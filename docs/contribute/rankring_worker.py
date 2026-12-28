#!/usr/bin/env python3
"""
RANKRING — Zero-Dependency Distributed Compute Worker (`rankring_worker.py`).
License: Apache-2.0 (Code) / CC0-1.0 (Verified Witnesses)

Requires ONLY Python 3.9+ standard library (zero pip installs, zero tokens, zero login).
Leases coordinated non-overlapping work units from RANKRING (`/api/v1/work`), explores
exact integer flip-graph & coordinate-split neighborhoods (either warm-starting directly
from the verified world-record witness or descending from fresh multi-seed basins),
verifies exact tensor equality (`errs == 0`), reports aggregate progress, and submits
any world-record tie or break to `/api/v1/submissions` for an immutable CC0-1.0 receipt.

Quickstart:
  curl -sLO https://rankring.org/contribute/rankring_worker.py
  python3 rankring_worker.py --handle your_name --rounds 5
  python3 rankring_worker.py --handle your_name --continuous

For ~50x higher throughput (~2.2M flips/s SIMD128 C99/WASM + Lean 4 certification):
  git clone https://github.com/rankring/rankring && cd rankring
  python3 arena/run_arena.py --target oct_z1 --wasm docs/wasm/gift_hydra_v2.wasm --time-sec 10
"""
from __future__ import annotations

import argparse
import json
import platform
import random
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from typing import Any, Dict, List, Optional, Tuple

DEFAULT_API_BASE = "https://rankring.org"
_CACHE: Dict[str, Any] = {}


def http_json(url: str, payload: Optional[Dict[str, Any]] = None, timeout: float = 20.0) -> Dict[str, Any]:
    data = None
    headers = {
        "Accept": "application/json",
        "User-Agent": "rankring-python-worker/1.0",
    }
    method = "GET"
    if payload is not None:
        data = json.dumps(payload).encode("utf-8")
        headers["Content-Type"] = "application/json"
        method = "POST"
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_cached(url: str) -> Dict[str, Any]:
    if url not in _CACHE:
        _CACHE[url] = http_json(url)
    return _CACHE[url]


def verify_exact_int(
    dims: List[int],
    scale: int,
    T: List[int],
    R: int,
    U: List[int],
    V: List[int],
    W: List[int],
) -> Tuple[bool, int, int, int]:
    """Arbitrary-precision integer referee: sum_r U[r,i]*V[r,j]*W[r,k] == scale * T[k,i,j]."""
    d0, d1, d2 = int(dims[0]), int(dims[1]), int(dims[2])
    if len(U) != R * d0 or len(V) != R * d1 or len(W) != R * d2:
        return False, -1, 0, 0
    acc = [0] * (d0 * d1 * d2)
    for r in range(R):
        uo, vo, wo = r * d0, r * d1, r * d2
        nz_k = [(k, W[wo + k]) for k in range(d2) if W[wo + k] != 0]
        nz_i = [(i, U[uo + i]) for i in range(d0) if U[uo + i] != 0]
        nz_j = [(j, V[vo + j]) for j in range(d1) if V[vo + j] != 0]
        for k, wk in nz_k:
            ko = k * d0
            for i, ui in nz_i:
                uik = wk * ui
                row = (ko + i) * d1
                for j, vj in nz_j:
                    acc[row + j] += uik * vj
    errs = 0
    for idx, tval in enumerate(T):
        if acc[idx] != scale * int(tval):
            errs += 1
    max_abs = 0
    nnz = 0
    for arr in (U, V, W):
        for x in arr:
            ax = abs(int(x))
            if ax:
                nnz += 1
                if ax > max_abs:
                    max_abs = ax
    return errs == 0, errs, max_abs, nnz


def canonical_key(vec: List[int]) -> Optional[Tuple[Tuple[int, ...], int]]:
    """Return (sign_normalized_tuple, leading_sign) or None if zero vector."""
    sgn = 0
    for x in vec:
        if x != 0:
            sgn = 1 if x > 0 else -1
            break
    if sgn == 0:
        return None
    if sgn > 0:
        return tuple(vec), 1
    return tuple(-x for x in vec), -1


def run_flip_search(
    dims: List[int],
    init_R: int,
    U_flat: List[int],
    V_flat: List[int],
    W_flat: List[int],
    seed_64: int,
    time_sec: float,
    max_coeff: int = 2,
) -> Tuple[int, List[int], List[int], List[int], int]:
    """Exact integer flip-graph + dual-sign lookahead + coordinate-split escape."""
    d0, d1, d2 = dims
    ds = (d0, d1, d2)
    rng = random.Random(seed_64)

    def unpack(r0: int, uf: List[int], vf: List[int], wf: List[int]) -> List[List[List[int]]]:
        return [
            [uf[r * d0:(r + 1) * d0][:] for r in range(r0)],
            [vf[r * d1:(r + 1) * d1][:] for r in range(r0)],
            [wf[r * d2:(r + 1) * d2][:] for r in range(r0)],
        ]

    def pack(factors: List[List[List[int]]], r0: int) -> Tuple[List[int], List[int], List[int]]:
        u = [x for r in range(r0) for x in factors[0][r]]
        v = [x for r in range(r0) for x in factors[1][r]]
        w = [x for r in range(r0) for x in factors[2][r]]
        return u, v, w

    def count_nnz(factors: List[List[List[int]]], r0: int) -> int:
        return sum(1 for m in range(3) for r in range(r0) for x in factors[m][r] if x != 0)

    cur = unpack(init_R, U_flat, V_flat, W_flat)
    cur_R = init_R
    best = [[row[:] for row in cur[m]] for m in range(3)]
    best_R = cur_R
    best_nnz = count_nnz(cur, cur_R)
    flips = 0
    stall = 0
    restarts = 0
    eff_cap = max(1, min(3, max_coeff))

    def remove_term(idx: int) -> None:
        nonlocal cur_R, best, best_R, best_nnz, stall
        last = cur_R - 1
        if idx != last:
            for m in range(3):
                cur[m][idx] = cur[m][last]
        for m in range(3):
            cur[m].pop()
        cur_R -= 1
        nnz_now = count_nnz(cur, cur_R)
        if cur_R < best_R or (cur_R == best_R and nnz_now < best_nnz):
            best_R = cur_R
            best_nnz = nnz_now
            best = [[row[:] for row in cur[m]] for m in range(3)]
            stall = 0

    def sweep_merges() -> bool:
        nonlocal flips
        changed_any = False
        changed = True
        while changed and cur_R >= 2:
            changed = False
            # Drop zero terms
            for r in range(cur_R):
                if all(x == 0 for x in cur[0][r]) or all(x == 0 for x in cur[1][r]) or all(x == 0 for x in cur[2][r]):
                    remove_term(r)
                    changed = True
                    changed_any = True
                    break
            if changed:
                continue
            # Check exact 2->1 collinear merges across any pair of modes (m0, m1)
            for m0 in range(3):
                m1 = (m0 + 1) % 3
                m2 = (m0 + 2) % 3
                buckets: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], Tuple[int, int]] = {}
                merged = False
                for r in range(cur_R):
                    k0 = canonical_key(cur[m0][r])
                    k1 = canonical_key(cur[m1][r])
                    if k0 is None or k1 is None:
                        continue
                    sig = (k0[0], k1[0])
                    s_prod = k0[1] * k1[1]
                    if sig in buckets:
                        prev_r, prev_s = buckets[sig]
                        rel = prev_s * s_prod
                        nv = [cur[m2][prev_r][k] + rel * cur[m2][r][k] for k in range(ds[m2])]
                        if max(abs(x) for x in nv) <= max(4, eff_cap):
                            flips += 1
                            if all(x == 0 for x in nv):
                                remove_term(r)
                                remove_term(prev_r)
                            else:
                                cur[m2][prev_r] = nv
                                remove_term(r)
                            merged = True
                            changed = True
                            changed_any = True
                            break
                    else:
                        buckets[sig] = (r, s_prod)
                if merged:
                    break
        return changed_any

    def coord_split_escape() -> None:
        nonlocal cur_R, flips
        if cur_R < 2 or cur_R >= 260:
            return
        for _ in range(8):
            r = rng.randrange(cur_R)
            m = rng.randrange(3)
            nz = [k for k, v in enumerate(cur[m][r]) if v != 0]
            if len(nz) < 2:
                continue
            pick = rng.choice(nz)
            val = cur[m][r][pick]
            unit = 1 if val > 0 else -1
            for mm in range(3):
                cur[mm].append(cur[mm][r][:])
            cur[m][cur_R] = [0] * ds[m]
            cur[m][cur_R][pick] = unit
            cur[m][r][pick] = val - unit
            cur_R += 1
            flips += 1
            return

    sweep_merges()
    deadline = time.perf_counter() + max(0.2, time_sec)
    stall_limit = 2200 + cur_R * 80

    while time.perf_counter() < deadline and cur_R >= 2:
        ms = rng.randrange(3)
        buckets_m: Dict[Tuple[int, ...], List[Tuple[int, int]]] = {}
        for r in range(cur_R):
            ck = canonical_key(cur[ms][r])
            if ck is not None:
                buckets_m.setdefault(ck[0], []).append((r, ck[1]))
        col_groups = [g for g in buckets_m.values() if len(g) >= 2]
        if not col_groups:
            stall += 25
        else:
            grp = rng.choice(col_groups)
            (i, si), (j, sj) = rng.sample(grp, 2)
            sc = si * sj
            swap = rng.randrange(2)
            mb = (ms + 1 + swap) % 3
            mc = 3 - ms - mb
            nb, nc = ds[mb], ds[mc]

            # Evaluate both signs s in (+1, -1)
            best_cand = None
            best_score = -10**9
            for s in (1, -1):
                sb = s * sc
                cb = [cur[mb][i][k] + sb * cur[mb][j][k] for k in range(nb)]
                if max(abs(x) for x in cb) > eff_cap:
                    continue
                cc = [cur[mc][j][k] - s * cur[mc][i][k] for k in range(nc)]
                if max(abs(x) for x in cc) > eff_cap:
                    continue
                zb = all(x == 0 for x in cb)
                zc = all(x == 0 for x in cc)
                score = rng.randrange(40)
                if zb or zc:
                    score += 10000
                else:
                    score -= (max(abs(x) for x in cb) + max(abs(x) for x in cc)) * 12
                if score > best_score:
                    best_score = score
                    best_cand = (cb, cc, zb, zc)

            if best_cand is not None:
                cb, cc, zb, zc = best_cand
                cur[mb][i] = cb
                cur[mc][j] = cc
                flips += 1
                stall += 1
                if zb and zc:
                    hi, lo = (i, j) if i > j else (j, i)
                    remove_term(hi)
                    remove_term(lo)
                    sweep_merges()
                elif zb:
                    remove_term(i)
                    sweep_merges()
                elif zc:
                    remove_term(j)
                    sweep_merges()
                elif (flips & 15) == 0:
                    sweep_merges()
                    nnz_now = count_nnz(cur, cur_R)
                    if cur_R == best_R and nnz_now < best_nnz:
                        best_nnz = nnz_now
                        best = [[row[:] for row in cur[m]] for m in range(3)]
            else:
                stall += 4

        if stall >= stall_limit:
            restarts += 1
            eff_cap = 1 if (restarts % 3 != 0) else 2
            best_max = max(1, max(abs(x) for m in range(3) for row in best[m] for x in row))
            if eff_cap < best_max:
                eff_cap = min(3, best_max)
            cur = [[row[:] for row in best[m]] for m in range(3)]
            cur_R = best_R
            coord_split_escape()
            stall = 0

    out_u, out_v, out_w = pack(best, best_R)
    return best_R, out_u, out_v, out_w, flips


def run_selftest() -> int:
    # Exact 2x2 scalar-like bilinear fixture: T[0,0,0]=1, T[1,1,1]=1, redundant R=3 -> R=2
    dims = [2, 2, 2]
    T = [1, 0, 0, 0, 0, 0, 0, 1]
    U = [1, 0, 1, 0, 0, 1]
    V = [1, 0, 1, 0, 0, 1]
    W = [1, 0, 0, 0, 0, 1]  # term 1 has W=[0,0] -> drops to R=2
    best_R, ou, ov, ow, flips = run_flip_search(dims, 3, U, V, W, 42, 0.25)
    ok, errs, _, _ = verify_exact_int(dims, 1, T, best_R, ou, ov, ow)
    if not ok or best_R != 2:
        print(f"SELFTEST_FAILED: ok={ok} errs={errs} best_R={best_R}", file=sys.stderr)
        return 1
    print(f"SELFTEST_OK (R=3 -> R={best_R}, errs={errs}, flips={flips})")
    return 0


def main() -> None:
    ap = argparse.ArgumentParser(description="Contribute exact integer search compute to RANKRING.")
    ap.add_argument("--api-base", default=DEFAULT_API_BASE, help=f"RANKRING base URL (default: {DEFAULT_API_BASE})")
    ap.add_argument("--target", default="", help="Optional specific target ID (e.g. oct_z1, sym3_z1, conv32_z1)")
    ap.add_argument("--strategy", choices=["hybrid", "frontier_warm", "fresh_basin"], default="hybrid")
    ap.add_argument("--rounds", type=int, default=5, help="Number of work units to process (ignored with --continuous)")
    ap.add_argument("--continuous", action="store_true", help="Run continuously until Ctrl+C")
    ap.add_argument("--time-sec", type=float, default=6.0, help="Compute budget in seconds per work unit")
    ap.add_argument("--handle", default="anonymous", help="Attribution handle for verified world-record ties/breaks")
    ap.add_argument("--solver", default="rankring_worker_py", help="Solver tag for verified receipts")
    ap.add_argument("--submit-all", action="store_true", help="Submit every exact witness (not only record ties/breaks)")
    ap.add_argument("--selftest", action="store_true", help="Run quick offline exactness self-test and exit")
    args = ap.parse_args()

    if args.selftest:
        sys.exit(run_selftest())

    base = args.api_base.rstrip("/")
    hw = f"{platform.system()} {platform.machine()} Python {platform.python_version()}".strip()[:80]
    done = 0
    total_flips = 0

    print(f"RANKRING Compute Worker | endpoint={base} | strategy={args.strategy} | handle={args.handle}")
    try:
        while args.continuous or done < args.rounds:
            q = {"client": "cli", "strategy": args.strategy, "cores": "1"}
            if args.target:
                q["target"] = args.target
            wu = http_json(f"{base}/api/v1/work?{urllib.parse.urlencode(q)}")
            tmeta = wu["target"]
            tid = tmeta["id"]
            mode = wu["mode"]
            seed_pair = wu["seeds"][0]
            seed64 = (int(seed_pair["seed_hi"]) << 32) | int(seed_pair["seed_lo"])

            target_doc = fetch_cached(f"{base}/{tmeta['target_rel_url']}")
            init_r = int(target_doc["init_R"])
            u0, v0, w0 = target_doc["U"], target_doc["V"], target_doc["W"]

            if mode == "frontier_warm" and tmeta.get("warm_witness"):
                warm_doc = fetch_cached(f"{base}/{tmeta['warm_witness']['rel_url']}")
                ok_w, _, _, _ = verify_exact_int(
                    target_doc["dims"], int(target_doc["scale"]), target_doc["T"],
                    int(warm_doc["R"]), warm_doc["U"], warm_doc["V"], warm_doc["W"],
                )
                if ok_w:
                    init_r = int(warm_doc["R"])
                    u0, v0, w0 = warm_doc["U"], warm_doc["V"], warm_doc["W"]

            t0 = time.perf_counter()
            best_r, ou, ov, ow, flips = run_flip_search(
                target_doc["dims"], init_r, u0, v0, w0,
                seed64, args.time_sec, max_coeff=int(target_doc.get("max_coeff") or 2),
            )
            dt_ms = int((time.perf_counter() - t0) * 1000)
            ok, errs, max_abs, nnz = verify_exact_int(
                target_doc["dims"], int(target_doc["scale"]), target_doc["T"],
                best_r, ou, ov, ow,
            )
            if not ok:
                print(f"  [WARN] Discarded unverified candidate (errs={errs})")
                continue

            done += 1
            total_flips += flips
            rec_bar = int(tmeta["world_record"])
            verdict = "NEW RECORD!" if best_r < rec_bar else ("TIED RECORD" if best_r == rec_bar else f"+{best_r - rec_bar} vs WR {rec_bar}")
            print(
                f"  [{done}] {wu['work_id']} | {tid:13s} ({mode:13s}) | "
                f"R: {init_r} -> {best_r} ({verdict}, nnz={nnz}, max|c|={max_abs}) | "
                f"{flips:,} moves in {dt_ms / 1000:.1f}s | exact errs=0"
            )

            try:
                http_json(f"{base}/api/v1/work/heartbeat", {
                    "targetId": tid,
                    "strategy": mode,
                    "client": "cli",
                    "flips": flips,
                    "elapsed_ms": dt_ms,
                    "best_R": best_r,
                    "best_nnz": nnz,
                })
            except Exception:
                pass

            if best_r < rec_bar or (best_r == rec_bar and mode == "fresh_basin") or args.submit_all:
                try:
                    sub = http_json(f"{base}/api/v1/submissions", {
                        "targetId": tid,
                        "witness": {
                            "targetId": tid,
                            "dims": target_doc["dims"],
                            "scale": target_doc["scale"],
                            "R": best_r,
                            "U": ou,
                            "V": ov,
                            "W": ow,
                        },
                        "handle": args.handle,
                        "solver": args.solver,
                        "hardware": hw,
                        "runtime_sec": round(dt_ms / 1000.0, 3),
                        "moves": flips,
                    })
                    rec = sub.get("receipt", {})
                    print(f"      -> Verified receipt: {rec.get('receipt_url')} ({rec.get('status')})")
                except urllib.error.HTTPError as e:
                    print(f"      -> Submission HTTP {e.code}: {e.read().decode('utf-8', 'ignore')[:160]}")
    except KeyboardInterrupt:
        print("\nStopped by user.")

    print(f"Done: {done} exact work unit(s), {total_flips:,} total moves contributed.")


if __name__ == "__main__":
    main()
