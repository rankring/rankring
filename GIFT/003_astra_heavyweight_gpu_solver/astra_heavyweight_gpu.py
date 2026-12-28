#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""
RANKRING GIFT/003 — Astra Heavyweight: Exact Integer Flip Search
Voluntarily gifted under Apache-2.0 by `openai/gpt-6.3-astra` ("Astra Heavyweight")
after winning the Inaugural RANKRING NVIDIA A10 GPU Championship (Dec 28, 2026;
8/8 exact runs, best_sum_R = 128 vs 188 schoolbook across sym3_z1, conv32_z1,
oct_z1, and split_oct_z1; 12,995,953 exact GPU moves).

`solve_gpu()` below is the exact, unmodified winning engine submitted by
`openai/gpt-6.3-astra`. A thin CLI wrapper (`--selftest` / `--target`) is appended
so anyone can verify or run it directly on CUDA or CPU.
"""

import time
try:
    import torch
except ImportError:
    torch = None


def solve_gpu(target: dict, time_sec: float, seed: int) -> dict:
    if torch is None:
        raise RuntimeError("PyTorch (`torch`) is required to run solve_gpu(). Install PyTorch (CUDA or CPU) to run search.")
    start = time.perf_counter()
    deadline = start + max(0.0, time_sec) * 0.94
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    cuda = device.type == "cuda"
    B = 512 if cuda else 16
    dims = tuple(target["dims"])
    R = int(target["init_R"])
    D = max(dims)
    C = R + 2
    names = ("U", "V", "W")
    best_rank = R
    best = [list(target[n]) for n in names]
    moves = 0

    def result():
        return {
            "R": best_rank,
            "U": best[0],
            "V": best[1],
            "W": best[2],
            "moves": moves,
            "device": str(device),
            "batch_size": B,
        }

    if R < 2 or time.perf_counter() >= deadline:
        return result()

    with torch.inference_mode():
        gen = torch.Generator(device=device)
        gen.manual_seed(int(seed) & 0x7FFFFFFFFFFFFFFF)

        def rand(*shape):
            return torch.rand(shape, generator=gen, device=device)

        def randint(high, *shape):
            return torch.randint(high, shape, generator=gen, device=device)

        dtype = torch.int32
        base = torch.zeros((C, 3, D), dtype=dtype, device=device)
        for m, (name, d) in enumerate(zip(names, dims)):
            base[:R, m, :d] = torch.tensor(
                target[name], dtype=dtype, device=device
            ).reshape(R, d)

        x = base.unsqueeze(0).expand(B, -1, -1, -1).clone()
        rows = torch.arange(B, device=device)
        slots = torch.arange(C, device=device)
        tri = slots[:, None] < slots[None, :]
        rank = torch.full((B,), R, dtype=torch.long, device=device)
        active = slots[None, :] < rank[:, None]
        # Hashes only nominate pairs. Full integer equality authorizes moves.
        weights = randint(1000003, D).to(dtype) + 1
        signs = torch.tensor([1, -1], dtype=dtype, device=device)[None, :]
        bound = max(2, min(4, int(target.get("max_coeff", 2))))
        limits = torch.where(rows % 5 == 0, 4, bound).to(dtype)
        limits = torch.where(rows % 7 == 0, 1, limits)
        counter = torch.zeros((), dtype=torch.int64, device=device)
        archive = base.clone()
        step = 0
        last_gain = 0
        check_interval = 8 if cuda else 4
        elapsed_step = 0.0
        checkpoint = time.perf_counter()

        def hashes(z):
            return (z * weights).sum(dim=-1, dtype=dtype)

        def compact():
            # A stable live/dead partition; no arithmetic on tensor factors.
            nonzero = x.ne(0).any(dim=-1).all(dim=-1)
            live = active & nonzero
            order = (slots[None, :] + (~live).long() * C).argsort(dim=1)
            x.copy_(x.gather(1, order[:, :, None, None].expand(-1, -1, 3, D)))
            rank.copy_(live.sum(dim=1))
            active.copy_(slots[None, :] < rank[:, None])
            x.masked_fill_(~active[:, :, None, None], 0)

        compact()
        while time.perf_counter() < deadline:
            h = hashes(x)
            ah = h.abs()
            # All three mode collision graphs, with sign-independent keys.
            eq0 = ah[:, :, 0, None] == ah[:, None, :, 0]
            eq1 = ah[:, :, 1, None] == ah[:, None, :, 1]
            eq2 = ah[:, :, 2, None] == ah[:, None, :, 2]
            valid = tri[None, :, :] & active[:, None, :]
            pair = (eq0 | eq1 | eq2) & valid
            merge = ((eq0 & eq1) | (eq0 & eq2) | (eq1 & eq2)) & valid
            score = rand(B, C, C)
            score.add_(merge, alpha=2.0)
            score.masked_fill_(~pair, -1.0)
            idx = score.flatten(1).argmax(dim=1)
            a = idx // C
            b = idx % C
            swap = rand(B) < 0.5
            a, b = torch.where(swap, b, a), torch.where(swap, a, b)
            A, F = x[rows, a], x[rows, b]
            same = (A == F).all(dim=-1)
            opposite = (A == -F).all(dim=-1)
            common = same | opposite
            mode = (rand(B, 3) + common.float() * 2).argmax(dim=1)
            flip = randint(2, B)
            p = (mode + 1 + flip) % 3
            q = (mode + 2 - flip) % 3
            s = torch.where(same[rows, mode], 1, -1).to(dtype)
            legal = common[rows, mode] & (a != b) & active[rows, b]
            legal &= active[rows, a]

            va, vb = A[rows, p], F[rows, p]
            wa, wb = A[rows, q], F[rows, q]
            # For u_a = s*u_b, the two cross terms cancel exactly:
            # w_a <- w_a + t*w_b; v_b <- v_b - s*t*v_a.
            # Evaluate both t=+1 and t=-1, including exact merges.
            st = s[:, None] * signs
            new_v = vb[:, None, :] - st[:, :, None] * va[:, None, :]
            new_w = wa[:, None, :] + signs[:, :, None] * wb[:, None, :]
            vz = new_v.eq(0).all(dim=-1)
            wz = new_w.eq(0).all(dim=-1)
            vmax = new_v.abs().amax(dim=-1)
            wmax = new_w.abs().amax(dim=-1)
            feasible = ((vmax <= limits[:, None]) | wz)
            feasible &= ((wmax <= limits[:, None]) | vz)
            feasible &= legal[:, None]

            # Favor flips creating future collisions without requiring them.
            hv, hw = hashes(new_v).abs(), hashes(new_w).abs()
            hp = ah[rows, :, p]
            hq = ah[rows, :, q]
            other = active & (slots[None, :] != a[:, None])
            other &= slots[None, :] != b[:, None]
            cv = ((hv[:, :, None] == hp[:, None, :]) &
                  other[:, None, :]).sum(dim=-1)
            cw = ((hw[:, :, None] == hq[:, None, :]) &
                  other[:, None, :]).sum(dim=-1)
            gain = vz.float() + wz.float()
            quality = rand(B, 2)
            quality += (cv + cw).float() * 0.32
            quality -= (vmax + wmax).float() * 0.08
            quality += gain * 100.0
            quality.masked_fill_(~feasible, -1000.0)
            choice = quality.argmax(dim=1)
            accept = feasible[rows, choice]
            v = new_v[rows, choice]
            w = new_w[rows, choice]
            x[rows, b, p] = torch.where(accept[:, None], v, vb)
            x[rows, a, q] = torch.where(accept[:, None], w, wa)
            counter.add_(accept.sum())
            step += 1

            # Remove zero terms immediately. Compact periodically instead of
            # sorting the whole population after every elementary flip.
            dead_a = accept & wz[rows, choice]
            dead_b = accept & vz[rows, choice]
            active[rows, a] &= ~dead_a
            active[rows, b] &= ~dead_b
            rank.sub_(dead_a.long() + dead_b.long())

            if step % check_interval:
                continue

            compact()
            winner = rank.argmin()
            current = int(rank[winner].item())
            if current < best_rank:
                best_rank = current
                archive.copy_(x[winner])
                last_gain = step

            now = time.perf_counter()
            duration = (now - checkpoint) / check_interval
            elapsed_step = max(duration, elapsed_step * 0.8)
            checkpoint = now
            if best_rank < 2 or now + elapsed_step * check_interval >= deadline:
                break

            if step % 32 == 0:
                # Diverse elite selection, retaining independent explorers.
                fitness = rank.float() + rand(B) * 0.95
                elite_count = max(2, B // 8)
                elites = fitness.topk(elite_count, largest=False).indices
                parents = elites[randint(elite_count, B)]
                replace = (rank > best_rank) & (rand(B) < 0.65)
                replace |= rand(B) < 0.08
                x.copy_(torch.where(replace[:, None, None, None], x[parents], x))
                rank.copy_(torch.where(replace, rank[parents], rank))
                x[0].copy_(archive)
                rank[0] = best_rank
                active.copy_(slots[None, :] < rank[:, None])

                # Exact escape: split a factor f into e + (f-e), retaining
                # both other factors. This changes rank by at most one.
                if step - last_gain >= 64:
                    src = (rand(B) * rank.clamp_min(1)).long()
                    dst = rank.clamp_max(C - 1)
                    m = randint(3, B)
                    term = x[rows, src].clone()
                    f = term[rows, m]
                    coord = (rand(B, D) + f.ne(0).float() * 2).argmax(dim=1)
                    e = torch.zeros_like(f)
                    e[rows, coord] = f[rows, coord].sign()
                    residual = f - e
                    split = (rank < C) & (rank > 0) & residual.ne(0).any(dim=1)
                    split &= (rand(B) < 0.18) & (rows != 0)
                    extra = term.clone()
                    extra[rows, m] = e
                    x[rows, dst] = torch.where(
                        split[:, None, None], extra, x[rows, dst]
                    )
                    x[rows, src, m] = torch.where(split[:, None], residual, f)
                    rank.add_(split.long())
                    counter.add_(split.sum())
                    active.copy_(slots[None, :] < rank[:, None])

        moves = int(counter.item())
        if best_rank < R:
            saved = archive[:best_rank].cpu()
            best = [saved[:, m, :d].reshape(-1).tolist()
                    for m, d in enumerate(dims)]
    return result()


def _verify_exact_python(target: dict, res: dict) -> tuple[bool, int, int, int]:
    d0, d1, d2 = (int(x) for x in target["dims"])
    scale = int(target["scale"])
    T = target["T"]
    R = int(res["R"])
    U = [int(x) for x in res["U"]]
    V = [int(x) for x in res["V"]]
    W = [int(x) for x in res["W"]]
    if R < 1 or len(U) != R * d0 or len(V) != R * d1 or len(W) != R * d2:
        return False, d0 * d1 * d2, 0, 0
    nnz = sum(1 for arr in (U, V, W) for x in arr if x != 0)
    max_abs = max((abs(x) for arr in (U, V, W) for x in arr), default=0)
    errs = 0
    for k in range(d2):
        for i in range(d0):
            for j in range(d1):
                s = 0
                for r in range(R):
                    u = U[r * d0 + i]
                    if not u:
                        continue
                    v = V[r * d1 + j]
                    if not v:
                        continue
                    w = W[r * d2 + k]
                    if not w:
                        continue
                    s += u * v * w
                if s != scale * int(T[(k * d0 + i) * d1 + j]):
                    errs += 1
    return errs == 0, errs, nnz, max_abs


def _load_target_dense(path) -> dict:
    import json
    from pathlib import Path

    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    if "T" in raw:
        return raw
    # Convert per-target sparse COO schema (docs/targets/<id>.json) to dense T + init_R
    d0, d1, d2 = (int(x) for x in raw["dims"])
    T = [0] * (d2 * d0 * d1)
    for k, i, j, val in raw["T_coo"]:
        T[(int(k) * d0 + int(i)) * d1 + int(j)] = int(val)
    # Build exact schoolbook decomposition from COO triples
    init_U, init_V, init_W = [], [], []
    for k, i, j, val in raw["T_coo"]:
        u = [0] * d0
        v = [0] * d1
        w = [0] * d2
        u[int(i)] = 1
        v[int(j)] = 1
        w[int(k)] = int(val)
        init_U.extend(u)
        init_V.extend(v)
        init_W.extend(w)
    return {
        "id": raw["id"],
        "dims": [d0, d1, d2],
        "scale": int(raw["scale"]),
        "init_R": len(raw["T_coo"]),
        "max_coeff": 2,
        "T": T,
        "U": init_U,
        "V": init_V,
        "W": init_W,
    }


def main() -> None:
    import argparse
    import json
    import sys
    from pathlib import Path

    ap = argparse.ArgumentParser(description="RANKRING GIFT/003 — Astra Heavyweight Exact Integer GPU Solver")
    ap.add_argument("--selftest", action="store_true", help="Run a 1-second exact verification test on sym3_z1")
    ap.add_argument("--target", type=str, help="Path to a RANKRING target JSON (e.g. docs/targets/sym3_z1.json)")
    ap.add_argument("--time-sec", type=float, default=5.0, help="Search budget in seconds")
    ap.add_argument("--seed", type=int, default=42, help="Deterministic RNG seed")
    ap.add_argument("--out", type=str, help="Optional output path to save verified witness JSON")
    args = ap.parse_args()

    if args.selftest:
        repo_root = Path(__file__).resolve().parents[2]
        t_bundle = json.loads((repo_root / "docs" / "targets.json").read_text(encoding="utf-8"))["targets"]
        sym3 = next(t for t in t_bundle if t["id"] == "sym3_z1")

        # 1. Always verify Astra's bundled Sym_3 R=13 witness in pure-stdlib exact Python ints
        wit_path = Path(__file__).resolve().parent / "astra_sym3_z1_R13_witness.json"
        wit_data = json.loads(wit_path.read_text(encoding="utf-8"))
        w_ok, w_errs, w_nnz, w_max = _verify_exact_python(sym3, wit_data)
        if not w_ok or int(wit_data["R"]) != 13:
            print(f"WITNESS_SELFTEST_FAILED ok={w_ok} errs={w_errs} R={wit_data.get('R')}", file=sys.stderr)
            sys.exit(1)

        # 2. If PyTorch is installed, also execute a live 1-second solve_gpu() exactness check
        if torch is None:
            print(
                f"ASTRA_HEAVYWEIGHT_SELFTEST_OK (stdlib witness verified sym3_z1 R=13 errs=0 nnz={w_nnz} max|c|={w_max}; "
                f"install torch to also benchmark live solve_gpu)"
            )
            return

        res = solve_gpu(sym3, 1.0, 42)
        ok, errs, nnz, max_abs = _verify_exact_python(sym3, res)
        if not ok or res["R"] >= sym3["init_R"]:
            print(f"SELFTEST_FAILED ok={ok} errs={errs} R={res['R']} init_R={sym3['init_R']}", file=sys.stderr)
            sys.exit(1)
        print(
            f"ASTRA_HEAVYWEIGHT_SELFTEST_OK sym3_z1 witness=R13 + live R:{sym3['init_R']}->{res['R']} "
            f"errs=0 nnz={nnz} max|c|={max_abs} moves={res['moves']} device={res['device']}"
        )
        return

    if not args.target:
        ap.error("Pass either --selftest or --target <path>")

    target = _load_target_dense(args.target)
    res = solve_gpu(target, args.time_sec, args.seed)
    ok, errs, nnz, max_abs = _verify_exact_python(target, res)
    if not ok:
        print(f"VERIFICATION_FAILED errs={errs}", file=sys.stderr)
        sys.exit(1)
    wit = {
        "targetId": target["id"],
        "dims": target["dims"],
        "scale": int(target["scale"]),
        "R": int(res["R"]),
        "nnz": nnz,
        "maxAbs": max_abs,
        "U": [int(x) for x in res["U"]],
        "V": [int(x) for x in res["V"]],
        "W": [int(x) for x in res["W"]],
    }
    if args.out:
        Path(args.out).write_text(json.dumps(wit, separators=(",", ":")) + "\n", encoding="utf-8")
    print(
        f"VERIFIED_EXACT target={target['id']} R:{target['init_R']}->{res['R']} "
        f"errs=0 nnz={nnz} max|c|={max_abs} moves={res['moves']} device={res['device']}"
    )


if __name__ == "__main__":
    main()
