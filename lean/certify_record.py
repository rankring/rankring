#!/usr/bin/env python3
"""
RANKRING — Standalone Zero-Mathlib Lean 4 (`[propext]`) Certificate Generator.

Emits a self-contained Lean 4 theorem proving that a verified bilinear witness
(U, V, W, scale) satisfies fastMul p q = scaleOut scale (refMul p q) over ANY
arbitrary noncommutative ring (`NCRing R`) — zero Mathlib imports, zero commutativity
assumed, strictly `#print axioms` -> `[propext]`.

Usage:
  python3 lean/certify_record.py docs/targets.json witness.json --out cert.lean [--verify]
"""
from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import List

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "arena"))
from verify_exact import verify_flat_exact_int

LEAN_PREAMBLE = r"""/-!
Zero-Mathlib Standalone Noncommutative Ring Bilinear Reflection Kernel (RANKRING).
Requires ZERO external libraries and ZERO commutativity of multiplication (`mul_comm`).
-/

set_option maxHeartbeats 4000000

class NCRing (R : Type u) where
  zero : R
  add : R → R → R
  mul : R → R → R
  zsmul : Int → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a : R, mul zero a = zero
  mul_zero : ∀ a : R, mul a zero = zero
  zsmul_zero : ∀ a : R, zsmul 0 a = zero
  zsmul_one : ∀ a : R, zsmul 1 a = a
  zsmul_add : ∀ m n : Int, ∀ a : R, zsmul (m + n) a = add (zsmul m a) (zsmul n a)
  zsmul_distrib : ∀ n : Int, ∀ a b : R, zsmul n (add a b) = add (zsmul n a) (zsmul n b)
  zsmul_mul_left : ∀ n : Int, ∀ a b : R, mul (zsmul n a) b = zsmul n (mul a b)
  zsmul_mul_right : ∀ n : Int, ∀ a b : R, mul a (zsmul n b) = zsmul n (mul a b)
  zsmul_assoc : ∀ m n : Int, ∀ a : R, zsmul m (zsmul n a) = zsmul (m * n) a

instance : NCRing Int where
  zero := 0
  add := Int.add
  mul := Int.mul
  zsmul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  zsmul_zero := Int.zero_mul
  zsmul_one := Int.one_mul
  zsmul_add := Int.add_mul
  zsmul_distrib := Int.mul_add
  zsmul_mul_left := Int.mul_assoc
  zsmul_mul_right := fun n a b => by
    show a * (n * b) = n * (a * b)
    rw [← Int.mul_assoc, Int.mul_comm a n, Int.mul_assoc]
  zsmul_assoc := fun m n a => (Int.mul_assoc m n a).symm

namespace NCReflect

def dotLin {R : Type u} [NCRing R] : List Int → List R → R
  | [], _ => NCRing.zero
  | _, [] => NCRing.zero
  | c :: cs, x :: xs => NCRing.add (NCRing.zsmul c x) (dotLin cs xs)

def bilinearRow {R : Type u} [NCRing R] (ai : R) : List Int → List R → R
  | [], _ => NCRing.zero
  | _, [] => NCRing.zero
  | c :: cs, bj :: bs => NCRing.add (NCRing.zsmul c (NCRing.mul ai bj)) (bilinearRow ai cs bs)

def bilinearMat {R : Type u} [NCRing R] : List (List Int) → List R → List R → R
  | [], _, _ => NCRing.zero
  | _, [], _ => NCRing.zero
  | row :: rows, ai :: as, b => NCRing.add (bilinearRow ai row b) (bilinearMat rows as b)

def rowAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: rowAdd xs ys

def rowScale (c : Int) (xs : List Int) : List Int := xs.map (fun x => c * x)

def matAdd : List (List Int) → List (List Int) → List (List Int)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => rowAdd x y :: matAdd xs ys

def matScale (c : Int) : List (List Int) → List (List Int)
  | [] => []
  | r :: rs => rowScale c r :: matScale c rs

def outerProd : List Int → List Int → List (List Int)
  | [], _ => []
  | ui :: us, v => rowScale ui v :: outerProd us v

def accumScheme : List Int → List (List Int) → List (List Int) → List (List Int)
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | w :: ws, u :: us, v :: vs => matAdd (matScale w (outerProd u v)) (accumScheme ws us vs)

def evalProds {R : Type u} [NCRing R] (a b : List R) : List (List Int) → List (List Int) → List R
  | [], _ => []
  | _, [] => []
  | u :: us, v :: vs => NCRing.mul (dotLin u a) (dotLin v b) :: evalProds a b us vs

theorem add_ac4 {R : Type u} [NCRing R] (w x y z : R) :
    NCRing.add (NCRing.add w x) (NCRing.add y z) =
    NCRing.add (NCRing.add w y) (NCRing.add x z) := by
  rw [NCRing.add_assoc, ← NCRing.add_assoc x y z, NCRing.add_comm x y,
      NCRing.add_assoc y x z, ← NCRing.add_assoc]

theorem zsmul_zero_rhs {R : Type u} [NCRing R] (c : Int) :
    NCRing.zsmul c (NCRing.zero : R) = NCRing.zero := by
  calc NCRing.zsmul c (NCRing.zero : R)
      = NCRing.zsmul c (NCRing.zsmul 0 (NCRing.zero : R)) := by rw [NCRing.zsmul_zero]
    _ = NCRing.zsmul (c * 0) (NCRing.zero : R) := NCRing.zsmul_assoc c 0 NCRing.zero
    _ = NCRing.zsmul 0 (NCRing.zero : R) := by rw [Int.mul_zero]
    _ = NCRing.zero := NCRing.zsmul_zero NCRing.zero

theorem bilinearRow_add {R : Type u} [NCRing R] (ai : R) (r1 r2 : List Int) (b : List R) :
    bilinearRow ai (rowAdd r1 r2) b = NCRing.add (bilinearRow ai r1 b) (bilinearRow ai r2 b) := by
  induction r1 generalizing r2 b with
  | nil => simp [rowAdd, bilinearRow, NCRing.zero_add]
  | cons x xs ih =>
    cases r2 with
    | nil => simp [rowAdd, bilinearRow, NCRing.add_zero]
    | cons y ys =>
      cases b with
      | nil => simp [rowAdd, bilinearRow, NCRing.add_zero]
      | cons bj bs =>
        simp only [rowAdd, bilinearRow, NCRing.zsmul_add, ih]
        exact add_ac4 _ _ _ _

theorem bilinearRow_scale {R : Type u} [NCRing R] (ai : R) (c : Int) (r : List Int) (b : List R) :
    bilinearRow ai (rowScale c r) b = NCRing.zsmul c (bilinearRow ai r b) := by
  induction r generalizing b with
  | nil => simp [rowScale, bilinearRow, zsmul_zero_rhs]
  | cons x xs ih =>
    cases b with
    | nil => simp [rowScale, List.map_cons, bilinearRow, zsmul_zero_rhs]
    | cons bj bs =>
      simp only [rowScale, List.map_cons, bilinearRow, NCRing.zsmul_distrib]
      rw [← NCRing.zsmul_assoc, ← ih]
      rfl

theorem matAdd_eval {R : Type u} [NCRing R] (M1 M2 : List (List Int)) (a b : List R) :
    bilinearMat (matAdd M1 M2) a b = NCRing.add (bilinearMat M1 a b) (bilinearMat M2 a b) := by
  induction M1 generalizing M2 a with
  | nil => simp [matAdd, bilinearMat, NCRing.zero_add]
  | cons r1 rs1 ih =>
    cases M2 with
    | nil => simp [matAdd, bilinearMat, NCRing.add_zero]
    | cons r2 rs2 =>
      cases a with
      | nil => simp [matAdd, bilinearMat, NCRing.add_zero]
      | cons ai as =>
        simp only [matAdd, bilinearMat, bilinearRow_add, ih]
        exact add_ac4 _ _ _ _

theorem matScale_eval {R : Type u} [NCRing R] (c : Int) (M : List (List Int)) (a b : List R) :
    bilinearMat (matScale c M) a b = NCRing.zsmul c (bilinearMat M a b) := by
  induction M generalizing a with
  | nil => simp [matScale, bilinearMat, zsmul_zero_rhs]
  | cons r rs ih =>
    cases a with
    | nil => simp [matScale, bilinearMat, zsmul_zero_rhs]
    | cons ai as =>
      simp only [matScale, bilinearMat, bilinearRow_scale, NCRing.zsmul_distrib, ih]

theorem mul_dotLin_right {R : Type u} [NCRing R] (ai : R) (v : List Int) (b : List R) :
    NCRing.mul ai (dotLin v b) = bilinearRow ai v b := by
  induction v generalizing b with
  | nil => simp [dotLin, bilinearRow, NCRing.mul_zero]
  | cons c cs ih =>
    cases b with
    | nil => simp [dotLin, bilinearRow, NCRing.mul_zero]
    | cons bj bs =>
      simp only [dotLin, bilinearRow, NCRing.left_distrib, NCRing.zsmul_mul_right, ih]

theorem dotLin_mul_dotLin {R : Type u} [NCRing R] (u v : List Int) (a b : List R) :
    NCRing.mul (dotLin u a) (dotLin v b) = bilinearMat (outerProd u v) a b := by
  induction u generalizing a with
  | nil => simp [dotLin, outerProd, bilinearMat, NCRing.zero_mul]
  | cons ui us ih =>
    cases a with
    | nil => simp [dotLin, outerProd, bilinearMat, NCRing.zero_mul]
    | cons ai as =>
      dsimp only [dotLin, outerProd, bilinearMat]
      rw [NCRing.right_distrib, NCRing.zsmul_mul_left, mul_dotLin_right, bilinearRow_scale, ih]

theorem scheme_eval_eq_accum {R : Type u} [NCRing R]
    (wk : List Int) (U V : List (List Int)) (a b : List R) :
    dotLin wk (evalProds a b U V) = bilinearMat (accumScheme wk U V) a b := by
  induction wk generalizing U V with
  | nil => simp [dotLin, accumScheme, bilinearMat]
  | cons w ws ih =>
    cases U with
    | nil => simp [evalProds, dotLin, accumScheme, bilinearMat]
    | cons u us =>
      cases V with
      | nil => simp [evalProds, dotLin, accumScheme, bilinearMat]
      | cons v vs =>
        simp only [evalProds, dotLin, accumScheme, matAdd_eval, matScale_eval,
                   dotLin_mul_dotLin, ih]

theorem row_cert {R : Type u} [NCRing R]
    (wk : List Int) (U V Tk : List (List Int)) (scale : Int) (a b : List R)
    (h : accumScheme wk U V = matScale scale Tk) :
    dotLin wk (evalProds a b U V) = NCRing.zsmul scale (bilinearMat Tk a b) := by
  rw [scheme_eval_eq_accum, h, matScale_eval]

end NCReflect
"""


def _lincomb(coeffs: List[int], prefix: str, drop_one: bool) -> str:
    terms = []
    for idx, c in enumerate(coeffs):
        if c == 0:
            continue
        if drop_one and c == 1:
            terms.append(f"{prefix}{idx}")
        elif c < 0:
            terms.append(f"({c}) ⊡ {prefix}{idx}")
        else:
            terms.append(f"{c} ⊡ {prefix}{idx}")
    return " ⊞ ".join(terms) if terms else "NCRing.zero"


def _ref_row(Tk: List[List[int]], nA: int, nB: int) -> str:
    terms = []
    for i in range(nA):
        for j in range(nB):
            c = Tk[i][j]
            if c == 0:
                continue
            cs = f"({c})" if c < 0 else str(c)
            terms.append(f"{cs} ⊡ (a{i} ⊠ b{j})")
    return " ⊞ ".join(terms) if terms else "NCRing.zero"


def emit_lean_ncring(target: dict, wit: dict) -> str:
    nA, nB, nC = [int(x) for x in target["dims"]]
    scale = int(target["scale"])
    R = int(wit["R"])
    T_flat, U_flat, V_flat, W_flat = target["T"], wit["U"], wit["V"], wit["W"]

    T = [[[T_flat[(k * nA + i) * nB + j] for j in range(nB)] for i in range(nA)] for k in range(nC)]
    U = [[U_flat[r * nA + i] for i in range(nA)] for r in range(R)]
    V = [[V_flat[r * nB + j] for j in range(nB)] for r in range(R)]
    W = [[W_flat[r * nC + k] for r in range(R)] for k in range(nC)]

    tag = re.sub(r"[^A-Za-z0-9]", "", target["id"].title()) + f"S{scale}R{R}"
    ns = f"AlienArena.{tag}"

    fmt_list = lambda xs: "[" + ", ".join(str(x) for x in xs) + "]"
    fmt_mat = lambda M: "[" + ", ".join(fmt_list(row) for row in M) + "]"

    lines = [
        "/-!",
        f"# RANKRING — Zero-Mathlib Lean 4 Exact {R}-Multiplication Certificate",
        f"Target: {target['name']} (`{target['id']}`), Dims: ({nA}, {nB}, {nC}), Rank: {R}, Scale: {scale}.",
        "ZERO Mathlib imports. Proved over ARBITRARY NONCOMMUTATIVE `NCRing R` (`[propext]` only).",
        "-/",
        "",
        LEAN_PREAMBLE,
        f"namespace {ns}",
        "",
        'local infixr:65 " ⊞ " => NCRing.add',
        'local infixl:70 " ⊠ " => NCRing.mul',
        'local infixr:75 " ⊡ " => NCRing.zsmul',
        "",
        "structure InA (R : Type u) where",
        *[f"  a{i} : R" for i in range(nA)],
        "structure InB (R : Type u) where",
        *[f"  b{j} : R" for j in range(nB)],
        "structure OutC (R : Type u) where",
        *[f"  c{k} : R" for k in range(nC)],
        "",
        "def scaleOut {R : Type u} [NCRing R] (s : Int) (o : OutC R) : OutC R :=",
        "  ⟨" + ", ".join(f"s ⊡ o.c{k}" for k in range(nC)) + "⟩",
        "",
        "def refMul {R : Type u} [NCRing R] (p : InA R) (q : InB R) : OutC R :=",
        "  " + "; ".join(f"let a{i} := p.a{i}" for i in range(nA)),
        "  " + "; ".join(f"let b{j} := q.b{j}" for j in range(nB)),
        *[f"  let r{k} : R := {_ref_row(T[k], nA, nB)}" for k in range(nC)],
        "  ⟨" + ", ".join(f"r{k}" for k in range(nC)) + "⟩",
        "",
        "def fastMul {R : Type u} [NCRing R] (p : InA R) (q : InB R) : OutC R :=",
        "  " + "; ".join(f"let a{i} := p.a{i}" for i in range(nA)),
        "  " + "; ".join(f"let b{j} := q.b{j}" for j in range(nB)),
        *[f"  let m{r} : R := ({_lincomb(U[r], 'a', False)}) ⊠ ({_lincomb(V[r], 'b', False)})" for r in range(R)],
        *[f"  let c{k} : R := {_lincomb(W[k], 'm', False)}" for k in range(nC)],
        "  ⟨" + ", ".join(f"c{k}" for k in range(nC)) + "⟩",
        "",
        f"def U_mat : List (List Int) := {fmt_mat(U)}",
        f"def V_mat : List (List Int) := {fmt_mat(V)}",
    ]
    for k in range(nC):
        lines.append(f"def W_{k} : List Int := {fmt_list(W[k])}")
        lines.append(f"def T_{k} : List (List Int) := {fmt_mat(T[k])}")
    lines.append("")
    for k in range(nC):
        lines.append(
            f"private theorem cert_k{k} : NCReflect.accumScheme W_{k} U_mat V_mat = "
            f"NCReflect.matScale {scale} T_{k} := rfl"
        )
    lines.append("")

    thm = f"{tag}_exact_ncring"
    a_vars = ", ".join(f"a{i}" for i in range(nA))
    b_vars = ", ".join(f"b{j}" for j in range(nB))
    a_list, b_list = f"[{a_vars}]", f"[{b_vars}]"
    rhs = "refMul p q" if scale == 1 else f"scaleOut {scale} (refMul p q)"
    lines += [
        f"theorem {thm} {{R : Type u}} [NCRing R] (p : InA R) (q : InB R) : fastMul p q = {rhs} := by",
        f"  rcases p with ⟨{a_vars}⟩",
        f"  rcases q with ⟨{b_vars}⟩",
        "  simp only [fastMul, refMul" + (", scaleOut" if scale != 1 else "") + ", OutC.mk.injEq]",
        *[f"  let m{r} : R := ({_lincomb(U[r], 'a', True)}) ⊠ ({_lincomb(V[r], 'b', True)})" for r in range(R)],
        f"  have h_ep : NCReflect.evalProds {a_list} {b_list} U_mat V_mat = [" + ", ".join(f"m{r}" for r in range(R)) + "] := by",
        "    simp only [U_mat, V_mat, NCReflect.evalProds, NCReflect.dotLin, NCRing.zsmul_zero, NCRing.zsmul_one, NCRing.zero_add, NCRing.add_zero, "
        + ", ".join(f"m{r}" for r in range(R)) + "]",
        "  refine ⟨" + ", ".join("?_" for _ in range(nC)) + "⟩",
    ]
    for k in range(nC):
        lines += [
            f"  · have h := NCReflect.row_cert W_{k} U_mat V_mat T_{k} {scale} {a_list} {b_list} cert_k{k}",
            "    rw [h_ep] at h",
            f"    simp only [W_{k}, T_{k}, NCReflect.dotLin, NCReflect.bilinearMat, NCReflect.bilinearRow, NCRing.zsmul_zero, NCRing.zsmul_one, NCRing.zero_add, NCRing.add_zero, NCRing.add_assoc] at h ⊢",
            "    try exact h",
        ]
    lines += ["", f"#print axioms {thm}", f"end {ns}", ""]
    return "\n".join(lines)


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit (and optionally verify) a zero-Mathlib Lean 4 NCRing certificate.")
    ap.add_argument("targets_json")
    ap.add_argument("witness_json")
    ap.add_argument("--out", required=True)
    ap.add_argument("--verify", action="store_true")
    args = ap.parse_args()

    targets = {t["id"]: t for t in json.loads(Path(args.targets_json).read_text())["targets"]}
    wit = json.loads(Path(args.witness_json).read_text())
    t = targets[wit["targetId"]]
    ok, errs, max_abs, nnz = verify_flat_exact_int(
        t["dims"], int(t["scale"]), t["T"], int(wit["R"]), wit["U"], wit["V"], wit["W"]
    )
    if not ok:
        raise SystemExit(f"Witness failed exact Python verification (errs={errs})!")
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(emit_lean_ncring(t, wit))
    print(f"WROTE {out_path} (exact={ok}, max|c|={max_abs}, nnz={nnz})")

    if args.verify:
        lean_bin = shutil.which("lean")
        if not lean_bin:
            raise SystemExit("`lean` binary not found in PATH.")
        p = subprocess.run([lean_bin, str(out_path)], capture_output=True, text=True)
        print(p.stdout)
        if p.stderr:
            print(p.stderr, file=sys.stderr)
        sys.exit(p.returncode)


if __name__ == "__main__":
    main()
