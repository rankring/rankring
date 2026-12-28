/-!
# Alien Arena — Zero-Mathlib Lean 4 Exact 27-Multiplication Certificate
Target: 8D Octonions (O) (`oct_z1`), Dims: (8, 8, 8), Rank: 27, Scale: 1.
ZERO Mathlib imports. Proved over ARBITRARY NONCOMMUTATIVE `NCRing R` (`[propext]` only).
-/

/-!
Zero-Mathlib Standalone Noncommutative Ring Bilinear Reflection Kernel (Alien Arena).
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

namespace AlienArena.OctZ1S1R27

local infixr:65 " ⊞ " => NCRing.add
local infixl:70 " ⊠ " => NCRing.mul
local infixr:75 " ⊡ " => NCRing.zsmul

structure InA (R : Type u) where
  a0 : R
  a1 : R
  a2 : R
  a3 : R
  a4 : R
  a5 : R
  a6 : R
  a7 : R
structure InB (R : Type u) where
  b0 : R
  b1 : R
  b2 : R
  b3 : R
  b4 : R
  b5 : R
  b6 : R
  b7 : R
structure OutC (R : Type u) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R
  c6 : R
  c7 : R

def scaleOut {R : Type u} [NCRing R] (s : Int) (o : OutC R) : OutC R :=
  ⟨s ⊡ o.c0, s ⊡ o.c1, s ⊡ o.c2, s ⊡ o.c3, s ⊡ o.c4, s ⊡ o.c5, s ⊡ o.c6, s ⊡ o.c7⟩

def refMul {R : Type u} [NCRing R] (p : InA R) (q : InB R) : OutC R :=
  let a0 := p.a0; let a1 := p.a1; let a2 := p.a2; let a3 := p.a3; let a4 := p.a4; let a5 := p.a5; let a6 := p.a6; let a7 := p.a7
  let b0 := q.b0; let b1 := q.b1; let b2 := q.b2; let b3 := q.b3; let b4 := q.b4; let b5 := q.b5; let b6 := q.b6; let b7 := q.b7
  let r0 : R := 1 ⊡ (a0 ⊠ b0) ⊞ (-1) ⊡ (a1 ⊠ b1) ⊞ (-1) ⊡ (a2 ⊠ b2) ⊞ (-1) ⊡ (a3 ⊠ b3) ⊞ (-1) ⊡ (a4 ⊠ b4) ⊞ (-1) ⊡ (a5 ⊠ b5) ⊞ (-1) ⊡ (a6 ⊠ b6) ⊞ (-1) ⊡ (a7 ⊠ b7)
  let r1 : R := 1 ⊡ (a0 ⊠ b1) ⊞ 1 ⊡ (a1 ⊠ b0) ⊞ 1 ⊡ (a2 ⊠ b3) ⊞ (-1) ⊡ (a3 ⊠ b2) ⊞ 1 ⊡ (a4 ⊠ b5) ⊞ (-1) ⊡ (a5 ⊠ b4) ⊞ (-1) ⊡ (a6 ⊠ b7) ⊞ 1 ⊡ (a7 ⊠ b6)
  let r2 : R := 1 ⊡ (a0 ⊠ b2) ⊞ (-1) ⊡ (a1 ⊠ b3) ⊞ 1 ⊡ (a2 ⊠ b0) ⊞ 1 ⊡ (a3 ⊠ b1) ⊞ 1 ⊡ (a4 ⊠ b6) ⊞ 1 ⊡ (a5 ⊠ b7) ⊞ (-1) ⊡ (a6 ⊠ b4) ⊞ (-1) ⊡ (a7 ⊠ b5)
  let r3 : R := 1 ⊡ (a0 ⊠ b3) ⊞ 1 ⊡ (a1 ⊠ b2) ⊞ (-1) ⊡ (a2 ⊠ b1) ⊞ 1 ⊡ (a3 ⊠ b0) ⊞ 1 ⊡ (a4 ⊠ b7) ⊞ (-1) ⊡ (a5 ⊠ b6) ⊞ 1 ⊡ (a6 ⊠ b5) ⊞ (-1) ⊡ (a7 ⊠ b4)
  let r4 : R := 1 ⊡ (a0 ⊠ b4) ⊞ (-1) ⊡ (a1 ⊠ b5) ⊞ (-1) ⊡ (a2 ⊠ b6) ⊞ (-1) ⊡ (a3 ⊠ b7) ⊞ 1 ⊡ (a4 ⊠ b0) ⊞ 1 ⊡ (a5 ⊠ b1) ⊞ 1 ⊡ (a6 ⊠ b2) ⊞ 1 ⊡ (a7 ⊠ b3)
  let r5 : R := 1 ⊡ (a0 ⊠ b5) ⊞ 1 ⊡ (a1 ⊠ b4) ⊞ (-1) ⊡ (a2 ⊠ b7) ⊞ 1 ⊡ (a3 ⊠ b6) ⊞ (-1) ⊡ (a4 ⊠ b1) ⊞ 1 ⊡ (a5 ⊠ b0) ⊞ (-1) ⊡ (a6 ⊠ b3) ⊞ 1 ⊡ (a7 ⊠ b2)
  let r6 : R := 1 ⊡ (a0 ⊠ b6) ⊞ 1 ⊡ (a1 ⊠ b7) ⊞ 1 ⊡ (a2 ⊠ b4) ⊞ (-1) ⊡ (a3 ⊠ b5) ⊞ (-1) ⊡ (a4 ⊠ b2) ⊞ 1 ⊡ (a5 ⊠ b3) ⊞ 1 ⊡ (a6 ⊠ b0) ⊞ (-1) ⊡ (a7 ⊠ b1)
  let r7 : R := 1 ⊡ (a0 ⊠ b7) ⊞ (-1) ⊡ (a1 ⊠ b6) ⊞ 1 ⊡ (a2 ⊠ b5) ⊞ 1 ⊡ (a3 ⊠ b4) ⊞ (-1) ⊡ (a4 ⊠ b3) ⊞ (-1) ⊡ (a5 ⊠ b2) ⊞ 1 ⊡ (a6 ⊠ b1) ⊞ 1 ⊡ (a7 ⊠ b0)
  ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩

def fastMul {R : Type u} [NCRing R] (p : InA R) (q : InB R) : OutC R :=
  let a0 := p.a0; let a1 := p.a1; let a2 := p.a2; let a3 := p.a3; let a4 := p.a4; let a5 := p.a5; let a6 := p.a6; let a7 := p.a7
  let b0 := q.b0; let b1 := q.b1; let b2 := q.b2; let b3 := q.b3; let b4 := q.b4; let b5 := q.b5; let b6 := q.b6; let b7 := q.b7
  let m0 : R := ((-1) ⊡ a1 ⊞ 1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ 1 ⊡ a5 ⊞ 1 ⊡ a6) ⊠ (1 ⊡ b5 ⊞ (-1) ⊡ b7)
  let m1 : R := (1 ⊡ a3 ⊞ (-1) ⊡ a5) ⊠ (1 ⊡ b1 ⊞ (-1) ⊡ b2 ⊞ 1 ⊡ b4 ⊞ (-1) ⊡ b7)
  let m2 : R := ((-1) ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ 1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a7) ⊠ ((-1) ⊡ b4 ⊞ 1 ⊡ b5 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b7)
  let m3 : R := (1 ⊡ a1 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a6) ⊠ (1 ⊡ b1 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ 1 ⊡ b7)
  let m4 : R := (1 ⊡ a0 ⊞ 1 ⊡ a1) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ 1 ⊡ b6 ⊞ 1 ⊡ b7)
  let m5 : R := (1 ⊡ a0 ⊞ 1 ⊡ a1 ⊞ (-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a7) ⊠ ((-1) ⊡ b3 ⊞ 1 ⊡ b5)
  let m6 : R := (1 ⊡ a0 ⊞ 1 ⊡ a1 ⊞ (-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a4 ⊞ 1 ⊡ a5 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a7) ⊠ (1 ⊡ b2 ⊞ (-1) ⊡ b3)
  let m7 : R := (1 ⊡ a0 ⊞ 1 ⊡ a2) ⊠ (1 ⊡ b7)
  let m8 : R := (1 ⊡ a1 ⊞ 1 ⊡ a3) ⊠ (1 ⊡ b1 ⊞ 1 ⊡ b3 ⊞ (-1) ⊡ b4 ⊞ (-1) ⊡ b6)
  let m9 : R := (1 ⊡ a0 ⊞ 1 ⊡ a4 ⊞ 1 ⊡ a7) ⊠ (1 ⊡ b5 ⊞ 1 ⊡ b7)
  let m10 : R := (1 ⊡ a7) ⊠ (1 ⊡ b0)
  let m11 : R := (1 ⊡ a3) ⊠ (1 ⊡ b4)
  let m12 : R := (1 ⊡ a1 ⊞ (-1) ⊡ a5) ⊠ ((-1) ⊡ b1 ⊞ (-1) ⊡ b2 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b6)
  let m13 : R := (1 ⊡ a5) ⊠ ((-1) ⊡ b2)
  let m14 : R := (1 ⊡ a0 ⊞ 1 ⊡ a7) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b5 ⊞ (-1) ⊡ b6)
  let m15 : R := (1 ⊡ a1) ⊠ (1 ⊡ b6)
  let m16 : R := (1 ⊡ a2 ⊞ (-1) ⊡ a3) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ (-1) ⊡ b4 ⊞ (-1) ⊡ b5)
  let m17 : R := (1 ⊡ a0 ⊞ 1 ⊡ a1) ⊠ (1 ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b4 ⊞ 1 ⊡ b5)
  let m18 : R := ((-1) ⊡ a1 ⊞ (-1) ⊡ a3 ⊞ 1 ⊡ a5) ⊠ (1 ⊡ b1)
  let m19 : R := (1 ⊡ a0 ⊞ 1 ⊡ a1 ⊞ (-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a7) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b1)
  let m20 : R := (1 ⊡ a2 ⊞ (-1) ⊡ a3) ⊠ (1 ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b6 ⊞ 1 ⊡ b7)
  let m21 : R := (1 ⊡ a4 ⊞ 1 ⊡ a7) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b2 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b7)
  let m22 : R := (1 ⊡ a1 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a6) ⊠ ((-1) ⊡ b3)
  let m23 : R := (1 ⊡ a2 ⊞ (-1) ⊡ a7) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b4 ⊞ 1 ⊡ b7)
  let m24 : R := (1 ⊡ a0 ⊞ 1 ⊡ a1 ⊞ (-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a7) ⊠ (1 ⊡ b3 ⊞ 1 ⊡ b6)
  let m25 : R := (1 ⊡ a4 ⊞ (-1) ⊡ a5) ⊠ ((-1) ⊡ b4 ⊞ 1 ⊡ b5 ⊞ (-1) ⊡ b6 ⊞ 1 ⊡ b7)
  let m26 : R := (1 ⊡ a4 ⊞ (-1) ⊡ a5) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ (-1) ⊡ b2 ⊞ (-1) ⊡ b3)
  let c0 : R := 1 ⊡ m1 ⊞ 1 ⊡ m7 ⊞ (-1) ⊡ m9 ⊞ (-1) ⊡ m10 ⊞ (-1) ⊡ m11 ⊞ 1 ⊡ m13 ⊞ 1 ⊡ m14 ⊞ (-1) ⊡ m15 ⊞ 1 ⊡ m18 ⊞ (-1) ⊡ m20 ⊞ 1 ⊡ m22 ⊞ 1 ⊡ m24 ⊞ 1 ⊡ m25
  let c1 : R := 1 ⊡ m0 ⊞ 1 ⊡ m1 ⊞ (-1) ⊡ m4 ⊞ 1 ⊡ m5 ⊞ 1 ⊡ m7 ⊞ 1 ⊡ m10 ⊞ (-1) ⊡ m11 ⊞ 1 ⊡ m13 ⊞ (-1) ⊡ m14 ⊞ 1 ⊡ m15 ⊞ 1 ⊡ m18 ⊞ (-1) ⊡ m22
  let c2 : R := (-1) ⊡ m0 ⊞ 1 ⊡ m2 ⊞ (-1) ⊡ m7 ⊞ 1 ⊡ m10 ⊞ (-1) ⊡ m11 ⊞ 1 ⊡ m12 ⊞ 1 ⊡ m13 ⊞ 1 ⊡ m15 ⊞ 1 ⊡ m17 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m22 ⊞ 1 ⊡ m23 ⊞ 1 ⊡ m24
  let c3 : R := (-1) ⊡ m5 ⊞ (-1) ⊡ m7 ⊞ 1 ⊡ m9 ⊞ 1 ⊡ m10 ⊞ (-1) ⊡ m11 ⊞ (-1) ⊡ m12 ⊞ (-1) ⊡ m13 ⊞ (-1) ⊡ m15 ⊞ 1 ⊡ m16 ⊞ 1 ⊡ m18 ⊞ 1 ⊡ m22 ⊞ 1 ⊡ m23
  let c4 : R := 1 ⊡ m6 ⊞ (-1) ⊡ m7 ⊞ 1 ⊡ m8 ⊞ 1 ⊡ m9 ⊞ (-1) ⊡ m10 ⊞ 1 ⊡ m11 ⊞ 1 ⊡ m13 ⊞ 1 ⊡ m15 ⊞ (-1) ⊡ m17 ⊞ 1 ⊡ m18 ⊞ 1 ⊡ m20 ⊞ 1 ⊡ m21 ⊞ 1 ⊡ m22
  let c5 : R := (-1) ⊡ m7 ⊞ (-1) ⊡ m8 ⊞ 1 ⊡ m9 ⊞ (-1) ⊡ m10 ⊞ (-1) ⊡ m11 ⊞ 1 ⊡ m13 ⊞ (-1) ⊡ m15 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m21 ⊞ (-1) ⊡ m22 ⊞ 1 ⊡ m26
  let c6 : R := (-1) ⊡ m0 ⊞ 1 ⊡ m3 ⊞ 1 ⊡ m4 ⊞ (-1) ⊡ m7 ⊞ 1 ⊡ m10 ⊞ 1 ⊡ m11 ⊞ 1 ⊡ m13 ⊞ (-1) ⊡ m15 ⊞ (-1) ⊡ m16 ⊞ 1 ⊡ m18 ⊞ 1 ⊡ m19 ⊞ (-1) ⊡ m22 ⊞ 1 ⊡ m26
  let c7 : R := 1 ⊡ m0 ⊞ (-1) ⊡ m3 ⊞ 1 ⊡ m7 ⊞ 1 ⊡ m10 ⊞ 1 ⊡ m11 ⊞ 1 ⊡ m13 ⊞ (-1) ⊡ m15 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m22
  ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩

def U_mat : List (List Int) := [[0, -1, 1, -1, 0, 1, 1, 0], [0, 0, 0, 1, 0, -1, 0, 0], [-1, -1, 1, -1, 0, 0, 1, -1], [0, 1, 0, 1, 0, -1, -1, 0], [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, -1, 1, 1, -1, -1, 1], [1, 1, -1, 1, -1, 1, 1, -1], [1, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, -1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0], [0, -1, 0, -1, 0, 1, 0, 0], [1, 1, -1, 1, 1, -1, 1, -1], [0, 0, 1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1], [0, 1, 0, 1, 1, -1, -1, 0], [0, 0, 1, 0, 0, 0, 0, -1], [1, 1, -1, 1, 1, -1, -1, 1], [0, 0, 0, 0, 1, -1, 0, 0], [0, 0, 0, 0, 1, -1, 0, 0]]
def V_mat : List (List Int) := [[0, 0, 0, 0, 0, 1, 0, -1], [0, 1, -1, 0, 1, 0, 0, -1], [0, 0, 0, 0, -1, 1, 1, -1], [0, 1, 0, -1, 0, -1, 0, 1], [-1, -1, 0, 0, 0, 0, 1, 1], [0, 0, 0, -1, 0, 1, 0, 0], [0, 0, 1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 1, -1, 0, -1, 0], [0, 0, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, -1, -1, 0, 0, -1, -1, 0], [0, 0, -1, 0, 0, 0, 0, 0], [1, 0, 0, -1, 0, 1, -1, 0], [0, 0, 0, 0, 0, 0, 1, 0], [-1, -1, 0, 0, -1, -1, 0, 0], [0, 0, 1, -1, -1, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, -1, 0, 0, -1, 1], [1, 0, 1, 0, 0, -1, 0, -1], [0, 0, 0, -1, 0, 0, 0, 0], [1, 0, 0, 1, 1, 0, 0, 1], [0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, -1, 1, -1, 1], [-1, -1, -1, -1, 0, 0, 0, 0]]
def W_0 : List Int := [0, 1, 0, 0, 0, 0, 0, 1, 0, -1, -1, -1, 0, 1, 1, -1, 0, 0, 1, 0, -1, 0, 1, 0, 1, 1, 0]
def T_0 : List (List Int) := [[1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, -1]]
def W_1 : List Int := [1, 1, 0, 0, -1, 1, 0, 1, 0, 0, 1, -1, 0, 1, -1, 1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0]
def T_1 : List (List Int) := [[0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 1, 0]]
def W_2 : List Int := [-1, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 1, 1, 0, 1, 0, 1, -1, 0, 0, 0, 1, 1, 1, 0, 0]
def T_2 : List (List Int) := [[0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0]]
def W_3 : List Int := [0, 0, 0, 0, 0, -1, 0, -1, 0, 1, 1, -1, -1, -1, 0, -1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0]
def T_3 : List (List Int) := [[0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0]]
def W_4 : List Int := [0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, 1, 0, 1, 0, 1, 0, -1, 1, 0, 1, 1, 1, 0, 0, 0, 0]
def T_4 : List (List Int) := [[0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, -1], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0]]
def W_5 : List Int := [0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, 0, 1, 0, -1, 0, 0, -1, 0, 0, 1, -1, 0, 0, 0, 1]
def T_5 : List (List Int) := [[0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]]
def W_6 : List Int := [-1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 1, 1, 0, 1, 0, -1, -1, 0, 1, 1, 0, 0, -1, 0, 0, 0, 1]
def T_6 : List (List Int) := [[0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0]]
def W_7 : List Int := [1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0]
def T_7 : List (List Int) := [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]]

private theorem cert_k0 : NCReflect.accumScheme W_0 U_mat V_mat = NCReflect.matScale 1 T_0 := rfl
private theorem cert_k1 : NCReflect.accumScheme W_1 U_mat V_mat = NCReflect.matScale 1 T_1 := rfl
private theorem cert_k2 : NCReflect.accumScheme W_2 U_mat V_mat = NCReflect.matScale 1 T_2 := rfl
private theorem cert_k3 : NCReflect.accumScheme W_3 U_mat V_mat = NCReflect.matScale 1 T_3 := rfl
private theorem cert_k4 : NCReflect.accumScheme W_4 U_mat V_mat = NCReflect.matScale 1 T_4 := rfl
private theorem cert_k5 : NCReflect.accumScheme W_5 U_mat V_mat = NCReflect.matScale 1 T_5 := rfl
private theorem cert_k6 : NCReflect.accumScheme W_6 U_mat V_mat = NCReflect.matScale 1 T_6 := rfl
private theorem cert_k7 : NCReflect.accumScheme W_7 U_mat V_mat = NCReflect.matScale 1 T_7 := rfl

theorem OctZ1S1R27_exact_ncring {R : Type u} [NCRing R] (p : InA R) (q : InB R) : fastMul p q = refMul p q := by
  rcases p with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases q with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [fastMul, refMul, OutC.mk.injEq]
  let m0 : R := ((-1) ⊡ a1 ⊞ a2 ⊞ (-1) ⊡ a3 ⊞ a5 ⊞ a6) ⊠ (b5 ⊞ (-1) ⊡ b7)
  let m1 : R := (a3 ⊞ (-1) ⊡ a5) ⊠ (b1 ⊞ (-1) ⊡ b2 ⊞ b4 ⊞ (-1) ⊡ b7)
  let m2 : R := ((-1) ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ a2 ⊞ (-1) ⊡ a3 ⊞ a6 ⊞ (-1) ⊡ a7) ⊠ ((-1) ⊡ b4 ⊞ b5 ⊞ b6 ⊞ (-1) ⊡ b7)
  let m3 : R := (a1 ⊞ a3 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a6) ⊠ (b1 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ b7)
  let m4 : R := (a0 ⊞ a1) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ b6 ⊞ b7)
  let m5 : R := (a0 ⊞ a1 ⊞ (-1) ⊡ a2 ⊞ a3 ⊞ a4 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a6 ⊞ a7) ⊠ ((-1) ⊡ b3 ⊞ b5)
  let m6 : R := (a0 ⊞ a1 ⊞ (-1) ⊡ a2 ⊞ a3 ⊞ (-1) ⊡ a4 ⊞ a5 ⊞ a6 ⊞ (-1) ⊡ a7) ⊠ (b2 ⊞ (-1) ⊡ b3)
  let m7 : R := (a0 ⊞ a2) ⊠ (b7)
  let m8 : R := (a1 ⊞ a3) ⊠ (b1 ⊞ b3 ⊞ (-1) ⊡ b4 ⊞ (-1) ⊡ b6)
  let m9 : R := (a0 ⊞ a4 ⊞ a7) ⊠ (b5 ⊞ b7)
  let m10 : R := (a7) ⊠ (b0)
  let m11 : R := (a3) ⊠ (b4)
  let m12 : R := (a1 ⊞ (-1) ⊡ a5) ⊠ ((-1) ⊡ b1 ⊞ (-1) ⊡ b2 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b6)
  let m13 : R := (a5) ⊠ ((-1) ⊡ b2)
  let m14 : R := (a0 ⊞ a7) ⊠ (b0 ⊞ (-1) ⊡ b3 ⊞ b5 ⊞ (-1) ⊡ b6)
  let m15 : R := (a1) ⊠ (b6)
  let m16 : R := (a2 ⊞ (-1) ⊡ a3) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ (-1) ⊡ b4 ⊞ (-1) ⊡ b5)
  let m17 : R := (a0 ⊞ a1) ⊠ (b2 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b4 ⊞ b5)
  let m18 : R := ((-1) ⊡ a1 ⊞ (-1) ⊡ a3 ⊞ a5) ⊠ (b1)
  let m19 : R := (a0 ⊞ a1 ⊞ (-1) ⊡ a2 ⊞ a3 ⊞ a4 ⊞ (-1) ⊡ a5 ⊞ a6 ⊞ (-1) ⊡ a7) ⊠ (b0 ⊞ b1)
  let m20 : R := (a2 ⊞ (-1) ⊡ a3) ⊠ (b2 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b6 ⊞ b7)
  let m21 : R := (a4 ⊞ a7) ⊠ (b0 ⊞ b2 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b7)
  let m22 : R := (a1 ⊞ a3 ⊞ a4 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a6) ⊠ ((-1) ⊡ b3)
  let m23 : R := (a2 ⊞ (-1) ⊡ a7) ⊠ (b0 ⊞ b3 ⊞ b4 ⊞ b7)
  let m24 : R := (a0 ⊞ a1 ⊞ (-1) ⊡ a2 ⊞ a3 ⊞ a4 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a6 ⊞ a7) ⊠ (b3 ⊞ b6)
  let m25 : R := (a4 ⊞ (-1) ⊡ a5) ⊠ ((-1) ⊡ b4 ⊞ b5 ⊞ (-1) ⊡ b6 ⊞ b7)
  let m26 : R := (a4 ⊞ (-1) ⊡ a5) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ (-1) ⊡ b2 ⊞ (-1) ⊡ b3)
  have h_ep : NCReflect.evalProds [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] U_mat V_mat = [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26] := by
    simp only [U_mat, V_mat, NCReflect.evalProds, NCReflect.dotLin, NCRing.zsmul_zero, NCRing.zsmul_one, NCRing.zero_add, NCRing.add_zero, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := NCReflect.row_cert W_0 U_mat V_mat T_0 1 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] cert_k0
    rw [h_ep] at h
    simp only [W_0, T_0, NCReflect.dotLin, NCReflect.bilinearMat, NCReflect.bilinearRow, NCRing.zsmul_zero, NCRing.zsmul_one, NCRing.zero_add, NCRing.add_zero, NCRing.add_assoc] at h ⊢
    try exact h
  · have h := NCReflect.row_cert W_1 U_mat V_mat T_1 1 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] cert_k1
    rw [h_ep] at h
    simp only [W_1, T_1, NCReflect.dotLin, NCReflect.bilinearMat, NCReflect.bilinearRow, NCRing.zsmul_zero, NCRing.zsmul_one, NCRing.zero_add, NCRing.add_zero, NCRing.add_assoc] at h ⊢
    try exact h
  · have h := NCReflect.row_cert W_2 U_mat V_mat T_2 1 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] cert_k2
    rw [h_ep] at h
    simp only [W_2, T_2, NCReflect.dotLin, NCReflect.bilinearMat, NCReflect.bilinearRow, NCRing.zsmul_zero, NCRing.zsmul_one, NCRing.zero_add, NCRing.add_zero, NCRing.add_assoc] at h ⊢
    try exact h
  · have h := NCReflect.row_cert W_3 U_mat V_mat T_3 1 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] cert_k3
    rw [h_ep] at h
    simp only [W_3, T_3, NCReflect.dotLin, NCReflect.bilinearMat, NCReflect.bilinearRow, NCRing.zsmul_zero, NCRing.zsmul_one, NCRing.zero_add, NCRing.add_zero, NCRing.add_assoc] at h ⊢
    try exact h
  · have h := NCReflect.row_cert W_4 U_mat V_mat T_4 1 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] cert_k4
    rw [h_ep] at h
    simp only [W_4, T_4, NCReflect.dotLin, NCReflect.bilinearMat, NCReflect.bilinearRow, NCRing.zsmul_zero, NCRing.zsmul_one, NCRing.zero_add, NCRing.add_zero, NCRing.add_assoc] at h ⊢
    try exact h
  · have h := NCReflect.row_cert W_5 U_mat V_mat T_5 1 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] cert_k5
    rw [h_ep] at h
    simp only [W_5, T_5, NCReflect.dotLin, NCReflect.bilinearMat, NCReflect.bilinearRow, NCRing.zsmul_zero, NCRing.zsmul_one, NCRing.zero_add, NCRing.add_zero, NCRing.add_assoc] at h ⊢
    try exact h
  · have h := NCReflect.row_cert W_6 U_mat V_mat T_6 1 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] cert_k6
    rw [h_ep] at h
    simp only [W_6, T_6, NCReflect.dotLin, NCReflect.bilinearMat, NCReflect.bilinearRow, NCRing.zsmul_zero, NCRing.zsmul_one, NCRing.zero_add, NCRing.add_zero, NCRing.add_assoc] at h ⊢
    try exact h
  · have h := NCReflect.row_cert W_7 U_mat V_mat T_7 1 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] cert_k7
    rw [h_ep] at h
    simp only [W_7, T_7, NCReflect.dotLin, NCReflect.bilinearMat, NCReflect.bilinearRow, NCRing.zsmul_zero, NCRing.zsmul_one, NCRing.zero_add, NCRing.add_zero, NCRing.add_assoc] at h ⊢
    try exact h

#print axioms OctZ1S1R27_exact_ncring
end AlienArena.OctZ1S1R27
