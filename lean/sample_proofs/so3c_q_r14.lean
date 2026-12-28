/-!
# Zero-Mathlib Standalone 14-Multiplication Certificate: Exact Rational 6D Lorentz / Complexified Lie Algebra so_3(C) ~= sl_2(C) in 14 Multiplications
Dims: (6, 6, 6), Rank: 14, Scale: 9741680.
Holds over EVERY arbitrary noncommutative ring `NCRing R` (zero commutativity assumed).
-/

/-!
NCReflectTrie v3 — Call-by-Name Optimal Hybrid Reflection Kernel for Lean 4.35.
Combines O(log R) `BTrie` product indexing with branching-factor-1 `List` matrix accumulation
and zero-`simp` tail-exact normal-form evaluators (`evalLinVec`, `evalLinTrie`, `evalBilin`).
ZERO Mathlib. ZERO `native_decide`. Default `maxRecDepth` even for 16D R > 110!
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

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

namespace NCReflectTrie

inductive BIdx where
  | z : BIdx
  | o : BIdx → BIdx
  | e : BIdx → BIdx

inductive BTrie (α : Type u) where
  | empty : BTrie α
  | node : α → BTrie α → BTrie α → BTrie α

def BTrie.get {α : Type u} (d : α) : BTrie α → BIdx → α
  | .empty, _ => d
  | .node v _ _, .z => v
  | .node _ l _, .o i => BTrie.get d l i
  | .node _ _ r, .e i => BTrie.get d r i

def listGet {α : Type u} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listGet d xs i

/-- Tail-clean sparse linear combination over `List R` matching human right-associated `⊞`. -/
def evalLinVec {R : Type u} [NCRing R] (env : List R) : List (Nat × Int) → R
  | [] => NCRing.zero
  | [(i, c)] => NCRing.zsmul c (listGet NCRing.zero env i)
  | (i, c) :: t :: ts =>
      NCRing.add (NCRing.zsmul c (listGet NCRing.zero env i)) (evalLinVec env (t :: ts))

def evalLinVec0 {R : Type u} [NCRing R] (env : List R) : List (Nat × Int) → R
  | [] => NCRing.zero
  | (i, c) :: ts => NCRing.add (NCRing.zsmul c (listGet NCRing.zero env i)) (evalLinVec0 env ts)

theorem evalLinVec_eq0 {R : Type u} [NCRing R] (env : List R) :
    ∀ xs : List (Nat × Int), evalLinVec env xs = evalLinVec0 env xs
  | [] => rfl
  | [(_i, _c)] => (NCRing.add_zero _).symm
  | (_i, _c) :: t :: ts => congrArg (NCRing.add _) (evalLinVec_eq0 env (t :: ts))

/-- Tail-clean sparse linear combination over `BTrie R` (for O(log R) lookup of m_0..m_{R-1}). -/
def evalLinTrie {R : Type u} [NCRing R] (env : BTrie R) : List (BIdx × Int) → R
  | [] => NCRing.zero
  | [(i, c)] => NCRing.zsmul c (BTrie.get NCRing.zero env i)
  | (i, c) :: t :: ts =>
      NCRing.add (NCRing.zsmul c (BTrie.get NCRing.zero env i)) (evalLinTrie env (t :: ts))

def evalLinTrie0 {R : Type u} [NCRing R] (env : BTrie R) : List (BIdx × Int) → R
  | [] => NCRing.zero
  | (i, c) :: ts => NCRing.add (NCRing.zsmul c (BTrie.get NCRing.zero env i)) (evalLinTrie0 env ts)

theorem evalLinTrie_eq0 {R : Type u} [NCRing R] (env : BTrie R) :
    ∀ xs : List (BIdx × Int), evalLinTrie env xs = evalLinTrie0 env xs
  | [] => rfl
  | [(_i, _c)] => (NCRing.add_zero _).symm
  | (_i, _c) :: t :: ts => congrArg (NCRing.add _) (evalLinTrie_eq0 env (t :: ts))

def buildProdTrie {R : Type u} [NCRing R] (a b : List R) :
    BTrie (List (Nat × Int)) → BTrie (List (Nat × Int)) → BTrie R
  | .node u ul ur, .node v vl vr =>
      .node (NCRing.mul (evalLinVec a u) (evalLinVec b v))
            (buildProdTrie a b ul vl)
            (buildProdTrie a b ur vr)
  | _, _ => .empty

abbrev TermNat2 := (Nat × Nat) × Int

def evalTermNat2 {R : Type u} [NCRing R] (a b : List R) (t : TermNat2) : R :=
  NCRing.zsmul t.2 (NCRing.mul (listGet NCRing.zero a t.1.1) (listGet NCRing.zero b t.1.2))

def evalBilin {R : Type u} [NCRing R] (a b : List R) : List TermNat2 → R
  | [] => NCRing.zero
  | [t] => evalTermNat2 a b t
  | t1 :: t2 :: ts => NCRing.add (evalTermNat2 a b t1) (evalBilin a b (t2 :: ts))

def evalBilin0 {R : Type u} [NCRing R] (a b : List R) : List TermNat2 → R
  | [] => NCRing.zero
  | t :: ts => NCRing.add (evalTermNat2 a b t) (evalBilin0 a b ts)

theorem evalBilin_eq0 {R : Type u} [NCRing R] (a b : List R) :
    ∀ xs : List TermNat2, evalBilin a b xs = evalBilin0 a b xs
  | [] => rfl
  | [_t] => (NCRing.add_zero _).symm
  | _t1 :: t2 :: ts => congrArg (NCRing.add _) (evalBilin_eq0 a b (t2 :: ts))

/-! ### Branching-Factor-1 Dense-Row / Sparse-Term Matrix Accumulator -/

def rowAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: rowAdd xs ys

def matAdd : List (List Int) → List (List Int) → List (List Int)
  | [], ys => ys
  | xs, [] => xs
  | r1 :: rs1, r2 :: rs2 => rowAdd r1 r2 :: matAdd rs1 rs2

def addAtRow (c : Int) : Nat → List Int → List Int
  | 0, x :: xs => (x + c) :: xs
  | 0, [] => [c]
  | j + 1, x :: xs => x :: addAtRow c j xs
  | j + 1, [] => 0 :: addAtRow c j []

def addAtMat (c : Int) : Nat → Nat → List (List Int) → List (List Int)
  | 0, j, r :: rs => addAtRow c j r :: rs
  | 0, j, [] => [addAtRow c j []]
  | i + 1, j, r :: rs => r :: addAtMat c i j rs
  | i + 1, j, [] => [] :: addAtMat c i j []

def spToVec : List (Nat × Int) → List Int
  | [] => []
  | (i, c) :: xs => addAtRow c i (spToVec xs)

def rowScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: rowScale c xs

def outerDense (w : Int) : List Int → List Int → List (List Int)
  | [], _ => []
  | u :: us, v => rowScale (w * u) v :: outerDense w us v

def zeroRow : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zeroRow n

def zeroMat (nB : Nat) : Nat → List (List Int)
  | 0 => []
  | nA + 1 => zeroRow nB :: zeroMat nB nA

def accumSparseMat (ut vt : BTrie (List (Nat × Int))) (nA nB : Nat) :
    List (BIdx × Int) → List (List Int)
  | [] => zeroMat nB nA
  | (r, w) :: rs =>
      matAdd (outerDense w (spToVec (BTrie.get [] ut r)) (spToVec (BTrie.get [] vt r)))
             (accumSparseMat ut vt nA nB rs)

def termsToMat (scale : Int) (nA nB : Nat) : List TermNat2 → List (List Int)
  | [] => zeroMat nB nA
  | ((i, j), c) :: ts => addAtMat (scale * c) i j (termsToMat scale nA nB ts)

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

/-! ### Algebraic Soundness Theorems -/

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

theorem zeroRow_bilinear {R : Type u} [NCRing R] (ai : R) :
    ∀ (n : Nat) (b : List R), bilinearRow ai (zeroRow n) b = NCRing.zero
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: bs => by
      dsimp only [zeroRow, bilinearRow]
      rw [NCRing.zsmul_zero, zeroRow_bilinear ai n bs, NCRing.add_zero]

theorem zeroMat_bilinear {R : Type u} [NCRing R] (nB : Nat) :
    ∀ (nA : Nat) (a b : List R), bilinearMat (zeroMat nB nA) a b = NCRing.zero
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | nA + 1, ai :: as, b => by
      dsimp only [zeroMat, bilinearMat]
      rw [zeroRow_bilinear, zeroMat_bilinear nB nA as b, NCRing.add_zero]

theorem bilinearRow_add {R : Type u} [NCRing R] (ai : R) :
    ∀ (r1 r2 : List Int) (b : List R),
      bilinearRow ai (rowAdd r1 r2) b = NCRing.add (bilinearRow ai r1 b) (bilinearRow ai r2 b)
  | [], r2, b => (NCRing.zero_add _).symm
  | x :: xs, [], b => (NCRing.add_zero _).symm
  | x :: xs, y :: ys, [] => (NCRing.add_zero _).symm
  | x :: xs, y :: ys, bj :: bs => by
      dsimp only [rowAdd, bilinearRow]
      rw [NCRing.zsmul_add, bilinearRow_add ai xs ys bs]
      exact add_ac4 _ _ _ _

theorem matAdd_eval {R : Type u} [NCRing R] :
    ∀ (M1 M2 : List (List Int)) (a b : List R),
      bilinearMat (matAdd M1 M2) a b = NCRing.add (bilinearMat M1 a b) (bilinearMat M2 a b)
  | [], M2, a, b => (NCRing.zero_add _).symm
  | r1 :: rs1, [], a, b => (NCRing.add_zero _).symm
  | r1 :: rs1, r2 :: rs2, [], b => (NCRing.add_zero _).symm
  | r1 :: rs1, r2 :: rs2, ai :: as, b => by
      dsimp only [matAdd, bilinearMat]
      rw [bilinearRow_add, matAdd_eval rs1 rs2 as b]
      exact add_ac4 _ _ _ _

theorem addAtRow_dot {R : Type u} [NCRing R] (c : Int) :
    ∀ (j : Nat) (row : List Int) (b : List R),
      dotLin (addAtRow c j row) b = NCRing.add (NCRing.zsmul c (listGet NCRing.zero b j)) (dotLin row b)
  | 0, x :: xs, [] => by dsimp only [addAtRow, dotLin, listGet]; rw [zsmul_zero_rhs, NCRing.add_zero]
  | 0, [], [] => by dsimp only [addAtRow, dotLin, listGet]; rw [zsmul_zero_rhs, NCRing.add_zero]
  | j + 1, x :: xs, [] => by dsimp only [addAtRow, dotLin, listGet]; rw [zsmul_zero_rhs, NCRing.add_zero]
  | j + 1, [], [] => by dsimp only [addAtRow, dotLin, listGet]; rw [zsmul_zero_rhs, NCRing.add_zero]
  | 0, x :: xs, bj :: bs => by
      dsimp only [addAtRow, dotLin, listGet]
      rw [NCRing.zsmul_add, NCRing.add_comm (NCRing.zsmul x bj) (NCRing.zsmul c bj), NCRing.add_assoc]
  | 0, [], bj :: bs => by dsimp only [addAtRow, dotLin, listGet]
  | j + 1, x :: xs, bj :: bs => by
      dsimp only [addAtRow, dotLin, listGet]
      rw [addAtRow_dot c j xs bs, ← NCRing.add_assoc,
          NCRing.add_comm (NCRing.zsmul x bj) (NCRing.zsmul c (listGet NCRing.zero bs j)), NCRing.add_assoc]
  | j + 1, [], bj :: bs => by
      dsimp only [addAtRow, dotLin, listGet]
      rw [NCRing.zsmul_zero, NCRing.zero_add, addAtRow_dot c j [] bs]; rfl

theorem spToVec_dot {R : Type u} [NCRing R] (b : List R) :
    ∀ sp : List (Nat × Int), dotLin (spToVec sp) b = evalLinVec0 b sp
  | [] => rfl
  | (j, c) :: xs => by
      dsimp only [spToVec, evalLinVec0]
      rw [addAtRow_dot, spToVec_dot b xs]

theorem addAtRow_bilinear {R : Type u} [NCRing R] (ai : R) (c : Int) :
    ∀ (j : Nat) (row : List Int) (b : List R),
      bilinearRow ai (addAtRow c j row) b =
      NCRing.add (NCRing.zsmul c (NCRing.mul ai (listGet NCRing.zero b j))) (bilinearRow ai row b)
  | 0, x :: xs, [] => by dsimp only [addAtRow, bilinearRow, listGet]; rw [NCRing.mul_zero, zsmul_zero_rhs, NCRing.add_zero]
  | 0, [], [] => by dsimp only [addAtRow, bilinearRow, listGet]; rw [NCRing.mul_zero, zsmul_zero_rhs, NCRing.add_zero]
  | j + 1, x :: xs, [] => by dsimp only [addAtRow, bilinearRow, listGet]; rw [NCRing.mul_zero, zsmul_zero_rhs, NCRing.add_zero]
  | j + 1, [], [] => by dsimp only [addAtRow, bilinearRow, listGet]; rw [NCRing.mul_zero, zsmul_zero_rhs, NCRing.add_zero]
  | 0, x :: xs, bj :: bs => by
      dsimp only [addAtRow, bilinearRow, listGet]
      rw [NCRing.zsmul_add, NCRing.add_comm (NCRing.zsmul x (NCRing.mul ai bj)) _, NCRing.add_assoc]
  | 0, [], bj :: bs => by dsimp only [addAtRow, bilinearRow, listGet]
  | j + 1, x :: xs, bj :: bs => by
      dsimp only [addAtRow, bilinearRow, listGet]
      rw [addAtRow_bilinear ai c j xs bs, ← NCRing.add_assoc,
          NCRing.add_comm (NCRing.zsmul x (NCRing.mul ai bj)) _, NCRing.add_assoc]
  | j + 1, [], bj :: bs => by
      dsimp only [addAtRow, bilinearRow, listGet]
      rw [NCRing.zsmul_zero, NCRing.zero_add, addAtRow_bilinear ai c j [] bs]; rfl

theorem addAtMat_bilinear {R : Type u} [NCRing R] (c : Int) :
    ∀ (i j : Nat) (M : List (List Int)) (a b : List R),
      bilinearMat (addAtMat c i j M) a b =
      NCRing.add (NCRing.zsmul c (NCRing.mul (listGet NCRing.zero a i) (listGet NCRing.zero b j)))
                 (bilinearMat M a b)
  | 0, j, r :: rs, [], b => by dsimp only [addAtMat, bilinearMat, listGet]; rw [NCRing.zero_mul, zsmul_zero_rhs, NCRing.add_zero]
  | 0, j, [], [], b => by dsimp only [addAtMat, bilinearMat, listGet]; rw [NCRing.zero_mul, zsmul_zero_rhs, NCRing.add_zero]
  | i + 1, j, r :: rs, [], b => by dsimp only [addAtMat, bilinearMat, listGet]; rw [NCRing.zero_mul, zsmul_zero_rhs, NCRing.add_zero]
  | i + 1, j, [], [], b => by dsimp only [addAtMat, bilinearMat, listGet]; rw [NCRing.zero_mul, zsmul_zero_rhs, NCRing.add_zero]
  | 0, j, r :: rs, ai :: as, b => by
      dsimp only [addAtMat, bilinearMat, listGet]
      rw [addAtRow_bilinear, NCRing.add_assoc]
  | 0, j, [], ai :: as, b => by
      dsimp only [addAtMat, bilinearMat, listGet]
      rw [addAtRow_bilinear, bilinearRow, NCRing.add_zero]
  | i + 1, j, r :: rs, ai :: as, b => by
      dsimp only [addAtMat, bilinearMat, listGet]
      rw [addAtMat_bilinear c i j rs as b, ← NCRing.add_assoc,
          NCRing.add_comm (bilinearRow ai r b) _, NCRing.add_assoc]
  | i + 1, j, [], ai :: as, b => by
      dsimp only [addAtMat, bilinearMat, listGet]
      rw [bilinearRow, NCRing.zero_add, addAtMat_bilinear c i j [] as b]; rfl

theorem rowScale_bilinear {R : Type u} [NCRing R] (ai : R) (c : Int) :
    ∀ (v : List Int) (b : List R),
      bilinearRow ai (rowScale c v) b = NCRing.zsmul c (NCRing.mul ai (dotLin v b))
  | [], b => by cases b <;> (dsimp only [rowScale, bilinearRow, dotLin]; rw [NCRing.mul_zero, zsmul_zero_rhs])
  | vj :: vs, [] => by dsimp only [rowScale, bilinearRow, dotLin]; rw [NCRing.mul_zero, zsmul_zero_rhs]
  | vj :: vs, bj :: bs => by
      dsimp only [rowScale, bilinearRow, dotLin]
      rw [rowScale_bilinear ai c vs bs, NCRing.left_distrib, NCRing.zsmul_distrib,
          NCRing.zsmul_mul_right, NCRing.zsmul_assoc]

theorem outerDense_bilinear {R : Type u} [NCRing R] (w : Int) :
    ∀ (u v : List Int) (a b : List R),
      bilinearMat (outerDense w u v) a b = NCRing.zsmul w (NCRing.mul (dotLin u a) (dotLin v b))
  | [], v, a, b => by dsimp only [outerDense, bilinearMat, dotLin]; rw [NCRing.zero_mul, zsmul_zero_rhs]
  | u :: us, v, [], b => by dsimp only [outerDense, bilinearMat, dotLin]; rw [NCRing.zero_mul, zsmul_zero_rhs]
  | ui :: us, v, ai :: as, b => by
      dsimp only [outerDense, bilinearMat, dotLin]
      rw [rowScale_bilinear, outerDense_bilinear w us v as b,
          NCRing.right_distrib, NCRing.zsmul_distrib, NCRing.zsmul_mul_left, NCRing.zsmul_assoc]

theorem buildProdTrie_get {R : Type u} [NCRing R] (a b : List R) :
    ∀ (ut vt : BTrie (List (Nat × Int))) (r : BIdx),
      BTrie.get NCRing.zero (buildProdTrie a b ut vt) r =
      NCRing.mul (evalLinVec a (BTrie.get [] ut r)) (evalLinVec b (BTrie.get [] vt r))
  | .empty, .empty, _ => (NCRing.zero_mul _).symm
  | .empty, .node _ _ _, .z => (NCRing.zero_mul _).symm
  | .empty, .node _ _ _, .o _ => (NCRing.zero_mul _).symm
  | .empty, .node _ _ _, .e _ => (NCRing.zero_mul _).symm
  | .node _ _ _, .empty, .z => (NCRing.mul_zero _).symm
  | .node _ _ _, .empty, .o _ => (NCRing.mul_zero _).symm
  | .node _ _ _, .empty, .e _ => (NCRing.mul_zero _).symm
  | .node _ _ _, .node _ _ _, .z => rfl
  | .node _ ul _, .node _ vl _, .o i => buildProdTrie_get a b ul vl i
  | .node _ _ ur, .node _ _ vr, .e i => buildProdTrie_get a b ur vr i

theorem accumSparseMat_eval {R : Type u} [NCRing R] (a b : List R)
    (ut vt : BTrie (List (Nat × Int))) (nA nB : Nat) :
    ∀ wk : List (BIdx × Int),
      bilinearMat (accumSparseMat ut vt nA nB wk) a b =
      evalLinTrie0 (buildProdTrie a b ut vt) wk
  | [] => zeroMat_bilinear nB nA a b
  | (r, w) :: rs => by
      dsimp only [accumSparseMat, evalLinTrie0]
      rw [matAdd_eval, outerDense_bilinear, spToVec_dot, spToVec_dot,
          accumSparseMat_eval a b ut vt nA nB rs, buildProdTrie_get,
          evalLinVec_eq0, evalLinVec_eq0]

theorem termsToMat_eval {R : Type u} [NCRing R] (a b : List R) (s : Int) (nA nB : Nat) :
    ∀ tk : List TermNat2,
      bilinearMat (termsToMat s nA nB tk) a b = NCRing.zsmul s (evalBilin0 a b tk)
  | [] => by
      dsimp only [termsToMat, evalBilin0]
      rw [zeroMat_bilinear, zsmul_zero_rhs]
  | ((i, j), c) :: ts => by
      dsimp only [termsToMat, evalBilin0, evalTermNat2]
      rw [addAtMat_bilinear, termsToMat_eval a b s nA nB ts,
          NCRing.zsmul_distrib, NCRing.zsmul_assoc]

theorem row_cert_scaled {R : Type u} [NCRing R]
    (a b : List R) (ut vt : BTrie (List (Nat × Int)))
    (wk : List (BIdx × Int)) (tk : List TermNat2) (scale : Int) (nA nB : Nat)
    (h : accumSparseMat ut vt nA nB wk = termsToMat scale nA nB tk) :
    evalLinTrie (buildProdTrie a b ut vt) wk =
    NCRing.zsmul scale (evalBilin a b tk) := by
  have he := congrArg (fun M => bilinearMat M a b) h
  rw [accumSparseMat_eval, termsToMat_eval, ← evalLinTrie_eq0, ← evalBilin_eq0] at he
  exact he

theorem row_cert_unit {R : Type u} [NCRing R]
    (a b : List R) (ut vt : BTrie (List (Nat × Int)))
    (wk : List (BIdx × Int)) (tk : List TermNat2) (nA nB : Nat)
    (h : accumSparseMat ut vt nA nB wk = termsToMat 1 nA nB tk) :
    evalLinTrie (buildProdTrie a b ut vt) wk =
    evalBilin a b tk := by
  have he := row_cert_scaled a b ut vt wk tk 1 nA nB h
  rw [NCRing.zsmul_one] at he
  exact he

def accumBatch (ut vt : BTrie (List (Nat × Int))) (nA nB : Nat) :
    List (List (BIdx × Int)) → List (List (List Int))
  | [] => []
  | w :: ws => accumSparseMat ut vt nA nB w :: accumBatch ut vt nA nB ws

def termsBatch (scale : Int) (nA nB : Nat) :
    List (List TermNat2) → List (List (List Int))
  | [] => []
  | t :: ts => termsToMat scale nA nB t :: termsBatch scale nA nB ts

def evalBatchTrie {R : Type u} [NCRing R] (mp : BTrie R) :
    List (List (BIdx × Int)) → List R
  | [] => []
  | w :: ws => evalLinTrie mp w :: evalBatchTrie mp ws

def evalBatchBilinScaled {R : Type u} [NCRing R] (scale : Int) (a b : List R) :
    List (List TermNat2) → List R
  | [] => []
  | t :: ts => NCRing.zsmul scale (evalBilin a b t) :: evalBatchBilinScaled scale a b ts

def evalBatchBilinUnit {R : Type u} [NCRing R] (a b : List R) :
    List (List TermNat2) → List R
  | [] => []
  | t :: ts => evalBilin a b t :: evalBatchBilinUnit a b ts

theorem batch_cert_scaled {R : Type u} [NCRing R]
    (a b : List R) (ut vt : BTrie (List (Nat × Int))) (scale : Int) (nA nB : Nat) :
    ∀ (ws : List (List (BIdx × Int))) (ts : List (List TermNat2)),
      accumBatch ut vt nA nB ws = termsBatch scale nA nB ts →
      evalBatchTrie (buildProdTrie a b ut vt) ws = evalBatchBilinScaled scale a b ts
  | [], [], _ => rfl
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | w :: ws, t :: ts, h => by
      injection h with hw hrest
      exact congr (congrArg List.cons (row_cert_scaled a b ut vt w t scale nA nB hw))
                  (batch_cert_scaled a b ut vt scale nA nB ws ts hrest)

theorem batch_cert_unit {R : Type u} [NCRing R]
    (a b : List R) (ut vt : BTrie (List (Nat × Int))) (nA nB : Nat) :
    ∀ (ws : List (List (BIdx × Int))) (ts : List (List TermNat2)),
      accumBatch ut vt nA nB ws = termsBatch 1 nA nB ts →
      evalBatchTrie (buildProdTrie a b ut vt) ws = evalBatchBilinUnit a b ts
  | [], [], _ => rfl
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | w :: ws, t :: ts, h => by
      injection h with hw hrest
      exact congr (congrArg List.cons (row_cert_unit a b ut vt w t nA nB hw))
                  (batch_cert_unit a b ut vt nA nB ws ts hrest)

end NCReflectTrie

namespace RankRing.So3ComplexQR14
open NCReflectTrie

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
structure InB (R : Type u) where
  b0 : R
  b1 : R
  b2 : R
  b3 : R
  b4 : R
  b5 : R
structure OutC (R : Type u) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R

def scaleOut {R : Type u} [NCRing R] (s : Int) (o : OutC R) : OutC R :=
  ⟨s ⊡ o.c0, s ⊡ o.c1, s ⊡ o.c2, s ⊡ o.c3, s ⊡ o.c4, s ⊡ o.c5⟩

def refMul {R : Type u} [NCRing R] (p : InA R) (q : InB R) : OutC R :=
  let a0 := p.a0; let a1 := p.a1; let a2 := p.a2; let a3 := p.a3; let a4 := p.a4; let a5 := p.a5
  let b0 := q.b0; let b1 := q.b1; let b2 := q.b2; let b3 := q.b3; let b4 := q.b4; let b5 := q.b5
  let r0 : R := 1 ⊡ (a2 ⊠ b4) ⊞ (-1) ⊡ (a3 ⊠ b5) ⊞ (-1) ⊡ (a4 ⊠ b2) ⊞ 1 ⊡ (a5 ⊠ b3)
  let r1 : R := 1 ⊡ (a2 ⊠ b5) ⊞ 1 ⊡ (a3 ⊠ b4) ⊞ (-1) ⊡ (a4 ⊠ b3) ⊞ (-1) ⊡ (a5 ⊠ b2)
  let r2 : R := (-1) ⊡ (a0 ⊠ b4) ⊞ 1 ⊡ (a1 ⊠ b5) ⊞ 1 ⊡ (a4 ⊠ b0) ⊞ (-1) ⊡ (a5 ⊠ b1)
  let r3 : R := (-1) ⊡ (a0 ⊠ b5) ⊞ (-1) ⊡ (a1 ⊠ b4) ⊞ 1 ⊡ (a4 ⊠ b1) ⊞ 1 ⊡ (a5 ⊠ b0)
  let r4 : R := 1 ⊡ (a0 ⊠ b2) ⊞ (-1) ⊡ (a1 ⊠ b3) ⊞ (-1) ⊡ (a2 ⊠ b0) ⊞ 1 ⊡ (a3 ⊠ b1)
  let r5 : R := 1 ⊡ (a0 ⊠ b3) ⊞ 1 ⊡ (a1 ⊠ b2) ⊞ (-1) ⊡ (a2 ⊠ b1) ⊞ (-1) ⊡ (a3 ⊠ b0)
  ⟨r0, r1, r2, r3, r4, r5⟩

def fastMul {R : Type u} [NCRing R] (p : InA R) (q : InB R) : OutC R :=
  let a0 := p.a0; let a1 := p.a1; let a2 := p.a2; let a3 := p.a3; let a4 := p.a4; let a5 := p.a5
  let b0 := q.b0; let b1 := q.b1; let b2 := q.b2; let b3 := q.b3; let b4 := q.b4; let b5 := q.b5
  let m0 : R := ((-1386) ⊡ a0 ⊞ (-362) ⊡ a1 ⊞ (-88) ⊡ a2 ⊞ 99 ⊡ a3 ⊞ 582 ⊡ a4 ⊞ 34 ⊡ a5) ⊠ ((-4) ⊡ b0 ⊞ 4 ⊡ b1 ⊞ 1 ⊡ b2 ⊞ (-1) ⊡ b3)
  let m1 : R := (1037 ⊡ a0 ⊞ 229 ⊡ a1 ⊞ (-187) ⊡ a2 ⊞ 11 ⊡ a3 ⊞ (-1) ⊡ a4 ⊞ (-17) ⊡ a5) ⊠ ((-17) ⊡ b0 ⊞ 17 ⊡ b1 ⊞ 4 ⊡ b2)
  let m2 : R := (965 ⊡ a0 ⊞ 165 ⊡ a1 ⊞ (-187) ⊡ a2 ⊞ 11 ⊡ a3 ⊞ (-73) ⊡ a4 ⊞ (-81) ⊡ a5) ⊠ ((-19) ⊡ b0 ⊞ 15 ⊡ b1 ⊞ 4 ⊡ b2 ⊞ (-2) ⊡ b4 ⊞ (-2) ⊡ b5)
  let m3 : R := ((-34) ⊡ a0 ⊞ 2 ⊡ a1 ⊞ 9 ⊡ a2 ⊞ 8 ⊡ a3 ⊞ 2 ⊡ a4 ⊞ 34 ⊡ a5) ⊠ (18 ⊡ b0 ⊞ (-15) ⊡ b1 ⊞ 1 ⊡ b5)
  let m4 : R := (1828 ⊡ a0 ⊞ 336 ⊡ a1 ⊞ 88 ⊡ a2 ⊞ (-99) ⊡ a3 ⊞ (-140) ⊡ a4 ⊞ (-60) ⊡ a5) ⊠ (120 ⊡ b0 ⊞ (-68) ⊡ b1 ⊞ (-17) ⊡ b2 ⊞ 17 ⊡ b3 ⊞ 52 ⊡ b4)
  let m5 : R := (1186 ⊡ a0 ⊞ (-138) ⊡ a1 ⊞ (-24) ⊡ a2 ⊞ 27 ⊡ a3 ⊞ (-70) ⊡ a4 ⊞ (-30) ⊡ a5) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b4)
  let m6 : R := (255 ⊡ a0 ⊞ (-305) ⊡ a1 ⊞ (-136) ⊡ a2 ⊞ 8 ⊡ a3 ⊞ 1 ⊡ a4 ⊞ 17 ⊡ a5) ⊠ ((-42) ⊡ b0 ⊞ (-34) ⊡ b1 ⊞ 11 ⊡ b2)
  let m7 : R := ((-931) ⊡ a0 ⊞ (-167) ⊡ a1 ⊞ 33 ⊡ a2 ⊞ (-19) ⊡ a3 ⊞ 71 ⊡ a4 ⊞ 47 ⊡ a5) ⊠ (3 ⊡ b0 ⊞ 1 ⊡ b1 ⊞ 3 ⊡ b4 ⊞ 1 ⊡ b5)
  let m8 : R := ((-36) ⊡ a0 ⊞ (-32) ⊡ a1 ⊞ 9 ⊡ a2 ⊞ 8 ⊡ a3) ⊠ (18 ⊡ b0 ⊞ (-17) ⊡ b1 ⊞ (-1) ⊡ b5)
  let m9 : R := ((-19) ⊡ a0 ⊞ (-33) ⊡ a1 ⊞ (-19) ⊡ a4 ⊞ (-33) ⊡ a5) ⊠ (52 ⊡ b0 ⊞ (-196) ⊡ b1 ⊞ 9 ⊡ b2 ⊞ 3 ⊡ b3 ⊞ 8 ⊡ b4 ⊞ 16 ⊡ b5)
  let m10 : R := ((-327) ⊡ a0 ⊞ 241 ⊡ a1 ⊞ 136 ⊡ a2 ⊞ (-8) ⊡ a3 ⊞ (-73) ⊡ a4 ⊞ (-81) ⊡ a5) ⊠ ((-38) ⊡ b0 ⊞ (-30) ⊡ b1 ⊞ 11 ⊡ b2 ⊞ 4 ⊡ b4 ⊞ 4 ⊡ b5)
  let m11 : R := (289 ⊡ a0 ⊞ (-307) ⊡ a1 ⊞ (-1) ⊡ a4 ⊞ (-17) ⊡ a5) ⊠ (4 ⊡ b1 ⊞ (-1) ⊡ b3)
  let m12 : R := ((-1) ⊡ a0 ⊞ (-17) ⊡ a1 ⊞ (-1) ⊡ a4 ⊞ (-17) ⊡ a5) ⊠ ((-32) ⊡ b0 ⊞ 34 ⊡ b1 ⊞ (-1) ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ (-2) ⊡ b5)
  let m13 : R := ((-32) ⊡ a0 ⊞ 36 ⊡ a1 ⊞ 8 ⊡ a2 ⊞ (-9) ⊡ a3) ⊠ ((-16) ⊡ b0 ⊞ (-188) ⊡ b1 ⊞ (-11) ⊡ b2 ⊞ 11 ⊡ b3 ⊞ 68 ⊡ b4)
  let c0 : R := (-1292) ⊡ m0 ⊞ (-63648) ⊡ m1 ⊞ 63648 ⊡ m2 ⊞ (-655044) ⊡ m3 ⊞ (-171) ⊡ m4 ⊞ (-49400) ⊡ m5 ⊞ (-18564) ⊡ m6 ⊞ (-67184) ⊡ m7 ⊞ 621452 ⊡ m8 ⊞ 33592 ⊡ m9 ⊞ (-18564) ⊡ m10 ⊞ (-33592) ⊡ m11 ⊞ 789412 ⊡ m12 ⊞ 4199 ⊡ m13
  let c1 : R := 20672 ⊡ m0 ⊞ (-30056) ⊡ m1 ⊞ 33592 ⊡ m2 ⊞ (-50388) ⊡ m3 ⊞ (-969) ⊡ m4 ⊞ (-33592) ⊡ m5 ⊞ (-1768) ⊡ m6 ⊞ (-67184) ⊡ m7 ⊞ 16796 ⊡ m8 ⊞ (-16796) ⊡ m12 ⊞ (-4199) ⊡ m13
  let c2 : R := 969 ⊡ m0 ⊞ 11934 ⊡ m1 ⊞ (-11934) ⊡ m2 ⊞ 16796 ⊡ m3 ⊞ (-57) ⊡ m4 ⊞ 22724 ⊡ m5 ⊞ 6630 ⊡ m6 ⊞ 16796 ⊡ m7 ⊞ (-16796) ⊡ m8 ⊞ (-8398) ⊡ m9 ⊞ 6630 ⊡ m10 ⊞ (-50388) ⊡ m12
  let c3 : R := 4862 ⊡ m1 ⊞ (-4862) ⊡ m2 ⊞ 16796 ⊡ m3 ⊞ 33592 ⊡ m5 ⊞ 1768 ⊡ m6 ⊞ 16796 ⊡ m7 ⊞ (-16796) ⊡ m8 ⊞ 1768 ⊡ m10
  let c4 : R := 1292 ⊡ m0 ⊞ (-16796) ⊡ m3 ⊞ (-323) ⊡ m4 ⊞ 33592 ⊡ m5 ⊞ (-16796) ⊡ m8 ⊞ (-33592) ⊡ m11 ⊞ 16796 ⊡ m12 ⊞ 4199 ⊡ m13
  let c5 : R := (-1292) ⊡ m0 ⊞ 3536 ⊡ m1 ⊞ (-16796) ⊡ m3 ⊞ 323 ⊡ m4 ⊞ (-33592) ⊡ m5 ⊞ (-1768) ⊡ m6 ⊞ (-16796) ⊡ m8 ⊞ 16796 ⊡ m12 ⊞ (-4199) ⊡ m13
  ⟨c0, c1, c2, c3, c4, c5⟩

def vecA {R : Type u} (p : InA R) : List R := [p.a0, p.a1, p.a2, p.a3, p.a4, p.a5]
def vecB {R : Type u} (q : InB R) : List R := [q.b0, q.b1, q.b2, q.b3, q.b4, q.b5]
private def u_r0 : List (Nat × Int) := [(0, -1386), (1, -362), (2, -88), (3, 99), (4, 582), (5, 34)]
private def v_r0 : List (Nat × Int) := [(0, -4), (1, 4), (2, 1), (3, -1)]
private def u_r1 : List (Nat × Int) := [(0, 1037), (1, 229), (2, -187), (3, 11), (4, -1), (5, -17)]
private def v_r1 : List (Nat × Int) := [(0, -17), (1, 17), (2, 4)]
private def u_r2 : List (Nat × Int) := [(0, 965), (1, 165), (2, -187), (3, 11), (4, -73), (5, -81)]
private def v_r2 : List (Nat × Int) := [(0, -19), (1, 15), (2, 4), (4, -2), (5, -2)]
private def u_r3 : List (Nat × Int) := [(0, -34), (1, 2), (2, 9), (3, 8), (4, 2), (5, 34)]
private def v_r3 : List (Nat × Int) := [(0, 18), (1, -15), (5, 1)]
private def u_r4 : List (Nat × Int) := [(0, 1828), (1, 336), (2, 88), (3, -99), (4, -140), (5, -60)]
private def v_r4 : List (Nat × Int) := [(0, 120), (1, -68), (2, -17), (3, 17), (4, 52)]
private def u_r5 : List (Nat × Int) := [(0, 1186), (1, -138), (2, -24), (3, 27), (4, -70), (5, -30)]
private def v_r5 : List (Nat × Int) := [(0, 1), (4, 1)]
private def u_r6 : List (Nat × Int) := [(0, 255), (1, -305), (2, -136), (3, 8), (4, 1), (5, 17)]
private def v_r6 : List (Nat × Int) := [(0, -42), (1, -34), (2, 11)]
private def u_r7 : List (Nat × Int) := [(0, -931), (1, -167), (2, 33), (3, -19), (4, 71), (5, 47)]
private def v_r7 : List (Nat × Int) := [(0, 3), (1, 1), (4, 3), (5, 1)]
private def u_r8 : List (Nat × Int) := [(0, -36), (1, -32), (2, 9), (3, 8)]
private def v_r8 : List (Nat × Int) := [(0, 18), (1, -17), (5, -1)]
private def u_r9 : List (Nat × Int) := [(0, -19), (1, -33), (4, -19), (5, -33)]
private def v_r9 : List (Nat × Int) := [(0, 52), (1, -196), (2, 9), (3, 3), (4, 8), (5, 16)]
private def u_r10 : List (Nat × Int) := [(0, -327), (1, 241), (2, 136), (3, -8), (4, -73), (5, -81)]
private def v_r10 : List (Nat × Int) := [(0, -38), (1, -30), (2, 11), (4, 4), (5, 4)]
private def u_r11 : List (Nat × Int) := [(0, 289), (1, -307), (4, -1), (5, -17)]
private def v_r11 : List (Nat × Int) := [(1, 4), (3, -1)]
private def u_r12 : List (Nat × Int) := [(0, -1), (1, -17), (4, -1), (5, -17)]
private def v_r12 : List (Nat × Int) := [(0, -32), (1, 34), (2, -1), (3, -1), (5, -2)]
private def u_r13 : List (Nat × Int) := [(0, -32), (1, 36), (2, 8), (3, -9)]
private def v_r13 : List (Nat × Int) := [(0, -16), (1, -188), (2, -11), (3, 11), (4, 68)]
def U_trie : BTrie (List (Nat × Int)) := (.node u_r0 (.node u_r1 (.node u_r3 (.node u_r7 .empty .empty) (.node u_r11 .empty .empty)) (.node u_r5 (.node u_r9 .empty .empty) (.node u_r13 .empty .empty))) (.node u_r2 (.node u_r4 (.node u_r8 .empty .empty) (.node u_r12 .empty .empty)) (.node u_r6 (.node u_r10 .empty .empty) .empty)))
def V_trie : BTrie (List (Nat × Int)) := (.node v_r0 (.node v_r1 (.node v_r3 (.node v_r7 .empty .empty) (.node v_r11 .empty .empty)) (.node v_r5 (.node v_r9 .empty .empty) (.node v_r13 .empty .empty))) (.node v_r2 (.node v_r4 (.node v_r8 .empty .empty) (.node v_r12 .empty .empty)) (.node v_r6 (.node v_r10 .empty .empty) .empty)))
private def w_k0 : List (BIdx × Int) := [(.z, -1292), ((.o .z), -63648), ((.e .z), 63648), ((.o (.o .z)), -655044), ((.e (.o .z)), -171), ((.o (.e .z)), -49400), ((.e (.e .z)), -18564), ((.o (.o (.o .z))), -67184), ((.e (.o (.o .z))), 621452), ((.o (.e (.o .z))), 33592), ((.e (.e (.o .z))), -18564), ((.o (.o (.e .z))), -33592), ((.e (.o (.e .z))), 789412), ((.o (.e (.e .z))), 4199)]
private def t_k0 : List TermNat2 := [((2, 4), 1), ((3, 5), -1), ((4, 2), -1), ((5, 3), 1)]
private def w_k1 : List (BIdx × Int) := [(.z, 20672), ((.o .z), -30056), ((.e .z), 33592), ((.o (.o .z)), -50388), ((.e (.o .z)), -969), ((.o (.e .z)), -33592), ((.e (.e .z)), -1768), ((.o (.o (.o .z))), -67184), ((.e (.o (.o .z))), 16796), ((.e (.o (.e .z))), -16796), ((.o (.e (.e .z))), -4199)]
private def t_k1 : List TermNat2 := [((2, 5), 1), ((3, 4), 1), ((4, 3), -1), ((5, 2), -1)]
private def w_k2 : List (BIdx × Int) := [(.z, 969), ((.o .z), 11934), ((.e .z), -11934), ((.o (.o .z)), 16796), ((.e (.o .z)), -57), ((.o (.e .z)), 22724), ((.e (.e .z)), 6630), ((.o (.o (.o .z))), 16796), ((.e (.o (.o .z))), -16796), ((.o (.e (.o .z))), -8398), ((.e (.e (.o .z))), 6630), ((.e (.o (.e .z))), -50388)]
private def t_k2 : List TermNat2 := [((0, 4), -1), ((1, 5), 1), ((4, 0), 1), ((5, 1), -1)]
private def w_k3 : List (BIdx × Int) := [((.o .z), 4862), ((.e .z), -4862), ((.o (.o .z)), 16796), ((.o (.e .z)), 33592), ((.e (.e .z)), 1768), ((.o (.o (.o .z))), 16796), ((.e (.o (.o .z))), -16796), ((.e (.e (.o .z))), 1768)]
private def t_k3 : List TermNat2 := [((0, 5), -1), ((1, 4), -1), ((4, 1), 1), ((5, 0), 1)]
private def w_k4 : List (BIdx × Int) := [(.z, 1292), ((.o (.o .z)), -16796), ((.e (.o .z)), -323), ((.o (.e .z)), 33592), ((.e (.o (.o .z))), -16796), ((.o (.o (.e .z))), -33592), ((.e (.o (.e .z))), 16796), ((.o (.e (.e .z))), 4199)]
private def t_k4 : List TermNat2 := [((0, 2), 1), ((1, 3), -1), ((2, 0), -1), ((3, 1), 1)]
private def w_k5 : List (BIdx × Int) := [(.z, -1292), ((.o .z), 3536), ((.o (.o .z)), -16796), ((.e (.o .z)), 323), ((.o (.e .z)), -33592), ((.e (.e .z)), -1768), ((.e (.o (.o .z))), -16796), ((.e (.o (.e .z))), 16796), ((.o (.e (.e .z))), -4199)]
private def t_k5 : List TermNat2 := [((0, 3), 1), ((1, 2), 1), ((2, 1), -1), ((3, 0), -1)]
def W_batch : List (List (BIdx × Int)) := [w_k0, w_k1, w_k2, w_k3, w_k4, w_k5]
def T_batch : List (List TermNat2) := [t_k0, t_k1, t_k2, t_k3, t_k4, t_k5]

private theorem cert_k0 : accumSparseMat U_trie V_trie 6 6 w_k0 = termsToMat 9741680 6 6 t_k0 := rfl
private theorem cert_k1 : accumSparseMat U_trie V_trie 6 6 w_k1 = termsToMat 9741680 6 6 t_k1 := rfl
private theorem cert_k2 : accumSparseMat U_trie V_trie 6 6 w_k2 = termsToMat 9741680 6 6 t_k2 := rfl
private theorem cert_k3 : accumSparseMat U_trie V_trie 6 6 w_k3 = termsToMat 9741680 6 6 t_k3 := rfl
private theorem cert_k4 : accumSparseMat U_trie V_trie 6 6 w_k4 = termsToMat 9741680 6 6 t_k4 := rfl
private theorem cert_k5 : accumSparseMat U_trie V_trie 6 6 w_k5 = termsToMat 9741680 6 6 t_k5 := rfl

private theorem cert_all : accumBatch U_trie V_trie 6 6 W_batch = termsBatch 9741680 6 6 T_batch :=
  congr (congrArg List.cons cert_k0) (congr (congrArg List.cons cert_k1) (congr (congrArg List.cons cert_k2) (congr (congrArg List.cons cert_k3) (congr (congrArg List.cons cert_k4) (congr (congrArg List.cons cert_k5) (rfl))))))

def outToList {R : Type u} : OutC R → List R | ⟨c0, c1, c2, c3, c4, c5⟩ => [c0, c1, c2, c3, c4, c5]
theorem OutC_of_list {R : Type u} (x y : OutC R) (h : outToList x = outToList y) : x = y := by
  cases x; cases y; simp only [outToList, List.cons.injEq, and_true, OutC.mk.injEq] at h ⊢; exact h

theorem So3ComplexQR14_exact_ncring {R : Type u} [NCRing R] (p : InA R) (q : InB R) : fastMul p q = scaleOut 9741680 (refMul p q) :=
  OutC_of_list (fastMul p q) (scaleOut 9741680 (refMul p q)) (batch_cert_scaled (vecA p) (vecB q) U_trie V_trie 9741680 6 6 W_batch T_batch cert_all)

#print axioms So3ComplexQR14_exact_ncring
end RankRing.So3ComplexQR14
