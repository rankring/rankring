/-!
# Zero-Mathlib Standalone 168-Multiplication Certificate: Exact Single-Shift (Scale 2) 32D Conformal Geometric Algebra Cl(4,1) in 168 Multiplications
Dims: (32, 32, 32), Rank: 168, Scale: 2.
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
set_option maxRecDepth 2048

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

namespace RankRing.Cl41CgaS2R168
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
  a6 : R
  a7 : R
  a8 : R
  a9 : R
  a10 : R
  a11 : R
  a12 : R
  a13 : R
  a14 : R
  a15 : R
  a16 : R
  a17 : R
  a18 : R
  a19 : R
  a20 : R
  a21 : R
  a22 : R
  a23 : R
  a24 : R
  a25 : R
  a26 : R
  a27 : R
  a28 : R
  a29 : R
  a30 : R
  a31 : R
structure InB (R : Type u) where
  b0 : R
  b1 : R
  b2 : R
  b3 : R
  b4 : R
  b5 : R
  b6 : R
  b7 : R
  b8 : R
  b9 : R
  b10 : R
  b11 : R
  b12 : R
  b13 : R
  b14 : R
  b15 : R
  b16 : R
  b17 : R
  b18 : R
  b19 : R
  b20 : R
  b21 : R
  b22 : R
  b23 : R
  b24 : R
  b25 : R
  b26 : R
  b27 : R
  b28 : R
  b29 : R
  b30 : R
  b31 : R
structure OutC (R : Type u) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R
  c6 : R
  c7 : R
  c8 : R
  c9 : R
  c10 : R
  c11 : R
  c12 : R
  c13 : R
  c14 : R
  c15 : R
  c16 : R
  c17 : R
  c18 : R
  c19 : R
  c20 : R
  c21 : R
  c22 : R
  c23 : R
  c24 : R
  c25 : R
  c26 : R
  c27 : R
  c28 : R
  c29 : R
  c30 : R
  c31 : R

def scaleOut {R : Type u} [NCRing R] (s : Int) (o : OutC R) : OutC R :=
  ⟨s ⊡ o.c0, s ⊡ o.c1, s ⊡ o.c2, s ⊡ o.c3, s ⊡ o.c4, s ⊡ o.c5, s ⊡ o.c6, s ⊡ o.c7, s ⊡ o.c8, s ⊡ o.c9, s ⊡ o.c10, s ⊡ o.c11, s ⊡ o.c12, s ⊡ o.c13, s ⊡ o.c14, s ⊡ o.c15, s ⊡ o.c16, s ⊡ o.c17, s ⊡ o.c18, s ⊡ o.c19, s ⊡ o.c20, s ⊡ o.c21, s ⊡ o.c22, s ⊡ o.c23, s ⊡ o.c24, s ⊡ o.c25, s ⊡ o.c26, s ⊡ o.c27, s ⊡ o.c28, s ⊡ o.c29, s ⊡ o.c30, s ⊡ o.c31⟩

def refMul {R : Type u} [NCRing R] (p : InA R) (q : InB R) : OutC R :=
  let a0 := p.a0; let a1 := p.a1; let a2 := p.a2; let a3 := p.a3; let a4 := p.a4; let a5 := p.a5; let a6 := p.a6; let a7 := p.a7; let a8 := p.a8; let a9 := p.a9; let a10 := p.a10; let a11 := p.a11; let a12 := p.a12; let a13 := p.a13; let a14 := p.a14; let a15 := p.a15; let a16 := p.a16; let a17 := p.a17; let a18 := p.a18; let a19 := p.a19; let a20 := p.a20; let a21 := p.a21; let a22 := p.a22; let a23 := p.a23; let a24 := p.a24; let a25 := p.a25; let a26 := p.a26; let a27 := p.a27; let a28 := p.a28; let a29 := p.a29; let a30 := p.a30; let a31 := p.a31
  let b0 := q.b0; let b1 := q.b1; let b2 := q.b2; let b3 := q.b3; let b4 := q.b4; let b5 := q.b5; let b6 := q.b6; let b7 := q.b7; let b8 := q.b8; let b9 := q.b9; let b10 := q.b10; let b11 := q.b11; let b12 := q.b12; let b13 := q.b13; let b14 := q.b14; let b15 := q.b15; let b16 := q.b16; let b17 := q.b17; let b18 := q.b18; let b19 := q.b19; let b20 := q.b20; let b21 := q.b21; let b22 := q.b22; let b23 := q.b23; let b24 := q.b24; let b25 := q.b25; let b26 := q.b26; let b27 := q.b27; let b28 := q.b28; let b29 := q.b29; let b30 := q.b30; let b31 := q.b31
  let r0 : R := 1 ⊡ (a0 ⊠ b0) ⊞ 1 ⊡ (a1 ⊠ b1) ⊞ 1 ⊡ (a2 ⊠ b2) ⊞ (-1) ⊡ (a3 ⊠ b3) ⊞ 1 ⊡ (a4 ⊠ b4) ⊞ (-1) ⊡ (a5 ⊠ b5) ⊞ (-1) ⊡ (a6 ⊠ b6) ⊞ (-1) ⊡ (a7 ⊠ b7) ⊞ 1 ⊡ (a8 ⊠ b8) ⊞ (-1) ⊡ (a9 ⊠ b9) ⊞ (-1) ⊡ (a10 ⊠ b10) ⊞ (-1) ⊡ (a11 ⊠ b11) ⊞ (-1) ⊡ (a12 ⊠ b12) ⊞ (-1) ⊡ (a13 ⊠ b13) ⊞ (-1) ⊡ (a14 ⊠ b14) ⊞ 1 ⊡ (a15 ⊠ b15) ⊞ (-1) ⊡ (a16 ⊠ b16) ⊞ 1 ⊡ (a17 ⊠ b17) ⊞ 1 ⊡ (a18 ⊠ b18) ⊞ 1 ⊡ (a19 ⊠ b19) ⊞ 1 ⊡ (a20 ⊠ b20) ⊞ 1 ⊡ (a21 ⊠ b21) ⊞ 1 ⊡ (a22 ⊠ b22) ⊞ (-1) ⊡ (a23 ⊠ b23) ⊞ 1 ⊡ (a24 ⊠ b24) ⊞ 1 ⊡ (a25 ⊠ b25) ⊞ 1 ⊡ (a26 ⊠ b26) ⊞ (-1) ⊡ (a27 ⊠ b27) ⊞ 1 ⊡ (a28 ⊠ b28) ⊞ (-1) ⊡ (a29 ⊠ b29) ⊞ (-1) ⊡ (a30 ⊠ b30) ⊞ (-1) ⊡ (a31 ⊠ b31)
  let r1 : R := 1 ⊡ (a0 ⊠ b1) ⊞ 1 ⊡ (a1 ⊠ b0) ⊞ (-1) ⊡ (a2 ⊠ b3) ⊞ 1 ⊡ (a3 ⊠ b2) ⊞ (-1) ⊡ (a4 ⊠ b5) ⊞ 1 ⊡ (a5 ⊠ b4) ⊞ (-1) ⊡ (a6 ⊠ b7) ⊞ (-1) ⊡ (a7 ⊠ b6) ⊞ (-1) ⊡ (a8 ⊠ b9) ⊞ 1 ⊡ (a9 ⊠ b8) ⊞ (-1) ⊡ (a10 ⊠ b11) ⊞ (-1) ⊡ (a11 ⊠ b10) ⊞ (-1) ⊡ (a12 ⊠ b13) ⊞ (-1) ⊡ (a13 ⊠ b12) ⊞ 1 ⊡ (a14 ⊠ b15) ⊞ (-1) ⊡ (a15 ⊠ b14) ⊞ 1 ⊡ (a16 ⊠ b17) ⊞ (-1) ⊡ (a17 ⊠ b16) ⊞ 1 ⊡ (a18 ⊠ b19) ⊞ 1 ⊡ (a19 ⊠ b18) ⊞ 1 ⊡ (a20 ⊠ b21) ⊞ 1 ⊡ (a21 ⊠ b20) ⊞ (-1) ⊡ (a22 ⊠ b23) ⊞ 1 ⊡ (a23 ⊠ b22) ⊞ 1 ⊡ (a24 ⊠ b25) ⊞ 1 ⊡ (a25 ⊠ b24) ⊞ (-1) ⊡ (a26 ⊠ b27) ⊞ 1 ⊡ (a27 ⊠ b26) ⊞ (-1) ⊡ (a28 ⊠ b29) ⊞ 1 ⊡ (a29 ⊠ b28) ⊞ (-1) ⊡ (a30 ⊠ b31) ⊞ (-1) ⊡ (a31 ⊠ b30)
  let r2 : R := 1 ⊡ (a0 ⊠ b2) ⊞ 1 ⊡ (a1 ⊠ b3) ⊞ 1 ⊡ (a2 ⊠ b0) ⊞ (-1) ⊡ (a3 ⊠ b1) ⊞ (-1) ⊡ (a4 ⊠ b6) ⊞ 1 ⊡ (a5 ⊠ b7) ⊞ 1 ⊡ (a6 ⊠ b4) ⊞ 1 ⊡ (a7 ⊠ b5) ⊞ (-1) ⊡ (a8 ⊠ b10) ⊞ 1 ⊡ (a9 ⊠ b11) ⊞ 1 ⊡ (a10 ⊠ b8) ⊞ 1 ⊡ (a11 ⊠ b9) ⊞ (-1) ⊡ (a12 ⊠ b14) ⊞ (-1) ⊡ (a13 ⊠ b15) ⊞ (-1) ⊡ (a14 ⊠ b12) ⊞ 1 ⊡ (a15 ⊠ b13) ⊞ 1 ⊡ (a16 ⊠ b18) ⊞ (-1) ⊡ (a17 ⊠ b19) ⊞ (-1) ⊡ (a18 ⊠ b16) ⊞ (-1) ⊡ (a19 ⊠ b17) ⊞ 1 ⊡ (a20 ⊠ b22) ⊞ 1 ⊡ (a21 ⊠ b23) ⊞ 1 ⊡ (a22 ⊠ b20) ⊞ (-1) ⊡ (a23 ⊠ b21) ⊞ 1 ⊡ (a24 ⊠ b26) ⊞ 1 ⊡ (a25 ⊠ b27) ⊞ 1 ⊡ (a26 ⊠ b24) ⊞ (-1) ⊡ (a27 ⊠ b25) ⊞ (-1) ⊡ (a28 ⊠ b30) ⊞ 1 ⊡ (a29 ⊠ b31) ⊞ 1 ⊡ (a30 ⊠ b28) ⊞ 1 ⊡ (a31 ⊠ b29)
  let r3 : R := 1 ⊡ (a0 ⊠ b3) ⊞ 1 ⊡ (a1 ⊠ b2) ⊞ (-1) ⊡ (a2 ⊠ b1) ⊞ 1 ⊡ (a3 ⊠ b0) ⊞ 1 ⊡ (a4 ⊠ b7) ⊞ (-1) ⊡ (a5 ⊠ b6) ⊞ 1 ⊡ (a6 ⊠ b5) ⊞ 1 ⊡ (a7 ⊠ b4) ⊞ 1 ⊡ (a8 ⊠ b11) ⊞ (-1) ⊡ (a9 ⊠ b10) ⊞ 1 ⊡ (a10 ⊠ b9) ⊞ 1 ⊡ (a11 ⊠ b8) ⊞ (-1) ⊡ (a12 ⊠ b15) ⊞ (-1) ⊡ (a13 ⊠ b14) ⊞ 1 ⊡ (a14 ⊠ b13) ⊞ (-1) ⊡ (a15 ⊠ b12) ⊞ (-1) ⊡ (a16 ⊠ b19) ⊞ 1 ⊡ (a17 ⊠ b18) ⊞ (-1) ⊡ (a18 ⊠ b17) ⊞ (-1) ⊡ (a19 ⊠ b16) ⊞ 1 ⊡ (a20 ⊠ b23) ⊞ 1 ⊡ (a21 ⊠ b22) ⊞ (-1) ⊡ (a22 ⊠ b21) ⊞ 1 ⊡ (a23 ⊠ b20) ⊞ 1 ⊡ (a24 ⊠ b27) ⊞ 1 ⊡ (a25 ⊠ b26) ⊞ (-1) ⊡ (a26 ⊠ b25) ⊞ 1 ⊡ (a27 ⊠ b24) ⊞ 1 ⊡ (a28 ⊠ b31) ⊞ (-1) ⊡ (a29 ⊠ b30) ⊞ 1 ⊡ (a30 ⊠ b29) ⊞ 1 ⊡ (a31 ⊠ b28)
  let r4 : R := 1 ⊡ (a0 ⊠ b4) ⊞ 1 ⊡ (a1 ⊠ b5) ⊞ 1 ⊡ (a2 ⊠ b6) ⊞ (-1) ⊡ (a3 ⊠ b7) ⊞ 1 ⊡ (a4 ⊠ b0) ⊞ (-1) ⊡ (a5 ⊠ b1) ⊞ (-1) ⊡ (a6 ⊠ b2) ⊞ (-1) ⊡ (a7 ⊠ b3) ⊞ (-1) ⊡ (a8 ⊠ b12) ⊞ 1 ⊡ (a9 ⊠ b13) ⊞ 1 ⊡ (a10 ⊠ b14) ⊞ 1 ⊡ (a11 ⊠ b15) ⊞ 1 ⊡ (a12 ⊠ b8) ⊞ 1 ⊡ (a13 ⊠ b9) ⊞ 1 ⊡ (a14 ⊠ b10) ⊞ (-1) ⊡ (a15 ⊠ b11) ⊞ 1 ⊡ (a16 ⊠ b20) ⊞ (-1) ⊡ (a17 ⊠ b21) ⊞ (-1) ⊡ (a18 ⊠ b22) ⊞ (-1) ⊡ (a19 ⊠ b23) ⊞ (-1) ⊡ (a20 ⊠ b16) ⊞ (-1) ⊡ (a21 ⊠ b17) ⊞ (-1) ⊡ (a22 ⊠ b18) ⊞ 1 ⊡ (a23 ⊠ b19) ⊞ 1 ⊡ (a24 ⊠ b28) ⊞ 1 ⊡ (a25 ⊠ b29) ⊞ 1 ⊡ (a26 ⊠ b30) ⊞ (-1) ⊡ (a27 ⊠ b31) ⊞ 1 ⊡ (a28 ⊠ b24) ⊞ (-1) ⊡ (a29 ⊠ b25) ⊞ (-1) ⊡ (a30 ⊠ b26) ⊞ (-1) ⊡ (a31 ⊠ b27)
  let r5 : R := 1 ⊡ (a0 ⊠ b5) ⊞ 1 ⊡ (a1 ⊠ b4) ⊞ (-1) ⊡ (a2 ⊠ b7) ⊞ 1 ⊡ (a3 ⊠ b6) ⊞ (-1) ⊡ (a4 ⊠ b1) ⊞ 1 ⊡ (a5 ⊠ b0) ⊞ (-1) ⊡ (a6 ⊠ b3) ⊞ (-1) ⊡ (a7 ⊠ b2) ⊞ 1 ⊡ (a8 ⊠ b13) ⊞ (-1) ⊡ (a9 ⊠ b12) ⊞ 1 ⊡ (a10 ⊠ b15) ⊞ 1 ⊡ (a11 ⊠ b14) ⊞ 1 ⊡ (a12 ⊠ b9) ⊞ 1 ⊡ (a13 ⊠ b8) ⊞ (-1) ⊡ (a14 ⊠ b11) ⊞ 1 ⊡ (a15 ⊠ b10) ⊞ (-1) ⊡ (a16 ⊠ b21) ⊞ 1 ⊡ (a17 ⊠ b20) ⊞ (-1) ⊡ (a18 ⊠ b23) ⊞ (-1) ⊡ (a19 ⊠ b22) ⊞ (-1) ⊡ (a20 ⊠ b17) ⊞ (-1) ⊡ (a21 ⊠ b16) ⊞ 1 ⊡ (a22 ⊠ b19) ⊞ (-1) ⊡ (a23 ⊠ b18) ⊞ 1 ⊡ (a24 ⊠ b29) ⊞ 1 ⊡ (a25 ⊠ b28) ⊞ (-1) ⊡ (a26 ⊠ b31) ⊞ 1 ⊡ (a27 ⊠ b30) ⊞ (-1) ⊡ (a28 ⊠ b25) ⊞ 1 ⊡ (a29 ⊠ b24) ⊞ (-1) ⊡ (a30 ⊠ b27) ⊞ (-1) ⊡ (a31 ⊠ b26)
  let r6 : R := 1 ⊡ (a0 ⊠ b6) ⊞ 1 ⊡ (a1 ⊠ b7) ⊞ 1 ⊡ (a2 ⊠ b4) ⊞ (-1) ⊡ (a3 ⊠ b5) ⊞ (-1) ⊡ (a4 ⊠ b2) ⊞ 1 ⊡ (a5 ⊠ b3) ⊞ 1 ⊡ (a6 ⊠ b0) ⊞ 1 ⊡ (a7 ⊠ b1) ⊞ 1 ⊡ (a8 ⊠ b14) ⊞ (-1) ⊡ (a9 ⊠ b15) ⊞ (-1) ⊡ (a10 ⊠ b12) ⊞ (-1) ⊡ (a11 ⊠ b13) ⊞ 1 ⊡ (a12 ⊠ b10) ⊞ 1 ⊡ (a13 ⊠ b11) ⊞ 1 ⊡ (a14 ⊠ b8) ⊞ (-1) ⊡ (a15 ⊠ b9) ⊞ (-1) ⊡ (a16 ⊠ b22) ⊞ 1 ⊡ (a17 ⊠ b23) ⊞ 1 ⊡ (a18 ⊠ b20) ⊞ 1 ⊡ (a19 ⊠ b21) ⊞ (-1) ⊡ (a20 ⊠ b18) ⊞ (-1) ⊡ (a21 ⊠ b19) ⊞ (-1) ⊡ (a22 ⊠ b16) ⊞ 1 ⊡ (a23 ⊠ b17) ⊞ 1 ⊡ (a24 ⊠ b30) ⊞ 1 ⊡ (a25 ⊠ b31) ⊞ 1 ⊡ (a26 ⊠ b28) ⊞ (-1) ⊡ (a27 ⊠ b29) ⊞ (-1) ⊡ (a28 ⊠ b26) ⊞ 1 ⊡ (a29 ⊠ b27) ⊞ 1 ⊡ (a30 ⊠ b24) ⊞ 1 ⊡ (a31 ⊠ b25)
  let r7 : R := 1 ⊡ (a0 ⊠ b7) ⊞ 1 ⊡ (a1 ⊠ b6) ⊞ (-1) ⊡ (a2 ⊠ b5) ⊞ 1 ⊡ (a3 ⊠ b4) ⊞ 1 ⊡ (a4 ⊠ b3) ⊞ (-1) ⊡ (a5 ⊠ b2) ⊞ 1 ⊡ (a6 ⊠ b1) ⊞ 1 ⊡ (a7 ⊠ b0) ⊞ (-1) ⊡ (a8 ⊠ b15) ⊞ 1 ⊡ (a9 ⊠ b14) ⊞ (-1) ⊡ (a10 ⊠ b13) ⊞ (-1) ⊡ (a11 ⊠ b12) ⊞ 1 ⊡ (a12 ⊠ b11) ⊞ 1 ⊡ (a13 ⊠ b10) ⊞ (-1) ⊡ (a14 ⊠ b9) ⊞ 1 ⊡ (a15 ⊠ b8) ⊞ 1 ⊡ (a16 ⊠ b23) ⊞ (-1) ⊡ (a17 ⊠ b22) ⊞ 1 ⊡ (a18 ⊠ b21) ⊞ 1 ⊡ (a19 ⊠ b20) ⊞ (-1) ⊡ (a20 ⊠ b19) ⊞ (-1) ⊡ (a21 ⊠ b18) ⊞ 1 ⊡ (a22 ⊠ b17) ⊞ (-1) ⊡ (a23 ⊠ b16) ⊞ 1 ⊡ (a24 ⊠ b31) ⊞ 1 ⊡ (a25 ⊠ b30) ⊞ (-1) ⊡ (a26 ⊠ b29) ⊞ 1 ⊡ (a27 ⊠ b28) ⊞ 1 ⊡ (a28 ⊠ b27) ⊞ (-1) ⊡ (a29 ⊠ b26) ⊞ 1 ⊡ (a30 ⊠ b25) ⊞ 1 ⊡ (a31 ⊠ b24)
  let r8 : R := 1 ⊡ (a0 ⊠ b8) ⊞ 1 ⊡ (a1 ⊠ b9) ⊞ 1 ⊡ (a2 ⊠ b10) ⊞ (-1) ⊡ (a3 ⊠ b11) ⊞ 1 ⊡ (a4 ⊠ b12) ⊞ (-1) ⊡ (a5 ⊠ b13) ⊞ (-1) ⊡ (a6 ⊠ b14) ⊞ (-1) ⊡ (a7 ⊠ b15) ⊞ 1 ⊡ (a8 ⊠ b0) ⊞ (-1) ⊡ (a9 ⊠ b1) ⊞ (-1) ⊡ (a10 ⊠ b2) ⊞ (-1) ⊡ (a11 ⊠ b3) ⊞ (-1) ⊡ (a12 ⊠ b4) ⊞ (-1) ⊡ (a13 ⊠ b5) ⊞ (-1) ⊡ (a14 ⊠ b6) ⊞ 1 ⊡ (a15 ⊠ b7) ⊞ 1 ⊡ (a16 ⊠ b24) ⊞ (-1) ⊡ (a17 ⊠ b25) ⊞ (-1) ⊡ (a18 ⊠ b26) ⊞ (-1) ⊡ (a19 ⊠ b27) ⊞ (-1) ⊡ (a20 ⊠ b28) ⊞ (-1) ⊡ (a21 ⊠ b29) ⊞ (-1) ⊡ (a22 ⊠ b30) ⊞ 1 ⊡ (a23 ⊠ b31) ⊞ (-1) ⊡ (a24 ⊠ b16) ⊞ (-1) ⊡ (a25 ⊠ b17) ⊞ (-1) ⊡ (a26 ⊠ b18) ⊞ 1 ⊡ (a27 ⊠ b19) ⊞ (-1) ⊡ (a28 ⊠ b20) ⊞ 1 ⊡ (a29 ⊠ b21) ⊞ 1 ⊡ (a30 ⊠ b22) ⊞ 1 ⊡ (a31 ⊠ b23)
  let r9 : R := 1 ⊡ (a0 ⊠ b9) ⊞ 1 ⊡ (a1 ⊠ b8) ⊞ (-1) ⊡ (a2 ⊠ b11) ⊞ 1 ⊡ (a3 ⊠ b10) ⊞ (-1) ⊡ (a4 ⊠ b13) ⊞ 1 ⊡ (a5 ⊠ b12) ⊞ (-1) ⊡ (a6 ⊠ b15) ⊞ (-1) ⊡ (a7 ⊠ b14) ⊞ (-1) ⊡ (a8 ⊠ b1) ⊞ 1 ⊡ (a9 ⊠ b0) ⊞ (-1) ⊡ (a10 ⊠ b3) ⊞ (-1) ⊡ (a11 ⊠ b2) ⊞ (-1) ⊡ (a12 ⊠ b5) ⊞ (-1) ⊡ (a13 ⊠ b4) ⊞ 1 ⊡ (a14 ⊠ b7) ⊞ (-1) ⊡ (a15 ⊠ b6) ⊞ (-1) ⊡ (a16 ⊠ b25) ⊞ 1 ⊡ (a17 ⊠ b24) ⊞ (-1) ⊡ (a18 ⊠ b27) ⊞ (-1) ⊡ (a19 ⊠ b26) ⊞ (-1) ⊡ (a20 ⊠ b29) ⊞ (-1) ⊡ (a21 ⊠ b28) ⊞ 1 ⊡ (a22 ⊠ b31) ⊞ (-1) ⊡ (a23 ⊠ b30) ⊞ (-1) ⊡ (a24 ⊠ b17) ⊞ (-1) ⊡ (a25 ⊠ b16) ⊞ 1 ⊡ (a26 ⊠ b19) ⊞ (-1) ⊡ (a27 ⊠ b18) ⊞ 1 ⊡ (a28 ⊠ b21) ⊞ (-1) ⊡ (a29 ⊠ b20) ⊞ 1 ⊡ (a30 ⊠ b23) ⊞ 1 ⊡ (a31 ⊠ b22)
  let r10 : R := 1 ⊡ (a0 ⊠ b10) ⊞ 1 ⊡ (a1 ⊠ b11) ⊞ 1 ⊡ (a2 ⊠ b8) ⊞ (-1) ⊡ (a3 ⊠ b9) ⊞ (-1) ⊡ (a4 ⊠ b14) ⊞ 1 ⊡ (a5 ⊠ b15) ⊞ 1 ⊡ (a6 ⊠ b12) ⊞ 1 ⊡ (a7 ⊠ b13) ⊞ (-1) ⊡ (a8 ⊠ b2) ⊞ 1 ⊡ (a9 ⊠ b3) ⊞ 1 ⊡ (a10 ⊠ b0) ⊞ 1 ⊡ (a11 ⊠ b1) ⊞ (-1) ⊡ (a12 ⊠ b6) ⊞ (-1) ⊡ (a13 ⊠ b7) ⊞ (-1) ⊡ (a14 ⊠ b4) ⊞ 1 ⊡ (a15 ⊠ b5) ⊞ (-1) ⊡ (a16 ⊠ b26) ⊞ 1 ⊡ (a17 ⊠ b27) ⊞ 1 ⊡ (a18 ⊠ b24) ⊞ 1 ⊡ (a19 ⊠ b25) ⊞ (-1) ⊡ (a20 ⊠ b30) ⊞ (-1) ⊡ (a21 ⊠ b31) ⊞ (-1) ⊡ (a22 ⊠ b28) ⊞ 1 ⊡ (a23 ⊠ b29) ⊞ (-1) ⊡ (a24 ⊠ b18) ⊞ (-1) ⊡ (a25 ⊠ b19) ⊞ (-1) ⊡ (a26 ⊠ b16) ⊞ 1 ⊡ (a27 ⊠ b17) ⊞ 1 ⊡ (a28 ⊠ b22) ⊞ (-1) ⊡ (a29 ⊠ b23) ⊞ (-1) ⊡ (a30 ⊠ b20) ⊞ (-1) ⊡ (a31 ⊠ b21)
  let r11 : R := 1 ⊡ (a0 ⊠ b11) ⊞ 1 ⊡ (a1 ⊠ b10) ⊞ (-1) ⊡ (a2 ⊠ b9) ⊞ 1 ⊡ (a3 ⊠ b8) ⊞ 1 ⊡ (a4 ⊠ b15) ⊞ (-1) ⊡ (a5 ⊠ b14) ⊞ 1 ⊡ (a6 ⊠ b13) ⊞ 1 ⊡ (a7 ⊠ b12) ⊞ 1 ⊡ (a8 ⊠ b3) ⊞ (-1) ⊡ (a9 ⊠ b2) ⊞ 1 ⊡ (a10 ⊠ b1) ⊞ 1 ⊡ (a11 ⊠ b0) ⊞ (-1) ⊡ (a12 ⊠ b7) ⊞ (-1) ⊡ (a13 ⊠ b6) ⊞ 1 ⊡ (a14 ⊠ b5) ⊞ (-1) ⊡ (a15 ⊠ b4) ⊞ 1 ⊡ (a16 ⊠ b27) ⊞ (-1) ⊡ (a17 ⊠ b26) ⊞ 1 ⊡ (a18 ⊠ b25) ⊞ 1 ⊡ (a19 ⊠ b24) ⊞ (-1) ⊡ (a20 ⊠ b31) ⊞ (-1) ⊡ (a21 ⊠ b30) ⊞ 1 ⊡ (a22 ⊠ b29) ⊞ (-1) ⊡ (a23 ⊠ b28) ⊞ (-1) ⊡ (a24 ⊠ b19) ⊞ (-1) ⊡ (a25 ⊠ b18) ⊞ 1 ⊡ (a26 ⊠ b17) ⊞ (-1) ⊡ (a27 ⊠ b16) ⊞ (-1) ⊡ (a28 ⊠ b23) ⊞ 1 ⊡ (a29 ⊠ b22) ⊞ (-1) ⊡ (a30 ⊠ b21) ⊞ (-1) ⊡ (a31 ⊠ b20)
  let r12 : R := 1 ⊡ (a0 ⊠ b12) ⊞ 1 ⊡ (a1 ⊠ b13) ⊞ 1 ⊡ (a2 ⊠ b14) ⊞ (-1) ⊡ (a3 ⊠ b15) ⊞ 1 ⊡ (a4 ⊠ b8) ⊞ (-1) ⊡ (a5 ⊠ b9) ⊞ (-1) ⊡ (a6 ⊠ b10) ⊞ (-1) ⊡ (a7 ⊠ b11) ⊞ (-1) ⊡ (a8 ⊠ b4) ⊞ 1 ⊡ (a9 ⊠ b5) ⊞ 1 ⊡ (a10 ⊠ b6) ⊞ 1 ⊡ (a11 ⊠ b7) ⊞ 1 ⊡ (a12 ⊠ b0) ⊞ 1 ⊡ (a13 ⊠ b1) ⊞ 1 ⊡ (a14 ⊠ b2) ⊞ (-1) ⊡ (a15 ⊠ b3) ⊞ (-1) ⊡ (a16 ⊠ b28) ⊞ 1 ⊡ (a17 ⊠ b29) ⊞ 1 ⊡ (a18 ⊠ b30) ⊞ 1 ⊡ (a19 ⊠ b31) ⊞ 1 ⊡ (a20 ⊠ b24) ⊞ 1 ⊡ (a21 ⊠ b25) ⊞ 1 ⊡ (a22 ⊠ b26) ⊞ (-1) ⊡ (a23 ⊠ b27) ⊞ (-1) ⊡ (a24 ⊠ b20) ⊞ (-1) ⊡ (a25 ⊠ b21) ⊞ (-1) ⊡ (a26 ⊠ b22) ⊞ 1 ⊡ (a27 ⊠ b23) ⊞ (-1) ⊡ (a28 ⊠ b16) ⊞ 1 ⊡ (a29 ⊠ b17) ⊞ 1 ⊡ (a30 ⊠ b18) ⊞ 1 ⊡ (a31 ⊠ b19)
  let r13 : R := 1 ⊡ (a0 ⊠ b13) ⊞ 1 ⊡ (a1 ⊠ b12) ⊞ (-1) ⊡ (a2 ⊠ b15) ⊞ 1 ⊡ (a3 ⊠ b14) ⊞ (-1) ⊡ (a4 ⊠ b9) ⊞ 1 ⊡ (a5 ⊠ b8) ⊞ (-1) ⊡ (a6 ⊠ b11) ⊞ (-1) ⊡ (a7 ⊠ b10) ⊞ 1 ⊡ (a8 ⊠ b5) ⊞ (-1) ⊡ (a9 ⊠ b4) ⊞ 1 ⊡ (a10 ⊠ b7) ⊞ 1 ⊡ (a11 ⊠ b6) ⊞ 1 ⊡ (a12 ⊠ b1) ⊞ 1 ⊡ (a13 ⊠ b0) ⊞ (-1) ⊡ (a14 ⊠ b3) ⊞ 1 ⊡ (a15 ⊠ b2) ⊞ 1 ⊡ (a16 ⊠ b29) ⊞ (-1) ⊡ (a17 ⊠ b28) ⊞ 1 ⊡ (a18 ⊠ b31) ⊞ 1 ⊡ (a19 ⊠ b30) ⊞ 1 ⊡ (a20 ⊠ b25) ⊞ 1 ⊡ (a21 ⊠ b24) ⊞ (-1) ⊡ (a22 ⊠ b27) ⊞ 1 ⊡ (a23 ⊠ b26) ⊞ (-1) ⊡ (a24 ⊠ b21) ⊞ (-1) ⊡ (a25 ⊠ b20) ⊞ 1 ⊡ (a26 ⊠ b23) ⊞ (-1) ⊡ (a27 ⊠ b22) ⊞ 1 ⊡ (a28 ⊠ b17) ⊞ (-1) ⊡ (a29 ⊠ b16) ⊞ 1 ⊡ (a30 ⊠ b19) ⊞ 1 ⊡ (a31 ⊠ b18)
  let r14 : R := 1 ⊡ (a0 ⊠ b14) ⊞ 1 ⊡ (a1 ⊠ b15) ⊞ 1 ⊡ (a2 ⊠ b12) ⊞ (-1) ⊡ (a3 ⊠ b13) ⊞ (-1) ⊡ (a4 ⊠ b10) ⊞ 1 ⊡ (a5 ⊠ b11) ⊞ 1 ⊡ (a6 ⊠ b8) ⊞ 1 ⊡ (a7 ⊠ b9) ⊞ 1 ⊡ (a8 ⊠ b6) ⊞ (-1) ⊡ (a9 ⊠ b7) ⊞ (-1) ⊡ (a10 ⊠ b4) ⊞ (-1) ⊡ (a11 ⊠ b5) ⊞ 1 ⊡ (a12 ⊠ b2) ⊞ 1 ⊡ (a13 ⊠ b3) ⊞ 1 ⊡ (a14 ⊠ b0) ⊞ (-1) ⊡ (a15 ⊠ b1) ⊞ 1 ⊡ (a16 ⊠ b30) ⊞ (-1) ⊡ (a17 ⊠ b31) ⊞ (-1) ⊡ (a18 ⊠ b28) ⊞ (-1) ⊡ (a19 ⊠ b29) ⊞ 1 ⊡ (a20 ⊠ b26) ⊞ 1 ⊡ (a21 ⊠ b27) ⊞ 1 ⊡ (a22 ⊠ b24) ⊞ (-1) ⊡ (a23 ⊠ b25) ⊞ (-1) ⊡ (a24 ⊠ b22) ⊞ (-1) ⊡ (a25 ⊠ b23) ⊞ (-1) ⊡ (a26 ⊠ b20) ⊞ 1 ⊡ (a27 ⊠ b21) ⊞ 1 ⊡ (a28 ⊠ b18) ⊞ (-1) ⊡ (a29 ⊠ b19) ⊞ (-1) ⊡ (a30 ⊠ b16) ⊞ (-1) ⊡ (a31 ⊠ b17)
  let r15 : R := 1 ⊡ (a0 ⊠ b15) ⊞ 1 ⊡ (a1 ⊠ b14) ⊞ (-1) ⊡ (a2 ⊠ b13) ⊞ 1 ⊡ (a3 ⊠ b12) ⊞ 1 ⊡ (a4 ⊠ b11) ⊞ (-1) ⊡ (a5 ⊠ b10) ⊞ 1 ⊡ (a6 ⊠ b9) ⊞ 1 ⊡ (a7 ⊠ b8) ⊞ (-1) ⊡ (a8 ⊠ b7) ⊞ 1 ⊡ (a9 ⊠ b6) ⊞ (-1) ⊡ (a10 ⊠ b5) ⊞ (-1) ⊡ (a11 ⊠ b4) ⊞ 1 ⊡ (a12 ⊠ b3) ⊞ 1 ⊡ (a13 ⊠ b2) ⊞ (-1) ⊡ (a14 ⊠ b1) ⊞ 1 ⊡ (a15 ⊠ b0) ⊞ (-1) ⊡ (a16 ⊠ b31) ⊞ 1 ⊡ (a17 ⊠ b30) ⊞ (-1) ⊡ (a18 ⊠ b29) ⊞ (-1) ⊡ (a19 ⊠ b28) ⊞ 1 ⊡ (a20 ⊠ b27) ⊞ 1 ⊡ (a21 ⊠ b26) ⊞ (-1) ⊡ (a22 ⊠ b25) ⊞ 1 ⊡ (a23 ⊠ b24) ⊞ (-1) ⊡ (a24 ⊠ b23) ⊞ (-1) ⊡ (a25 ⊠ b22) ⊞ 1 ⊡ (a26 ⊠ b21) ⊞ (-1) ⊡ (a27 ⊠ b20) ⊞ (-1) ⊡ (a28 ⊠ b19) ⊞ 1 ⊡ (a29 ⊠ b18) ⊞ (-1) ⊡ (a30 ⊠ b17) ⊞ (-1) ⊡ (a31 ⊠ b16)
  let r16 : R := 1 ⊡ (a0 ⊠ b16) ⊞ 1 ⊡ (a1 ⊠ b17) ⊞ 1 ⊡ (a2 ⊠ b18) ⊞ (-1) ⊡ (a3 ⊠ b19) ⊞ 1 ⊡ (a4 ⊠ b20) ⊞ (-1) ⊡ (a5 ⊠ b21) ⊞ (-1) ⊡ (a6 ⊠ b22) ⊞ (-1) ⊡ (a7 ⊠ b23) ⊞ 1 ⊡ (a8 ⊠ b24) ⊞ (-1) ⊡ (a9 ⊠ b25) ⊞ (-1) ⊡ (a10 ⊠ b26) ⊞ (-1) ⊡ (a11 ⊠ b27) ⊞ (-1) ⊡ (a12 ⊠ b28) ⊞ (-1) ⊡ (a13 ⊠ b29) ⊞ (-1) ⊡ (a14 ⊠ b30) ⊞ 1 ⊡ (a15 ⊠ b31) ⊞ 1 ⊡ (a16 ⊠ b0) ⊞ (-1) ⊡ (a17 ⊠ b1) ⊞ (-1) ⊡ (a18 ⊠ b2) ⊞ (-1) ⊡ (a19 ⊠ b3) ⊞ (-1) ⊡ (a20 ⊠ b4) ⊞ (-1) ⊡ (a21 ⊠ b5) ⊞ (-1) ⊡ (a22 ⊠ b6) ⊞ 1 ⊡ (a23 ⊠ b7) ⊞ (-1) ⊡ (a24 ⊠ b8) ⊞ (-1) ⊡ (a25 ⊠ b9) ⊞ (-1) ⊡ (a26 ⊠ b10) ⊞ 1 ⊡ (a27 ⊠ b11) ⊞ (-1) ⊡ (a28 ⊠ b12) ⊞ 1 ⊡ (a29 ⊠ b13) ⊞ 1 ⊡ (a30 ⊠ b14) ⊞ 1 ⊡ (a31 ⊠ b15)
  let r17 : R := 1 ⊡ (a0 ⊠ b17) ⊞ 1 ⊡ (a1 ⊠ b16) ⊞ (-1) ⊡ (a2 ⊠ b19) ⊞ 1 ⊡ (a3 ⊠ b18) ⊞ (-1) ⊡ (a4 ⊠ b21) ⊞ 1 ⊡ (a5 ⊠ b20) ⊞ (-1) ⊡ (a6 ⊠ b23) ⊞ (-1) ⊡ (a7 ⊠ b22) ⊞ (-1) ⊡ (a8 ⊠ b25) ⊞ 1 ⊡ (a9 ⊠ b24) ⊞ (-1) ⊡ (a10 ⊠ b27) ⊞ (-1) ⊡ (a11 ⊠ b26) ⊞ (-1) ⊡ (a12 ⊠ b29) ⊞ (-1) ⊡ (a13 ⊠ b28) ⊞ 1 ⊡ (a14 ⊠ b31) ⊞ (-1) ⊡ (a15 ⊠ b30) ⊞ (-1) ⊡ (a16 ⊠ b1) ⊞ 1 ⊡ (a17 ⊠ b0) ⊞ (-1) ⊡ (a18 ⊠ b3) ⊞ (-1) ⊡ (a19 ⊠ b2) ⊞ (-1) ⊡ (a20 ⊠ b5) ⊞ (-1) ⊡ (a21 ⊠ b4) ⊞ 1 ⊡ (a22 ⊠ b7) ⊞ (-1) ⊡ (a23 ⊠ b6) ⊞ (-1) ⊡ (a24 ⊠ b9) ⊞ (-1) ⊡ (a25 ⊠ b8) ⊞ 1 ⊡ (a26 ⊠ b11) ⊞ (-1) ⊡ (a27 ⊠ b10) ⊞ 1 ⊡ (a28 ⊠ b13) ⊞ (-1) ⊡ (a29 ⊠ b12) ⊞ 1 ⊡ (a30 ⊠ b15) ⊞ 1 ⊡ (a31 ⊠ b14)
  let r18 : R := 1 ⊡ (a0 ⊠ b18) ⊞ 1 ⊡ (a1 ⊠ b19) ⊞ 1 ⊡ (a2 ⊠ b16) ⊞ (-1) ⊡ (a3 ⊠ b17) ⊞ (-1) ⊡ (a4 ⊠ b22) ⊞ 1 ⊡ (a5 ⊠ b23) ⊞ 1 ⊡ (a6 ⊠ b20) ⊞ 1 ⊡ (a7 ⊠ b21) ⊞ (-1) ⊡ (a8 ⊠ b26) ⊞ 1 ⊡ (a9 ⊠ b27) ⊞ 1 ⊡ (a10 ⊠ b24) ⊞ 1 ⊡ (a11 ⊠ b25) ⊞ (-1) ⊡ (a12 ⊠ b30) ⊞ (-1) ⊡ (a13 ⊠ b31) ⊞ (-1) ⊡ (a14 ⊠ b28) ⊞ 1 ⊡ (a15 ⊠ b29) ⊞ (-1) ⊡ (a16 ⊠ b2) ⊞ 1 ⊡ (a17 ⊠ b3) ⊞ 1 ⊡ (a18 ⊠ b0) ⊞ 1 ⊡ (a19 ⊠ b1) ⊞ (-1) ⊡ (a20 ⊠ b6) ⊞ (-1) ⊡ (a21 ⊠ b7) ⊞ (-1) ⊡ (a22 ⊠ b4) ⊞ 1 ⊡ (a23 ⊠ b5) ⊞ (-1) ⊡ (a24 ⊠ b10) ⊞ (-1) ⊡ (a25 ⊠ b11) ⊞ (-1) ⊡ (a26 ⊠ b8) ⊞ 1 ⊡ (a27 ⊠ b9) ⊞ 1 ⊡ (a28 ⊠ b14) ⊞ (-1) ⊡ (a29 ⊠ b15) ⊞ (-1) ⊡ (a30 ⊠ b12) ⊞ (-1) ⊡ (a31 ⊠ b13)
  let r19 : R := 1 ⊡ (a0 ⊠ b19) ⊞ 1 ⊡ (a1 ⊠ b18) ⊞ (-1) ⊡ (a2 ⊠ b17) ⊞ 1 ⊡ (a3 ⊠ b16) ⊞ 1 ⊡ (a4 ⊠ b23) ⊞ (-1) ⊡ (a5 ⊠ b22) ⊞ 1 ⊡ (a6 ⊠ b21) ⊞ 1 ⊡ (a7 ⊠ b20) ⊞ 1 ⊡ (a8 ⊠ b27) ⊞ (-1) ⊡ (a9 ⊠ b26) ⊞ 1 ⊡ (a10 ⊠ b25) ⊞ 1 ⊡ (a11 ⊠ b24) ⊞ (-1) ⊡ (a12 ⊠ b31) ⊞ (-1) ⊡ (a13 ⊠ b30) ⊞ 1 ⊡ (a14 ⊠ b29) ⊞ (-1) ⊡ (a15 ⊠ b28) ⊞ 1 ⊡ (a16 ⊠ b3) ⊞ (-1) ⊡ (a17 ⊠ b2) ⊞ 1 ⊡ (a18 ⊠ b1) ⊞ 1 ⊡ (a19 ⊠ b0) ⊞ (-1) ⊡ (a20 ⊠ b7) ⊞ (-1) ⊡ (a21 ⊠ b6) ⊞ 1 ⊡ (a22 ⊠ b5) ⊞ (-1) ⊡ (a23 ⊠ b4) ⊞ (-1) ⊡ (a24 ⊠ b11) ⊞ (-1) ⊡ (a25 ⊠ b10) ⊞ 1 ⊡ (a26 ⊠ b9) ⊞ (-1) ⊡ (a27 ⊠ b8) ⊞ (-1) ⊡ (a28 ⊠ b15) ⊞ 1 ⊡ (a29 ⊠ b14) ⊞ (-1) ⊡ (a30 ⊠ b13) ⊞ (-1) ⊡ (a31 ⊠ b12)
  let r20 : R := 1 ⊡ (a0 ⊠ b20) ⊞ 1 ⊡ (a1 ⊠ b21) ⊞ 1 ⊡ (a2 ⊠ b22) ⊞ (-1) ⊡ (a3 ⊠ b23) ⊞ 1 ⊡ (a4 ⊠ b16) ⊞ (-1) ⊡ (a5 ⊠ b17) ⊞ (-1) ⊡ (a6 ⊠ b18) ⊞ (-1) ⊡ (a7 ⊠ b19) ⊞ (-1) ⊡ (a8 ⊠ b28) ⊞ 1 ⊡ (a9 ⊠ b29) ⊞ 1 ⊡ (a10 ⊠ b30) ⊞ 1 ⊡ (a11 ⊠ b31) ⊞ 1 ⊡ (a12 ⊠ b24) ⊞ 1 ⊡ (a13 ⊠ b25) ⊞ 1 ⊡ (a14 ⊠ b26) ⊞ (-1) ⊡ (a15 ⊠ b27) ⊞ (-1) ⊡ (a16 ⊠ b4) ⊞ 1 ⊡ (a17 ⊠ b5) ⊞ 1 ⊡ (a18 ⊠ b6) ⊞ 1 ⊡ (a19 ⊠ b7) ⊞ 1 ⊡ (a20 ⊠ b0) ⊞ 1 ⊡ (a21 ⊠ b1) ⊞ 1 ⊡ (a22 ⊠ b2) ⊞ (-1) ⊡ (a23 ⊠ b3) ⊞ (-1) ⊡ (a24 ⊠ b12) ⊞ (-1) ⊡ (a25 ⊠ b13) ⊞ (-1) ⊡ (a26 ⊠ b14) ⊞ 1 ⊡ (a27 ⊠ b15) ⊞ (-1) ⊡ (a28 ⊠ b8) ⊞ 1 ⊡ (a29 ⊠ b9) ⊞ 1 ⊡ (a30 ⊠ b10) ⊞ 1 ⊡ (a31 ⊠ b11)
  let r21 : R := 1 ⊡ (a0 ⊠ b21) ⊞ 1 ⊡ (a1 ⊠ b20) ⊞ (-1) ⊡ (a2 ⊠ b23) ⊞ 1 ⊡ (a3 ⊠ b22) ⊞ (-1) ⊡ (a4 ⊠ b17) ⊞ 1 ⊡ (a5 ⊠ b16) ⊞ (-1) ⊡ (a6 ⊠ b19) ⊞ (-1) ⊡ (a7 ⊠ b18) ⊞ 1 ⊡ (a8 ⊠ b29) ⊞ (-1) ⊡ (a9 ⊠ b28) ⊞ 1 ⊡ (a10 ⊠ b31) ⊞ 1 ⊡ (a11 ⊠ b30) ⊞ 1 ⊡ (a12 ⊠ b25) ⊞ 1 ⊡ (a13 ⊠ b24) ⊞ (-1) ⊡ (a14 ⊠ b27) ⊞ 1 ⊡ (a15 ⊠ b26) ⊞ 1 ⊡ (a16 ⊠ b5) ⊞ (-1) ⊡ (a17 ⊠ b4) ⊞ 1 ⊡ (a18 ⊠ b7) ⊞ 1 ⊡ (a19 ⊠ b6) ⊞ 1 ⊡ (a20 ⊠ b1) ⊞ 1 ⊡ (a21 ⊠ b0) ⊞ (-1) ⊡ (a22 ⊠ b3) ⊞ 1 ⊡ (a23 ⊠ b2) ⊞ (-1) ⊡ (a24 ⊠ b13) ⊞ (-1) ⊡ (a25 ⊠ b12) ⊞ 1 ⊡ (a26 ⊠ b15) ⊞ (-1) ⊡ (a27 ⊠ b14) ⊞ 1 ⊡ (a28 ⊠ b9) ⊞ (-1) ⊡ (a29 ⊠ b8) ⊞ 1 ⊡ (a30 ⊠ b11) ⊞ 1 ⊡ (a31 ⊠ b10)
  let r22 : R := 1 ⊡ (a0 ⊠ b22) ⊞ 1 ⊡ (a1 ⊠ b23) ⊞ 1 ⊡ (a2 ⊠ b20) ⊞ (-1) ⊡ (a3 ⊠ b21) ⊞ (-1) ⊡ (a4 ⊠ b18) ⊞ 1 ⊡ (a5 ⊠ b19) ⊞ 1 ⊡ (a6 ⊠ b16) ⊞ 1 ⊡ (a7 ⊠ b17) ⊞ 1 ⊡ (a8 ⊠ b30) ⊞ (-1) ⊡ (a9 ⊠ b31) ⊞ (-1) ⊡ (a10 ⊠ b28) ⊞ (-1) ⊡ (a11 ⊠ b29) ⊞ 1 ⊡ (a12 ⊠ b26) ⊞ 1 ⊡ (a13 ⊠ b27) ⊞ 1 ⊡ (a14 ⊠ b24) ⊞ (-1) ⊡ (a15 ⊠ b25) ⊞ 1 ⊡ (a16 ⊠ b6) ⊞ (-1) ⊡ (a17 ⊠ b7) ⊞ (-1) ⊡ (a18 ⊠ b4) ⊞ (-1) ⊡ (a19 ⊠ b5) ⊞ 1 ⊡ (a20 ⊠ b2) ⊞ 1 ⊡ (a21 ⊠ b3) ⊞ 1 ⊡ (a22 ⊠ b0) ⊞ (-1) ⊡ (a23 ⊠ b1) ⊞ (-1) ⊡ (a24 ⊠ b14) ⊞ (-1) ⊡ (a25 ⊠ b15) ⊞ (-1) ⊡ (a26 ⊠ b12) ⊞ 1 ⊡ (a27 ⊠ b13) ⊞ 1 ⊡ (a28 ⊠ b10) ⊞ (-1) ⊡ (a29 ⊠ b11) ⊞ (-1) ⊡ (a30 ⊠ b8) ⊞ (-1) ⊡ (a31 ⊠ b9)
  let r23 : R := 1 ⊡ (a0 ⊠ b23) ⊞ 1 ⊡ (a1 ⊠ b22) ⊞ (-1) ⊡ (a2 ⊠ b21) ⊞ 1 ⊡ (a3 ⊠ b20) ⊞ 1 ⊡ (a4 ⊠ b19) ⊞ (-1) ⊡ (a5 ⊠ b18) ⊞ 1 ⊡ (a6 ⊠ b17) ⊞ 1 ⊡ (a7 ⊠ b16) ⊞ (-1) ⊡ (a8 ⊠ b31) ⊞ 1 ⊡ (a9 ⊠ b30) ⊞ (-1) ⊡ (a10 ⊠ b29) ⊞ (-1) ⊡ (a11 ⊠ b28) ⊞ 1 ⊡ (a12 ⊠ b27) ⊞ 1 ⊡ (a13 ⊠ b26) ⊞ (-1) ⊡ (a14 ⊠ b25) ⊞ 1 ⊡ (a15 ⊠ b24) ⊞ (-1) ⊡ (a16 ⊠ b7) ⊞ 1 ⊡ (a17 ⊠ b6) ⊞ (-1) ⊡ (a18 ⊠ b5) ⊞ (-1) ⊡ (a19 ⊠ b4) ⊞ 1 ⊡ (a20 ⊠ b3) ⊞ 1 ⊡ (a21 ⊠ b2) ⊞ (-1) ⊡ (a22 ⊠ b1) ⊞ 1 ⊡ (a23 ⊠ b0) ⊞ (-1) ⊡ (a24 ⊠ b15) ⊞ (-1) ⊡ (a25 ⊠ b14) ⊞ 1 ⊡ (a26 ⊠ b13) ⊞ (-1) ⊡ (a27 ⊠ b12) ⊞ (-1) ⊡ (a28 ⊠ b11) ⊞ 1 ⊡ (a29 ⊠ b10) ⊞ (-1) ⊡ (a30 ⊠ b9) ⊞ (-1) ⊡ (a31 ⊠ b8)
  let r24 : R := 1 ⊡ (a0 ⊠ b24) ⊞ 1 ⊡ (a1 ⊠ b25) ⊞ 1 ⊡ (a2 ⊠ b26) ⊞ (-1) ⊡ (a3 ⊠ b27) ⊞ 1 ⊡ (a4 ⊠ b28) ⊞ (-1) ⊡ (a5 ⊠ b29) ⊞ (-1) ⊡ (a6 ⊠ b30) ⊞ (-1) ⊡ (a7 ⊠ b31) ⊞ 1 ⊡ (a8 ⊠ b16) ⊞ (-1) ⊡ (a9 ⊠ b17) ⊞ (-1) ⊡ (a10 ⊠ b18) ⊞ (-1) ⊡ (a11 ⊠ b19) ⊞ (-1) ⊡ (a12 ⊠ b20) ⊞ (-1) ⊡ (a13 ⊠ b21) ⊞ (-1) ⊡ (a14 ⊠ b22) ⊞ 1 ⊡ (a15 ⊠ b23) ⊞ (-1) ⊡ (a16 ⊠ b8) ⊞ 1 ⊡ (a17 ⊠ b9) ⊞ 1 ⊡ (a18 ⊠ b10) ⊞ 1 ⊡ (a19 ⊠ b11) ⊞ 1 ⊡ (a20 ⊠ b12) ⊞ 1 ⊡ (a21 ⊠ b13) ⊞ 1 ⊡ (a22 ⊠ b14) ⊞ (-1) ⊡ (a23 ⊠ b15) ⊞ 1 ⊡ (a24 ⊠ b0) ⊞ 1 ⊡ (a25 ⊠ b1) ⊞ 1 ⊡ (a26 ⊠ b2) ⊞ (-1) ⊡ (a27 ⊠ b3) ⊞ 1 ⊡ (a28 ⊠ b4) ⊞ (-1) ⊡ (a29 ⊠ b5) ⊞ (-1) ⊡ (a30 ⊠ b6) ⊞ (-1) ⊡ (a31 ⊠ b7)
  let r25 : R := 1 ⊡ (a0 ⊠ b25) ⊞ 1 ⊡ (a1 ⊠ b24) ⊞ (-1) ⊡ (a2 ⊠ b27) ⊞ 1 ⊡ (a3 ⊠ b26) ⊞ (-1) ⊡ (a4 ⊠ b29) ⊞ 1 ⊡ (a5 ⊠ b28) ⊞ (-1) ⊡ (a6 ⊠ b31) ⊞ (-1) ⊡ (a7 ⊠ b30) ⊞ (-1) ⊡ (a8 ⊠ b17) ⊞ 1 ⊡ (a9 ⊠ b16) ⊞ (-1) ⊡ (a10 ⊠ b19) ⊞ (-1) ⊡ (a11 ⊠ b18) ⊞ (-1) ⊡ (a12 ⊠ b21) ⊞ (-1) ⊡ (a13 ⊠ b20) ⊞ 1 ⊡ (a14 ⊠ b23) ⊞ (-1) ⊡ (a15 ⊠ b22) ⊞ 1 ⊡ (a16 ⊠ b9) ⊞ (-1) ⊡ (a17 ⊠ b8) ⊞ 1 ⊡ (a18 ⊠ b11) ⊞ 1 ⊡ (a19 ⊠ b10) ⊞ 1 ⊡ (a20 ⊠ b13) ⊞ 1 ⊡ (a21 ⊠ b12) ⊞ (-1) ⊡ (a22 ⊠ b15) ⊞ 1 ⊡ (a23 ⊠ b14) ⊞ 1 ⊡ (a24 ⊠ b1) ⊞ 1 ⊡ (a25 ⊠ b0) ⊞ (-1) ⊡ (a26 ⊠ b3) ⊞ 1 ⊡ (a27 ⊠ b2) ⊞ (-1) ⊡ (a28 ⊠ b5) ⊞ 1 ⊡ (a29 ⊠ b4) ⊞ (-1) ⊡ (a30 ⊠ b7) ⊞ (-1) ⊡ (a31 ⊠ b6)
  let r26 : R := 1 ⊡ (a0 ⊠ b26) ⊞ 1 ⊡ (a1 ⊠ b27) ⊞ 1 ⊡ (a2 ⊠ b24) ⊞ (-1) ⊡ (a3 ⊠ b25) ⊞ (-1) ⊡ (a4 ⊠ b30) ⊞ 1 ⊡ (a5 ⊠ b31) ⊞ 1 ⊡ (a6 ⊠ b28) ⊞ 1 ⊡ (a7 ⊠ b29) ⊞ (-1) ⊡ (a8 ⊠ b18) ⊞ 1 ⊡ (a9 ⊠ b19) ⊞ 1 ⊡ (a10 ⊠ b16) ⊞ 1 ⊡ (a11 ⊠ b17) ⊞ (-1) ⊡ (a12 ⊠ b22) ⊞ (-1) ⊡ (a13 ⊠ b23) ⊞ (-1) ⊡ (a14 ⊠ b20) ⊞ 1 ⊡ (a15 ⊠ b21) ⊞ 1 ⊡ (a16 ⊠ b10) ⊞ (-1) ⊡ (a17 ⊠ b11) ⊞ (-1) ⊡ (a18 ⊠ b8) ⊞ (-1) ⊡ (a19 ⊠ b9) ⊞ 1 ⊡ (a20 ⊠ b14) ⊞ 1 ⊡ (a21 ⊠ b15) ⊞ 1 ⊡ (a22 ⊠ b12) ⊞ (-1) ⊡ (a23 ⊠ b13) ⊞ 1 ⊡ (a24 ⊠ b2) ⊞ 1 ⊡ (a25 ⊠ b3) ⊞ 1 ⊡ (a26 ⊠ b0) ⊞ (-1) ⊡ (a27 ⊠ b1) ⊞ (-1) ⊡ (a28 ⊠ b6) ⊞ 1 ⊡ (a29 ⊠ b7) ⊞ 1 ⊡ (a30 ⊠ b4) ⊞ 1 ⊡ (a31 ⊠ b5)
  let r27 : R := 1 ⊡ (a0 ⊠ b27) ⊞ 1 ⊡ (a1 ⊠ b26) ⊞ (-1) ⊡ (a2 ⊠ b25) ⊞ 1 ⊡ (a3 ⊠ b24) ⊞ 1 ⊡ (a4 ⊠ b31) ⊞ (-1) ⊡ (a5 ⊠ b30) ⊞ 1 ⊡ (a6 ⊠ b29) ⊞ 1 ⊡ (a7 ⊠ b28) ⊞ 1 ⊡ (a8 ⊠ b19) ⊞ (-1) ⊡ (a9 ⊠ b18) ⊞ 1 ⊡ (a10 ⊠ b17) ⊞ 1 ⊡ (a11 ⊠ b16) ⊞ (-1) ⊡ (a12 ⊠ b23) ⊞ (-1) ⊡ (a13 ⊠ b22) ⊞ 1 ⊡ (a14 ⊠ b21) ⊞ (-1) ⊡ (a15 ⊠ b20) ⊞ (-1) ⊡ (a16 ⊠ b11) ⊞ 1 ⊡ (a17 ⊠ b10) ⊞ (-1) ⊡ (a18 ⊠ b9) ⊞ (-1) ⊡ (a19 ⊠ b8) ⊞ 1 ⊡ (a20 ⊠ b15) ⊞ 1 ⊡ (a21 ⊠ b14) ⊞ (-1) ⊡ (a22 ⊠ b13) ⊞ 1 ⊡ (a23 ⊠ b12) ⊞ 1 ⊡ (a24 ⊠ b3) ⊞ 1 ⊡ (a25 ⊠ b2) ⊞ (-1) ⊡ (a26 ⊠ b1) ⊞ 1 ⊡ (a27 ⊠ b0) ⊞ 1 ⊡ (a28 ⊠ b7) ⊞ (-1) ⊡ (a29 ⊠ b6) ⊞ 1 ⊡ (a30 ⊠ b5) ⊞ 1 ⊡ (a31 ⊠ b4)
  let r28 : R := 1 ⊡ (a0 ⊠ b28) ⊞ 1 ⊡ (a1 ⊠ b29) ⊞ 1 ⊡ (a2 ⊠ b30) ⊞ (-1) ⊡ (a3 ⊠ b31) ⊞ 1 ⊡ (a4 ⊠ b24) ⊞ (-1) ⊡ (a5 ⊠ b25) ⊞ (-1) ⊡ (a6 ⊠ b26) ⊞ (-1) ⊡ (a7 ⊠ b27) ⊞ (-1) ⊡ (a8 ⊠ b20) ⊞ 1 ⊡ (a9 ⊠ b21) ⊞ 1 ⊡ (a10 ⊠ b22) ⊞ 1 ⊡ (a11 ⊠ b23) ⊞ 1 ⊡ (a12 ⊠ b16) ⊞ 1 ⊡ (a13 ⊠ b17) ⊞ 1 ⊡ (a14 ⊠ b18) ⊞ (-1) ⊡ (a15 ⊠ b19) ⊞ 1 ⊡ (a16 ⊠ b12) ⊞ (-1) ⊡ (a17 ⊠ b13) ⊞ (-1) ⊡ (a18 ⊠ b14) ⊞ (-1) ⊡ (a19 ⊠ b15) ⊞ (-1) ⊡ (a20 ⊠ b8) ⊞ (-1) ⊡ (a21 ⊠ b9) ⊞ (-1) ⊡ (a22 ⊠ b10) ⊞ 1 ⊡ (a23 ⊠ b11) ⊞ 1 ⊡ (a24 ⊠ b4) ⊞ 1 ⊡ (a25 ⊠ b5) ⊞ 1 ⊡ (a26 ⊠ b6) ⊞ (-1) ⊡ (a27 ⊠ b7) ⊞ 1 ⊡ (a28 ⊠ b0) ⊞ (-1) ⊡ (a29 ⊠ b1) ⊞ (-1) ⊡ (a30 ⊠ b2) ⊞ (-1) ⊡ (a31 ⊠ b3)
  let r29 : R := 1 ⊡ (a0 ⊠ b29) ⊞ 1 ⊡ (a1 ⊠ b28) ⊞ (-1) ⊡ (a2 ⊠ b31) ⊞ 1 ⊡ (a3 ⊠ b30) ⊞ (-1) ⊡ (a4 ⊠ b25) ⊞ 1 ⊡ (a5 ⊠ b24) ⊞ (-1) ⊡ (a6 ⊠ b27) ⊞ (-1) ⊡ (a7 ⊠ b26) ⊞ 1 ⊡ (a8 ⊠ b21) ⊞ (-1) ⊡ (a9 ⊠ b20) ⊞ 1 ⊡ (a10 ⊠ b23) ⊞ 1 ⊡ (a11 ⊠ b22) ⊞ 1 ⊡ (a12 ⊠ b17) ⊞ 1 ⊡ (a13 ⊠ b16) ⊞ (-1) ⊡ (a14 ⊠ b19) ⊞ 1 ⊡ (a15 ⊠ b18) ⊞ (-1) ⊡ (a16 ⊠ b13) ⊞ 1 ⊡ (a17 ⊠ b12) ⊞ (-1) ⊡ (a18 ⊠ b15) ⊞ (-1) ⊡ (a19 ⊠ b14) ⊞ (-1) ⊡ (a20 ⊠ b9) ⊞ (-1) ⊡ (a21 ⊠ b8) ⊞ 1 ⊡ (a22 ⊠ b11) ⊞ (-1) ⊡ (a23 ⊠ b10) ⊞ 1 ⊡ (a24 ⊠ b5) ⊞ 1 ⊡ (a25 ⊠ b4) ⊞ (-1) ⊡ (a26 ⊠ b7) ⊞ 1 ⊡ (a27 ⊠ b6) ⊞ (-1) ⊡ (a28 ⊠ b1) ⊞ 1 ⊡ (a29 ⊠ b0) ⊞ (-1) ⊡ (a30 ⊠ b3) ⊞ (-1) ⊡ (a31 ⊠ b2)
  let r30 : R := 1 ⊡ (a0 ⊠ b30) ⊞ 1 ⊡ (a1 ⊠ b31) ⊞ 1 ⊡ (a2 ⊠ b28) ⊞ (-1) ⊡ (a3 ⊠ b29) ⊞ (-1) ⊡ (a4 ⊠ b26) ⊞ 1 ⊡ (a5 ⊠ b27) ⊞ 1 ⊡ (a6 ⊠ b24) ⊞ 1 ⊡ (a7 ⊠ b25) ⊞ 1 ⊡ (a8 ⊠ b22) ⊞ (-1) ⊡ (a9 ⊠ b23) ⊞ (-1) ⊡ (a10 ⊠ b20) ⊞ (-1) ⊡ (a11 ⊠ b21) ⊞ 1 ⊡ (a12 ⊠ b18) ⊞ 1 ⊡ (a13 ⊠ b19) ⊞ 1 ⊡ (a14 ⊠ b16) ⊞ (-1) ⊡ (a15 ⊠ b17) ⊞ (-1) ⊡ (a16 ⊠ b14) ⊞ 1 ⊡ (a17 ⊠ b15) ⊞ 1 ⊡ (a18 ⊠ b12) ⊞ 1 ⊡ (a19 ⊠ b13) ⊞ (-1) ⊡ (a20 ⊠ b10) ⊞ (-1) ⊡ (a21 ⊠ b11) ⊞ (-1) ⊡ (a22 ⊠ b8) ⊞ 1 ⊡ (a23 ⊠ b9) ⊞ 1 ⊡ (a24 ⊠ b6) ⊞ 1 ⊡ (a25 ⊠ b7) ⊞ 1 ⊡ (a26 ⊠ b4) ⊞ (-1) ⊡ (a27 ⊠ b5) ⊞ (-1) ⊡ (a28 ⊠ b2) ⊞ 1 ⊡ (a29 ⊠ b3) ⊞ 1 ⊡ (a30 ⊠ b0) ⊞ 1 ⊡ (a31 ⊠ b1)
  let r31 : R := 1 ⊡ (a0 ⊠ b31) ⊞ 1 ⊡ (a1 ⊠ b30) ⊞ (-1) ⊡ (a2 ⊠ b29) ⊞ 1 ⊡ (a3 ⊠ b28) ⊞ 1 ⊡ (a4 ⊠ b27) ⊞ (-1) ⊡ (a5 ⊠ b26) ⊞ 1 ⊡ (a6 ⊠ b25) ⊞ 1 ⊡ (a7 ⊠ b24) ⊞ (-1) ⊡ (a8 ⊠ b23) ⊞ 1 ⊡ (a9 ⊠ b22) ⊞ (-1) ⊡ (a10 ⊠ b21) ⊞ (-1) ⊡ (a11 ⊠ b20) ⊞ 1 ⊡ (a12 ⊠ b19) ⊞ 1 ⊡ (a13 ⊠ b18) ⊞ (-1) ⊡ (a14 ⊠ b17) ⊞ 1 ⊡ (a15 ⊠ b16) ⊞ 1 ⊡ (a16 ⊠ b15) ⊞ (-1) ⊡ (a17 ⊠ b14) ⊞ 1 ⊡ (a18 ⊠ b13) ⊞ 1 ⊡ (a19 ⊠ b12) ⊞ (-1) ⊡ (a20 ⊠ b11) ⊞ (-1) ⊡ (a21 ⊠ b10) ⊞ 1 ⊡ (a22 ⊠ b9) ⊞ (-1) ⊡ (a23 ⊠ b8) ⊞ 1 ⊡ (a24 ⊠ b7) ⊞ 1 ⊡ (a25 ⊠ b6) ⊞ (-1) ⊡ (a26 ⊠ b5) ⊞ 1 ⊡ (a27 ⊠ b4) ⊞ 1 ⊡ (a28 ⊠ b3) ⊞ (-1) ⊡ (a29 ⊠ b2) ⊞ 1 ⊡ (a30 ⊠ b1) ⊞ 1 ⊡ (a31 ⊠ b0)
  ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩

def fastMul {R : Type u} [NCRing R] (p : InA R) (q : InB R) : OutC R :=
  let a0 := p.a0; let a1 := p.a1; let a2 := p.a2; let a3 := p.a3; let a4 := p.a4; let a5 := p.a5; let a6 := p.a6; let a7 := p.a7; let a8 := p.a8; let a9 := p.a9; let a10 := p.a10; let a11 := p.a11; let a12 := p.a12; let a13 := p.a13; let a14 := p.a14; let a15 := p.a15; let a16 := p.a16; let a17 := p.a17; let a18 := p.a18; let a19 := p.a19; let a20 := p.a20; let a21 := p.a21; let a22 := p.a22; let a23 := p.a23; let a24 := p.a24; let a25 := p.a25; let a26 := p.a26; let a27 := p.a27; let a28 := p.a28; let a29 := p.a29; let a30 := p.a30; let a31 := p.a31
  let b0 := q.b0; let b1 := q.b1; let b2 := q.b2; let b3 := q.b3; let b4 := q.b4; let b5 := q.b5; let b6 := q.b6; let b7 := q.b7; let b8 := q.b8; let b9 := q.b9; let b10 := q.b10; let b11 := q.b11; let b12 := q.b12; let b13 := q.b13; let b14 := q.b14; let b15 := q.b15; let b16 := q.b16; let b17 := q.b17; let b18 := q.b18; let b19 := q.b19; let b20 := q.b20; let b21 := q.b21; let b22 := q.b22; let b23 := q.b23; let b24 := q.b24; let b25 := q.b25; let b26 := q.b26; let b27 := q.b27; let b28 := q.b28; let b29 := q.b29; let b30 := q.b30; let b31 := q.b31
  let m0 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ 1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b12 ⊞ (-1) ⊡ b15 ⊞ 1 ⊡ b16 ⊞ (-1) ⊡ b19 ⊞ 1 ⊡ b28 ⊞ (-1) ⊡ b31)
  let m1 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a1 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a11 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25) ⊠ ((-1) ⊡ b1 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b13 ⊞ (-1) ⊡ b15 ⊞ 1 ⊡ b16 ⊞ (-1) ⊡ b18 ⊞ 1 ⊡ b28 ⊞ (-1) ⊡ b30)
  let m2 : R := ((-1) ⊡ a3 ⊞ 1 ⊡ a9 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a26) ⊠ ((-1) ⊡ b0 ⊞ 1 ⊡ b1 ⊞ 1 ⊡ b2 ⊞ 1 ⊡ b3 ⊞ (-1) ⊡ b12 ⊞ 1 ⊡ b13 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b16 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b28 ⊞ (-1) ⊡ b29 ⊞ 1 ⊡ b30 ⊞ (-1) ⊡ b31)
  let m3 : R := (1 ⊡ a1 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a16 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a26) ⊠ ((-1) ⊡ b3 ⊞ (-1) ⊡ b15 ⊞ 1 ⊡ b16 ⊞ 1 ⊡ b28)
  let m4 : R := ((-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a16 ⊞ 1 ⊡ a17 ⊞ 1 ⊡ a26 ⊞ (-1) ⊡ a27) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b2 ⊞ 1 ⊡ b12 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b19 ⊞ 1 ⊡ b29 ⊞ 1 ⊡ b31)
  let m5 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ 1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27) ⊠ (1 ⊡ b1 ⊞ 1 ⊡ b2 ⊞ 1 ⊡ b13 ⊞ 1 ⊡ b14 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b18 ⊞ (-1) ⊡ b29 ⊞ 1 ⊡ b30)
  let m6 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a19 ⊞ 1 ⊡ a25) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ 1 ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b12 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b14 ⊞ (-1) ⊡ b15 ⊞ 1 ⊡ b16 ⊞ (-1) ⊡ b17 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ 1 ⊡ b28 ⊞ (-1) ⊡ b29 ⊞ (-1) ⊡ b30 ⊞ (-1) ⊡ b31)
  let m7 : R := (1 ⊡ a0 ⊞ 1 ⊡ a2 ⊞ (-1) ⊡ a8 ⊞ (-1) ⊡ a10 ⊞ (-1) ⊡ a17 ⊞ 1 ⊡ a19 ⊞ (-1) ⊡ a25 ⊞ 1 ⊡ a27) ⊠ ((-1) ⊡ b2 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b29)
  let m8 : R := (1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a4 ⊞ 1 ⊡ a5 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a21 ⊞ 1 ⊡ a26 ⊞ (-1) ⊡ a27 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29) ⊠ ((-1) ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b12 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b21 ⊞ (-1) ⊡ b26 ⊞ (-1) ⊡ b28)
  let m9 : R := ((-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19 ⊞ (-1) ⊡ a20 ⊞ 1 ⊡ a21) ⊠ ((-1) ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ 1 ⊡ b11 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b20 ⊞ (-1) ⊡ b26 ⊞ (-1) ⊡ b28)
  let m10 : R := ((-1) ⊡ a3 ⊞ 1 ⊡ a5 ⊞ 1 ⊡ a26 ⊞ (-1) ⊡ a28) ⊠ (1 ⊡ b2 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b4 ⊞ 1 ⊡ b5 ⊞ 1 ⊡ b10 ⊞ (-1) ⊡ b11 ⊞ 1 ⊡ b12 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ 1 ⊡ b20 ⊞ (-1) ⊡ b21 ⊞ 1 ⊡ b26 ⊞ 1 ⊡ b27 ⊞ 1 ⊡ b28 ⊞ 1 ⊡ b29)
  let m11 : R := (1 ⊡ a3 ⊞ (-1) ⊡ a5 ⊞ 1 ⊡ a11 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a20 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a28) ⊠ ((-1) ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b26 ⊞ (-1) ⊡ b28)
  let m12 : R := ((-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29) ⊠ ((-1) ⊡ b2 ⊞ (-1) ⊡ b4 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b12 ⊞ 1 ⊡ b19 ⊞ 1 ⊡ b21 ⊞ (-1) ⊡ b27 ⊞ (-1) ⊡ b29)
  let m13 : R := (1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a4 ⊞ 1 ⊡ a5 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a21 ⊞ 1 ⊡ a26 ⊞ (-1) ⊡ a27 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29) ⊠ (1 ⊡ b2 ⊞ 1 ⊡ b4 ⊞ (-1) ⊡ b11 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b18 ⊞ 1 ⊡ b20 ⊞ 1 ⊡ b27 ⊞ 1 ⊡ b29)
  let m14 : R := ((-1) ⊡ a10 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a19 ⊞ 1 ⊡ a21) ⊠ (1 ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b4 ⊞ (-1) ⊡ b5 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b11 ⊞ 1 ⊡ b12 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b20 ⊞ (-1) ⊡ b21 ⊞ (-1) ⊡ b26 ⊞ 1 ⊡ b27 ⊞ (-1) ⊡ b28 ⊞ 1 ⊡ b29)
  let m15 : R := (1 ⊡ a2 ⊞ (-1) ⊡ a4 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a19 ⊞ (-1) ⊡ a21 ⊞ (-1) ⊡ a27 ⊞ 1 ⊡ a29) ⊠ ((-1) ⊡ b2 ⊞ (-1) ⊡ b4 ⊞ (-1) ⊡ b27 ⊞ (-1) ⊡ b29)
  let m16 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ 1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a4 ⊞ 1 ⊡ a5 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a21 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b12 ⊞ (-1) ⊡ b15 ⊞ 1 ⊡ b28 ⊞ (-1) ⊡ b31)
  let m17 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a1 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19 ⊞ (-1) ⊡ a20 ⊞ 1 ⊡ a21 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25 ⊞ 1 ⊡ a30 ⊞ (-1) ⊡ a31) ⊠ ((-1) ⊡ b13 ⊞ (-1) ⊡ b15 ⊞ 1 ⊡ b28 ⊞ (-1) ⊡ b30)
  let m18 : R := ((-1) ⊡ a3 ⊞ 1 ⊡ a5 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a22 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a28) ⊠ ((-1) ⊡ b12 ⊞ 1 ⊡ b13 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b28 ⊞ (-1) ⊡ b29 ⊞ 1 ⊡ b30 ⊞ (-1) ⊡ b31)
  let m19 : R := (1 ⊡ a1 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a7 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a11 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a20 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a26 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a30) ⊠ ((-1) ⊡ b15 ⊞ 1 ⊡ b28)
  let m20 : R := ((-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a14 ⊞ 1 ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ 1 ⊡ a17 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a23 ⊞ 1 ⊡ a26 ⊞ (-1) ⊡ a27 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29) ⊠ (1 ⊡ b12 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b29 ⊞ 1 ⊡ b31)
  let m21 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ 1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a4 ⊞ 1 ⊡ a5 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a21 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ (1 ⊡ b13 ⊞ 1 ⊡ b14 ⊞ (-1) ⊡ b29 ⊞ 1 ⊡ b30)
  let m22 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a6 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a12 ⊞ (-1) ⊡ a19 ⊞ 1 ⊡ a21 ⊞ 1 ⊡ a25 ⊞ (-1) ⊡ a31) ⊠ ((-1) ⊡ b12 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b14 ⊞ (-1) ⊡ b15 ⊞ 1 ⊡ b28 ⊞ (-1) ⊡ b29 ⊞ (-1) ⊡ b30 ⊞ (-1) ⊡ b31)
  let m23 : R := (1 ⊡ a0 ⊞ 1 ⊡ a2 ⊞ (-1) ⊡ a4 ⊞ (-1) ⊡ a6 ⊞ (-1) ⊡ a8 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a12 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a17 ⊞ 1 ⊡ a19 ⊞ (-1) ⊡ a21 ⊞ 1 ⊡ a23 ⊞ (-1) ⊡ a25 ⊞ 1 ⊡ a27 ⊞ (-1) ⊡ a29 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b14 ⊞ 1 ⊡ b29)
  let m24 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b6 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b16 ⊞ 1 ⊡ b22 ⊞ (-1) ⊡ b25 ⊞ 1 ⊡ b31)
  let m25 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a1 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25) ⊠ (1 ⊡ b1 ⊞ (-1) ⊡ b7 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b16 ⊞ 1 ⊡ b22 ⊞ (-1) ⊡ b24 ⊞ 1 ⊡ b30)
  let m26 : R := (1 ⊡ a9 ⊞ 1 ⊡ a16) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ (-1) ⊡ b6 ⊞ 1 ⊡ b7 ⊞ 1 ⊡ b8 ⊞ 1 ⊡ b9 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b15 ⊞ 1 ⊡ b16 ⊞ 1 ⊡ b17 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b24 ⊞ (-1) ⊡ b25 ⊞ (-1) ⊡ b30 ⊞ 1 ⊡ b31)
  let m27 : R := (1 ⊡ a1 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a16 ⊞ (-1) ⊡ a24) ⊠ ((-1) ⊡ b9 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b16 ⊞ 1 ⊡ b22)
  let m28 : R := (1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a16 ⊞ 1 ⊡ a17) ⊠ ((-1) ⊡ b0 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b8 ⊞ 1 ⊡ b14 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b25 ⊞ (-1) ⊡ b31)
  let m29 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25) ⊠ ((-1) ⊡ b1 ⊞ 1 ⊡ b7 ⊞ 1 ⊡ b8 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b17 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b24 ⊞ (-1) ⊡ b30)
  let m30 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a25) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b1 ⊞ (-1) ⊡ b6 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b16 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b22 ⊞ (-1) ⊡ b23 ⊞ (-1) ⊡ b24 ⊞ (-1) ⊡ b25 ⊞ 1 ⊡ b30 ⊞ 1 ⊡ b31)
  let m31 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a8 ⊞ (-1) ⊡ a17 ⊞ (-1) ⊡ a25) ⊠ ((-1) ⊡ b8 ⊞ 1 ⊡ b14 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b23)
  let m32 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ (-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b16 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b25 ⊞ 1 ⊡ b26)
  let m33 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a1 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ 1 ⊡ a30 ⊞ (-1) ⊡ a31) ⊠ (1 ⊡ b1 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b11 ⊞ (-1) ⊡ b16 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b24 ⊞ 1 ⊡ b26)
  let m34 : R := (1 ⊡ a3 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a28) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ 1 ⊡ b2 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b8 ⊞ 1 ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ 1 ⊡ b11 ⊞ 1 ⊡ b16 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ 1 ⊡ b24 ⊞ (-1) ⊡ b25 ⊞ (-1) ⊡ b26 ⊞ (-1) ⊡ b27)
  let m35 : R := (1 ⊡ a1 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a28 ⊞ 1 ⊡ a30) ⊠ ((-1) ⊡ b3 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b16 ⊞ 1 ⊡ b26)
  let m36 : R := (1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a14 ⊞ 1 ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ 1 ⊡ a17 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b2 ⊞ (-1) ⊡ b8 ⊞ 1 ⊡ b10 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b19 ⊞ 1 ⊡ b25 ⊞ 1 ⊡ b27)
  let m37 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ (-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b1 ⊞ 1 ⊡ b2 ⊞ 1 ⊡ b8 ⊞ 1 ⊡ b11 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b18 ⊞ 1 ⊡ b24 ⊞ (-1) ⊡ b27)
  let m38 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a12 ⊞ 1 ⊡ a19 ⊞ (-1) ⊡ a31) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b1 ⊞ 1 ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b11 ⊞ (-1) ⊡ b16 ⊞ 1 ⊡ b17 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b24 ⊞ (-1) ⊡ b25 ⊞ 1 ⊡ b26 ⊞ (-1) ⊡ b27)
  let m39 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a2 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a17 ⊞ (-1) ⊡ a19 ⊞ 1 ⊡ a29 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b2 ⊞ (-1) ⊡ b8 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b27)
  let m40 : R := ((-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29) ⊠ (1 ⊡ b6 ⊞ 1 ⊡ b12 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b28)
  let m41 : R := (1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a13) ⊠ (1 ⊡ b7 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b28)
  let m42 : R := ((-1) ⊡ a22 ⊞ 1 ⊡ a28) ⊠ (1 ⊡ b6 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b12 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b22 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b28 ⊞ 1 ⊡ b29)
  let m43 : R := ((-1) ⊡ a7 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a28) ⊠ ((-1) ⊡ b22 ⊞ (-1) ⊡ b28)
  let m44 : R := (1 ⊡ a22 ⊞ (-1) ⊡ a23 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29) ⊠ ((-1) ⊡ b6 ⊞ (-1) ⊡ b12 ⊞ (-1) ⊡ b23 ⊞ (-1) ⊡ b29)
  let m45 : R := ((-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29) ⊠ ((-1) ⊡ b7 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b29)
  let m46 : R := (1 ⊡ a6 ⊞ (-1) ⊡ a12) ⊠ (1 ⊡ b6 ⊞ 1 ⊡ b7 ⊞ 1 ⊡ b12 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b22 ⊞ 1 ⊡ b23 ⊞ (-1) ⊡ b28 ⊞ 1 ⊡ b29)
  let m47 : R := ((-1) ⊡ a6 ⊞ 1 ⊡ a12 ⊞ 1 ⊡ a23 ⊞ (-1) ⊡ a29) ⊠ ((-1) ⊡ b23 ⊞ (-1) ⊡ b29)
  let m48 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ (-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a4 ⊞ 1 ⊡ a5 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a21 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a23 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ (1 ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b25 ⊞ (-1) ⊡ b26)
  let m49 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a1 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a11 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ (-1) ⊡ a20 ⊞ 1 ⊡ a21 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25 ⊞ 1 ⊡ a30 ⊞ (-1) ⊡ a31) ⊠ (1 ⊡ b9 ⊞ 1 ⊡ b11 ⊞ 1 ⊡ b24 ⊞ (-1) ⊡ b26)
  let m50 : R := (1 ⊡ a3 ⊞ 1 ⊡ a5 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a16 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a26 ⊞ (-1) ⊡ a28) ⊠ ((-1) ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b10 ⊞ (-1) ⊡ b11 ⊞ (-1) ⊡ b24 ⊞ 1 ⊡ b25 ⊞ 1 ⊡ b26 ⊞ 1 ⊡ b27)
  let m51 : R := (1 ⊡ a1 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a5 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ (-1) ⊡ a18 ⊞ (-1) ⊡ a20 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a24 ⊞ 1 ⊡ a26 ⊞ 1 ⊡ a28 ⊞ 1 ⊡ a30) ⊠ (1 ⊡ b9 ⊞ (-1) ⊡ b26)
  let m52 : R := (1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ 1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a14 ⊞ 1 ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ 1 ⊡ a17 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23 ⊞ 1 ⊡ a26 ⊞ (-1) ⊡ a27 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29) ⊠ (1 ⊡ b8 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b25 ⊞ (-1) ⊡ b27)
  let m53 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ (-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a4 ⊞ 1 ⊡ a5 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a21 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a23 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b8 ⊞ (-1) ⊡ b11 ⊞ (-1) ⊡ b24 ⊞ 1 ⊡ b27)
  let m54 : R := ((-1) ⊡ a0 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a10 ⊞ 1 ⊡ a12 ⊞ 1 ⊡ a19 ⊞ 1 ⊡ a21 ⊞ (-1) ⊡ a25 ⊞ (-1) ⊡ a31) ⊠ ((-1) ⊡ b8 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b11 ⊞ 1 ⊡ b24 ⊞ 1 ⊡ b25 ⊞ (-1) ⊡ b26 ⊞ 1 ⊡ b27)
  let m55 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a2 ⊞ (-1) ⊡ a4 ⊞ 1 ⊡ a6 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a10 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a17 ⊞ (-1) ⊡ a19 ⊞ (-1) ⊡ a21 ⊞ (-1) ⊡ a23 ⊞ 1 ⊡ a25 ⊞ 1 ⊡ a27 ⊞ 1 ⊡ a29 ⊞ 1 ⊡ a31) ⊠ (1 ⊡ b8 ⊞ (-1) ⊡ b27)
  let m56 : R := (1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ (-1) ⊡ a20 ⊞ 1 ⊡ a21 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a23 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27) ⊠ ((-1) ⊡ b5 ⊞ 1 ⊡ b6 ⊞ 1 ⊡ b12 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b21 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b28 ⊞ 1 ⊡ b31)
  let m57 : R := ((-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a11 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a21 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25) ⊠ ((-1) ⊡ b5 ⊞ 1 ⊡ b7 ⊞ 1 ⊡ b13 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b20 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b28 ⊞ 1 ⊡ b30)
  let m58 : R := ((-1) ⊡ a5 ⊞ 1 ⊡ a9 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a26) ⊠ (1 ⊡ b4 ⊞ 1 ⊡ b5 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b12 ⊞ (-1) ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b15 ⊞ 1 ⊡ b20 ⊞ (-1) ⊡ b21 ⊞ 1 ⊡ b22 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b28 ⊞ 1 ⊡ b29 ⊞ (-1) ⊡ b30 ⊞ 1 ⊡ b31)
  let m59 : R := (1 ⊡ a5 ⊞ 1 ⊡ a7 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a11 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a22 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a26) ⊠ ((-1) ⊡ b5 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b28)
  let m60 : R := ((-1) ⊡ a4 ⊞ 1 ⊡ a5 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23 ⊞ 1 ⊡ a26 ⊞ (-1) ⊡ a27) ⊠ ((-1) ⊡ b4 ⊞ (-1) ⊡ b6 ⊞ (-1) ⊡ b12 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b21 ⊞ (-1) ⊡ b23 ⊞ (-1) ⊡ b29 ⊞ (-1) ⊡ b31)
  let m61 : R := (1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ (-1) ⊡ a20 ⊞ 1 ⊡ a21 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a23 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27) ⊠ (1 ⊡ b4 ⊞ (-1) ⊡ b7 ⊞ (-1) ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b20 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b29 ⊞ (-1) ⊡ b30)
  let m62 : R := ((-1) ⊡ a6 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a21 ⊞ 1 ⊡ a25) ⊠ (1 ⊡ b4 ⊞ (-1) ⊡ b5 ⊞ 1 ⊡ b6 ⊞ 1 ⊡ b7 ⊞ 1 ⊡ b12 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b20 ⊞ (-1) ⊡ b21 ⊞ (-1) ⊡ b22 ⊞ 1 ⊡ b23 ⊞ (-1) ⊡ b28 ⊞ 1 ⊡ b29 ⊞ 1 ⊡ b30 ⊞ 1 ⊡ b31)
  let m63 : R := (1 ⊡ a4 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a8 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a21 ⊞ (-1) ⊡ a23 ⊞ (-1) ⊡ a25 ⊞ 1 ⊡ a27) ⊠ ((-1) ⊡ b4 ⊞ 1 ⊡ b14 ⊞ (-1) ⊡ b23 ⊞ (-1) ⊡ b29)
  let m64 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a1 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ 1 ⊡ a17 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b0 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b16 ⊞ 1 ⊡ b25)
  let m65 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25 ⊞ 1 ⊡ a30 ⊞ (-1) ⊡ a31) ⊠ ((-1) ⊡ b1 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b16 ⊞ 1 ⊡ b24)
  let m66 : R := ((-1) ⊡ a9 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ (-1) ⊡ a22) ⊠ ((-1) ⊡ b0 ⊞ 1 ⊡ b1 ⊞ (-1) ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b16 ⊞ (-1) ⊡ b17 ⊞ (-1) ⊡ b24 ⊞ 1 ⊡ b25)
  let m67 : R := ((-1) ⊡ a1 ⊞ (-1) ⊡ a7 ⊞ 1 ⊡ a9 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ 1 ⊡ a22 ⊞ 1 ⊡ a24 ⊞ 1 ⊡ a30) ⊠ (1 ⊡ b9 ⊞ 1 ⊡ b16)
  let m68 : R := ((-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a14 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a23) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b8 ⊞ 1 ⊡ b17 ⊞ (-1) ⊡ b25)
  let m69 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a1 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ 1 ⊡ a17 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ (1 ⊡ b1 ⊞ (-1) ⊡ b8 ⊞ (-1) ⊡ b17 ⊞ (-1) ⊡ b24)
  let m70 : R := (1 ⊡ a0 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a25 ⊞ (-1) ⊡ a31) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ (-1) ⊡ b8 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b16 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b24 ⊞ 1 ⊡ b25)
  let m71 : R := ((-1) ⊡ a0 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a8 ⊞ 1 ⊡ a14 ⊞ 1 ⊡ a17 ⊞ 1 ⊡ a23 ⊞ 1 ⊡ a25 ⊞ 1 ⊡ a31) ⊠ (1 ⊡ b8 ⊞ 1 ⊡ b17)
  let m72 : R := ((-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b12 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b16 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b21 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b25 ⊞ (-1) ⊡ b26 ⊞ (-1) ⊡ b28 ⊞ 1 ⊡ b31)
  let m73 : R := (1 ⊡ a10 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25) ⊠ ((-1) ⊡ b1 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ 1 ⊡ b7 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b11 ⊞ 1 ⊡ b13 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b16 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b20 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b24 ⊞ (-1) ⊡ b26 ⊞ (-1) ⊡ b28 ⊞ 1 ⊡ b30)
  let m74 : R := (1 ⊡ a9 ⊞ (-1) ⊡ a26) ⊠ ((-1) ⊡ b0 ⊞ 1 ⊡ b1 ⊞ 1 ⊡ b2 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b4 ⊞ 1 ⊡ b5 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b8 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b10 ⊞ (-1) ⊡ b11 ⊞ 1 ⊡ b12 ⊞ (-1) ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b15 ⊞ (-1) ⊡ b16 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ 1 ⊡ b20 ⊞ (-1) ⊡ b21 ⊞ 1 ⊡ b22 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b24 ⊞ (-1) ⊡ b25 ⊞ 1 ⊡ b26 ⊞ 1 ⊡ b27 ⊞ 1 ⊡ b28 ⊞ 1 ⊡ b29 ⊞ (-1) ⊡ b30 ⊞ 1 ⊡ b31)
  let m75 : R := ((-1) ⊡ a9 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a26) ⊠ ((-1) ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b16 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b26 ⊞ (-1) ⊡ b28)
  let m76 : R := (1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ 1 ⊡ a26 ⊞ (-1) ⊡ a27) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b2 ⊞ (-1) ⊡ b4 ⊞ (-1) ⊡ b6 ⊞ (-1) ⊡ b8 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b12 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b19 ⊞ 1 ⊡ b21 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b25 ⊞ (-1) ⊡ b27 ⊞ (-1) ⊡ b29 ⊞ (-1) ⊡ b31)
  let m77 : R := ((-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27) ⊠ (1 ⊡ b1 ⊞ 1 ⊡ b2 ⊞ 1 ⊡ b4 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b8 ⊞ (-1) ⊡ b11 ⊞ (-1) ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b18 ⊞ 1 ⊡ b20 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b24 ⊞ 1 ⊡ b27 ⊞ 1 ⊡ b29 ⊞ (-1) ⊡ b30)
  let m78 : R := (1 ⊡ a10 ⊞ 1 ⊡ a25) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ 1 ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b4 ⊞ (-1) ⊡ b5 ⊞ 1 ⊡ b6 ⊞ 1 ⊡ b7 ⊞ 1 ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b11 ⊞ 1 ⊡ b12 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b16 ⊞ (-1) ⊡ b17 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b20 ⊞ (-1) ⊡ b21 ⊞ (-1) ⊡ b22 ⊞ 1 ⊡ b23 ⊞ (-1) ⊡ b24 ⊞ (-1) ⊡ b25 ⊞ (-1) ⊡ b26 ⊞ 1 ⊡ b27 ⊞ (-1) ⊡ b28 ⊞ 1 ⊡ b29 ⊞ 1 ⊡ b30 ⊞ 1 ⊡ b31)
  let m79 : R := ((-1) ⊡ a8 ⊞ (-1) ⊡ a10 ⊞ (-1) ⊡ a25 ⊞ 1 ⊡ a27) ⊠ ((-1) ⊡ b2 ⊞ (-1) ⊡ b4 ⊞ (-1) ⊡ b8 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b17 ⊞ (-1) ⊡ b23 ⊞ (-1) ⊡ b27 ⊞ (-1) ⊡ b29)
  let m80 : R := (1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ (-1) ⊡ a14 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a23 ⊞ 1 ⊡ a30 ⊞ (-1) ⊡ a31) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b6 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b16 ⊞ 1 ⊡ b22 ⊞ 1 ⊡ b25 ⊞ 1 ⊡ b31)
  let m81 : R := ((-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b1 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b16 ⊞ 1 ⊡ b22 ⊞ 1 ⊡ b24 ⊞ 1 ⊡ b30)
  let m82 : R := (1 ⊡ a15 ⊞ 1 ⊡ a22) ⊠ ((-1) ⊡ b0 ⊞ 1 ⊡ b1 ⊞ (-1) ⊡ b6 ⊞ 1 ⊡ b7 ⊞ (-1) ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b15 ⊞ (-1) ⊡ b16 ⊞ (-1) ⊡ b17 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b23 ⊞ (-1) ⊡ b24 ⊞ 1 ⊡ b25 ⊞ (-1) ⊡ b30 ⊞ 1 ⊡ b31)
  let m83 : R := (1 ⊡ a7 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a22 ⊞ (-1) ⊡ a30) ⊠ (1 ⊡ b9 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b16 ⊞ 1 ⊡ b22)
  let m84 : R := (1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b6 ⊞ 1 ⊡ b8 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b23 ⊞ (-1) ⊡ b25 ⊞ (-1) ⊡ b31)
  let m85 : R := (1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ (-1) ⊡ a14 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a23 ⊞ 1 ⊡ a30 ⊞ (-1) ⊡ a31) ⊠ (1 ⊡ b1 ⊞ 1 ⊡ b7 ⊞ (-1) ⊡ b8 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b17 ⊞ (-1) ⊡ b23 ⊞ (-1) ⊡ b24 ⊞ (-1) ⊡ b30)
  let m86 : R := ((-1) ⊡ a6 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ (-1) ⊡ b6 ⊞ (-1) ⊡ b7 ⊞ (-1) ⊡ b8 ⊞ 1 ⊡ b9 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b16 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b22 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b24 ⊞ 1 ⊡ b25 ⊞ 1 ⊡ b30 ⊞ 1 ⊡ b31)
  let m87 : R := (1 ⊡ a6 ⊞ (-1) ⊡ a14 ⊞ (-1) ⊡ a23 ⊞ (-1) ⊡ a31) ⊠ (1 ⊡ b8 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b23)
  let m88 : R := (1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ (-1) ⊡ a20 ⊞ 1 ⊡ a21 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29) ⊠ (1 ⊡ b5 ⊞ (-1) ⊡ b12 ⊞ 1 ⊡ b21 ⊞ 1 ⊡ b28)
  let m89 : R := ((-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a21) ⊠ (1 ⊡ b5 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b20 ⊞ 1 ⊡ b28)
  let m90 : R := ((-1) ⊡ a5 ⊞ 1 ⊡ a28) ⊠ ((-1) ⊡ b4 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b12 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b20 ⊞ 1 ⊡ b21 ⊞ (-1) ⊡ b28 ⊞ (-1) ⊡ b29)
  let m91 : R := (1 ⊡ a5 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a28) ⊠ (1 ⊡ b5 ⊞ 1 ⊡ b28)
  let m92 : R := ((-1) ⊡ a4 ⊞ 1 ⊡ a5 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29) ⊠ (1 ⊡ b4 ⊞ 1 ⊡ b12 ⊞ (-1) ⊡ b21 ⊞ 1 ⊡ b29)
  let m93 : R := (1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ (-1) ⊡ a20 ⊞ 1 ⊡ a21 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29) ⊠ ((-1) ⊡ b4 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b20 ⊞ (-1) ⊡ b29)
  let m94 : R := ((-1) ⊡ a12 ⊞ (-1) ⊡ a21) ⊠ ((-1) ⊡ b4 ⊞ 1 ⊡ b5 ⊞ (-1) ⊡ b12 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b20 ⊞ 1 ⊡ b21 ⊞ 1 ⊡ b28 ⊞ (-1) ⊡ b29)
  let m95 : R := (1 ⊡ a4 ⊞ 1 ⊡ a12 ⊞ 1 ⊡ a21 ⊞ (-1) ⊡ a29) ⊠ (1 ⊡ b4 ⊞ 1 ⊡ b29)
  let m96 : R := ((-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25) ⊠ ((-1) ⊡ b3 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b25)
  let m97 : R := ((-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25) ⊠ ((-1) ⊡ b3 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b24)
  let m98 : R := (1 ⊡ a3 ⊞ (-1) ⊡ a9) ⊠ (1 ⊡ b2 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b8 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ 1 ⊡ b24 ⊞ (-1) ⊡ b25)
  let m99 : R := ((-1) ⊡ a3 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a24) ⊠ ((-1) ⊡ b3 ⊞ (-1) ⊡ b9)
  let m100 : R := (1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9) ⊠ ((-1) ⊡ b2 ⊞ (-1) ⊡ b8 ⊞ 1 ⊡ b19 ⊞ 1 ⊡ b25)
  let m101 : R := ((-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25) ⊠ (1 ⊡ b2 ⊞ 1 ⊡ b8 ⊞ 1 ⊡ b18 ⊞ 1 ⊡ b24)
  let m102 : R := (1 ⊡ a19 ⊞ (-1) ⊡ a25) ⊠ (1 ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b24 ⊞ (-1) ⊡ b25)
  let m103 : R := ((-1) ⊡ a2 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a19 ⊞ 1 ⊡ a25) ⊠ ((-1) ⊡ b2 ⊞ (-1) ⊡ b8)
  let m104 : R := ((-1) ⊡ a4 ⊞ 1 ⊡ a5 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a21 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a23 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ (1 ⊡ b5 ⊞ 1 ⊡ b6 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b21 ⊞ (-1) ⊡ b22 ⊞ 1 ⊡ b25 ⊞ (-1) ⊡ b26)
  let m105 : R := ((-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ (-1) ⊡ a20 ⊞ 1 ⊡ a21 ⊞ 1 ⊡ a30 ⊞ (-1) ⊡ a31) ⊠ (1 ⊡ b5 ⊞ 1 ⊡ b7 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b11 ⊞ 1 ⊡ b20 ⊞ (-1) ⊡ b22 ⊞ 1 ⊡ b24 ⊞ (-1) ⊡ b26)
  let m106 : R := (1 ⊡ a5 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a28) ⊠ ((-1) ⊡ b4 ⊞ (-1) ⊡ b5 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b7 ⊞ (-1) ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b10 ⊞ (-1) ⊡ b11 ⊞ (-1) ⊡ b20 ⊞ 1 ⊡ b21 ⊞ 1 ⊡ b22 ⊞ 1 ⊡ b23 ⊞ (-1) ⊡ b24 ⊞ 1 ⊡ b25 ⊞ 1 ⊡ b26 ⊞ 1 ⊡ b27)
  let m107 : R := ((-1) ⊡ a5 ⊞ 1 ⊡ a7 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a15 ⊞ (-1) ⊡ a20 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a28 ⊞ 1 ⊡ a30) ⊠ (1 ⊡ b5 ⊞ 1 ⊡ b9 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b26)
  let m108 : R := (1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a14 ⊞ 1 ⊡ a15 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29) ⊠ (1 ⊡ b4 ⊞ (-1) ⊡ b6 ⊞ 1 ⊡ b8 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b21 ⊞ (-1) ⊡ b23 ⊞ (-1) ⊡ b25 ⊞ (-1) ⊡ b27)
  let m109 : R := ((-1) ⊡ a4 ⊞ 1 ⊡ a5 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a21 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a23 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b4 ⊞ (-1) ⊡ b7 ⊞ (-1) ⊡ b8 ⊞ (-1) ⊡ b11 ⊞ (-1) ⊡ b20 ⊞ 1 ⊡ b23 ⊞ (-1) ⊡ b24 ⊞ 1 ⊡ b27)
  let m110 : R := ((-1) ⊡ a6 ⊞ 1 ⊡ a12 ⊞ 1 ⊡ a21 ⊞ (-1) ⊡ a31) ⊠ ((-1) ⊡ b4 ⊞ 1 ⊡ b5 ⊞ 1 ⊡ b6 ⊞ 1 ⊡ b7 ⊞ (-1) ⊡ b8 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b11 ⊞ 1 ⊡ b20 ⊞ 1 ⊡ b21 ⊞ (-1) ⊡ b22 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b24 ⊞ 1 ⊡ b25 ⊞ (-1) ⊡ b26 ⊞ 1 ⊡ b27)
  let m111 : R := ((-1) ⊡ a4 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a21 ⊞ (-1) ⊡ a23 ⊞ 1 ⊡ a29 ⊞ 1 ⊡ a31) ⊠ (1 ⊡ b4 ⊞ 1 ⊡ b8 ⊞ (-1) ⊡ b23 ⊞ (-1) ⊡ b27)
  let m112 : R := ((-1) ⊡ a4 ⊞ 1 ⊡ a5 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a21 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b12 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b16 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b28 ⊞ 1 ⊡ b31)
  let m113 : R := (1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ (-1) ⊡ a20 ⊞ 1 ⊡ a21 ⊞ 1 ⊡ a30 ⊞ (-1) ⊡ a31) ⊠ ((-1) ⊡ b1 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b13 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b16 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b28 ⊞ 1 ⊡ b30)
  let m114 : R := (1 ⊡ a5 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a28) ⊠ ((-1) ⊡ b0 ⊞ 1 ⊡ b1 ⊞ 1 ⊡ b2 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b12 ⊞ (-1) ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b15 ⊞ (-1) ⊡ b16 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ 1 ⊡ b28 ⊞ 1 ⊡ b29 ⊞ (-1) ⊡ b30 ⊞ 1 ⊡ b31)
  let m115 : R := ((-1) ⊡ a5 ⊞ (-1) ⊡ a7 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a15 ⊞ (-1) ⊡ a20 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a30) ⊠ ((-1) ⊡ b3 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b16 ⊞ (-1) ⊡ b28)
  let m116 : R := (1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a14 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a23 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b2 ⊞ (-1) ⊡ b12 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b19 ⊞ (-1) ⊡ b29 ⊞ (-1) ⊡ b31)
  let m117 : R := ((-1) ⊡ a4 ⊞ 1 ⊡ a5 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a21 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ (1 ⊡ b1 ⊞ 1 ⊡ b2 ⊞ (-1) ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b18 ⊞ 1 ⊡ b29 ⊞ (-1) ⊡ b30)
  let m118 : R := (1 ⊡ a6 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a21 ⊞ (-1) ⊡ a31) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ 1 ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b12 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b16 ⊞ (-1) ⊡ b17 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b28 ⊞ 1 ⊡ b29 ⊞ 1 ⊡ b30 ⊞ 1 ⊡ b31)
  let m119 : R := ((-1) ⊡ a4 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a12 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a21 ⊞ 1 ⊡ a23 ⊞ (-1) ⊡ a29 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b2 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b17 ⊞ (-1) ⊡ b29)
  let m120 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ (-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27) ⊠ (1 ⊡ b5 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ 1 ⊡ b21 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b25 ⊞ 1 ⊡ b26)
  let m121 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a1 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25) ⊠ (1 ⊡ b5 ⊞ 1 ⊡ b7 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b11 ⊞ 1 ⊡ b20 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b24 ⊞ 1 ⊡ b26)
  let m122 : R := (1 ⊡ a3 ⊞ (-1) ⊡ a9 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a26) ⊠ ((-1) ⊡ b4 ⊞ (-1) ⊡ b5 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b8 ⊞ 1 ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ 1 ⊡ b11 ⊞ (-1) ⊡ b20 ⊞ 1 ⊡ b21 ⊞ 1 ⊡ b22 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b24 ⊞ (-1) ⊡ b25 ⊞ (-1) ⊡ b26 ⊞ (-1) ⊡ b27)
  let m123 : R := (1 ⊡ a1 ⊞ (-1) ⊡ a3 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a16 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a24 ⊞ 1 ⊡ a26) ⊠ (1 ⊡ b5 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b22 ⊞ 1 ⊡ b26)
  let m124 : R := (1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a16 ⊞ 1 ⊡ a17 ⊞ 1 ⊡ a26 ⊞ (-1) ⊡ a27) ⊠ (1 ⊡ b4 ⊞ (-1) ⊡ b6 ⊞ (-1) ⊡ b8 ⊞ 1 ⊡ b10 ⊞ (-1) ⊡ b21 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b25 ⊞ 1 ⊡ b27)
  let m125 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ (-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27) ⊠ ((-1) ⊡ b4 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b8 ⊞ 1 ⊡ b11 ⊞ (-1) ⊡ b20 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b24 ⊞ (-1) ⊡ b27)
  let m126 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a10 ⊞ 1 ⊡ a19 ⊞ (-1) ⊡ a25) ⊠ ((-1) ⊡ b4 ⊞ 1 ⊡ b5 ⊞ 1 ⊡ b6 ⊞ 1 ⊡ b7 ⊞ 1 ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b11 ⊞ 1 ⊡ b20 ⊞ 1 ⊡ b21 ⊞ (-1) ⊡ b22 ⊞ 1 ⊡ b23 ⊞ (-1) ⊡ b24 ⊞ (-1) ⊡ b25 ⊞ 1 ⊡ b26 ⊞ (-1) ⊡ b27)
  let m127 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a2 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a10 ⊞ (-1) ⊡ a17 ⊞ (-1) ⊡ a19 ⊞ 1 ⊡ a25 ⊞ 1 ⊡ a27) ⊠ (1 ⊡ b4 ⊞ (-1) ⊡ b8 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b27)
  let m128 : R := (1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ 1 ⊡ a26 ⊞ (-1) ⊡ a27) ⊠ (1 ⊡ b3 ⊞ (-1) ⊡ b10 ⊞ 1 ⊡ b19 ⊞ 1 ⊡ b26)
  let m129 : R := ((-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19) ⊠ (1 ⊡ b3 ⊞ (-1) ⊡ b11 ⊞ 1 ⊡ b18 ⊞ 1 ⊡ b26)
  let m130 : R := ((-1) ⊡ a3 ⊞ 1 ⊡ a26) ⊠ ((-1) ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b10 ⊞ 1 ⊡ b11 ⊞ (-1) ⊡ b18 ⊞ 1 ⊡ b19 ⊞ (-1) ⊡ b26 ⊞ (-1) ⊡ b27)
  let m131 : R := (1 ⊡ a3 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a26) ⊠ (1 ⊡ b3 ⊞ 1 ⊡ b26)
  let m132 : R := ((-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27) ⊠ (1 ⊡ b2 ⊞ 1 ⊡ b10 ⊞ (-1) ⊡ b19 ⊞ 1 ⊡ b27)
  let m133 : R := (1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ 1 ⊡ a26 ⊞ (-1) ⊡ a27) ⊠ ((-1) ⊡ b2 ⊞ 1 ⊡ b11 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b27)
  let m134 : R := ((-1) ⊡ a10 ⊞ (-1) ⊡ a19) ⊠ ((-1) ⊡ b2 ⊞ 1 ⊡ b3 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b11 ⊞ 1 ⊡ b18 ⊞ 1 ⊡ b19 ⊞ 1 ⊡ b26 ⊞ (-1) ⊡ b27)
  let m135 : R := (1 ⊡ a2 ⊞ 1 ⊡ a10 ⊞ 1 ⊡ a19 ⊞ (-1) ⊡ a27) ⊠ (1 ⊡ b2 ⊞ 1 ⊡ b27)
  let m136 : R := ((-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29) ⊠ ((-1) ⊡ b3 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b12 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b25 ⊞ (-1) ⊡ b28)
  let m137 : R := (1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25) ⊠ ((-1) ⊡ b3 ⊞ 1 ⊡ b7 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b24 ⊞ (-1) ⊡ b28)
  let m138 : R := (1 ⊡ a3 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a28) ⊠ (1 ⊡ b2 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b8 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b12 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ 1 ⊡ b22 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b24 ⊞ (-1) ⊡ b25 ⊞ 1 ⊡ b28 ⊞ 1 ⊡ b29)
  let m139 : R := ((-1) ⊡ a3 ⊞ (-1) ⊡ a7 ⊞ 1 ⊡ a9 ⊞ 1 ⊡ a13 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a22 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a28) ⊠ ((-1) ⊡ b3 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b28)
  let m140 : R := (1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a23 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29) ⊠ ((-1) ⊡ b2 ⊞ (-1) ⊡ b6 ⊞ (-1) ⊡ b8 ⊞ (-1) ⊡ b12 ⊞ 1 ⊡ b19 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b25 ⊞ (-1) ⊡ b29)
  let m141 : R := ((-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29) ⊠ (1 ⊡ b2 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b8 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b18 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b24 ⊞ 1 ⊡ b29)
  let m142 : R := (1 ⊡ a6 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a19 ⊞ (-1) ⊡ a25) ⊠ (1 ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b6 ⊞ 1 ⊡ b7 ⊞ 1 ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b12 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b22 ⊞ 1 ⊡ b23 ⊞ (-1) ⊡ b24 ⊞ (-1) ⊡ b25 ⊞ (-1) ⊡ b28 ⊞ 1 ⊡ b29)
  let m143 : R := ((-1) ⊡ a2 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a8 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a19 ⊞ 1 ⊡ a23 ⊞ 1 ⊡ a25 ⊞ (-1) ⊡ a29) ⊠ ((-1) ⊡ b2 ⊞ (-1) ⊡ b8 ⊞ (-1) ⊡ b23 ⊞ (-1) ⊡ b29)
  let m144 : R := (1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a20 ⊞ 1 ⊡ a21 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a23 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25 ⊞ 1 ⊡ a26 ⊞ (-1) ⊡ a27) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b16 ⊞ 1 ⊡ b19 ⊞ 1 ⊡ b25 ⊞ 1 ⊡ b26)
  let m145 : R := ((-1) ⊡ a6 ⊞ 1 ⊡ a7 ⊞ (-1) ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a21 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a25) ⊠ (1 ⊡ b1 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b9 ⊞ (-1) ⊡ b11 ⊞ (-1) ⊡ b16 ⊞ 1 ⊡ b18 ⊞ 1 ⊡ b24 ⊞ 1 ⊡ b26)
  let m146 : R := ((-1) ⊡ a5 ⊞ (-1) ⊡ a9 ⊞ 1 ⊡ a22 ⊞ 1 ⊡ a26) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ (-1) ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ 1 ⊡ b11 ⊞ 1 ⊡ b16 ⊞ 1 ⊡ b17 ⊞ (-1) ⊡ b18 ⊞ 1 ⊡ b19 ⊞ (-1) ⊡ b24 ⊞ 1 ⊡ b25 ⊞ (-1) ⊡ b26 ⊞ (-1) ⊡ b27)
  let m147 : R := (1 ⊡ a5 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a9 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a20 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a24 ⊞ (-1) ⊡ a26) ⊠ (1 ⊡ b3 ⊞ 1 ⊡ b9 ⊞ (-1) ⊡ b16 ⊞ 1 ⊡ b26)
  let m148 : R := ((-1) ⊡ a4 ⊞ 1 ⊡ a5 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a22 ⊞ 1 ⊡ a23 ⊞ (-1) ⊡ a26 ⊞ 1 ⊡ a27) ⊠ ((-1) ⊡ b0 ⊞ 1 ⊡ b2 ⊞ 1 ⊡ b8 ⊞ 1 ⊡ b10 ⊞ (-1) ⊡ b17 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b25 ⊞ 1 ⊡ b27)
  let m149 : R := (1 ⊡ a4 ⊞ (-1) ⊡ a5 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ 1 ⊡ a10 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a20 ⊞ 1 ⊡ a21 ⊞ 1 ⊡ a22 ⊞ (-1) ⊡ a23 ⊞ (-1) ⊡ a24 ⊞ 1 ⊡ a25 ⊞ 1 ⊡ a26 ⊞ (-1) ⊡ a27) ⊠ ((-1) ⊡ b1 ⊞ (-1) ⊡ b2 ⊞ (-1) ⊡ b8 ⊞ 1 ⊡ b11 ⊞ 1 ⊡ b17 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b24 ⊞ (-1) ⊡ b27)
  let m150 : R := ((-1) ⊡ a6 ⊞ (-1) ⊡ a10 ⊞ (-1) ⊡ a21 ⊞ (-1) ⊡ a25) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b1 ⊞ (-1) ⊡ b2 ⊞ 1 ⊡ b3 ⊞ (-1) ⊡ b8 ⊞ 1 ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b11 ⊞ (-1) ⊡ b16 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b18 ⊞ 1 ⊡ b19 ⊞ 1 ⊡ b24 ⊞ 1 ⊡ b25 ⊞ 1 ⊡ b26 ⊞ (-1) ⊡ b27)
  let m151 : R := (1 ⊡ a4 ⊞ 1 ⊡ a6 ⊞ 1 ⊡ a8 ⊞ 1 ⊡ a10 ⊞ 1 ⊡ a21 ⊞ (-1) ⊡ a23 ⊞ 1 ⊡ a25 ⊞ (-1) ⊡ a27) ⊠ (1 ⊡ b2 ⊞ 1 ⊡ b8 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b27)
  let m152 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a1 ⊞ 1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ 1 ⊡ a17 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b5 ⊞ (-1) ⊡ b6 ⊞ (-1) ⊡ b12 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b21 ⊞ 1 ⊡ b22 ⊞ 1 ⊡ b28 ⊞ 1 ⊡ b31)
  let m153 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a18 ⊞ (-1) ⊡ a19 ⊞ 1 ⊡ a30 ⊞ (-1) ⊡ a31) ⊠ ((-1) ⊡ b5 ⊞ (-1) ⊡ b7 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b20 ⊞ 1 ⊡ b22 ⊞ 1 ⊡ b28 ⊞ 1 ⊡ b30)
  let m154 : R := ((-1) ⊡ a3 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ (-1) ⊡ a28) ⊠ (1 ⊡ b4 ⊞ 1 ⊡ b5 ⊞ (-1) ⊡ b6 ⊞ 1 ⊡ b7 ⊞ (-1) ⊡ b12 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b15 ⊞ 1 ⊡ b20 ⊞ (-1) ⊡ b21 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b23 ⊞ (-1) ⊡ b28 ⊞ (-1) ⊡ b29 ⊞ (-1) ⊡ b30 ⊞ 1 ⊡ b31)
  let m155 : R := ((-1) ⊡ a1 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ 1 ⊡ a18 ⊞ 1 ⊡ a28 ⊞ 1 ⊡ a30) ⊠ ((-1) ⊡ b5 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b22 ⊞ 1 ⊡ b28)
  let m156 : R := ((-1) ⊡ a2 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a14 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29) ⊠ ((-1) ⊡ b4 ⊞ 1 ⊡ b6 ⊞ 1 ⊡ b12 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b21 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b29 ⊞ (-1) ⊡ b31)
  let m157 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a1 ⊞ 1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ 1 ⊡ a17 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ (1 ⊡ b4 ⊞ 1 ⊡ b7 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b20 ⊞ (-1) ⊡ b23 ⊞ (-1) ⊡ b29 ⊞ (-1) ⊡ b30)
  let m158 : R := (1 ⊡ a0 ⊞ 1 ⊡ a12 ⊞ (-1) ⊡ a19 ⊞ (-1) ⊡ a31) ⊠ (1 ⊡ b4 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b6 ⊞ (-1) ⊡ b7 ⊞ (-1) ⊡ b12 ⊞ (-1) ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b20 ⊞ (-1) ⊡ b21 ⊞ 1 ⊡ b22 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b28 ⊞ (-1) ⊡ b29 ⊞ 1 ⊡ b30 ⊞ 1 ⊡ b31)
  let m159 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a2 ⊞ (-1) ⊡ a12 ⊞ 1 ⊡ a14 ⊞ 1 ⊡ a17 ⊞ 1 ⊡ a19 ⊞ 1 ⊡ a29 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b4 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b29)
  let m160 : R := ((-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b6 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b12 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b16 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b21 ⊞ 1 ⊡ b22 ⊞ (-1) ⊡ b25 ⊞ 1 ⊡ b26 ⊞ 1 ⊡ b28 ⊞ 1 ⊡ b31)
  let m161 : R := (1 ⊡ a12 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a30 ⊞ (-1) ⊡ a31) ⊠ (1 ⊡ b1 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b7 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b11 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b16 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b20 ⊞ 1 ⊡ b22 ⊞ (-1) ⊡ b24 ⊞ 1 ⊡ b26 ⊞ 1 ⊡ b28 ⊞ 1 ⊡ b30)
  let m162 : R := ((-1) ⊡ a15 ⊞ (-1) ⊡ a28) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b1 ⊞ 1 ⊡ b2 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b4 ⊞ 1 ⊡ b5 ⊞ (-1) ⊡ b6 ⊞ 1 ⊡ b7 ⊞ 1 ⊡ b8 ⊞ 1 ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ 1 ⊡ b11 ⊞ (-1) ⊡ b12 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b15 ⊞ 1 ⊡ b16 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ 1 ⊡ b20 ⊞ (-1) ⊡ b21 ⊞ (-1) ⊡ b22 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b24 ⊞ (-1) ⊡ b25 ⊞ (-1) ⊡ b26 ⊞ (-1) ⊡ b27 ⊞ (-1) ⊡ b28 ⊞ (-1) ⊡ b29 ⊞ (-1) ⊡ b30 ⊞ 1 ⊡ b31)
  let m163 : R := ((-1) ⊡ a13 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a28 ⊞ 1 ⊡ a30) ⊠ ((-1) ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b16 ⊞ 1 ⊡ b22 ⊞ 1 ⊡ b26 ⊞ 1 ⊡ b28)
  let m164 : R := ((-1) ⊡ a14 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a28 ⊞ (-1) ⊡ a29) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b2 ⊞ (-1) ⊡ b4 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b8 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b12 ⊞ 1 ⊡ b14 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b19 ⊞ 1 ⊡ b21 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b25 ⊞ 1 ⊡ b27 ⊞ 1 ⊡ b29 ⊞ (-1) ⊡ b31)
  let m165 : R := ((-1) ⊡ a12 ⊞ 1 ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a28 ⊞ 1 ⊡ a29 ⊞ (-1) ⊡ a30 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b1 ⊞ 1 ⊡ b2 ⊞ 1 ⊡ b4 ⊞ 1 ⊡ b7 ⊞ 1 ⊡ b8 ⊞ 1 ⊡ b11 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b18 ⊞ 1 ⊡ b20 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b24 ⊞ (-1) ⊡ b27 ⊞ (-1) ⊡ b29 ⊞ (-1) ⊡ b30)
  let m166 : R := (1 ⊡ a12 ⊞ (-1) ⊡ a31) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b1 ⊞ 1 ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b4 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b6 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b11 ⊞ (-1) ⊡ b12 ⊞ (-1) ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b16 ⊞ 1 ⊡ b17 ⊞ (-1) ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b20 ⊞ (-1) ⊡ b21 ⊞ 1 ⊡ b22 ⊞ (-1) ⊡ b23 ⊞ (-1) ⊡ b24 ⊞ (-1) ⊡ b25 ⊞ 1 ⊡ b26 ⊞ (-1) ⊡ b27 ⊞ 1 ⊡ b28 ⊞ (-1) ⊡ b29 ⊞ 1 ⊡ b30 ⊞ 1 ⊡ b31)
  let m167 : R := ((-1) ⊡ a12 ⊞ 1 ⊡ a14 ⊞ 1 ⊡ a29 ⊞ 1 ⊡ a31) ⊠ ((-1) ⊡ b2 ⊞ (-1) ⊡ b4 ⊞ (-1) ⊡ b8 ⊞ 1 ⊡ b14 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b23 ⊞ 1 ⊡ b27 ⊞ 1 ⊡ b29)
  let c0 : R := (-1) ⊡ m1 ⊞ 1 ⊡ m3 ⊞ 1 ⊡ m6 ⊞ (-1) ⊡ m7 ⊞ 1 ⊡ m17 ⊞ (-1) ⊡ m19 ⊞ (-1) ⊡ m22 ⊞ 1 ⊡ m23 ⊞ 1 ⊡ m33 ⊞ (-1) ⊡ m35 ⊞ (-1) ⊡ m38 ⊞ 1 ⊡ m39 ⊞ 1 ⊡ m49 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m54 ⊞ 1 ⊡ m55 ⊞ (-1) ⊡ m57 ⊞ 1 ⊡ m59 ⊞ 1 ⊡ m62 ⊞ (-1) ⊡ m63 ⊞ 1 ⊡ m73 ⊞ (-1) ⊡ m75 ⊞ (-1) ⊡ m78 ⊞ 1 ⊡ m79 ⊞ (-1) ⊡ m105 ⊞ 1 ⊡ m107 ⊞ 1 ⊡ m110 ⊞ (-1) ⊡ m111 ⊞ (-1) ⊡ m161 ⊞ 1 ⊡ m163 ⊞ 1 ⊡ m166 ⊞ (-1) ⊡ m167
  let c1 : R := 1 ⊡ m0 ⊞ 1 ⊡ m3 ⊞ (-1) ⊡ m4 ⊞ 1 ⊡ m6 ⊞ (-1) ⊡ m7 ⊞ (-1) ⊡ m16 ⊞ (-1) ⊡ m19 ⊞ 1 ⊡ m20 ⊞ (-1) ⊡ m22 ⊞ 1 ⊡ m23 ⊞ (-1) ⊡ m32 ⊞ (-1) ⊡ m35 ⊞ 1 ⊡ m36 ⊞ (-1) ⊡ m38 ⊞ 1 ⊡ m39 ⊞ (-1) ⊡ m48 ⊞ (-1) ⊡ m51 ⊞ 1 ⊡ m52 ⊞ (-1) ⊡ m54 ⊞ 1 ⊡ m55 ⊞ 1 ⊡ m56 ⊞ 1 ⊡ m59 ⊞ (-1) ⊡ m60 ⊞ 1 ⊡ m62 ⊞ (-1) ⊡ m63 ⊞ (-1) ⊡ m72 ⊞ (-1) ⊡ m75 ⊞ 1 ⊡ m76 ⊞ (-1) ⊡ m78 ⊞ 1 ⊡ m79 ⊞ 1 ⊡ m104 ⊞ 1 ⊡ m107 ⊞ (-1) ⊡ m108 ⊞ 1 ⊡ m110 ⊞ (-1) ⊡ m111 ⊞ 1 ⊡ m160 ⊞ 1 ⊡ m163 ⊞ (-1) ⊡ m164 ⊞ 1 ⊡ m166 ⊞ (-1) ⊡ m167
  let c2 : R := 1 ⊡ m2 ⊞ (-1) ⊡ m3 ⊞ (-1) ⊡ m4 ⊞ (-1) ⊡ m7 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m20 ⊞ 1 ⊡ m23 ⊞ 1 ⊡ m34 ⊞ (-1) ⊡ m35 ⊞ (-1) ⊡ m36 ⊞ (-1) ⊡ m39 ⊞ 1 ⊡ m50 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m52 ⊞ (-1) ⊡ m55 ⊞ 1 ⊡ m58 ⊞ (-1) ⊡ m59 ⊞ (-1) ⊡ m60 ⊞ (-1) ⊡ m63 ⊞ (-1) ⊡ m74 ⊞ 1 ⊡ m75 ⊞ 1 ⊡ m76 ⊞ 1 ⊡ m79 ⊞ (-1) ⊡ m106 ⊞ 1 ⊡ m107 ⊞ 1 ⊡ m108 ⊞ 1 ⊡ m111 ⊞ (-1) ⊡ m162 ⊞ 1 ⊡ m163 ⊞ 1 ⊡ m164 ⊞ 1 ⊡ m167
  let c3 : R := 1 ⊡ m1 ⊞ 1 ⊡ m2 ⊞ (-1) ⊡ m3 ⊞ (-1) ⊡ m5 ⊞ (-1) ⊡ m7 ⊞ (-1) ⊡ m17 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m21 ⊞ 1 ⊡ m23 ⊞ 1 ⊡ m33 ⊞ 1 ⊡ m34 ⊞ (-1) ⊡ m35 ⊞ (-1) ⊡ m37 ⊞ (-1) ⊡ m39 ⊞ 1 ⊡ m49 ⊞ 1 ⊡ m50 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m53 ⊞ (-1) ⊡ m55 ⊞ 1 ⊡ m57 ⊞ 1 ⊡ m58 ⊞ (-1) ⊡ m59 ⊞ (-1) ⊡ m61 ⊞ (-1) ⊡ m63 ⊞ (-1) ⊡ m73 ⊞ (-1) ⊡ m74 ⊞ 1 ⊡ m75 ⊞ 1 ⊡ m77 ⊞ 1 ⊡ m79 ⊞ (-1) ⊡ m105 ⊞ (-1) ⊡ m106 ⊞ 1 ⊡ m107 ⊞ 1 ⊡ m109 ⊞ 1 ⊡ m111 ⊞ (-1) ⊡ m161 ⊞ (-1) ⊡ m162 ⊞ 1 ⊡ m163 ⊞ 1 ⊡ m165 ⊞ 1 ⊡ m167
  let c4 : R := 2 ⊡ m10 ⊞ (-2) ⊡ m11 ⊞ (-2) ⊡ m12 ⊞ (-2) ⊡ m15 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m20 ⊞ 1 ⊡ m23 ⊞ (-2) ⊡ m26 ⊞ 2 ⊡ m27 ⊞ 2 ⊡ m28 ⊞ 2 ⊡ m31 ⊞ (-4) ⊡ m42 ⊞ 4 ⊡ m43 ⊞ 4 ⊡ m44 ⊞ 4 ⊡ m47 ⊞ (-1) ⊡ m50 ⊞ 1 ⊡ m51 ⊞ 1 ⊡ m52 ⊞ 1 ⊡ m55 ⊞ 2 ⊡ m66 ⊞ (-2) ⊡ m67 ⊞ (-2) ⊡ m68 ⊞ (-2) ⊡ m71 ⊞ 1 ⊡ m74 ⊞ (-1) ⊡ m75 ⊞ (-1) ⊡ m76 ⊞ (-1) ⊡ m79 ⊞ (-2) ⊡ m90 ⊞ 2 ⊡ m91 ⊞ 2 ⊡ m92 ⊞ 2 ⊡ m95 ⊞ (-4) ⊡ m98 ⊞ 4 ⊡ m99 ⊞ 4 ⊡ m100 ⊞ 4 ⊡ m103 ⊞ (-1) ⊡ m114 ⊞ 1 ⊡ m115 ⊞ 1 ⊡ m116 ⊞ 1 ⊡ m119 ⊞ (-1) ⊡ m122 ⊞ 1 ⊡ m123 ⊞ 1 ⊡ m124 ⊞ 1 ⊡ m127 ⊞ 2 ⊡ m130 ⊞ (-2) ⊡ m131 ⊞ (-2) ⊡ m132 ⊞ (-2) ⊡ m135 ⊞ 4 ⊡ m138 ⊞ (-4) ⊡ m139 ⊞ (-4) ⊡ m140 ⊞ (-4) ⊡ m143 ⊞ (-1) ⊡ m146 ⊞ 1 ⊡ m147 ⊞ 1 ⊡ m148 ⊞ 1 ⊡ m151 ⊞ (-1) ⊡ m154 ⊞ 1 ⊡ m155 ⊞ 1 ⊡ m156 ⊞ 1 ⊡ m159 ⊞ 1 ⊡ m162 ⊞ (-1) ⊡ m163 ⊞ (-1) ⊡ m164 ⊞ (-1) ⊡ m167
  let c5 : R := 2 ⊡ m9 ⊞ 2 ⊡ m10 ⊞ (-2) ⊡ m11 ⊞ (-2) ⊡ m13 ⊞ (-2) ⊡ m15 ⊞ (-1) ⊡ m17 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m21 ⊞ 1 ⊡ m23 ⊞ (-2) ⊡ m25 ⊞ (-2) ⊡ m26 ⊞ 2 ⊡ m27 ⊞ 2 ⊡ m29 ⊞ 2 ⊡ m31 ⊞ (-4) ⊡ m41 ⊞ (-4) ⊡ m42 ⊞ 4 ⊡ m43 ⊞ 4 ⊡ m45 ⊞ 4 ⊡ m47 ⊞ (-1) ⊡ m49 ⊞ (-1) ⊡ m50 ⊞ 1 ⊡ m51 ⊞ 1 ⊡ m53 ⊞ 1 ⊡ m55 ⊞ 2 ⊡ m65 ⊞ 2 ⊡ m66 ⊞ (-2) ⊡ m67 ⊞ (-2) ⊡ m69 ⊞ (-2) ⊡ m71 ⊞ 1 ⊡ m73 ⊞ 1 ⊡ m74 ⊞ (-1) ⊡ m75 ⊞ (-1) ⊡ m77 ⊞ (-1) ⊡ m79 ⊞ (-2) ⊡ m89 ⊞ (-2) ⊡ m90 ⊞ 2 ⊡ m91 ⊞ 2 ⊡ m93 ⊞ 2 ⊡ m95 ⊞ (-4) ⊡ m97 ⊞ (-4) ⊡ m98 ⊞ 4 ⊡ m99 ⊞ 4 ⊡ m101 ⊞ 4 ⊡ m103 ⊞ (-1) ⊡ m113 ⊞ (-1) ⊡ m114 ⊞ 1 ⊡ m115 ⊞ 1 ⊡ m117 ⊞ 1 ⊡ m119 ⊞ (-1) ⊡ m121 ⊞ (-1) ⊡ m122 ⊞ 1 ⊡ m123 ⊞ 1 ⊡ m125 ⊞ 1 ⊡ m127 ⊞ 2 ⊡ m129 ⊞ 2 ⊡ m130 ⊞ (-2) ⊡ m131 ⊞ (-2) ⊡ m133 ⊞ (-2) ⊡ m135 ⊞ 4 ⊡ m137 ⊞ 4 ⊡ m138 ⊞ (-4) ⊡ m139 ⊞ (-4) ⊡ m141 ⊞ (-4) ⊡ m143 ⊞ (-1) ⊡ m145 ⊞ (-1) ⊡ m146 ⊞ 1 ⊡ m147 ⊞ 1 ⊡ m149 ⊞ 1 ⊡ m151 ⊞ (-1) ⊡ m153 ⊞ (-1) ⊡ m154 ⊞ 1 ⊡ m155 ⊞ 1 ⊡ m157 ⊞ 1 ⊡ m159 ⊞ 1 ⊡ m161 ⊞ 1 ⊡ m162 ⊞ (-1) ⊡ m163 ⊞ (-1) ⊡ m165 ⊞ (-1) ⊡ m167
  let c6 : R := (-2) ⊡ m9 ⊞ 2 ⊡ m11 ⊞ 2 ⊡ m14 ⊞ (-2) ⊡ m15 ⊞ (-1) ⊡ m17 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m22 ⊞ (-1) ⊡ m23 ⊞ (-2) ⊡ m25 ⊞ 2 ⊡ m27 ⊞ 2 ⊡ m30 ⊞ (-2) ⊡ m31 ⊞ 1 ⊡ m49 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m54 ⊞ 1 ⊡ m55 ⊞ 2 ⊡ m65 ⊞ (-2) ⊡ m67 ⊞ (-2) ⊡ m70 ⊞ 2 ⊡ m71 ⊞ (-1) ⊡ m73 ⊞ 1 ⊡ m75 ⊞ 1 ⊡ m78 ⊞ (-1) ⊡ m79 ⊞ 2 ⊡ m89 ⊞ (-2) ⊡ m91 ⊞ (-2) ⊡ m94 ⊞ 2 ⊡ m95 ⊞ (-1) ⊡ m113 ⊞ 1 ⊡ m115 ⊞ 1 ⊡ m118 ⊞ (-1) ⊡ m119 ⊞ 1 ⊡ m121 ⊞ (-1) ⊡ m123 ⊞ (-1) ⊡ m126 ⊞ 1 ⊡ m127 ⊞ (-2) ⊡ m129 ⊞ 2 ⊡ m131 ⊞ 2 ⊡ m134 ⊞ (-2) ⊡ m135 ⊞ 1 ⊡ m145 ⊞ (-1) ⊡ m147 ⊞ (-1) ⊡ m150 ⊞ 1 ⊡ m151 ⊞ (-1) ⊡ m153 ⊞ 1 ⊡ m155 ⊞ 1 ⊡ m158 ⊞ (-1) ⊡ m159 ⊞ 1 ⊡ m161 ⊞ (-1) ⊡ m163 ⊞ (-1) ⊡ m166 ⊞ 1 ⊡ m167
  let c7 : R := 2 ⊡ m8 ⊞ 2 ⊡ m11 ⊞ (-2) ⊡ m12 ⊞ 2 ⊡ m14 ⊞ (-2) ⊡ m15 ⊞ 1 ⊡ m16 ⊞ 1 ⊡ m19 ⊞ (-1) ⊡ m20 ⊞ 1 ⊡ m22 ⊞ (-1) ⊡ m23 ⊞ 2 ⊡ m24 ⊞ 2 ⊡ m27 ⊞ (-2) ⊡ m28 ⊞ 2 ⊡ m30 ⊞ (-2) ⊡ m31 ⊞ (-1) ⊡ m48 ⊞ (-1) ⊡ m51 ⊞ 1 ⊡ m52 ⊞ (-1) ⊡ m54 ⊞ 1 ⊡ m55 ⊞ (-2) ⊡ m64 ⊞ (-2) ⊡ m67 ⊞ 2 ⊡ m68 ⊞ (-2) ⊡ m70 ⊞ 2 ⊡ m71 ⊞ 1 ⊡ m72 ⊞ 1 ⊡ m75 ⊞ (-1) ⊡ m76 ⊞ 1 ⊡ m78 ⊞ (-1) ⊡ m79 ⊞ (-2) ⊡ m88 ⊞ (-2) ⊡ m91 ⊞ 2 ⊡ m92 ⊞ (-2) ⊡ m94 ⊞ 2 ⊡ m95 ⊞ 1 ⊡ m112 ⊞ 1 ⊡ m115 ⊞ (-1) ⊡ m116 ⊞ 1 ⊡ m118 ⊞ (-1) ⊡ m119 ⊞ (-1) ⊡ m120 ⊞ (-1) ⊡ m123 ⊞ 1 ⊡ m124 ⊞ (-1) ⊡ m126 ⊞ 1 ⊡ m127 ⊞ 2 ⊡ m128 ⊞ 2 ⊡ m131 ⊞ (-2) ⊡ m132 ⊞ 2 ⊡ m134 ⊞ (-2) ⊡ m135 ⊞ (-1) ⊡ m144 ⊞ (-1) ⊡ m147 ⊞ 1 ⊡ m148 ⊞ (-1) ⊡ m150 ⊞ 1 ⊡ m151 ⊞ 1 ⊡ m152 ⊞ 1 ⊡ m155 ⊞ (-1) ⊡ m156 ⊞ 1 ⊡ m158 ⊞ (-1) ⊡ m159 ⊞ (-1) ⊡ m160 ⊞ (-1) ⊡ m163 ⊞ 1 ⊡ m164 ⊞ (-1) ⊡ m166 ⊞ 1 ⊡ m167
  let c8 : R := 1 ⊡ m2 ⊞ (-1) ⊡ m3 ⊞ (-1) ⊡ m4 ⊞ (-1) ⊡ m7 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m20 ⊞ 1 ⊡ m23 ⊞ (-1) ⊡ m34 ⊞ 1 ⊡ m35 ⊞ 1 ⊡ m36 ⊞ 1 ⊡ m39 ⊞ (-1) ⊡ m50 ⊞ 1 ⊡ m51 ⊞ 1 ⊡ m52 ⊞ 1 ⊡ m55 ⊞ 1 ⊡ m58 ⊞ (-1) ⊡ m59 ⊞ (-1) ⊡ m60 ⊞ (-1) ⊡ m63 ⊞ 2 ⊡ m66 ⊞ (-2) ⊡ m67 ⊞ (-2) ⊡ m68 ⊞ (-2) ⊡ m71 ⊞ (-1) ⊡ m74 ⊞ 1 ⊡ m75 ⊞ 1 ⊡ m76 ⊞ 1 ⊡ m79 ⊞ 2 ⊡ m82 ⊞ (-2) ⊡ m83 ⊞ (-2) ⊡ m84 ⊞ (-2) ⊡ m87 ⊞ 2 ⊡ m90 ⊞ (-2) ⊡ m91 ⊞ (-2) ⊡ m92 ⊞ (-2) ⊡ m95 ⊞ 1 ⊡ m106 ⊞ (-1) ⊡ m107 ⊞ (-1) ⊡ m108 ⊞ (-1) ⊡ m111 ⊞ 2 ⊡ m130 ⊞ (-2) ⊡ m131 ⊞ (-2) ⊡ m132 ⊞ (-2) ⊡ m135 ⊞ 1 ⊡ m162 ⊞ (-1) ⊡ m163 ⊞ (-1) ⊡ m164 ⊞ (-1) ⊡ m167
  let c9 : R := 1 ⊡ m1 ⊞ 1 ⊡ m2 ⊞ (-1) ⊡ m3 ⊞ (-1) ⊡ m5 ⊞ (-1) ⊡ m7 ⊞ (-1) ⊡ m17 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m21 ⊞ 1 ⊡ m23 ⊞ (-1) ⊡ m33 ⊞ (-1) ⊡ m34 ⊞ 1 ⊡ m35 ⊞ 1 ⊡ m37 ⊞ 1 ⊡ m39 ⊞ (-1) ⊡ m49 ⊞ (-1) ⊡ m50 ⊞ 1 ⊡ m51 ⊞ 1 ⊡ m53 ⊞ 1 ⊡ m55 ⊞ 1 ⊡ m57 ⊞ 1 ⊡ m58 ⊞ (-1) ⊡ m59 ⊞ (-1) ⊡ m61 ⊞ (-1) ⊡ m63 ⊞ 2 ⊡ m65 ⊞ 2 ⊡ m66 ⊞ (-2) ⊡ m67 ⊞ (-2) ⊡ m69 ⊞ (-2) ⊡ m71 ⊞ (-1) ⊡ m73 ⊞ (-1) ⊡ m74 ⊞ 1 ⊡ m75 ⊞ 1 ⊡ m77 ⊞ 1 ⊡ m79 ⊞ 2 ⊡ m81 ⊞ 2 ⊡ m82 ⊞ (-2) ⊡ m83 ⊞ (-2) ⊡ m85 ⊞ (-2) ⊡ m87 ⊞ 2 ⊡ m89 ⊞ 2 ⊡ m90 ⊞ (-2) ⊡ m91 ⊞ (-2) ⊡ m93 ⊞ (-2) ⊡ m95 ⊞ 1 ⊡ m105 ⊞ 1 ⊡ m106 ⊞ (-1) ⊡ m107 ⊞ (-1) ⊡ m109 ⊞ (-1) ⊡ m111 ⊞ 2 ⊡ m129 ⊞ 2 ⊡ m130 ⊞ (-2) ⊡ m131 ⊞ (-2) ⊡ m133 ⊞ (-2) ⊡ m135 ⊞ 1 ⊡ m161 ⊞ 1 ⊡ m162 ⊞ (-1) ⊡ m163 ⊞ (-1) ⊡ m165 ⊞ (-1) ⊡ m167
  let c10 : R := 1 ⊡ m1 ⊞ (-1) ⊡ m3 ⊞ (-1) ⊡ m6 ⊞ 1 ⊡ m7 ⊞ (-1) ⊡ m17 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m22 ⊞ (-1) ⊡ m23 ⊞ (-1) ⊡ m33 ⊞ 1 ⊡ m35 ⊞ 1 ⊡ m38 ⊞ (-1) ⊡ m39 ⊞ (-4) ⊡ m41 ⊞ 4 ⊡ m43 ⊞ 4 ⊡ m46 ⊞ (-4) ⊡ m47 ⊞ 1 ⊡ m49 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m54 ⊞ 1 ⊡ m55 ⊞ (-1) ⊡ m57 ⊞ 1 ⊡ m59 ⊞ 1 ⊡ m62 ⊞ (-1) ⊡ m63 ⊞ 2 ⊡ m65 ⊞ (-2) ⊡ m67 ⊞ (-2) ⊡ m70 ⊞ 2 ⊡ m71 ⊞ 1 ⊡ m73 ⊞ (-1) ⊡ m75 ⊞ (-1) ⊡ m78 ⊞ 1 ⊡ m79 ⊞ 2 ⊡ m81 ⊞ (-2) ⊡ m83 ⊞ (-2) ⊡ m86 ⊞ 2 ⊡ m87 ⊞ (-2) ⊡ m89 ⊞ 2 ⊡ m91 ⊞ 2 ⊡ m94 ⊞ (-2) ⊡ m95 ⊞ 4 ⊡ m97 ⊞ (-4) ⊡ m99 ⊞ (-4) ⊡ m102 ⊞ 4 ⊡ m103 ⊞ (-1) ⊡ m105 ⊞ 1 ⊡ m107 ⊞ 1 ⊡ m110 ⊞ (-1) ⊡ m111 ⊞ (-2) ⊡ m129 ⊞ 2 ⊡ m131 ⊞ 2 ⊡ m134 ⊞ (-2) ⊡ m135 ⊞ 1 ⊡ m161 ⊞ (-1) ⊡ m163 ⊞ (-1) ⊡ m166 ⊞ 1 ⊡ m167
  let c11 : R := (-1) ⊡ m0 ⊞ (-1) ⊡ m3 ⊞ 1 ⊡ m4 ⊞ (-1) ⊡ m6 ⊞ 1 ⊡ m7 ⊞ 1 ⊡ m16 ⊞ 1 ⊡ m19 ⊞ (-1) ⊡ m20 ⊞ 1 ⊡ m22 ⊞ (-1) ⊡ m23 ⊞ 1 ⊡ m32 ⊞ 1 ⊡ m35 ⊞ (-1) ⊡ m36 ⊞ 1 ⊡ m38 ⊞ (-1) ⊡ m39 ⊞ 4 ⊡ m40 ⊞ 4 ⊡ m43 ⊞ (-4) ⊡ m44 ⊞ 4 ⊡ m46 ⊞ (-4) ⊡ m47 ⊞ (-1) ⊡ m48 ⊞ (-1) ⊡ m51 ⊞ 1 ⊡ m52 ⊞ (-1) ⊡ m54 ⊞ 1 ⊡ m55 ⊞ 1 ⊡ m56 ⊞ 1 ⊡ m59 ⊞ (-1) ⊡ m60 ⊞ 1 ⊡ m62 ⊞ (-1) ⊡ m63 ⊞ (-2) ⊡ m64 ⊞ (-2) ⊡ m67 ⊞ 2 ⊡ m68 ⊞ (-2) ⊡ m70 ⊞ 2 ⊡ m71 ⊞ (-1) ⊡ m72 ⊞ (-1) ⊡ m75 ⊞ 1 ⊡ m76 ⊞ (-1) ⊡ m78 ⊞ 1 ⊡ m79 ⊞ (-2) ⊡ m80 ⊞ (-2) ⊡ m83 ⊞ 2 ⊡ m84 ⊞ (-2) ⊡ m86 ⊞ 2 ⊡ m87 ⊞ 2 ⊡ m88 ⊞ 2 ⊡ m91 ⊞ (-2) ⊡ m92 ⊞ 2 ⊡ m94 ⊞ (-2) ⊡ m95 ⊞ (-4) ⊡ m96 ⊞ (-4) ⊡ m99 ⊞ 4 ⊡ m100 ⊞ (-4) ⊡ m102 ⊞ 4 ⊡ m103 ⊞ 1 ⊡ m104 ⊞ 1 ⊡ m107 ⊞ (-1) ⊡ m108 ⊞ 1 ⊡ m110 ⊞ (-1) ⊡ m111 ⊞ 2 ⊡ m128 ⊞ 2 ⊡ m131 ⊞ (-2) ⊡ m132 ⊞ 2 ⊡ m134 ⊞ (-2) ⊡ m135 ⊞ (-1) ⊡ m160 ⊞ (-1) ⊡ m163 ⊞ 1 ⊡ m164 ⊞ (-1) ⊡ m166 ⊞ 1 ⊡ m167
  let c12 : R := (-1) ⊡ m17 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m22 ⊞ (-1) ⊡ m23 ⊞ (-1) ⊡ m49 ⊞ 1 ⊡ m51 ⊞ 1 ⊡ m54 ⊞ (-1) ⊡ m55 ⊞ (-1) ⊡ m73 ⊞ 1 ⊡ m75 ⊞ 1 ⊡ m78 ⊞ (-1) ⊡ m79 ⊞ (-1) ⊡ m113 ⊞ 1 ⊡ m115 ⊞ 1 ⊡ m118 ⊞ (-1) ⊡ m119 ⊞ (-1) ⊡ m121 ⊞ 1 ⊡ m123 ⊞ 1 ⊡ m126 ⊞ (-1) ⊡ m127 ⊞ 1 ⊡ m145 ⊞ (-1) ⊡ m147 ⊞ (-1) ⊡ m150 ⊞ 1 ⊡ m151 ⊞ 1 ⊡ m153 ⊞ (-1) ⊡ m155 ⊞ (-1) ⊡ m158 ⊞ 1 ⊡ m159 ⊞ (-1) ⊡ m161 ⊞ 1 ⊡ m163 ⊞ 1 ⊡ m166 ⊞ (-1) ⊡ m167
  let c13 : R := 1 ⊡ m16 ⊞ 1 ⊡ m19 ⊞ (-1) ⊡ m20 ⊞ 1 ⊡ m22 ⊞ (-1) ⊡ m23 ⊞ 1 ⊡ m48 ⊞ 1 ⊡ m51 ⊞ (-1) ⊡ m52 ⊞ 1 ⊡ m54 ⊞ (-1) ⊡ m55 ⊞ 1 ⊡ m72 ⊞ 1 ⊡ m75 ⊞ (-1) ⊡ m76 ⊞ 1 ⊡ m78 ⊞ (-1) ⊡ m79 ⊞ 1 ⊡ m112 ⊞ 1 ⊡ m115 ⊞ (-1) ⊡ m116 ⊞ 1 ⊡ m118 ⊞ (-1) ⊡ m119 ⊞ 1 ⊡ m120 ⊞ 1 ⊡ m123 ⊞ (-1) ⊡ m124 ⊞ 1 ⊡ m126 ⊞ (-1) ⊡ m127 ⊞ (-1) ⊡ m144 ⊞ (-1) ⊡ m147 ⊞ 1 ⊡ m148 ⊞ (-1) ⊡ m150 ⊞ 1 ⊡ m151 ⊞ (-1) ⊡ m152 ⊞ (-1) ⊡ m155 ⊞ 1 ⊡ m156 ⊞ (-1) ⊡ m158 ⊞ 1 ⊡ m159 ⊞ 1 ⊡ m160 ⊞ 1 ⊡ m163 ⊞ (-1) ⊡ m164 ⊞ 1 ⊡ m166 ⊞ (-1) ⊡ m167
  let c14 : R := 1 ⊡ m18 ⊞ (-1) ⊡ m19 ⊞ (-1) ⊡ m20 ⊞ (-1) ⊡ m23 ⊞ (-1) ⊡ m50 ⊞ 1 ⊡ m51 ⊞ 1 ⊡ m52 ⊞ 1 ⊡ m55 ⊞ 1 ⊡ m74 ⊞ (-1) ⊡ m75 ⊞ (-1) ⊡ m76 ⊞ (-1) ⊡ m79 ⊞ 1 ⊡ m114 ⊞ (-1) ⊡ m115 ⊞ (-1) ⊡ m116 ⊞ (-1) ⊡ m119 ⊞ (-1) ⊡ m122 ⊞ 1 ⊡ m123 ⊞ 1 ⊡ m124 ⊞ 1 ⊡ m127 ⊞ (-1) ⊡ m146 ⊞ 1 ⊡ m147 ⊞ 1 ⊡ m148 ⊞ 1 ⊡ m151 ⊞ 1 ⊡ m154 ⊞ (-1) ⊡ m155 ⊞ (-1) ⊡ m156 ⊞ (-1) ⊡ m159 ⊞ (-1) ⊡ m162 ⊞ 1 ⊡ m163 ⊞ 1 ⊡ m164 ⊞ 1 ⊡ m167
  let c15 : R := 1 ⊡ m17 ⊞ 1 ⊡ m18 ⊞ (-1) ⊡ m19 ⊞ (-1) ⊡ m21 ⊞ (-1) ⊡ m23 ⊞ (-1) ⊡ m49 ⊞ (-1) ⊡ m50 ⊞ 1 ⊡ m51 ⊞ 1 ⊡ m53 ⊞ 1 ⊡ m55 ⊞ 1 ⊡ m73 ⊞ 1 ⊡ m74 ⊞ (-1) ⊡ m75 ⊞ (-1) ⊡ m77 ⊞ (-1) ⊡ m79 ⊞ 1 ⊡ m113 ⊞ 1 ⊡ m114 ⊞ (-1) ⊡ m115 ⊞ (-1) ⊡ m117 ⊞ (-1) ⊡ m119 ⊞ (-1) ⊡ m121 ⊞ (-1) ⊡ m122 ⊞ 1 ⊡ m123 ⊞ 1 ⊡ m125 ⊞ 1 ⊡ m127 ⊞ (-1) ⊡ m145 ⊞ (-1) ⊡ m146 ⊞ 1 ⊡ m147 ⊞ 1 ⊡ m149 ⊞ 1 ⊡ m151 ⊞ 1 ⊡ m153 ⊞ 1 ⊡ m154 ⊞ (-1) ⊡ m155 ⊞ (-1) ⊡ m157 ⊞ (-1) ⊡ m159 ⊞ (-1) ⊡ m161 ⊞ (-1) ⊡ m162 ⊞ 1 ⊡ m163 ⊞ 1 ⊡ m165 ⊞ 1 ⊡ m167
  let c16 : R := (-1) ⊡ m1 ⊞ (-1) ⊡ m2 ⊞ 1 ⊡ m3 ⊞ 1 ⊡ m5 ⊞ 1 ⊡ m7 ⊞ 1 ⊡ m17 ⊞ 1 ⊡ m18 ⊞ (-1) ⊡ m19 ⊞ (-1) ⊡ m21 ⊞ (-1) ⊡ m23 ⊞ 1 ⊡ m33 ⊞ 1 ⊡ m34 ⊞ (-1) ⊡ m35 ⊞ (-1) ⊡ m37 ⊞ (-1) ⊡ m39 ⊞ 1 ⊡ m49 ⊞ 1 ⊡ m50 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m53 ⊞ (-1) ⊡ m55 ⊞ (-1) ⊡ m57 ⊞ (-1) ⊡ m58 ⊞ 1 ⊡ m59 ⊞ 1 ⊡ m61 ⊞ 1 ⊡ m63 ⊞ 1 ⊡ m73 ⊞ 1 ⊡ m74 ⊞ (-1) ⊡ m75 ⊞ (-1) ⊡ m77 ⊞ (-1) ⊡ m79 ⊞ (-1) ⊡ m105 ⊞ (-1) ⊡ m106 ⊞ 1 ⊡ m107 ⊞ 1 ⊡ m109 ⊞ 1 ⊡ m111 ⊞ (-1) ⊡ m161 ⊞ (-1) ⊡ m162 ⊞ 1 ⊡ m163 ⊞ 1 ⊡ m165 ⊞ 1 ⊡ m167
  let c17 : R := (-1) ⊡ m2 ⊞ 1 ⊡ m3 ⊞ 1 ⊡ m4 ⊞ 1 ⊡ m7 ⊞ 1 ⊡ m18 ⊞ (-1) ⊡ m19 ⊞ (-1) ⊡ m20 ⊞ (-1) ⊡ m23 ⊞ 1 ⊡ m34 ⊞ (-1) ⊡ m35 ⊞ (-1) ⊡ m36 ⊞ (-1) ⊡ m39 ⊞ 1 ⊡ m50 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m52 ⊞ (-1) ⊡ m55 ⊞ (-1) ⊡ m58 ⊞ 1 ⊡ m59 ⊞ 1 ⊡ m60 ⊞ 1 ⊡ m63 ⊞ 1 ⊡ m74 ⊞ (-1) ⊡ m75 ⊞ (-1) ⊡ m76 ⊞ (-1) ⊡ m79 ⊞ (-1) ⊡ m106 ⊞ 1 ⊡ m107 ⊞ 1 ⊡ m108 ⊞ 1 ⊡ m111 ⊞ (-1) ⊡ m162 ⊞ 1 ⊡ m163 ⊞ 1 ⊡ m164 ⊞ 1 ⊡ m167
  let c18 : R := 1 ⊡ m0 ⊞ 1 ⊡ m3 ⊞ (-1) ⊡ m4 ⊞ 1 ⊡ m6 ⊞ (-1) ⊡ m7 ⊞ (-1) ⊡ m16 ⊞ (-1) ⊡ m19 ⊞ 1 ⊡ m20 ⊞ (-1) ⊡ m22 ⊞ 1 ⊡ m23 ⊞ 1 ⊡ m32 ⊞ 1 ⊡ m35 ⊞ (-1) ⊡ m36 ⊞ 1 ⊡ m38 ⊞ (-1) ⊡ m39 ⊞ 1 ⊡ m48 ⊞ 1 ⊡ m51 ⊞ (-1) ⊡ m52 ⊞ 1 ⊡ m54 ⊞ (-1) ⊡ m55 ⊞ 1 ⊡ m56 ⊞ 1 ⊡ m59 ⊞ (-1) ⊡ m60 ⊞ 1 ⊡ m62 ⊞ (-1) ⊡ m63 ⊞ (-1) ⊡ m72 ⊞ (-1) ⊡ m75 ⊞ 1 ⊡ m76 ⊞ (-1) ⊡ m78 ⊞ 1 ⊡ m79 ⊞ (-1) ⊡ m104 ⊞ (-1) ⊡ m107 ⊞ 1 ⊡ m108 ⊞ (-1) ⊡ m110 ⊞ 1 ⊡ m111 ⊞ (-1) ⊡ m160 ⊞ (-1) ⊡ m163 ⊞ 1 ⊡ m164 ⊞ (-1) ⊡ m166 ⊞ 1 ⊡ m167
  let c19 : R := (-1) ⊡ m1 ⊞ 1 ⊡ m3 ⊞ 1 ⊡ m6 ⊞ (-1) ⊡ m7 ⊞ 1 ⊡ m17 ⊞ (-1) ⊡ m19 ⊞ (-1) ⊡ m22 ⊞ 1 ⊡ m23 ⊞ (-1) ⊡ m33 ⊞ 1 ⊡ m35 ⊞ 1 ⊡ m38 ⊞ (-1) ⊡ m39 ⊞ (-1) ⊡ m49 ⊞ 1 ⊡ m51 ⊞ 1 ⊡ m54 ⊞ (-1) ⊡ m55 ⊞ (-1) ⊡ m57 ⊞ 1 ⊡ m59 ⊞ 1 ⊡ m62 ⊞ (-1) ⊡ m63 ⊞ 1 ⊡ m73 ⊞ (-1) ⊡ m75 ⊞ (-1) ⊡ m78 ⊞ 1 ⊡ m79 ⊞ 1 ⊡ m105 ⊞ (-1) ⊡ m107 ⊞ (-1) ⊡ m110 ⊞ 1 ⊡ m111 ⊞ 1 ⊡ m161 ⊞ (-1) ⊡ m163 ⊞ (-1) ⊡ m166 ⊞ 1 ⊡ m167
  let c20 : R := 2 ⊡ m8 ⊞ 2 ⊡ m11 ⊞ (-2) ⊡ m12 ⊞ 2 ⊡ m14 ⊞ (-2) ⊡ m15 ⊞ (-1) ⊡ m16 ⊞ (-1) ⊡ m19 ⊞ 1 ⊡ m20 ⊞ (-1) ⊡ m22 ⊞ 1 ⊡ m23 ⊞ (-2) ⊡ m24 ⊞ (-2) ⊡ m27 ⊞ 2 ⊡ m28 ⊞ (-2) ⊡ m30 ⊞ 2 ⊡ m31 ⊞ (-4) ⊡ m40 ⊞ (-4) ⊡ m43 ⊞ 4 ⊡ m44 ⊞ (-4) ⊡ m46 ⊞ 4 ⊡ m47 ⊞ (-1) ⊡ m48 ⊞ (-1) ⊡ m51 ⊞ 1 ⊡ m52 ⊞ (-1) ⊡ m54 ⊞ 1 ⊡ m55 ⊞ 2 ⊡ m64 ⊞ 2 ⊡ m67 ⊞ (-2) ⊡ m68 ⊞ 2 ⊡ m70 ⊞ (-2) ⊡ m71 ⊞ 1 ⊡ m72 ⊞ 1 ⊡ m75 ⊞ (-1) ⊡ m76 ⊞ 1 ⊡ m78 ⊞ (-1) ⊡ m79 ⊞ (-2) ⊡ m88 ⊞ (-2) ⊡ m91 ⊞ 2 ⊡ m92 ⊞ (-2) ⊡ m94 ⊞ 2 ⊡ m95 ⊞ (-4) ⊡ m96 ⊞ (-4) ⊡ m99 ⊞ 4 ⊡ m100 ⊞ (-4) ⊡ m102 ⊞ 4 ⊡ m103 ⊞ (-1) ⊡ m112 ⊞ (-1) ⊡ m115 ⊞ 1 ⊡ m116 ⊞ (-1) ⊡ m118 ⊞ 1 ⊡ m119 ⊞ (-1) ⊡ m120 ⊞ (-1) ⊡ m123 ⊞ 1 ⊡ m124 ⊞ (-1) ⊡ m126 ⊞ 1 ⊡ m127 ⊞ 2 ⊡ m128 ⊞ 2 ⊡ m131 ⊞ (-2) ⊡ m132 ⊞ 2 ⊡ m134 ⊞ (-2) ⊡ m135 ⊞ 4 ⊡ m136 ⊞ 4 ⊡ m139 ⊞ (-4) ⊡ m140 ⊞ 4 ⊡ m142 ⊞ (-4) ⊡ m143 ⊞ (-1) ⊡ m144 ⊞ (-1) ⊡ m147 ⊞ 1 ⊡ m148 ⊞ (-1) ⊡ m150 ⊞ 1 ⊡ m151 ⊞ (-1) ⊡ m152 ⊞ (-1) ⊡ m155 ⊞ 1 ⊡ m156 ⊞ (-1) ⊡ m158 ⊞ 1 ⊡ m159 ⊞ 1 ⊡ m160 ⊞ 1 ⊡ m163 ⊞ (-1) ⊡ m164 ⊞ 1 ⊡ m166 ⊞ (-1) ⊡ m167
  let c21 : R := (-2) ⊡ m9 ⊞ 2 ⊡ m11 ⊞ 2 ⊡ m14 ⊞ (-2) ⊡ m15 ⊞ 1 ⊡ m17 ⊞ (-1) ⊡ m19 ⊞ (-1) ⊡ m22 ⊞ 1 ⊡ m23 ⊞ 2 ⊡ m25 ⊞ (-2) ⊡ m27 ⊞ (-2) ⊡ m30 ⊞ 2 ⊡ m31 ⊞ 4 ⊡ m41 ⊞ (-4) ⊡ m43 ⊞ (-4) ⊡ m46 ⊞ 4 ⊡ m47 ⊞ 1 ⊡ m49 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m54 ⊞ 1 ⊡ m55 ⊞ (-2) ⊡ m65 ⊞ 2 ⊡ m67 ⊞ 2 ⊡ m70 ⊞ (-2) ⊡ m71 ⊞ (-1) ⊡ m73 ⊞ 1 ⊡ m75 ⊞ 1 ⊡ m78 ⊞ (-1) ⊡ m79 ⊞ 2 ⊡ m89 ⊞ (-2) ⊡ m91 ⊞ (-2) ⊡ m94 ⊞ 2 ⊡ m95 ⊞ 4 ⊡ m97 ⊞ (-4) ⊡ m99 ⊞ (-4) ⊡ m102 ⊞ 4 ⊡ m103 ⊞ 1 ⊡ m113 ⊞ (-1) ⊡ m115 ⊞ (-1) ⊡ m118 ⊞ 1 ⊡ m119 ⊞ 1 ⊡ m121 ⊞ (-1) ⊡ m123 ⊞ (-1) ⊡ m126 ⊞ 1 ⊡ m127 ⊞ (-2) ⊡ m129 ⊞ 2 ⊡ m131 ⊞ 2 ⊡ m134 ⊞ (-2) ⊡ m135 ⊞ (-4) ⊡ m137 ⊞ 4 ⊡ m139 ⊞ 4 ⊡ m142 ⊞ (-4) ⊡ m143 ⊞ 1 ⊡ m145 ⊞ (-1) ⊡ m147 ⊞ (-1) ⊡ m150 ⊞ 1 ⊡ m151 ⊞ 1 ⊡ m153 ⊞ (-1) ⊡ m155 ⊞ (-1) ⊡ m158 ⊞ 1 ⊡ m159 ⊞ (-1) ⊡ m161 ⊞ 1 ⊡ m163 ⊞ 1 ⊡ m166 ⊞ (-1) ⊡ m167
  let c22 : R := (-2) ⊡ m9 ⊞ (-2) ⊡ m10 ⊞ 2 ⊡ m11 ⊞ 2 ⊡ m13 ⊞ 2 ⊡ m15 ⊞ (-1) ⊡ m17 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m21 ⊞ 1 ⊡ m23 ⊞ (-2) ⊡ m25 ⊞ (-2) ⊡ m26 ⊞ 2 ⊡ m27 ⊞ 2 ⊡ m29 ⊞ 2 ⊡ m31 ⊞ 1 ⊡ m49 ⊞ 1 ⊡ m50 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m53 ⊞ (-1) ⊡ m55 ⊞ 2 ⊡ m65 ⊞ 2 ⊡ m66 ⊞ (-2) ⊡ m67 ⊞ (-2) ⊡ m69 ⊞ (-2) ⊡ m71 ⊞ (-1) ⊡ m73 ⊞ (-1) ⊡ m74 ⊞ 1 ⊡ m75 ⊞ 1 ⊡ m77 ⊞ 1 ⊡ m79 ⊞ 2 ⊡ m89 ⊞ 2 ⊡ m90 ⊞ (-2) ⊡ m91 ⊞ (-2) ⊡ m93 ⊞ (-2) ⊡ m95 ⊞ (-1) ⊡ m113 ⊞ (-1) ⊡ m114 ⊞ 1 ⊡ m115 ⊞ 1 ⊡ m117 ⊞ 1 ⊡ m119 ⊞ 1 ⊡ m121 ⊞ 1 ⊡ m122 ⊞ (-1) ⊡ m123 ⊞ (-1) ⊡ m125 ⊞ (-1) ⊡ m127 ⊞ (-2) ⊡ m129 ⊞ (-2) ⊡ m130 ⊞ 2 ⊡ m131 ⊞ 2 ⊡ m133 ⊞ 2 ⊡ m135 ⊞ 1 ⊡ m145 ⊞ 1 ⊡ m146 ⊞ (-1) ⊡ m147 ⊞ (-1) ⊡ m149 ⊞ (-1) ⊡ m151 ⊞ (-1) ⊡ m153 ⊞ (-1) ⊡ m154 ⊞ 1 ⊡ m155 ⊞ 1 ⊡ m157 ⊞ 1 ⊡ m159 ⊞ 1 ⊡ m161 ⊞ 1 ⊡ m162 ⊞ (-1) ⊡ m163 ⊞ (-1) ⊡ m165 ⊞ (-1) ⊡ m167
  let c23 : R := (-2) ⊡ m10 ⊞ 2 ⊡ m11 ⊞ 2 ⊡ m12 ⊞ 2 ⊡ m15 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m20 ⊞ 1 ⊡ m23 ⊞ (-2) ⊡ m26 ⊞ 2 ⊡ m27 ⊞ 2 ⊡ m28 ⊞ 2 ⊡ m31 ⊞ 1 ⊡ m50 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m52 ⊞ (-1) ⊡ m55 ⊞ 2 ⊡ m66 ⊞ (-2) ⊡ m67 ⊞ (-2) ⊡ m68 ⊞ (-2) ⊡ m71 ⊞ (-1) ⊡ m74 ⊞ 1 ⊡ m75 ⊞ 1 ⊡ m76 ⊞ 1 ⊡ m79 ⊞ 2 ⊡ m90 ⊞ (-2) ⊡ m91 ⊞ (-2) ⊡ m92 ⊞ (-2) ⊡ m95 ⊞ (-1) ⊡ m114 ⊞ 1 ⊡ m115 ⊞ 1 ⊡ m116 ⊞ 1 ⊡ m119 ⊞ 1 ⊡ m122 ⊞ (-1) ⊡ m123 ⊞ (-1) ⊡ m124 ⊞ (-1) ⊡ m127 ⊞ (-2) ⊡ m130 ⊞ 2 ⊡ m131 ⊞ 2 ⊡ m132 ⊞ 2 ⊡ m135 ⊞ 1 ⊡ m146 ⊞ (-1) ⊡ m147 ⊞ (-1) ⊡ m148 ⊞ (-1) ⊡ m151 ⊞ (-1) ⊡ m154 ⊞ 1 ⊡ m155 ⊞ 1 ⊡ m156 ⊞ 1 ⊡ m159 ⊞ 1 ⊡ m162 ⊞ (-1) ⊡ m163 ⊞ (-1) ⊡ m164 ⊞ (-1) ⊡ m167
  let c24 : R := 1 ⊡ m0 ⊞ 1 ⊡ m3 ⊞ (-1) ⊡ m4 ⊞ 1 ⊡ m6 ⊞ (-1) ⊡ m7 ⊞ (-1) ⊡ m16 ⊞ (-1) ⊡ m19 ⊞ 1 ⊡ m20 ⊞ (-1) ⊡ m22 ⊞ 1 ⊡ m23 ⊞ (-1) ⊡ m32 ⊞ (-1) ⊡ m35 ⊞ 1 ⊡ m36 ⊞ (-1) ⊡ m38 ⊞ 1 ⊡ m39 ⊞ (-1) ⊡ m48 ⊞ (-1) ⊡ m51 ⊞ 1 ⊡ m52 ⊞ (-1) ⊡ m54 ⊞ 1 ⊡ m55 ⊞ 1 ⊡ m56 ⊞ 1 ⊡ m59 ⊞ (-1) ⊡ m60 ⊞ 1 ⊡ m62 ⊞ (-1) ⊡ m63 ⊞ 2 ⊡ m64 ⊞ 2 ⊡ m67 ⊞ (-2) ⊡ m68 ⊞ 2 ⊡ m70 ⊞ (-2) ⊡ m71 ⊞ (-1) ⊡ m72 ⊞ (-1) ⊡ m75 ⊞ 1 ⊡ m76 ⊞ (-1) ⊡ m78 ⊞ 1 ⊡ m79 ⊞ 2 ⊡ m80 ⊞ 2 ⊡ m83 ⊞ (-2) ⊡ m84 ⊞ 2 ⊡ m86 ⊞ (-2) ⊡ m87 ⊞ 2 ⊡ m88 ⊞ 2 ⊡ m91 ⊞ (-2) ⊡ m92 ⊞ 2 ⊡ m94 ⊞ (-2) ⊡ m95 ⊞ 1 ⊡ m104 ⊞ 1 ⊡ m107 ⊞ (-1) ⊡ m108 ⊞ 1 ⊡ m110 ⊞ (-1) ⊡ m111 ⊞ 2 ⊡ m128 ⊞ 2 ⊡ m131 ⊞ (-2) ⊡ m132 ⊞ 2 ⊡ m134 ⊞ (-2) ⊡ m135 ⊞ 1 ⊡ m160 ⊞ 1 ⊡ m163 ⊞ (-1) ⊡ m164 ⊞ 1 ⊡ m166 ⊞ (-1) ⊡ m167
  let c25 : R := (-1) ⊡ m1 ⊞ 1 ⊡ m3 ⊞ 1 ⊡ m6 ⊞ (-1) ⊡ m7 ⊞ 1 ⊡ m17 ⊞ (-1) ⊡ m19 ⊞ (-1) ⊡ m22 ⊞ 1 ⊡ m23 ⊞ 1 ⊡ m33 ⊞ (-1) ⊡ m35 ⊞ (-1) ⊡ m38 ⊞ 1 ⊡ m39 ⊞ 1 ⊡ m49 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m54 ⊞ 1 ⊡ m55 ⊞ (-1) ⊡ m57 ⊞ 1 ⊡ m59 ⊞ 1 ⊡ m62 ⊞ (-1) ⊡ m63 ⊞ (-2) ⊡ m65 ⊞ 2 ⊡ m67 ⊞ 2 ⊡ m70 ⊞ (-2) ⊡ m71 ⊞ 1 ⊡ m73 ⊞ (-1) ⊡ m75 ⊞ (-1) ⊡ m78 ⊞ 1 ⊡ m79 ⊞ (-2) ⊡ m81 ⊞ 2 ⊡ m83 ⊞ 2 ⊡ m86 ⊞ (-2) ⊡ m87 ⊞ (-2) ⊡ m89 ⊞ 2 ⊡ m91 ⊞ 2 ⊡ m94 ⊞ (-2) ⊡ m95 ⊞ (-1) ⊡ m105 ⊞ 1 ⊡ m107 ⊞ 1 ⊡ m110 ⊞ (-1) ⊡ m111 ⊞ (-2) ⊡ m129 ⊞ 2 ⊡ m131 ⊞ 2 ⊡ m134 ⊞ (-2) ⊡ m135 ⊞ (-1) ⊡ m161 ⊞ 1 ⊡ m163 ⊞ 1 ⊡ m166 ⊞ (-1) ⊡ m167
  let c26 : R := 1 ⊡ m1 ⊞ 1 ⊡ m2 ⊞ (-1) ⊡ m3 ⊞ (-1) ⊡ m5 ⊞ (-1) ⊡ m7 ⊞ (-1) ⊡ m17 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m21 ⊞ 1 ⊡ m23 ⊞ (-1) ⊡ m33 ⊞ (-1) ⊡ m34 ⊞ 1 ⊡ m35 ⊞ 1 ⊡ m37 ⊞ 1 ⊡ m39 ⊞ (-4) ⊡ m41 ⊞ (-4) ⊡ m42 ⊞ 4 ⊡ m43 ⊞ 4 ⊡ m45 ⊞ 4 ⊡ m47 ⊞ 1 ⊡ m49 ⊞ 1 ⊡ m50 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m53 ⊞ (-1) ⊡ m55 ⊞ (-1) ⊡ m57 ⊞ (-1) ⊡ m58 ⊞ 1 ⊡ m59 ⊞ 1 ⊡ m61 ⊞ 1 ⊡ m63 ⊞ 2 ⊡ m65 ⊞ 2 ⊡ m66 ⊞ (-2) ⊡ m67 ⊞ (-2) ⊡ m69 ⊞ (-2) ⊡ m71 ⊞ 1 ⊡ m73 ⊞ 1 ⊡ m74 ⊞ (-1) ⊡ m75 ⊞ (-1) ⊡ m77 ⊞ (-1) ⊡ m79 ⊞ 2 ⊡ m81 ⊞ 2 ⊡ m82 ⊞ (-2) ⊡ m83 ⊞ (-2) ⊡ m85 ⊞ (-2) ⊡ m87 ⊞ (-2) ⊡ m89 ⊞ (-2) ⊡ m90 ⊞ 2 ⊡ m91 ⊞ 2 ⊡ m93 ⊞ 2 ⊡ m95 ⊞ 4 ⊡ m97 ⊞ 4 ⊡ m98 ⊞ (-4) ⊡ m99 ⊞ (-4) ⊡ m101 ⊞ (-4) ⊡ m103 ⊞ (-1) ⊡ m105 ⊞ (-1) ⊡ m106 ⊞ 1 ⊡ m107 ⊞ 1 ⊡ m109 ⊞ 1 ⊡ m111 ⊞ (-2) ⊡ m129 ⊞ (-2) ⊡ m130 ⊞ 2 ⊡ m131 ⊞ 2 ⊡ m133 ⊞ 2 ⊡ m135 ⊞ 1 ⊡ m161 ⊞ 1 ⊡ m162 ⊞ (-1) ⊡ m163 ⊞ (-1) ⊡ m165 ⊞ (-1) ⊡ m167
  let c27 : R := 1 ⊡ m2 ⊞ (-1) ⊡ m3 ⊞ (-1) ⊡ m4 ⊞ (-1) ⊡ m7 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m20 ⊞ 1 ⊡ m23 ⊞ (-1) ⊡ m34 ⊞ 1 ⊡ m35 ⊞ 1 ⊡ m36 ⊞ 1 ⊡ m39 ⊞ (-4) ⊡ m42 ⊞ 4 ⊡ m43 ⊞ 4 ⊡ m44 ⊞ 4 ⊡ m47 ⊞ 1 ⊡ m50 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m52 ⊞ (-1) ⊡ m55 ⊞ (-1) ⊡ m58 ⊞ 1 ⊡ m59 ⊞ 1 ⊡ m60 ⊞ 1 ⊡ m63 ⊞ 2 ⊡ m66 ⊞ (-2) ⊡ m67 ⊞ (-2) ⊡ m68 ⊞ (-2) ⊡ m71 ⊞ 1 ⊡ m74 ⊞ (-1) ⊡ m75 ⊞ (-1) ⊡ m76 ⊞ (-1) ⊡ m79 ⊞ 2 ⊡ m82 ⊞ (-2) ⊡ m83 ⊞ (-2) ⊡ m84 ⊞ (-2) ⊡ m87 ⊞ (-2) ⊡ m90 ⊞ 2 ⊡ m91 ⊞ 2 ⊡ m92 ⊞ 2 ⊡ m95 ⊞ 4 ⊡ m98 ⊞ (-4) ⊡ m99 ⊞ (-4) ⊡ m100 ⊞ (-4) ⊡ m103 ⊞ (-1) ⊡ m106 ⊞ 1 ⊡ m107 ⊞ 1 ⊡ m108 ⊞ 1 ⊡ m111 ⊞ (-2) ⊡ m130 ⊞ 2 ⊡ m131 ⊞ 2 ⊡ m132 ⊞ 2 ⊡ m135 ⊞ 1 ⊡ m162 ⊞ (-1) ⊡ m163 ⊞ (-1) ⊡ m164 ⊞ (-1) ⊡ m167
  let c28 : R := (-1) ⊡ m17 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m21 ⊞ 1 ⊡ m23 ⊞ (-1) ⊡ m49 ⊞ (-1) ⊡ m50 ⊞ 1 ⊡ m51 ⊞ 1 ⊡ m53 ⊞ 1 ⊡ m55 ⊞ (-1) ⊡ m73 ⊞ (-1) ⊡ m74 ⊞ 1 ⊡ m75 ⊞ 1 ⊡ m77 ⊞ 1 ⊡ m79 ⊞ (-1) ⊡ m113 ⊞ (-1) ⊡ m114 ⊞ 1 ⊡ m115 ⊞ 1 ⊡ m117 ⊞ 1 ⊡ m119 ⊞ (-1) ⊡ m121 ⊞ (-1) ⊡ m122 ⊞ 1 ⊡ m123 ⊞ 1 ⊡ m125 ⊞ 1 ⊡ m127 ⊞ 1 ⊡ m145 ⊞ 1 ⊡ m146 ⊞ (-1) ⊡ m147 ⊞ (-1) ⊡ m149 ⊞ (-1) ⊡ m151 ⊞ 1 ⊡ m153 ⊞ 1 ⊡ m154 ⊞ (-1) ⊡ m155 ⊞ (-1) ⊡ m157 ⊞ (-1) ⊡ m159 ⊞ (-1) ⊡ m161 ⊞ (-1) ⊡ m162 ⊞ 1 ⊡ m163 ⊞ 1 ⊡ m165 ⊞ 1 ⊡ m167
  let c29 : R := (-1) ⊡ m18 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m20 ⊞ 1 ⊡ m23 ⊞ (-1) ⊡ m50 ⊞ 1 ⊡ m51 ⊞ 1 ⊡ m52 ⊞ 1 ⊡ m55 ⊞ (-1) ⊡ m74 ⊞ 1 ⊡ m75 ⊞ 1 ⊡ m76 ⊞ 1 ⊡ m79 ⊞ (-1) ⊡ m114 ⊞ 1 ⊡ m115 ⊞ 1 ⊡ m116 ⊞ 1 ⊡ m119 ⊞ (-1) ⊡ m122 ⊞ 1 ⊡ m123 ⊞ 1 ⊡ m124 ⊞ 1 ⊡ m127 ⊞ 1 ⊡ m146 ⊞ (-1) ⊡ m147 ⊞ (-1) ⊡ m148 ⊞ (-1) ⊡ m151 ⊞ 1 ⊡ m154 ⊞ (-1) ⊡ m155 ⊞ (-1) ⊡ m156 ⊞ (-1) ⊡ m159 ⊞ (-1) ⊡ m162 ⊞ 1 ⊡ m163 ⊞ 1 ⊡ m164 ⊞ 1 ⊡ m167
  let c30 : R := 1 ⊡ m16 ⊞ 1 ⊡ m19 ⊞ (-1) ⊡ m20 ⊞ 1 ⊡ m22 ⊞ (-1) ⊡ m23 ⊞ (-1) ⊡ m48 ⊞ (-1) ⊡ m51 ⊞ 1 ⊡ m52 ⊞ (-1) ⊡ m54 ⊞ 1 ⊡ m55 ⊞ 1 ⊡ m72 ⊞ 1 ⊡ m75 ⊞ (-1) ⊡ m76 ⊞ 1 ⊡ m78 ⊞ (-1) ⊡ m79 ⊞ 1 ⊡ m112 ⊞ 1 ⊡ m115 ⊞ (-1) ⊡ m116 ⊞ 1 ⊡ m118 ⊞ (-1) ⊡ m119 ⊞ (-1) ⊡ m120 ⊞ (-1) ⊡ m123 ⊞ 1 ⊡ m124 ⊞ (-1) ⊡ m126 ⊞ 1 ⊡ m127 ⊞ (-1) ⊡ m144 ⊞ (-1) ⊡ m147 ⊞ 1 ⊡ m148 ⊞ (-1) ⊡ m150 ⊞ 1 ⊡ m151 ⊞ 1 ⊡ m152 ⊞ 1 ⊡ m155 ⊞ (-1) ⊡ m156 ⊞ 1 ⊡ m158 ⊞ (-1) ⊡ m159 ⊞ (-1) ⊡ m160 ⊞ (-1) ⊡ m163 ⊞ 1 ⊡ m164 ⊞ (-1) ⊡ m166 ⊞ 1 ⊡ m167
  let c31 : R := (-1) ⊡ m17 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m22 ⊞ (-1) ⊡ m23 ⊞ 1 ⊡ m49 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m54 ⊞ 1 ⊡ m55 ⊞ (-1) ⊡ m73 ⊞ 1 ⊡ m75 ⊞ 1 ⊡ m78 ⊞ (-1) ⊡ m79 ⊞ (-1) ⊡ m113 ⊞ 1 ⊡ m115 ⊞ 1 ⊡ m118 ⊞ (-1) ⊡ m119 ⊞ 1 ⊡ m121 ⊞ (-1) ⊡ m123 ⊞ (-1) ⊡ m126 ⊞ 1 ⊡ m127 ⊞ 1 ⊡ m145 ⊞ (-1) ⊡ m147 ⊞ (-1) ⊡ m150 ⊞ 1 ⊡ m151 ⊞ (-1) ⊡ m153 ⊞ 1 ⊡ m155 ⊞ 1 ⊡ m158 ⊞ (-1) ⊡ m159 ⊞ 1 ⊡ m161 ⊞ (-1) ⊡ m163 ⊞ (-1) ⊡ m166 ⊞ 1 ⊡ m167
  ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩

def vecA {R : Type u} (p : InA R) : List R := [p.a0, p.a1, p.a2, p.a3, p.a4, p.a5, p.a6, p.a7, p.a8, p.a9, p.a10, p.a11, p.a12, p.a13, p.a14, p.a15, p.a16, p.a17, p.a18, p.a19, p.a20, p.a21, p.a22, p.a23, p.a24, p.a25, p.a26, p.a27, p.a28, p.a29, p.a30, p.a31]
def vecB {R : Type u} (q : InB R) : List R := [q.b0, q.b1, q.b2, q.b3, q.b4, q.b5, q.b6, q.b7, q.b8, q.b9, q.b10, q.b11, q.b12, q.b13, q.b14, q.b15, q.b16, q.b17, q.b18, q.b19, q.b20, q.b21, q.b22, q.b23, q.b24, q.b25, q.b26, q.b27, q.b28, q.b29, q.b30, q.b31]
private def u_r0 : List (Nat × Int) := [(0, 1), (1, -1), (2, 1), (3, -1), (8, -1), (9, 1), (10, -1), (11, 1), (16, 1), (17, -1), (18, -1), (19, 1), (24, 1), (25, -1), (26, -1), (27, 1)]
private def v_r0 : List (Nat × Int) := [(0, -1), (3, -1), (12, -1), (15, -1), (16, 1), (19, -1), (28, 1), (31, -1)]
private def u_r1 : List (Nat × Int) := [(0, -1), (1, 1), (10, 1), (11, -1), (18, 1), (19, -1), (24, -1), (25, 1)]
private def v_r1 : List (Nat × Int) := [(1, -1), (3, -1), (13, -1), (15, -1), (16, 1), (18, -1), (28, 1), (30, -1)]
private def u_r2 : List (Nat × Int) := [(3, -1), (9, 1), (16, 1), (26, -1)]
private def v_r2 : List (Nat × Int) := [(0, -1), (1, 1), (2, 1), (3, 1), (12, -1), (13, 1), (14, 1), (15, 1), (16, -1), (17, -1), (18, 1), (19, -1), (28, -1), (29, -1), (30, 1), (31, -1)]
private def u_r3 : List (Nat × Int) := [(1, 1), (3, 1), (9, -1), (11, -1), (16, -1), (18, 1), (24, -1), (26, 1)]
private def v_r3 : List (Nat × Int) := [(3, -1), (15, -1), (16, 1), (28, 1)]
private def u_r4 : List (Nat × Int) := [(2, -1), (3, 1), (8, 1), (9, -1), (16, -1), (17, 1), (26, 1), (27, -1)]
private def v_r4 : List (Nat × Int) := [(0, 1), (2, -1), (12, 1), (14, -1), (17, 1), (19, 1), (29, 1), (31, 1)]
private def u_r5 : List (Nat × Int) := [(0, 1), (1, -1), (2, 1), (3, -1), (8, -1), (9, 1), (10, -1), (11, 1), (16, 1), (17, -1), (18, -1), (19, 1), (24, 1), (25, -1), (26, -1), (27, 1)]
private def v_r5 : List (Nat × Int) := [(1, 1), (2, 1), (13, 1), (14, 1), (17, -1), (18, 1), (29, -1), (30, 1)]
private def u_r6 : List (Nat × Int) := [(0, -1), (10, 1), (19, -1), (25, 1)]
private def v_r6 : List (Nat × Int) := [(0, -1), (1, -1), (2, 1), (3, -1), (12, -1), (13, -1), (14, 1), (15, -1), (16, 1), (17, -1), (18, -1), (19, -1), (28, 1), (29, -1), (30, -1), (31, -1)]
private def u_r7 : List (Nat × Int) := [(0, 1), (2, 1), (8, -1), (10, -1), (17, -1), (19, 1), (25, -1), (27, 1)]
private def v_r7 : List (Nat × Int) := [(2, -1), (14, -1), (17, 1), (29, 1)]
private def u_r8 : List (Nat × Int) := [(2, 1), (3, -1), (4, -1), (5, 1), (10, 1), (11, -1), (12, -1), (13, 1), (18, -1), (19, 1), (20, 1), (21, -1), (26, 1), (27, -1), (28, -1), (29, 1)]
private def v_r8 : List (Nat × Int) := [(3, -1), (5, -1), (10, 1), (12, 1), (19, -1), (21, -1), (26, -1), (28, -1)]
private def u_r9 : List (Nat × Int) := [(10, -1), (11, 1), (12, 1), (13, -1), (18, 1), (19, -1), (20, -1), (21, 1)]
private def v_r9 : List (Nat × Int) := [(3, -1), (5, -1), (11, 1), (13, 1), (18, -1), (20, -1), (26, -1), (28, -1)]
private def u_r10 : List (Nat × Int) := [(3, -1), (5, 1), (26, 1), (28, -1)]
private def v_r10 : List (Nat × Int) := [(2, 1), (3, 1), (4, 1), (5, 1), (10, 1), (11, -1), (12, 1), (13, -1), (18, 1), (19, -1), (20, 1), (21, -1), (26, 1), (27, 1), (28, 1), (29, 1)]
private def u_r11 : List (Nat × Int) := [(3, 1), (5, -1), (11, 1), (13, -1), (18, 1), (20, -1), (26, -1), (28, 1)]
private def v_r11 : List (Nat × Int) := [(3, -1), (5, -1), (26, -1), (28, -1)]
private def u_r12 : List (Nat × Int) := [(2, -1), (3, 1), (4, 1), (5, -1), (26, -1), (27, 1), (28, 1), (29, -1)]
private def v_r12 : List (Nat × Int) := [(2, -1), (4, -1), (10, -1), (12, -1), (19, 1), (21, 1), (27, -1), (29, -1)]
private def u_r13 : List (Nat × Int) := [(2, 1), (3, -1), (4, -1), (5, 1), (10, 1), (11, -1), (12, -1), (13, 1), (18, -1), (19, 1), (20, 1), (21, -1), (26, 1), (27, -1), (28, -1), (29, 1)]
private def v_r13 : List (Nat × Int) := [(2, 1), (4, 1), (11, -1), (13, -1), (18, 1), (20, 1), (27, 1), (29, 1)]
private def u_r14 : List (Nat × Int) := [(10, -1), (12, 1), (19, -1), (21, 1)]
private def v_r14 : List (Nat × Int) := [(2, 1), (3, -1), (4, 1), (5, -1), (10, 1), (11, 1), (12, 1), (13, 1), (18, -1), (19, -1), (20, -1), (21, -1), (26, -1), (27, 1), (28, -1), (29, 1)]
private def u_r15 : List (Nat × Int) := [(2, 1), (4, -1), (10, 1), (12, -1), (19, 1), (21, -1), (27, -1), (29, 1)]
private def v_r15 : List (Nat × Int) := [(2, -1), (4, -1), (27, -1), (29, -1)]
private def u_r16 : List (Nat × Int) := [(0, 1), (1, -1), (2, 1), (3, -1), (4, -1), (5, 1), (6, -1), (7, 1), (8, -1), (9, 1), (10, -1), (11, 1), (12, 1), (13, -1), (14, 1), (15, -1), (16, 1), (17, -1), (18, -1), (19, 1), (20, 1), (21, -1), (22, -1), (23, 1), (24, 1), (25, -1), (26, -1), (27, 1), (28, 1), (29, -1), (30, -1), (31, 1)]
private def v_r16 : List (Nat × Int) := [(12, -1), (15, -1), (28, 1), (31, -1)]
private def u_r17 : List (Nat × Int) := [(0, -1), (1, 1), (6, 1), (7, -1), (10, 1), (11, -1), (12, -1), (13, 1), (18, 1), (19, -1), (20, -1), (21, 1), (24, -1), (25, 1), (30, 1), (31, -1)]
private def v_r17 : List (Nat × Int) := [(13, -1), (15, -1), (28, 1), (30, -1)]
private def u_r18 : List (Nat × Int) := [(3, -1), (5, 1), (9, 1), (15, -1), (16, 1), (22, -1), (26, -1), (28, 1)]
private def v_r18 : List (Nat × Int) := [(12, -1), (13, 1), (14, 1), (15, 1), (28, -1), (29, -1), (30, 1), (31, -1)]
private def u_r19 : List (Nat × Int) := [(1, 1), (3, 1), (5, -1), (7, -1), (9, -1), (11, -1), (13, 1), (15, 1), (16, -1), (18, 1), (20, -1), (22, 1), (24, -1), (26, 1), (28, -1), (30, 1)]
private def v_r19 : List (Nat × Int) := [(15, -1), (28, 1)]
private def u_r20 : List (Nat × Int) := [(2, -1), (3, 1), (4, 1), (5, -1), (8, 1), (9, -1), (14, -1), (15, 1), (16, -1), (17, 1), (22, 1), (23, -1), (26, 1), (27, -1), (28, -1), (29, 1)]
private def v_r20 : List (Nat × Int) := [(12, 1), (14, -1), (29, 1), (31, 1)]
private def u_r21 : List (Nat × Int) := [(0, 1), (1, -1), (2, 1), (3, -1), (4, -1), (5, 1), (6, -1), (7, 1), (8, -1), (9, 1), (10, -1), (11, 1), (12, 1), (13, -1), (14, 1), (15, -1), (16, 1), (17, -1), (18, -1), (19, 1), (20, 1), (21, -1), (22, -1), (23, 1), (24, 1), (25, -1), (26, -1), (27, 1), (28, 1), (29, -1), (30, -1), (31, 1)]
private def v_r21 : List (Nat × Int) := [(13, 1), (14, 1), (29, -1), (30, 1)]
private def u_r22 : List (Nat × Int) := [(0, -1), (6, 1), (10, 1), (12, -1), (19, -1), (21, 1), (25, 1), (31, -1)]
private def v_r22 : List (Nat × Int) := [(12, -1), (13, -1), (14, 1), (15, -1), (28, 1), (29, -1), (30, -1), (31, -1)]
private def u_r23 : List (Nat × Int) := [(0, 1), (2, 1), (4, -1), (6, -1), (8, -1), (10, -1), (12, 1), (14, 1), (17, -1), (19, 1), (21, -1), (23, 1), (25, -1), (27, 1), (29, -1), (31, 1)]
private def v_r23 : List (Nat × Int) := [(14, -1), (29, 1)]
private def u_r24 : List (Nat × Int) := [(0, 1), (1, -1), (8, -1), (9, 1), (16, 1), (17, -1), (24, 1), (25, -1)]
private def v_r24 : List (Nat × Int) := [(0, 1), (6, -1), (9, -1), (15, 1), (16, -1), (22, 1), (25, -1), (31, 1)]
private def u_r25 : List (Nat × Int) := [(0, -1), (1, 1), (24, -1), (25, 1)]
private def v_r25 : List (Nat × Int) := [(1, 1), (7, -1), (9, -1), (15, 1), (16, -1), (22, 1), (24, -1), (30, 1)]
private def u_r26 : List (Nat × Int) := [(9, 1), (16, 1)]
private def v_r26 : List (Nat × Int) := [(0, 1), (1, -1), (6, -1), (7, 1), (8, 1), (9, 1), (14, -1), (15, -1), (16, 1), (17, 1), (22, -1), (23, -1), (24, 1), (25, -1), (30, -1), (31, 1)]
private def u_r27 : List (Nat × Int) := [(1, 1), (9, -1), (16, -1), (24, -1)]
private def v_r27 : List (Nat × Int) := [(9, -1), (15, 1), (16, -1), (22, 1)]
private def u_r28 : List (Nat × Int) := [(8, 1), (9, -1), (16, -1), (17, 1)]
private def v_r28 : List (Nat × Int) := [(0, -1), (6, 1), (8, -1), (14, 1), (17, -1), (23, 1), (25, 1), (31, -1)]
private def u_r29 : List (Nat × Int) := [(0, 1), (1, -1), (8, -1), (9, 1), (16, 1), (17, -1), (24, 1), (25, -1)]
private def v_r29 : List (Nat × Int) := [(1, -1), (7, 1), (8, 1), (14, -1), (17, 1), (23, -1), (24, 1), (30, -1)]
private def u_r30 : List (Nat × Int) := [(0, -1), (25, 1)]
private def v_r30 : List (Nat × Int) := [(0, 1), (1, 1), (6, -1), (7, -1), (8, 1), (9, -1), (14, -1), (15, 1), (16, -1), (17, 1), (22, 1), (23, -1), (24, -1), (25, -1), (30, 1), (31, 1)]
private def u_r31 : List (Nat × Int) := [(0, 1), (8, -1), (17, -1), (25, -1)]
private def v_r31 : List (Nat × Int) := [(8, -1), (14, 1), (17, -1), (23, 1)]
private def u_r32 : List (Nat × Int) := [(0, 1), (1, -1), (2, -1), (3, 1), (12, -1), (13, 1), (14, 1), (15, -1), (16, 1), (17, -1), (18, 1), (19, -1), (28, -1), (29, 1), (30, -1), (31, 1)]
private def v_r32 : List (Nat × Int) := [(0, 1), (3, -1), (9, -1), (10, -1), (16, -1), (19, -1), (25, -1), (26, 1)]
private def u_r33 : List (Nat × Int) := [(0, -1), (1, 1), (12, 1), (13, -1), (18, -1), (19, 1), (30, 1), (31, -1)]
private def v_r33 : List (Nat × Int) := [(1, 1), (3, -1), (9, -1), (11, -1), (16, -1), (18, -1), (24, -1), (26, 1)]
private def u_r34 : List (Nat × Int) := [(3, 1), (15, -1), (16, 1), (28, -1)]
private def v_r34 : List (Nat × Int) := [(0, 1), (1, -1), (2, 1), (3, 1), (8, 1), (9, 1), (10, -1), (11, 1), (16, 1), (17, 1), (18, 1), (19, -1), (24, 1), (25, -1), (26, -1), (27, -1)]
private def u_r35 : List (Nat × Int) := [(1, 1), (3, -1), (13, -1), (15, 1), (16, -1), (18, -1), (28, 1), (30, 1)]
private def v_r35 : List (Nat × Int) := [(3, -1), (9, -1), (16, -1), (26, 1)]
private def u_r36 : List (Nat × Int) := [(2, 1), (3, -1), (14, -1), (15, 1), (16, -1), (17, 1), (28, 1), (29, -1)]
private def v_r36 : List (Nat × Int) := [(0, -1), (2, -1), (8, -1), (10, 1), (17, -1), (19, 1), (25, 1), (27, 1)]
private def u_r37 : List (Nat × Int) := [(0, 1), (1, -1), (2, -1), (3, 1), (12, -1), (13, 1), (14, 1), (15, -1), (16, 1), (17, -1), (18, 1), (19, -1), (28, -1), (29, 1), (30, -1), (31, 1)]
private def v_r37 : List (Nat × Int) := [(1, -1), (2, 1), (8, 1), (11, 1), (17, 1), (18, 1), (24, 1), (27, -1)]
private def u_r38 : List (Nat × Int) := [(0, -1), (12, 1), (19, 1), (31, -1)]
private def v_r38 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, -1), (8, 1), (9, -1), (10, -1), (11, -1), (16, -1), (17, 1), (18, -1), (19, -1), (24, -1), (25, -1), (26, 1), (27, -1)]
private def u_r39 : List (Nat × Int) := [(0, 1), (2, -1), (12, -1), (14, 1), (17, -1), (19, -1), (29, 1), (31, 1)]
private def v_r39 : List (Nat × Int) := [(2, -1), (8, -1), (17, -1), (27, 1)]
private def u_r40 : List (Nat × Int) := [(6, -1), (7, 1), (12, 1), (13, -1), (22, -1), (23, 1), (28, 1), (29, -1)]
private def v_r40 : List (Nat × Int) := [(6, 1), (12, 1), (22, -1), (28, -1)]
private def u_r41 : List (Nat × Int) := [(6, 1), (7, -1), (12, -1), (13, 1)]
private def v_r41 : List (Nat × Int) := [(7, 1), (13, 1), (22, -1), (28, -1)]
private def u_r42 : List (Nat × Int) := [(22, -1), (28, 1)]
private def v_r42 : List (Nat × Int) := [(6, 1), (7, -1), (12, 1), (13, -1), (22, 1), (23, 1), (28, 1), (29, 1)]
private def u_r43 : List (Nat × Int) := [(7, -1), (13, 1), (22, 1), (28, -1)]
private def v_r43 : List (Nat × Int) := [(22, -1), (28, -1)]
private def u_r44 : List (Nat × Int) := [(22, 1), (23, -1), (28, -1), (29, 1)]
private def v_r44 : List (Nat × Int) := [(6, -1), (12, -1), (23, -1), (29, -1)]
private def u_r45 : List (Nat × Int) := [(6, -1), (7, 1), (12, 1), (13, -1), (22, -1), (23, 1), (28, 1), (29, -1)]
private def v_r45 : List (Nat × Int) := [(7, -1), (13, -1), (23, 1), (29, 1)]
private def u_r46 : List (Nat × Int) := [(6, 1), (12, -1)]
private def v_r46 : List (Nat × Int) := [(6, 1), (7, 1), (12, 1), (13, 1), (22, -1), (23, 1), (28, -1), (29, 1)]
private def u_r47 : List (Nat × Int) := [(6, -1), (12, 1), (23, 1), (29, -1)]
private def v_r47 : List (Nat × Int) := [(23, -1), (29, -1)]
private def u_r48 : List (Nat × Int) := [(0, 1), (1, -1), (2, -1), (3, 1), (4, -1), (5, 1), (6, 1), (7, -1), (8, 1), (9, -1), (10, -1), (11, 1), (12, -1), (13, 1), (14, 1), (15, -1), (16, 1), (17, -1), (18, 1), (19, -1), (20, 1), (21, -1), (22, 1), (23, -1), (24, -1), (25, 1), (26, -1), (27, 1), (28, -1), (29, 1), (30, -1), (31, 1)]
private def v_r48 : List (Nat × Int) := [(9, 1), (10, 1), (25, 1), (26, -1)]
private def u_r49 : List (Nat × Int) := [(0, -1), (1, 1), (6, -1), (7, 1), (10, 1), (11, -1), (12, 1), (13, -1), (18, -1), (19, 1), (20, -1), (21, 1), (24, 1), (25, -1), (30, 1), (31, -1)]
private def v_r49 : List (Nat × Int) := [(9, 1), (11, 1), (24, 1), (26, -1)]
private def u_r50 : List (Nat × Int) := [(3, 1), (5, 1), (9, -1), (15, -1), (16, 1), (22, 1), (26, -1), (28, -1)]
private def v_r50 : List (Nat × Int) := [(8, -1), (9, -1), (10, 1), (11, -1), (24, -1), (25, 1), (26, 1), (27, 1)]
private def u_r51 : List (Nat × Int) := [(1, 1), (3, -1), (5, -1), (7, 1), (9, 1), (11, -1), (13, -1), (15, 1), (16, -1), (18, -1), (20, -1), (22, -1), (24, 1), (26, 1), (28, 1), (30, 1)]
private def v_r51 : List (Nat × Int) := [(9, 1), (26, -1)]
private def u_r52 : List (Nat × Int) := [(2, 1), (3, -1), (4, 1), (5, -1), (8, -1), (9, 1), (14, -1), (15, 1), (16, -1), (17, 1), (22, -1), (23, 1), (26, 1), (27, -1), (28, 1), (29, -1)]
private def v_r52 : List (Nat × Int) := [(8, 1), (10, -1), (25, -1), (27, -1)]
private def u_r53 : List (Nat × Int) := [(0, 1), (1, -1), (2, -1), (3, 1), (4, -1), (5, 1), (6, 1), (7, -1), (8, 1), (9, -1), (10, -1), (11, 1), (12, -1), (13, 1), (14, 1), (15, -1), (16, 1), (17, -1), (18, 1), (19, -1), (20, 1), (21, -1), (22, 1), (23, -1), (24, -1), (25, 1), (26, -1), (27, 1), (28, -1), (29, 1), (30, -1), (31, 1)]
private def v_r53 : List (Nat × Int) := [(8, -1), (11, -1), (24, -1), (27, 1)]
private def u_r54 : List (Nat × Int) := [(0, -1), (6, -1), (10, 1), (12, 1), (19, 1), (21, 1), (25, -1), (31, -1)]
private def v_r54 : List (Nat × Int) := [(8, -1), (9, 1), (10, 1), (11, 1), (24, 1), (25, 1), (26, -1), (27, 1)]
private def u_r55 : List (Nat × Int) := [(0, 1), (2, -1), (4, -1), (6, 1), (8, 1), (10, -1), (12, -1), (14, 1), (17, -1), (19, -1), (21, -1), (23, -1), (25, 1), (27, 1), (29, 1), (31, 1)]
private def v_r55 : List (Nat × Int) := [(8, 1), (27, -1)]
private def u_r56 : List (Nat × Int) := [(4, 1), (5, -1), (6, 1), (7, -1), (8, -1), (9, 1), (10, -1), (11, 1), (20, -1), (21, 1), (22, 1), (23, -1), (24, 1), (25, -1), (26, -1), (27, 1)]
private def v_r56 : List (Nat × Int) := [(5, -1), (6, 1), (12, 1), (15, 1), (21, -1), (22, -1), (28, -1), (31, 1)]
private def u_r57 : List (Nat × Int) := [(6, -1), (7, 1), (10, 1), (11, -1), (20, 1), (21, -1), (24, -1), (25, 1)]
private def v_r57 : List (Nat × Int) := [(5, -1), (7, 1), (13, 1), (15, 1), (20, -1), (22, -1), (28, -1), (30, 1)]
private def u_r58 : List (Nat × Int) := [(5, -1), (9, 1), (22, 1), (26, -1)]
private def v_r58 : List (Nat × Int) := [(4, 1), (5, 1), (6, 1), (7, -1), (12, 1), (13, -1), (14, -1), (15, -1), (20, 1), (21, -1), (22, 1), (23, 1), (28, 1), (29, 1), (30, -1), (31, 1)]
private def u_r59 : List (Nat × Int) := [(5, 1), (7, 1), (9, -1), (11, -1), (20, 1), (22, -1), (24, -1), (26, 1)]
private def v_r59 : List (Nat × Int) := [(5, -1), (15, 1), (22, -1), (28, -1)]
private def u_r60 : List (Nat × Int) := [(4, -1), (5, 1), (8, 1), (9, -1), (22, -1), (23, 1), (26, 1), (27, -1)]
private def v_r60 : List (Nat × Int) := [(4, -1), (6, -1), (12, -1), (14, 1), (21, 1), (23, -1), (29, -1), (31, -1)]
private def u_r61 : List (Nat × Int) := [(4, 1), (5, -1), (6, 1), (7, -1), (8, -1), (9, 1), (10, -1), (11, 1), (20, -1), (21, 1), (22, 1), (23, -1), (24, 1), (25, -1), (26, -1), (27, 1)]
private def v_r61 : List (Nat × Int) := [(4, 1), (7, -1), (13, -1), (14, -1), (20, 1), (23, 1), (29, 1), (30, -1)]
private def u_r62 : List (Nat × Int) := [(6, -1), (10, 1), (21, -1), (25, 1)]
private def v_r62 : List (Nat × Int) := [(4, 1), (5, -1), (6, 1), (7, 1), (12, 1), (13, 1), (14, -1), (15, 1), (20, -1), (21, -1), (22, -1), (23, 1), (28, -1), (29, 1), (30, 1), (31, 1)]
private def u_r63 : List (Nat × Int) := [(4, 1), (6, 1), (8, -1), (10, -1), (21, 1), (23, -1), (25, -1), (27, 1)]
private def v_r63 : List (Nat × Int) := [(4, -1), (14, 1), (23, -1), (29, -1)]
private def u_r64 : List (Nat × Int) := [(0, -1), (1, 1), (6, -1), (7, 1), (8, 1), (9, -1), (14, 1), (15, -1), (16, -1), (17, 1), (22, -1), (23, 1), (24, -1), (25, 1), (30, -1), (31, 1)]
private def v_r64 : List (Nat × Int) := [(0, -1), (9, 1), (16, 1), (25, 1)]
private def u_r65 : List (Nat × Int) := [(0, 1), (1, -1), (6, 1), (7, -1), (24, 1), (25, -1), (30, 1), (31, -1)]
private def v_r65 : List (Nat × Int) := [(1, -1), (9, 1), (16, 1), (24, 1)]
private def u_r66 : List (Nat × Int) := [(9, -1), (15, -1), (16, -1), (22, -1)]
private def v_r66 : List (Nat × Int) := [(0, -1), (1, 1), (8, -1), (9, -1), (16, -1), (17, -1), (24, -1), (25, 1)]
private def u_r67 : List (Nat × Int) := [(1, -1), (7, -1), (9, 1), (15, 1), (16, 1), (22, 1), (24, 1), (30, 1)]
private def v_r67 : List (Nat × Int) := [(9, 1), (16, 1)]
private def u_r68 : List (Nat × Int) := [(8, -1), (9, 1), (14, -1), (15, 1), (16, 1), (17, -1), (22, 1), (23, -1)]
private def v_r68 : List (Nat × Int) := [(0, 1), (8, 1), (17, 1), (25, -1)]
private def u_r69 : List (Nat × Int) := [(0, -1), (1, 1), (6, -1), (7, 1), (8, 1), (9, -1), (14, 1), (15, -1), (16, -1), (17, 1), (22, -1), (23, 1), (24, -1), (25, 1), (30, -1), (31, 1)]
private def v_r69 : List (Nat × Int) := [(1, 1), (8, -1), (17, -1), (24, -1)]
private def u_r70 : List (Nat × Int) := [(0, 1), (6, 1), (25, -1), (31, -1)]
private def v_r70 : List (Nat × Int) := [(0, -1), (1, -1), (8, -1), (9, 1), (16, 1), (17, -1), (24, 1), (25, 1)]
private def u_r71 : List (Nat × Int) := [(0, -1), (6, -1), (8, 1), (14, 1), (17, 1), (23, 1), (25, 1), (31, 1)]
private def v_r71 : List (Nat × Int) := [(8, 1), (17, 1)]
private def u_r72 : List (Nat × Int) := [(8, -1), (9, 1), (10, -1), (11, 1), (24, 1), (25, -1), (26, -1), (27, 1)]
private def v_r72 : List (Nat × Int) := [(0, -1), (3, -1), (5, -1), (6, 1), (9, -1), (10, 1), (12, 1), (15, 1), (16, 1), (19, -1), (21, -1), (22, -1), (25, -1), (26, -1), (28, -1), (31, 1)]
private def u_r73 : List (Nat × Int) := [(10, 1), (11, -1), (24, -1), (25, 1)]
private def v_r73 : List (Nat × Int) := [(1, -1), (3, -1), (5, -1), (7, 1), (9, -1), (11, 1), (13, 1), (15, 1), (16, 1), (18, -1), (20, -1), (22, -1), (24, -1), (26, -1), (28, -1), (30, 1)]
private def u_r74 : List (Nat × Int) := [(9, 1), (26, -1)]
private def v_r74 : List (Nat × Int) := [(0, -1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, -1), (8, 1), (9, 1), (10, 1), (11, -1), (12, 1), (13, -1), (14, -1), (15, -1), (16, -1), (17, -1), (18, 1), (19, -1), (20, 1), (21, -1), (22, 1), (23, 1), (24, 1), (25, -1), (26, 1), (27, 1), (28, 1), (29, 1), (30, -1), (31, 1)]
private def u_r75 : List (Nat × Int) := [(9, -1), (11, -1), (24, -1), (26, 1)]
private def v_r75 : List (Nat × Int) := [(3, -1), (5, -1), (9, -1), (15, 1), (16, 1), (22, -1), (26, -1), (28, -1)]
private def u_r76 : List (Nat × Int) := [(8, 1), (9, -1), (26, 1), (27, -1)]
private def v_r76 : List (Nat × Int) := [(0, 1), (2, -1), (4, -1), (6, -1), (8, -1), (10, -1), (12, -1), (14, 1), (17, 1), (19, 1), (21, 1), (23, -1), (25, 1), (27, -1), (29, -1), (31, -1)]
private def u_r77 : List (Nat × Int) := [(8, -1), (9, 1), (10, -1), (11, 1), (24, 1), (25, -1), (26, -1), (27, 1)]
private def v_r77 : List (Nat × Int) := [(1, 1), (2, 1), (4, 1), (7, -1), (8, 1), (11, -1), (13, -1), (14, -1), (17, -1), (18, 1), (20, 1), (23, 1), (24, 1), (27, 1), (29, 1), (30, -1)]
private def u_r78 : List (Nat × Int) := [(10, 1), (25, 1)]
private def v_r78 : List (Nat × Int) := [(0, -1), (1, -1), (2, 1), (3, -1), (4, 1), (5, -1), (6, 1), (7, 1), (8, 1), (9, -1), (10, 1), (11, 1), (12, 1), (13, 1), (14, -1), (15, 1), (16, 1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, 1), (24, -1), (25, -1), (26, -1), (27, 1), (28, -1), (29, 1), (30, 1), (31, 1)]
private def u_r79 : List (Nat × Int) := [(8, -1), (10, -1), (25, -1), (27, 1)]
private def v_r79 : List (Nat × Int) := [(2, -1), (4, -1), (8, -1), (14, 1), (17, 1), (23, -1), (27, -1), (29, -1)]
private def u_r80 : List (Nat × Int) := [(6, 1), (7, -1), (14, -1), (15, 1), (22, 1), (23, -1), (30, 1), (31, -1)]
private def v_r80 : List (Nat × Int) := [(0, -1), (6, -1), (9, 1), (15, 1), (16, 1), (22, 1), (25, 1), (31, 1)]
private def u_r81 : List (Nat × Int) := [(6, -1), (7, 1), (30, -1), (31, 1)]
private def v_r81 : List (Nat × Int) := [(1, -1), (7, -1), (9, 1), (15, 1), (16, 1), (22, 1), (24, 1), (30, 1)]
private def u_r82 : List (Nat × Int) := [(15, 1), (22, 1)]
private def v_r82 : List (Nat × Int) := [(0, -1), (1, 1), (6, -1), (7, 1), (8, -1), (9, -1), (14, -1), (15, -1), (16, -1), (17, -1), (22, -1), (23, -1), (24, -1), (25, 1), (30, -1), (31, 1)]
private def u_r83 : List (Nat × Int) := [(7, 1), (15, -1), (22, -1), (30, -1)]
private def v_r83 : List (Nat × Int) := [(9, 1), (15, 1), (16, 1), (22, 1)]
private def u_r84 : List (Nat × Int) := [(14, 1), (15, -1), (22, -1), (23, 1)]
private def v_r84 : List (Nat × Int) := [(0, 1), (6, 1), (8, 1), (14, 1), (17, 1), (23, 1), (25, -1), (31, -1)]
private def u_r85 : List (Nat × Int) := [(6, 1), (7, -1), (14, -1), (15, 1), (22, 1), (23, -1), (30, 1), (31, -1)]
private def v_r85 : List (Nat × Int) := [(1, 1), (7, 1), (8, -1), (14, -1), (17, -1), (23, -1), (24, -1), (30, -1)]
private def u_r86 : List (Nat × Int) := [(6, -1), (31, 1)]
private def v_r86 : List (Nat × Int) := [(0, -1), (1, -1), (6, -1), (7, -1), (8, -1), (9, 1), (14, -1), (15, 1), (16, 1), (17, -1), (22, 1), (23, -1), (24, 1), (25, 1), (30, 1), (31, 1)]
private def u_r87 : List (Nat × Int) := [(6, 1), (14, -1), (23, -1), (31, -1)]
private def v_r87 : List (Nat × Int) := [(8, 1), (14, 1), (17, 1), (23, 1)]
private def u_r88 : List (Nat × Int) := [(4, 1), (5, -1), (12, 1), (13, -1), (20, -1), (21, 1), (28, 1), (29, -1)]
private def v_r88 : List (Nat × Int) := [(5, 1), (12, -1), (21, 1), (28, 1)]
private def u_r89 : List (Nat × Int) := [(12, -1), (13, 1), (20, 1), (21, -1)]
private def v_r89 : List (Nat × Int) := [(5, 1), (13, -1), (20, 1), (28, 1)]
private def u_r90 : List (Nat × Int) := [(5, -1), (28, 1)]
private def v_r90 : List (Nat × Int) := [(4, -1), (5, -1), (12, -1), (13, 1), (20, -1), (21, 1), (28, -1), (29, -1)]
private def u_r91 : List (Nat × Int) := [(5, 1), (13, 1), (20, 1), (28, -1)]
private def v_r91 : List (Nat × Int) := [(5, 1), (28, 1)]
private def u_r92 : List (Nat × Int) := [(4, -1), (5, 1), (28, -1), (29, 1)]
private def v_r92 : List (Nat × Int) := [(4, 1), (12, 1), (21, -1), (29, 1)]
private def u_r93 : List (Nat × Int) := [(4, 1), (5, -1), (12, 1), (13, -1), (20, -1), (21, 1), (28, 1), (29, -1)]
private def v_r93 : List (Nat × Int) := [(4, -1), (13, 1), (20, -1), (29, -1)]
private def u_r94 : List (Nat × Int) := [(12, -1), (21, -1)]
private def v_r94 : List (Nat × Int) := [(4, -1), (5, 1), (12, -1), (13, -1), (20, 1), (21, 1), (28, 1), (29, -1)]
private def u_r95 : List (Nat × Int) := [(4, 1), (12, 1), (21, 1), (29, -1)]
private def v_r95 : List (Nat × Int) := [(4, 1), (29, 1)]
private def u_r96 : List (Nat × Int) := [(2, -1), (3, 1), (8, 1), (9, -1), (18, 1), (19, -1), (24, -1), (25, 1)]
private def v_r96 : List (Nat × Int) := [(3, -1), (9, -1), (19, -1), (25, -1)]
private def u_r97 : List (Nat × Int) := [(18, -1), (19, 1), (24, 1), (25, -1)]
private def v_r97 : List (Nat × Int) := [(3, -1), (9, -1), (18, -1), (24, -1)]
private def u_r98 : List (Nat × Int) := [(3, 1), (9, -1)]
private def v_r98 : List (Nat × Int) := [(2, 1), (3, 1), (8, 1), (9, 1), (18, 1), (19, -1), (24, 1), (25, -1)]
private def u_r99 : List (Nat × Int) := [(3, -1), (9, 1), (18, -1), (24, 1)]
private def v_r99 : List (Nat × Int) := [(3, -1), (9, -1)]
private def u_r100 : List (Nat × Int) := [(2, 1), (3, -1), (8, -1), (9, 1)]
private def v_r100 : List (Nat × Int) := [(2, -1), (8, -1), (19, 1), (25, 1)]
private def u_r101 : List (Nat × Int) := [(2, -1), (3, 1), (8, 1), (9, -1), (18, 1), (19, -1), (24, -1), (25, 1)]
private def v_r101 : List (Nat × Int) := [(2, 1), (8, 1), (18, 1), (24, 1)]
private def u_r102 : List (Nat × Int) := [(19, 1), (25, -1)]
private def v_r102 : List (Nat × Int) := [(2, 1), (3, -1), (8, 1), (9, -1), (18, -1), (19, -1), (24, -1), (25, -1)]
private def u_r103 : List (Nat × Int) := [(2, -1), (8, 1), (19, -1), (25, 1)]
private def v_r103 : List (Nat × Int) := [(2, -1), (8, -1)]
private def u_r104 : List (Nat × Int) := [(4, -1), (5, 1), (6, 1), (7, -1), (12, -1), (13, 1), (14, 1), (15, -1), (20, 1), (21, -1), (22, 1), (23, -1), (28, -1), (29, 1), (30, -1), (31, 1)]
private def v_r104 : List (Nat × Int) := [(5, 1), (6, 1), (9, 1), (10, 1), (21, 1), (22, -1), (25, 1), (26, -1)]
private def u_r105 : List (Nat × Int) := [(6, -1), (7, 1), (12, 1), (13, -1), (20, -1), (21, 1), (30, 1), (31, -1)]
private def v_r105 : List (Nat × Int) := [(5, 1), (7, 1), (9, 1), (11, 1), (20, 1), (22, -1), (24, 1), (26, -1)]
private def u_r106 : List (Nat × Int) := [(5, 1), (15, -1), (22, 1), (28, -1)]
private def v_r106 : List (Nat × Int) := [(4, -1), (5, -1), (6, 1), (7, -1), (8, -1), (9, -1), (10, 1), (11, -1), (20, -1), (21, 1), (22, 1), (23, 1), (24, -1), (25, 1), (26, 1), (27, 1)]
private def u_r107 : List (Nat × Int) := [(5, -1), (7, 1), (13, -1), (15, 1), (20, -1), (22, -1), (28, 1), (30, 1)]
private def v_r107 : List (Nat × Int) := [(5, 1), (9, 1), (22, -1), (26, -1)]
private def u_r108 : List (Nat × Int) := [(4, 1), (5, -1), (14, -1), (15, 1), (22, -1), (23, 1), (28, 1), (29, -1)]
private def v_r108 : List (Nat × Int) := [(4, 1), (6, -1), (8, 1), (10, -1), (21, -1), (23, -1), (25, -1), (27, -1)]
private def u_r109 : List (Nat × Int) := [(4, -1), (5, 1), (6, 1), (7, -1), (12, -1), (13, 1), (14, 1), (15, -1), (20, 1), (21, -1), (22, 1), (23, -1), (28, -1), (29, 1), (30, -1), (31, 1)]
private def v_r109 : List (Nat × Int) := [(4, -1), (7, -1), (8, -1), (11, -1), (20, -1), (23, 1), (24, -1), (27, 1)]
private def u_r110 : List (Nat × Int) := [(6, -1), (12, 1), (21, 1), (31, -1)]
private def v_r110 : List (Nat × Int) := [(4, -1), (5, 1), (6, 1), (7, 1), (8, -1), (9, 1), (10, 1), (11, 1), (20, 1), (21, 1), (22, -1), (23, 1), (24, 1), (25, 1), (26, -1), (27, 1)]
private def u_r111 : List (Nat × Int) := [(4, -1), (6, 1), (12, -1), (14, 1), (21, -1), (23, -1), (29, 1), (31, 1)]
private def v_r111 : List (Nat × Int) := [(4, 1), (8, 1), (23, -1), (27, -1)]
private def u_r112 : List (Nat × Int) := [(4, -1), (5, 1), (6, -1), (7, 1), (12, 1), (13, -1), (14, 1), (15, -1), (20, 1), (21, -1), (22, -1), (23, 1), (28, 1), (29, -1), (30, -1), (31, 1)]
private def v_r112 : List (Nat × Int) := [(0, -1), (3, -1), (12, 1), (15, 1), (16, 1), (19, -1), (28, -1), (31, 1)]
private def u_r113 : List (Nat × Int) := [(6, 1), (7, -1), (12, -1), (13, 1), (20, -1), (21, 1), (30, 1), (31, -1)]
private def v_r113 : List (Nat × Int) := [(1, -1), (3, -1), (13, 1), (15, 1), (16, 1), (18, -1), (28, -1), (30, 1)]
private def u_r114 : List (Nat × Int) := [(5, 1), (15, -1), (22, -1), (28, 1)]
private def v_r114 : List (Nat × Int) := [(0, -1), (1, 1), (2, 1), (3, 1), (12, 1), (13, -1), (14, -1), (15, -1), (16, -1), (17, -1), (18, 1), (19, -1), (28, 1), (29, 1), (30, -1), (31, 1)]
private def u_r115 : List (Nat × Int) := [(5, -1), (7, -1), (13, 1), (15, 1), (20, -1), (22, 1), (28, -1), (30, 1)]
private def v_r115 : List (Nat × Int) := [(3, -1), (15, 1), (16, 1), (28, -1)]
private def u_r116 : List (Nat × Int) := [(4, 1), (5, -1), (14, -1), (15, 1), (22, 1), (23, -1), (28, -1), (29, 1)]
private def v_r116 : List (Nat × Int) := [(0, 1), (2, -1), (12, -1), (14, 1), (17, 1), (19, 1), (29, -1), (31, -1)]
private def u_r117 : List (Nat × Int) := [(4, -1), (5, 1), (6, -1), (7, 1), (12, 1), (13, -1), (14, 1), (15, -1), (20, 1), (21, -1), (22, -1), (23, 1), (28, 1), (29, -1), (30, -1), (31, 1)]
private def v_r117 : List (Nat × Int) := [(1, 1), (2, 1), (13, -1), (14, -1), (17, -1), (18, 1), (29, 1), (30, -1)]
private def u_r118 : List (Nat × Int) := [(6, 1), (12, -1), (21, 1), (31, -1)]
private def v_r118 : List (Nat × Int) := [(0, -1), (1, -1), (2, 1), (3, -1), (12, 1), (13, 1), (14, -1), (15, 1), (16, 1), (17, -1), (18, -1), (19, -1), (28, -1), (29, 1), (30, 1), (31, 1)]
private def u_r119 : List (Nat × Int) := [(4, -1), (6, -1), (12, 1), (14, 1), (21, -1), (23, 1), (29, -1), (31, 1)]
private def v_r119 : List (Nat × Int) := [(2, -1), (14, 1), (17, 1), (29, -1)]
private def u_r120 : List (Nat × Int) := [(0, 1), (1, -1), (2, -1), (3, 1), (8, 1), (9, -1), (10, -1), (11, 1), (16, 1), (17, -1), (18, 1), (19, -1), (24, -1), (25, 1), (26, -1), (27, 1)]
private def v_r120 : List (Nat × Int) := [(5, 1), (6, 1), (9, -1), (10, -1), (21, 1), (22, -1), (25, -1), (26, 1)]
private def u_r121 : List (Nat × Int) := [(0, -1), (1, 1), (10, 1), (11, -1), (18, -1), (19, 1), (24, 1), (25, -1)]
private def v_r121 : List (Nat × Int) := [(5, 1), (7, 1), (9, -1), (11, -1), (20, 1), (22, -1), (24, -1), (26, 1)]
private def u_r122 : List (Nat × Int) := [(3, 1), (9, -1), (16, 1), (26, -1)]
private def v_r122 : List (Nat × Int) := [(4, -1), (5, -1), (6, 1), (7, -1), (8, 1), (9, 1), (10, -1), (11, 1), (20, -1), (21, 1), (22, 1), (23, 1), (24, 1), (25, -1), (26, -1), (27, -1)]
private def u_r123 : List (Nat × Int) := [(1, 1), (3, -1), (9, 1), (11, -1), (16, -1), (18, -1), (24, 1), (26, 1)]
private def v_r123 : List (Nat × Int) := [(5, 1), (9, -1), (22, -1), (26, 1)]
private def u_r124 : List (Nat × Int) := [(2, 1), (3, -1), (8, -1), (9, 1), (16, -1), (17, 1), (26, 1), (27, -1)]
private def v_r124 : List (Nat × Int) := [(4, 1), (6, -1), (8, -1), (10, 1), (21, -1), (23, -1), (25, 1), (27, 1)]
private def u_r125 : List (Nat × Int) := [(0, 1), (1, -1), (2, -1), (3, 1), (8, 1), (9, -1), (10, -1), (11, 1), (16, 1), (17, -1), (18, 1), (19, -1), (24, -1), (25, 1), (26, -1), (27, 1)]
private def v_r125 : List (Nat × Int) := [(4, -1), (7, -1), (8, 1), (11, 1), (20, -1), (23, 1), (24, 1), (27, -1)]
private def u_r126 : List (Nat × Int) := [(0, -1), (10, 1), (19, 1), (25, -1)]
private def v_r126 : List (Nat × Int) := [(4, -1), (5, 1), (6, 1), (7, 1), (8, 1), (9, -1), (10, -1), (11, -1), (20, 1), (21, 1), (22, -1), (23, 1), (24, -1), (25, -1), (26, 1), (27, -1)]
private def u_r127 : List (Nat × Int) := [(0, 1), (2, -1), (8, 1), (10, -1), (17, -1), (19, -1), (25, 1), (27, 1)]
private def v_r127 : List (Nat × Int) := [(4, 1), (8, -1), (23, -1), (27, 1)]
private def u_r128 : List (Nat × Int) := [(2, 1), (3, -1), (10, 1), (11, -1), (18, -1), (19, 1), (26, 1), (27, -1)]
private def v_r128 : List (Nat × Int) := [(3, 1), (10, -1), (19, 1), (26, 1)]
private def u_r129 : List (Nat × Int) := [(10, -1), (11, 1), (18, 1), (19, -1)]
private def v_r129 : List (Nat × Int) := [(3, 1), (11, -1), (18, 1), (26, 1)]
private def u_r130 : List (Nat × Int) := [(3, -1), (26, 1)]
private def v_r130 : List (Nat × Int) := [(2, -1), (3, -1), (10, -1), (11, 1), (18, -1), (19, 1), (26, -1), (27, -1)]
private def u_r131 : List (Nat × Int) := [(3, 1), (11, 1), (18, 1), (26, -1)]
private def v_r131 : List (Nat × Int) := [(3, 1), (26, 1)]
private def u_r132 : List (Nat × Int) := [(2, -1), (3, 1), (26, -1), (27, 1)]
private def v_r132 : List (Nat × Int) := [(2, 1), (10, 1), (19, -1), (27, 1)]
private def u_r133 : List (Nat × Int) := [(2, 1), (3, -1), (10, 1), (11, -1), (18, -1), (19, 1), (26, 1), (27, -1)]
private def v_r133 : List (Nat × Int) := [(2, -1), (11, 1), (18, -1), (27, -1)]
private def u_r134 : List (Nat × Int) := [(10, -1), (19, -1)]
private def v_r134 : List (Nat × Int) := [(2, -1), (3, 1), (10, -1), (11, -1), (18, 1), (19, 1), (26, 1), (27, -1)]
private def u_r135 : List (Nat × Int) := [(2, 1), (10, 1), (19, 1), (27, -1)]
private def v_r135 : List (Nat × Int) := [(2, 1), (27, 1)]
private def u_r136 : List (Nat × Int) := [(2, -1), (3, 1), (6, -1), (7, 1), (8, 1), (9, -1), (12, 1), (13, -1), (18, 1), (19, -1), (22, -1), (23, 1), (24, -1), (25, 1), (28, 1), (29, -1)]
private def v_r136 : List (Nat × Int) := [(3, -1), (6, 1), (9, -1), (12, 1), (19, -1), (22, -1), (25, -1), (28, -1)]
private def u_r137 : List (Nat × Int) := [(6, 1), (7, -1), (12, -1), (13, 1), (18, -1), (19, 1), (24, 1), (25, -1)]
private def v_r137 : List (Nat × Int) := [(3, -1), (7, 1), (9, -1), (13, 1), (18, -1), (22, -1), (24, -1), (28, -1)]
private def u_r138 : List (Nat × Int) := [(3, 1), (9, -1), (22, -1), (28, 1)]
private def v_r138 : List (Nat × Int) := [(2, 1), (3, 1), (6, 1), (7, -1), (8, 1), (9, 1), (12, 1), (13, -1), (18, 1), (19, -1), (22, 1), (23, 1), (24, 1), (25, -1), (28, 1), (29, 1)]
private def u_r139 : List (Nat × Int) := [(3, -1), (7, -1), (9, 1), (13, 1), (18, -1), (22, 1), (24, 1), (28, -1)]
private def v_r139 : List (Nat × Int) := [(3, -1), (9, -1), (22, -1), (28, -1)]
private def u_r140 : List (Nat × Int) := [(2, 1), (3, -1), (8, -1), (9, 1), (22, 1), (23, -1), (28, -1), (29, 1)]
private def v_r140 : List (Nat × Int) := [(2, -1), (6, -1), (8, -1), (12, -1), (19, 1), (23, -1), (25, 1), (29, -1)]
private def u_r141 : List (Nat × Int) := [(2, -1), (3, 1), (6, -1), (7, 1), (8, 1), (9, -1), (12, 1), (13, -1), (18, 1), (19, -1), (22, -1), (23, 1), (24, -1), (25, 1), (28, 1), (29, -1)]
private def v_r141 : List (Nat × Int) := [(2, 1), (7, -1), (8, 1), (13, -1), (18, 1), (23, 1), (24, 1), (29, 1)]
private def u_r142 : List (Nat × Int) := [(6, 1), (12, -1), (19, 1), (25, -1)]
private def v_r142 : List (Nat × Int) := [(2, 1), (3, -1), (6, 1), (7, 1), (8, 1), (9, -1), (12, 1), (13, 1), (18, -1), (19, -1), (22, -1), (23, 1), (24, -1), (25, -1), (28, -1), (29, 1)]
private def u_r143 : List (Nat × Int) := [(2, -1), (6, -1), (8, 1), (12, 1), (19, -1), (23, 1), (25, 1), (29, -1)]
private def v_r143 : List (Nat × Int) := [(2, -1), (8, -1), (23, -1), (29, -1)]
private def u_r144 : List (Nat × Int) := [(4, 1), (5, -1), (6, 1), (7, -1), (8, 1), (9, -1), (10, 1), (11, -1), (20, -1), (21, 1), (22, 1), (23, -1), (24, -1), (25, 1), (26, 1), (27, -1)]
private def v_r144 : List (Nat × Int) := [(0, 1), (3, 1), (9, 1), (10, -1), (16, -1), (19, 1), (25, 1), (26, 1)]
private def u_r145 : List (Nat × Int) := [(6, -1), (7, 1), (10, -1), (11, 1), (20, 1), (21, -1), (24, 1), (25, -1)]
private def v_r145 : List (Nat × Int) := [(1, 1), (3, 1), (9, 1), (11, -1), (16, -1), (18, 1), (24, 1), (26, 1)]
private def u_r146 : List (Nat × Int) := [(5, -1), (9, -1), (22, 1), (26, 1)]
private def v_r146 : List (Nat × Int) := [(0, 1), (1, -1), (2, -1), (3, -1), (8, -1), (9, -1), (10, -1), (11, 1), (16, 1), (17, 1), (18, -1), (19, 1), (24, -1), (25, 1), (26, -1), (27, -1)]
private def u_r147 : List (Nat × Int) := [(5, 1), (7, 1), (9, 1), (11, 1), (20, 1), (22, -1), (24, 1), (26, -1)]
private def v_r147 : List (Nat × Int) := [(3, 1), (9, 1), (16, -1), (26, 1)]
private def u_r148 : List (Nat × Int) := [(4, -1), (5, 1), (8, -1), (9, 1), (22, -1), (23, 1), (26, -1), (27, 1)]
private def v_r148 : List (Nat × Int) := [(0, -1), (2, 1), (8, 1), (10, 1), (17, -1), (19, -1), (25, -1), (27, 1)]
private def u_r149 : List (Nat × Int) := [(4, 1), (5, -1), (6, 1), (7, -1), (8, 1), (9, -1), (10, 1), (11, -1), (20, -1), (21, 1), (22, 1), (23, -1), (24, -1), (25, 1), (26, 1), (27, -1)]
private def v_r149 : List (Nat × Int) := [(1, -1), (2, -1), (8, -1), (11, 1), (17, 1), (18, -1), (24, -1), (27, -1)]
private def u_r150 : List (Nat × Int) := [(6, -1), (10, -1), (21, -1), (25, -1)]
private def v_r150 : List (Nat × Int) := [(0, 1), (1, 1), (2, -1), (3, 1), (8, -1), (9, 1), (10, -1), (11, -1), (16, -1), (17, 1), (18, 1), (19, 1), (24, 1), (25, 1), (26, 1), (27, -1)]
private def u_r151 : List (Nat × Int) := [(4, 1), (6, 1), (8, 1), (10, 1), (21, 1), (23, -1), (25, 1), (27, -1)]
private def v_r151 : List (Nat × Int) := [(2, 1), (8, 1), (17, -1), (27, 1)]
private def u_r152 : List (Nat × Int) := [(0, -1), (1, 1), (2, 1), (3, -1), (12, -1), (13, 1), (14, 1), (15, -1), (16, -1), (17, 1), (18, -1), (19, 1), (28, -1), (29, 1), (30, -1), (31, 1)]
private def v_r152 : List (Nat × Int) := [(5, -1), (6, -1), (12, -1), (15, 1), (21, -1), (22, 1), (28, 1), (31, 1)]
private def u_r153 : List (Nat × Int) := [(0, 1), (1, -1), (12, 1), (13, -1), (18, 1), (19, -1), (30, 1), (31, -1)]
private def v_r153 : List (Nat × Int) := [(5, -1), (7, -1), (13, -1), (15, 1), (20, -1), (22, 1), (28, 1), (30, 1)]
private def u_r154 : List (Nat × Int) := [(3, -1), (15, -1), (16, -1), (28, -1)]
private def v_r154 : List (Nat × Int) := [(4, 1), (5, 1), (6, -1), (7, 1), (12, -1), (13, 1), (14, -1), (15, -1), (20, 1), (21, -1), (22, -1), (23, -1), (28, -1), (29, -1), (30, -1), (31, 1)]
private def u_r155 : List (Nat × Int) := [(1, -1), (3, 1), (13, -1), (15, 1), (16, 1), (18, 1), (28, 1), (30, 1)]
private def v_r155 : List (Nat × Int) := [(5, -1), (15, 1), (22, 1), (28, 1)]
private def u_r156 : List (Nat × Int) := [(2, -1), (3, 1), (14, -1), (15, 1), (16, 1), (17, -1), (28, 1), (29, -1)]
private def v_r156 : List (Nat × Int) := [(4, -1), (6, 1), (12, 1), (14, 1), (21, 1), (23, 1), (29, 1), (31, -1)]
private def u_r157 : List (Nat × Int) := [(0, -1), (1, 1), (2, 1), (3, -1), (12, -1), (13, 1), (14, 1), (15, -1), (16, -1), (17, 1), (18, -1), (19, 1), (28, -1), (29, 1), (30, -1), (31, 1)]
private def v_r157 : List (Nat × Int) := [(4, 1), (7, 1), (13, 1), (14, -1), (20, 1), (23, -1), (29, -1), (30, -1)]
private def u_r158 : List (Nat × Int) := [(0, 1), (12, 1), (19, -1), (31, -1)]
private def v_r158 : List (Nat × Int) := [(4, 1), (5, -1), (6, -1), (7, -1), (12, -1), (13, -1), (14, -1), (15, 1), (20, -1), (21, -1), (22, 1), (23, -1), (28, 1), (29, -1), (30, 1), (31, 1)]
private def u_r159 : List (Nat × Int) := [(0, -1), (2, 1), (12, -1), (14, 1), (17, 1), (19, 1), (29, 1), (31, 1)]
private def v_r159 : List (Nat × Int) := [(4, -1), (14, 1), (23, 1), (29, 1)]
private def u_r160 : List (Nat × Int) := [(12, -1), (13, 1), (14, 1), (15, -1), (28, -1), (29, 1), (30, -1), (31, 1)]
private def v_r160 : List (Nat × Int) := [(0, 1), (3, -1), (5, -1), (6, -1), (9, -1), (10, -1), (12, -1), (15, 1), (16, -1), (19, -1), (21, -1), (22, 1), (25, -1), (26, 1), (28, 1), (31, 1)]
private def u_r161 : List (Nat × Int) := [(12, 1), (13, -1), (30, 1), (31, -1)]
private def v_r161 : List (Nat × Int) := [(1, 1), (3, -1), (5, -1), (7, -1), (9, -1), (11, -1), (13, -1), (15, 1), (16, -1), (18, -1), (20, -1), (22, 1), (24, -1), (26, 1), (28, 1), (30, 1)]
private def u_r162 : List (Nat × Int) := [(15, -1), (28, -1)]
private def v_r162 : List (Nat × Int) := [(0, 1), (1, -1), (2, 1), (3, 1), (4, 1), (5, 1), (6, -1), (7, 1), (8, 1), (9, 1), (10, -1), (11, 1), (12, -1), (13, 1), (14, -1), (15, -1), (16, 1), (17, 1), (18, 1), (19, -1), (20, 1), (21, -1), (22, -1), (23, -1), (24, 1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, 1)]
private def u_r163 : List (Nat × Int) := [(13, -1), (15, 1), (28, 1), (30, 1)]
private def v_r163 : List (Nat × Int) := [(3, -1), (5, -1), (9, -1), (15, 1), (16, -1), (22, 1), (26, 1), (28, 1)]
private def u_r164 : List (Nat × Int) := [(14, -1), (15, 1), (28, 1), (29, -1)]
private def v_r164 : List (Nat × Int) := [(0, -1), (2, -1), (4, -1), (6, 1), (8, -1), (10, 1), (12, 1), (14, 1), (17, -1), (19, 1), (21, 1), (23, 1), (25, 1), (27, 1), (29, 1), (31, -1)]
private def u_r165 : List (Nat × Int) := [(12, -1), (13, 1), (14, 1), (15, -1), (28, -1), (29, 1), (30, -1), (31, 1)]
private def v_r165 : List (Nat × Int) := [(1, -1), (2, 1), (4, 1), (7, 1), (8, 1), (11, 1), (13, 1), (14, -1), (17, 1), (18, 1), (20, 1), (23, -1), (24, 1), (27, -1), (29, -1), (30, -1)]
private def u_r166 : List (Nat × Int) := [(12, 1), (31, -1)]
private def v_r166 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, -1), (4, 1), (5, -1), (6, -1), (7, -1), (8, 1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, 1), (16, -1), (17, 1), (18, -1), (19, -1), (20, -1), (21, -1), (22, 1), (23, -1), (24, -1), (25, -1), (26, 1), (27, -1), (28, 1), (29, -1), (30, 1), (31, 1)]
private def u_r167 : List (Nat × Int) := [(12, -1), (14, 1), (29, 1), (31, 1)]
private def v_r167 : List (Nat × Int) := [(2, -1), (4, -1), (8, -1), (14, 1), (17, -1), (23, 1), (27, 1), (29, 1)]
def U_trie : BTrie (List (Nat × Int)) := (.node u_r0 (.node u_r1 (.node u_r3 (.node u_r7 (.node u_r15 (.node u_r31 (.node u_r63 (.node u_r127 .empty .empty) .empty) (.node u_r95 (.node u_r159 .empty .empty) .empty)) (.node u_r47 (.node u_r79 (.node u_r143 .empty .empty) .empty) (.node u_r111 .empty .empty))) (.node u_r23 (.node u_r39 (.node u_r71 (.node u_r135 .empty .empty) .empty) (.node u_r103 (.node u_r167 .empty .empty) .empty)) (.node u_r55 (.node u_r87 (.node u_r151 .empty .empty) .empty) (.node u_r119 .empty .empty)))) (.node u_r11 (.node u_r19 (.node u_r35 (.node u_r67 (.node u_r131 .empty .empty) .empty) (.node u_r99 (.node u_r163 .empty .empty) .empty)) (.node u_r51 (.node u_r83 (.node u_r147 .empty .empty) .empty) (.node u_r115 .empty .empty))) (.node u_r27 (.node u_r43 (.node u_r75 (.node u_r139 .empty .empty) .empty) (.node u_r107 .empty .empty)) (.node u_r59 (.node u_r91 (.node u_r155 .empty .empty) .empty) (.node u_r123 .empty .empty))))) (.node u_r5 (.node u_r9 (.node u_r17 (.node u_r33 (.node u_r65 (.node u_r129 .empty .empty) .empty) (.node u_r97 (.node u_r161 .empty .empty) .empty)) (.node u_r49 (.node u_r81 (.node u_r145 .empty .empty) .empty) (.node u_r113 .empty .empty))) (.node u_r25 (.node u_r41 (.node u_r73 (.node u_r137 .empty .empty) .empty) (.node u_r105 .empty .empty)) (.node u_r57 (.node u_r89 (.node u_r153 .empty .empty) .empty) (.node u_r121 .empty .empty)))) (.node u_r13 (.node u_r21 (.node u_r37 (.node u_r69 (.node u_r133 .empty .empty) .empty) (.node u_r101 (.node u_r165 .empty .empty) .empty)) (.node u_r53 (.node u_r85 (.node u_r149 .empty .empty) .empty) (.node u_r117 .empty .empty))) (.node u_r29 (.node u_r45 (.node u_r77 (.node u_r141 .empty .empty) .empty) (.node u_r109 .empty .empty)) (.node u_r61 (.node u_r93 (.node u_r157 .empty .empty) .empty) (.node u_r125 .empty .empty)))))) (.node u_r2 (.node u_r4 (.node u_r8 (.node u_r16 (.node u_r32 (.node u_r64 (.node u_r128 .empty .empty) .empty) (.node u_r96 (.node u_r160 .empty .empty) .empty)) (.node u_r48 (.node u_r80 (.node u_r144 .empty .empty) .empty) (.node u_r112 .empty .empty))) (.node u_r24 (.node u_r40 (.node u_r72 (.node u_r136 .empty .empty) .empty) (.node u_r104 .empty .empty)) (.node u_r56 (.node u_r88 (.node u_r152 .empty .empty) .empty) (.node u_r120 .empty .empty)))) (.node u_r12 (.node u_r20 (.node u_r36 (.node u_r68 (.node u_r132 .empty .empty) .empty) (.node u_r100 (.node u_r164 .empty .empty) .empty)) (.node u_r52 (.node u_r84 (.node u_r148 .empty .empty) .empty) (.node u_r116 .empty .empty))) (.node u_r28 (.node u_r44 (.node u_r76 (.node u_r140 .empty .empty) .empty) (.node u_r108 .empty .empty)) (.node u_r60 (.node u_r92 (.node u_r156 .empty .empty) .empty) (.node u_r124 .empty .empty))))) (.node u_r6 (.node u_r10 (.node u_r18 (.node u_r34 (.node u_r66 (.node u_r130 .empty .empty) .empty) (.node u_r98 (.node u_r162 .empty .empty) .empty)) (.node u_r50 (.node u_r82 (.node u_r146 .empty .empty) .empty) (.node u_r114 .empty .empty))) (.node u_r26 (.node u_r42 (.node u_r74 (.node u_r138 .empty .empty) .empty) (.node u_r106 .empty .empty)) (.node u_r58 (.node u_r90 (.node u_r154 .empty .empty) .empty) (.node u_r122 .empty .empty)))) (.node u_r14 (.node u_r22 (.node u_r38 (.node u_r70 (.node u_r134 .empty .empty) .empty) (.node u_r102 (.node u_r166 .empty .empty) .empty)) (.node u_r54 (.node u_r86 (.node u_r150 .empty .empty) .empty) (.node u_r118 .empty .empty))) (.node u_r30 (.node u_r46 (.node u_r78 (.node u_r142 .empty .empty) .empty) (.node u_r110 .empty .empty)) (.node u_r62 (.node u_r94 (.node u_r158 .empty .empty) .empty) (.node u_r126 .empty .empty)))))))
def V_trie : BTrie (List (Nat × Int)) := (.node v_r0 (.node v_r1 (.node v_r3 (.node v_r7 (.node v_r15 (.node v_r31 (.node v_r63 (.node v_r127 .empty .empty) .empty) (.node v_r95 (.node v_r159 .empty .empty) .empty)) (.node v_r47 (.node v_r79 (.node v_r143 .empty .empty) .empty) (.node v_r111 .empty .empty))) (.node v_r23 (.node v_r39 (.node v_r71 (.node v_r135 .empty .empty) .empty) (.node v_r103 (.node v_r167 .empty .empty) .empty)) (.node v_r55 (.node v_r87 (.node v_r151 .empty .empty) .empty) (.node v_r119 .empty .empty)))) (.node v_r11 (.node v_r19 (.node v_r35 (.node v_r67 (.node v_r131 .empty .empty) .empty) (.node v_r99 (.node v_r163 .empty .empty) .empty)) (.node v_r51 (.node v_r83 (.node v_r147 .empty .empty) .empty) (.node v_r115 .empty .empty))) (.node v_r27 (.node v_r43 (.node v_r75 (.node v_r139 .empty .empty) .empty) (.node v_r107 .empty .empty)) (.node v_r59 (.node v_r91 (.node v_r155 .empty .empty) .empty) (.node v_r123 .empty .empty))))) (.node v_r5 (.node v_r9 (.node v_r17 (.node v_r33 (.node v_r65 (.node v_r129 .empty .empty) .empty) (.node v_r97 (.node v_r161 .empty .empty) .empty)) (.node v_r49 (.node v_r81 (.node v_r145 .empty .empty) .empty) (.node v_r113 .empty .empty))) (.node v_r25 (.node v_r41 (.node v_r73 (.node v_r137 .empty .empty) .empty) (.node v_r105 .empty .empty)) (.node v_r57 (.node v_r89 (.node v_r153 .empty .empty) .empty) (.node v_r121 .empty .empty)))) (.node v_r13 (.node v_r21 (.node v_r37 (.node v_r69 (.node v_r133 .empty .empty) .empty) (.node v_r101 (.node v_r165 .empty .empty) .empty)) (.node v_r53 (.node v_r85 (.node v_r149 .empty .empty) .empty) (.node v_r117 .empty .empty))) (.node v_r29 (.node v_r45 (.node v_r77 (.node v_r141 .empty .empty) .empty) (.node v_r109 .empty .empty)) (.node v_r61 (.node v_r93 (.node v_r157 .empty .empty) .empty) (.node v_r125 .empty .empty)))))) (.node v_r2 (.node v_r4 (.node v_r8 (.node v_r16 (.node v_r32 (.node v_r64 (.node v_r128 .empty .empty) .empty) (.node v_r96 (.node v_r160 .empty .empty) .empty)) (.node v_r48 (.node v_r80 (.node v_r144 .empty .empty) .empty) (.node v_r112 .empty .empty))) (.node v_r24 (.node v_r40 (.node v_r72 (.node v_r136 .empty .empty) .empty) (.node v_r104 .empty .empty)) (.node v_r56 (.node v_r88 (.node v_r152 .empty .empty) .empty) (.node v_r120 .empty .empty)))) (.node v_r12 (.node v_r20 (.node v_r36 (.node v_r68 (.node v_r132 .empty .empty) .empty) (.node v_r100 (.node v_r164 .empty .empty) .empty)) (.node v_r52 (.node v_r84 (.node v_r148 .empty .empty) .empty) (.node v_r116 .empty .empty))) (.node v_r28 (.node v_r44 (.node v_r76 (.node v_r140 .empty .empty) .empty) (.node v_r108 .empty .empty)) (.node v_r60 (.node v_r92 (.node v_r156 .empty .empty) .empty) (.node v_r124 .empty .empty))))) (.node v_r6 (.node v_r10 (.node v_r18 (.node v_r34 (.node v_r66 (.node v_r130 .empty .empty) .empty) (.node v_r98 (.node v_r162 .empty .empty) .empty)) (.node v_r50 (.node v_r82 (.node v_r146 .empty .empty) .empty) (.node v_r114 .empty .empty))) (.node v_r26 (.node v_r42 (.node v_r74 (.node v_r138 .empty .empty) .empty) (.node v_r106 .empty .empty)) (.node v_r58 (.node v_r90 (.node v_r154 .empty .empty) .empty) (.node v_r122 .empty .empty)))) (.node v_r14 (.node v_r22 (.node v_r38 (.node v_r70 (.node v_r134 .empty .empty) .empty) (.node v_r102 (.node v_r166 .empty .empty) .empty)) (.node v_r54 (.node v_r86 (.node v_r150 .empty .empty) .empty) (.node v_r118 .empty .empty))) (.node v_r30 (.node v_r46 (.node v_r78 (.node v_r142 .empty .empty) .empty) (.node v_r110 .empty .empty)) (.node v_r62 (.node v_r94 (.node v_r158 .empty .empty) .empty) (.node v_r126 .empty .empty)))))))
private def w_k0 : List (BIdx × Int) := [((.o .z), -1), ((.o (.o .z)), 1), ((.e (.e .z)), 1), ((.o (.o (.o .z))), -1), ((.o (.e (.o (.o .z)))), 1), ((.o (.o (.e (.o .z)))), -1), ((.e (.e (.e (.o .z)))), -1), ((.o (.o (.o (.e .z)))), 1), ((.o (.e (.o (.o (.o .z))))), 1), ((.o (.o (.e (.o (.o .z))))), -1), ((.e (.e (.e (.o (.o .z))))), -1), ((.o (.o (.o (.e (.o .z))))), 1), ((.o (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), 1), ((.o (.e (.o (.e (.e .z))))), -1), ((.o (.o (.e (.e (.e .z))))), 1), ((.e (.e (.e (.e (.e .z))))), 1), ((.o (.o (.o (.o (.o (.o .z)))))), -1), ((.o (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.e (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.o (.e (.o (.e (.o (.e .z)))))), -1), ((.o (.o (.e (.e (.o (.e .z)))))), 1), ((.e (.e (.e (.e (.o (.e .z)))))), 1), ((.o (.o (.o (.o (.e (.e .z)))))), -1), ((.o (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k0 : List TermNat2 := [((0, 0), 1), ((1, 1), 1), ((2, 2), 1), ((3, 3), -1), ((4, 4), 1), ((5, 5), -1), ((6, 6), -1), ((7, 7), -1), ((8, 8), 1), ((9, 9), -1), ((10, 10), -1), ((11, 11), -1), ((12, 12), -1), ((13, 13), -1), ((14, 14), -1), ((15, 15), 1), ((16, 16), -1), ((17, 17), 1), ((18, 18), 1), ((19, 19), 1), ((20, 20), 1), ((21, 21), 1), ((22, 22), 1), ((23, 23), -1), ((24, 24), 1), ((25, 25), 1), ((26, 26), 1), ((27, 27), -1), ((28, 28), 1), ((29, 29), -1), ((30, 30), -1), ((31, 31), -1)]
private def w_k1 : List (BIdx × Int) := [(.z, 1), ((.o (.o .z)), 1), ((.e (.o .z)), -1), ((.e (.e .z)), 1), ((.o (.o (.o .z))), -1), ((.e (.o (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), -1), ((.e (.o (.e (.o .z)))), 1), ((.e (.e (.e (.o .z)))), -1), ((.o (.o (.o (.e .z)))), 1), ((.e (.o (.o (.o (.o .z))))), -1), ((.o (.o (.e (.o (.o .z))))), -1), ((.e (.o (.e (.o (.o .z))))), 1), ((.e (.e (.e (.o (.o .z))))), -1), ((.o (.o (.o (.e (.o .z))))), 1), ((.e (.o (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.o (.e (.o (.e .z))))), 1), ((.e (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), 1), ((.e (.o (.o (.e (.e .z))))), 1), ((.o (.o (.e (.e (.e .z))))), 1), ((.e (.o (.e (.e (.e .z))))), -1), ((.e (.e (.e (.e (.e .z))))), 1), ((.o (.o (.o (.o (.o (.o .z)))))), -1), ((.e (.o (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.e (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.e (.o (.o (.e (.o (.e .z)))))), 1), ((.o (.o (.e (.e (.o (.e .z)))))), 1), ((.e (.o (.e (.e (.o (.e .z)))))), -1), ((.e (.e (.e (.e (.o (.e .z)))))), 1), ((.o (.o (.o (.o (.e (.e .z)))))), -1), ((.e (.o (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k1 : List TermNat2 := [((0, 1), 1), ((1, 0), 1), ((2, 3), -1), ((3, 2), 1), ((4, 5), -1), ((5, 4), 1), ((6, 7), -1), ((7, 6), -1), ((8, 9), -1), ((9, 8), 1), ((10, 11), -1), ((11, 10), -1), ((12, 13), -1), ((13, 12), -1), ((14, 15), 1), ((15, 14), -1), ((16, 17), 1), ((17, 16), -1), ((18, 19), 1), ((19, 18), 1), ((20, 21), 1), ((21, 20), 1), ((22, 23), -1), ((23, 22), 1), ((24, 25), 1), ((25, 24), 1), ((26, 27), -1), ((27, 26), 1), ((28, 29), -1), ((29, 28), 1), ((30, 31), -1), ((31, 30), -1)]
private def w_k2 : List (BIdx × Int) := [((.e .z), 1), ((.o (.o .z)), -1), ((.e (.o .z)), -1), ((.o (.o (.o .z))), -1), ((.e (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.e (.o (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), 1), ((.e (.e (.o (.o (.o .z))))), 1), ((.o (.o (.e (.o (.o .z))))), -1), ((.e (.o (.e (.o (.o .z))))), -1), ((.o (.o (.o (.e (.o .z))))), -1), ((.e (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.o (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), -1), ((.e (.e (.o (.e (.e .z))))), 1), ((.o (.o (.e (.e (.e .z))))), -1), ((.e (.o (.e (.e (.e .z))))), -1), ((.o (.o (.o (.o (.o (.o .z)))))), -1), ((.e (.e (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.o (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.e (.e (.o (.e (.o (.e .z)))))), -1), ((.o (.o (.e (.e (.o (.e .z)))))), 1), ((.e (.o (.e (.e (.o (.e .z)))))), 1), ((.o (.o (.o (.o (.e (.e .z)))))), 1), ((.e (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k2 : List TermNat2 := [((0, 2), 1), ((1, 3), 1), ((2, 0), 1), ((3, 1), -1), ((4, 6), -1), ((5, 7), 1), ((6, 4), 1), ((7, 5), 1), ((8, 10), -1), ((9, 11), 1), ((10, 8), 1), ((11, 9), 1), ((12, 14), -1), ((13, 15), -1), ((14, 12), -1), ((15, 13), 1), ((16, 18), 1), ((17, 19), -1), ((18, 16), -1), ((19, 17), -1), ((20, 22), 1), ((21, 23), 1), ((22, 20), 1), ((23, 21), -1), ((24, 26), 1), ((25, 27), 1), ((26, 24), 1), ((27, 25), -1), ((28, 30), -1), ((29, 31), 1), ((30, 28), 1), ((31, 29), 1)]
private def w_k3 : List (BIdx × Int) := [((.o .z), 1), ((.e .z), 1), ((.o (.o .z)), -1), ((.o (.e .z)), -1), ((.o (.o (.o .z))), -1), ((.o (.e (.o (.o .z)))), -1), ((.e (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.o (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), 1), ((.o (.e (.o (.o (.o .z))))), 1), ((.e (.e (.o (.o (.o .z))))), 1), ((.o (.o (.e (.o (.o .z))))), -1), ((.o (.e (.e (.o (.o .z))))), -1), ((.o (.o (.o (.e (.o .z))))), -1), ((.o (.e (.o (.o (.e .z))))), 1), ((.e (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.o (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), -1), ((.o (.e (.o (.e (.e .z))))), 1), ((.e (.e (.o (.e (.e .z))))), 1), ((.o (.o (.e (.e (.e .z))))), -1), ((.o (.e (.e (.e (.e .z))))), -1), ((.o (.o (.o (.o (.o (.o .z)))))), -1), ((.o (.e (.o (.e (.o (.o .z)))))), -1), ((.e (.e (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.o (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.o (.e (.o (.e (.o (.e .z)))))), -1), ((.e (.e (.o (.e (.o (.e .z)))))), -1), ((.o (.o (.e (.e (.o (.e .z)))))), 1), ((.o (.e (.e (.e (.o (.e .z)))))), 1), ((.o (.o (.o (.o (.e (.e .z)))))), 1), ((.o (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.e (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.e (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k3 : List TermNat2 := [((0, 3), 1), ((1, 2), 1), ((2, 1), -1), ((3, 0), 1), ((4, 7), 1), ((5, 6), -1), ((6, 5), 1), ((7, 4), 1), ((8, 11), 1), ((9, 10), -1), ((10, 9), 1), ((11, 8), 1), ((12, 15), -1), ((13, 14), -1), ((14, 13), 1), ((15, 12), -1), ((16, 19), -1), ((17, 18), 1), ((18, 17), -1), ((19, 16), -1), ((20, 23), 1), ((21, 22), 1), ((22, 21), -1), ((23, 20), 1), ((24, 27), 1), ((25, 26), 1), ((26, 25), -1), ((27, 24), 1), ((28, 31), 1), ((29, 30), -1), ((30, 29), 1), ((31, 28), 1)]
private def w_k4 : List (BIdx × Int) := [((.e (.e (.o .z))), 2), ((.o (.o (.e .z))), -2), ((.e (.o (.e .z))), -2), ((.o (.o (.o (.o .z)))), -2), ((.e (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.e (.o (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), 1), ((.e (.e (.o (.e .z)))), -2), ((.o (.o (.e (.e .z)))), 2), ((.e (.o (.e (.e .z)))), 2), ((.o (.o (.o (.o (.o .z))))), 2), ((.e (.e (.o (.e (.o .z))))), -4), ((.o (.o (.e (.e (.o .z))))), 4), ((.e (.o (.e (.e (.o .z))))), 4), ((.o (.o (.o (.o (.e .z))))), 4), ((.e (.e (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), 1), ((.e (.o (.e (.o (.e .z))))), 1), ((.o (.o (.o (.e (.e .z))))), 1), ((.e (.e (.o (.o (.o (.o .z)))))), 2), ((.o (.o (.e (.o (.o (.o .z)))))), -2), ((.e (.o (.e (.o (.o (.o .z)))))), -2), ((.o (.o (.o (.e (.o (.o .z)))))), -2), ((.e (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.o (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.e (.e (.o (.e (.e (.o .z)))))), -2), ((.o (.o (.e (.e (.e (.o .z)))))), 2), ((.e (.o (.e (.e (.e (.o .z)))))), 2), ((.o (.o (.o (.o (.o (.e .z)))))), 2), ((.e (.e (.o (.o (.o (.e .z)))))), -4), ((.o (.o (.e (.o (.o (.e .z)))))), 4), ((.e (.o (.e (.o (.o (.e .z)))))), 4), ((.o (.o (.o (.e (.o (.e .z)))))), 4), ((.e (.e (.o (.o (.e (.e .z)))))), -1), ((.o (.o (.e (.o (.e (.e .z)))))), 1), ((.e (.o (.e (.o (.e (.e .z)))))), 1), ((.o (.o (.o (.e (.e (.e .z)))))), 1), ((.e (.e (.o (.e (.e (.e .z)))))), -1), ((.o (.o (.e (.e (.e (.e .z)))))), 1), ((.e (.o (.e (.e (.e (.e .z)))))), 1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), 1), ((.e (.e (.o (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), -2), ((.e (.o (.e (.o (.o (.o (.o .z))))))), -2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), -2), ((.e (.e (.o (.e (.o (.o (.o .z))))))), 4), ((.o (.o (.e (.e (.o (.o (.o .z))))))), -4), ((.e (.o (.e (.e (.o (.o (.o .z))))))), -4), ((.o (.o (.o (.o (.e (.o (.o .z))))))), -4), ((.e (.e (.o (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), 1), ((.e (.o (.e (.o (.e (.o (.o .z))))))), 1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), 1), ((.e (.e (.o (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), 1), ((.e (.o (.e (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), 1), ((.e (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k4 : List TermNat2 := [((0, 4), 1), ((1, 5), 1), ((2, 6), 1), ((3, 7), -1), ((4, 0), 1), ((5, 1), -1), ((6, 2), -1), ((7, 3), -1), ((8, 12), -1), ((9, 13), 1), ((10, 14), 1), ((11, 15), 1), ((12, 8), 1), ((13, 9), 1), ((14, 10), 1), ((15, 11), -1), ((16, 20), 1), ((17, 21), -1), ((18, 22), -1), ((19, 23), -1), ((20, 16), -1), ((21, 17), -1), ((22, 18), -1), ((23, 19), 1), ((24, 28), 1), ((25, 29), 1), ((26, 30), 1), ((27, 31), -1), ((28, 24), 1), ((29, 25), -1), ((30, 26), -1), ((31, 27), -1)]
private def w_k5 : List (BIdx × Int) := [((.o (.e (.o .z))), 2), ((.e (.e (.o .z))), 2), ((.o (.o (.e .z))), -2), ((.o (.e (.e .z))), -2), ((.o (.o (.o (.o .z)))), -2), ((.o (.e (.o (.o .z)))), -1), ((.e (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.o (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), 1), ((.o (.e (.o (.e .z)))), -2), ((.e (.e (.o (.e .z)))), -2), ((.o (.o (.e (.e .z)))), 2), ((.o (.e (.e (.e .z)))), 2), ((.o (.o (.o (.o (.o .z))))), 2), ((.o (.e (.o (.e (.o .z))))), -4), ((.e (.e (.o (.e (.o .z))))), -4), ((.o (.o (.e (.e (.o .z))))), 4), ((.o (.e (.e (.e (.o .z))))), 4), ((.o (.o (.o (.o (.e .z))))), 4), ((.o (.e (.o (.o (.e .z))))), -1), ((.e (.e (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), 1), ((.o (.e (.e (.o (.e .z))))), 1), ((.o (.o (.o (.e (.e .z))))), 1), ((.o (.e (.o (.o (.o (.o .z)))))), 2), ((.e (.e (.o (.o (.o (.o .z)))))), 2), ((.o (.o (.e (.o (.o (.o .z)))))), -2), ((.o (.e (.e (.o (.o (.o .z)))))), -2), ((.o (.o (.o (.e (.o (.o .z)))))), -2), ((.o (.e (.o (.e (.o (.o .z)))))), 1), ((.e (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.o (.e (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.o (.e (.o (.e (.e (.o .z)))))), -2), ((.e (.e (.o (.e (.e (.o .z)))))), -2), ((.o (.o (.e (.e (.e (.o .z)))))), 2), ((.o (.e (.e (.e (.e (.o .z)))))), 2), ((.o (.o (.o (.o (.o (.e .z)))))), 2), ((.o (.e (.o (.o (.o (.e .z)))))), -4), ((.e (.e (.o (.o (.o (.e .z)))))), -4), ((.o (.o (.e (.o (.o (.e .z)))))), 4), ((.o (.e (.e (.o (.o (.e .z)))))), 4), ((.o (.o (.o (.e (.o (.e .z)))))), 4), ((.o (.e (.o (.o (.e (.e .z)))))), -1), ((.e (.e (.o (.o (.e (.e .z)))))), -1), ((.o (.o (.e (.o (.e (.e .z)))))), 1), ((.o (.e (.e (.o (.e (.e .z)))))), 1), ((.o (.o (.o (.e (.e (.e .z)))))), 1), ((.o (.e (.o (.e (.e (.e .z)))))), -1), ((.e (.e (.o (.e (.e (.e .z)))))), -1), ((.o (.o (.e (.e (.e (.e .z)))))), 1), ((.o (.e (.e (.e (.e (.e .z)))))), 1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), 1), ((.o (.e (.o (.o (.o (.o (.o .z))))))), 2), ((.e (.e (.o (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), -2), ((.o (.e (.e (.o (.o (.o (.o .z))))))), -2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), -2), ((.o (.e (.o (.e (.o (.o (.o .z))))))), 4), ((.e (.e (.o (.e (.o (.o (.o .z))))))), 4), ((.o (.o (.e (.e (.o (.o (.o .z))))))), -4), ((.o (.e (.e (.e (.o (.o (.o .z))))))), -4), ((.o (.o (.o (.o (.e (.o (.o .z))))))), -4), ((.o (.e (.o (.o (.e (.o (.o .z))))))), -1), ((.e (.e (.o (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), 1), ((.o (.e (.e (.o (.e (.o (.o .z))))))), 1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), 1), ((.o (.e (.o (.e (.e (.o (.o .z))))))), -1), ((.e (.e (.o (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), 1), ((.o (.e (.e (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.e (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.e (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k5 : List TermNat2 := [((0, 5), 1), ((1, 4), 1), ((2, 7), -1), ((3, 6), 1), ((4, 1), -1), ((5, 0), 1), ((6, 3), -1), ((7, 2), -1), ((8, 13), 1), ((9, 12), -1), ((10, 15), 1), ((11, 14), 1), ((12, 9), 1), ((13, 8), 1), ((14, 11), -1), ((15, 10), 1), ((16, 21), -1), ((17, 20), 1), ((18, 23), -1), ((19, 22), -1), ((20, 17), -1), ((21, 16), -1), ((22, 19), 1), ((23, 18), -1), ((24, 29), 1), ((25, 28), 1), ((26, 31), -1), ((27, 30), 1), ((28, 25), -1), ((29, 24), 1), ((30, 27), -1), ((31, 26), -1)]
private def w_k6 : List (BIdx × Int) := [((.o (.e (.o .z))), -2), ((.o (.o (.e .z))), 2), ((.e (.e (.e .z))), 2), ((.o (.o (.o (.o .z)))), -2), ((.o (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.e (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), -1), ((.o (.e (.o (.e .z)))), -2), ((.o (.o (.e (.e .z)))), 2), ((.e (.e (.e (.e .z)))), 2), ((.o (.o (.o (.o (.o .z))))), -2), ((.o (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), 1), ((.o (.e (.o (.o (.o (.o .z)))))), 2), ((.o (.o (.e (.o (.o (.o .z)))))), -2), ((.e (.e (.e (.o (.o (.o .z)))))), -2), ((.o (.o (.o (.e (.o (.o .z)))))), 2), ((.o (.e (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.o (.e (.o (.e (.e (.o .z)))))), 2), ((.o (.o (.e (.e (.e (.o .z)))))), -2), ((.e (.e (.e (.e (.e (.o .z)))))), -2), ((.o (.o (.o (.o (.o (.e .z)))))), 2), ((.o (.e (.o (.o (.e (.e .z)))))), -1), ((.o (.o (.e (.o (.e (.e .z)))))), 1), ((.e (.e (.e (.o (.e (.e .z)))))), 1), ((.o (.o (.o (.e (.e (.e .z)))))), -1), ((.o (.e (.o (.e (.e (.e .z)))))), 1), ((.o (.o (.e (.e (.e (.e .z)))))), -1), ((.e (.e (.e (.e (.e (.e .z)))))), -1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), 1), ((.o (.e (.o (.o (.o (.o (.o .z))))))), -2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), 2), ((.e (.e (.e (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), -2), ((.o (.e (.o (.o (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), -1), ((.e (.e (.e (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), 1), ((.o (.e (.o (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), 1), ((.e (.e (.e (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k6 : List TermNat2 := [((0, 6), 1), ((1, 7), 1), ((2, 4), 1), ((3, 5), -1), ((4, 2), -1), ((5, 3), 1), ((6, 0), 1), ((7, 1), 1), ((8, 14), 1), ((9, 15), -1), ((10, 12), -1), ((11, 13), -1), ((12, 10), 1), ((13, 11), 1), ((14, 8), 1), ((15, 9), -1), ((16, 22), -1), ((17, 23), 1), ((18, 20), 1), ((19, 21), 1), ((20, 18), -1), ((21, 19), -1), ((22, 16), -1), ((23, 17), 1), ((24, 30), 1), ((25, 31), 1), ((26, 28), 1), ((27, 29), -1), ((28, 26), -1), ((29, 27), 1), ((30, 24), 1), ((31, 25), 1)]
private def w_k7 : List (BIdx × Int) := [((.e (.o (.o .z))), 2), ((.o (.o (.e .z))), 2), ((.e (.o (.e .z))), -2), ((.e (.e (.e .z))), 2), ((.o (.o (.o (.o .z)))), -2), ((.e (.o (.o (.o .z)))), 1), ((.o (.o (.e (.o .z)))), 1), ((.e (.o (.e (.o .z)))), -1), ((.e (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), -1), ((.e (.o (.o (.e .z)))), 2), ((.o (.o (.e (.e .z)))), 2), ((.e (.o (.e (.e .z)))), -2), ((.e (.e (.e (.e .z)))), 2), ((.o (.o (.o (.o (.o .z))))), -2), ((.e (.o (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.o (.e (.o (.e .z))))), 1), ((.e (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), 1), ((.e (.o (.o (.o (.o (.o .z)))))), -2), ((.o (.o (.e (.o (.o (.o .z)))))), -2), ((.e (.o (.e (.o (.o (.o .z)))))), 2), ((.e (.e (.e (.o (.o (.o .z)))))), -2), ((.o (.o (.o (.e (.o (.o .z)))))), 2), ((.e (.o (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.e (.o (.o (.e (.e (.o .z)))))), -2), ((.o (.o (.e (.e (.e (.o .z)))))), -2), ((.e (.o (.e (.e (.e (.o .z)))))), 2), ((.e (.e (.e (.e (.e (.o .z)))))), -2), ((.o (.o (.o (.o (.o (.e .z)))))), 2), ((.e (.o (.o (.o (.e (.e .z)))))), 1), ((.o (.o (.e (.o (.e (.e .z)))))), 1), ((.e (.o (.e (.o (.e (.e .z)))))), -1), ((.e (.e (.e (.o (.e (.e .z)))))), 1), ((.o (.o (.o (.e (.e (.e .z)))))), -1), ((.e (.o (.o (.e (.e (.e .z)))))), -1), ((.o (.o (.e (.e (.e (.e .z)))))), -1), ((.e (.o (.e (.e (.e (.e .z)))))), 1), ((.e (.e (.e (.e (.e (.e .z)))))), -1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), 1), ((.e (.o (.o (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), 2), ((.e (.o (.e (.o (.o (.o (.o .z))))))), -2), ((.e (.e (.e (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), -2), ((.e (.o (.o (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), -1), ((.e (.o (.e (.o (.e (.o (.o .z))))))), 1), ((.e (.e (.e (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), 1), ((.e (.o (.o (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), 1), ((.e (.o (.e (.e (.e (.o (.o .z))))))), -1), ((.e (.e (.e (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), -1), ((.e (.o (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k7 : List TermNat2 := [((0, 7), 1), ((1, 6), 1), ((2, 5), -1), ((3, 4), 1), ((4, 3), 1), ((5, 2), -1), ((6, 1), 1), ((7, 0), 1), ((8, 15), -1), ((9, 14), 1), ((10, 13), -1), ((11, 12), -1), ((12, 11), 1), ((13, 10), 1), ((14, 9), -1), ((15, 8), 1), ((16, 23), 1), ((17, 22), -1), ((18, 21), 1), ((19, 20), 1), ((20, 19), -1), ((21, 18), -1), ((22, 17), 1), ((23, 16), -1), ((24, 31), 1), ((25, 30), 1), ((26, 29), -1), ((27, 28), 1), ((28, 27), 1), ((29, 26), -1), ((30, 25), 1), ((31, 24), 1)]
private def w_k8 : List (BIdx × Int) := [((.e .z), 1), ((.o (.o .z)), -1), ((.e (.o .z)), -1), ((.o (.o (.o .z))), -1), ((.e (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.e (.o (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), 1), ((.e (.e (.o (.o (.o .z))))), -1), ((.o (.o (.e (.o (.o .z))))), 1), ((.e (.o (.e (.o (.o .z))))), 1), ((.o (.o (.o (.e (.o .z))))), 1), ((.e (.e (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), 1), ((.e (.o (.e (.o (.e .z))))), 1), ((.o (.o (.o (.e (.e .z))))), 1), ((.e (.e (.o (.e (.e .z))))), 1), ((.o (.o (.e (.e (.e .z))))), -1), ((.e (.o (.e (.e (.e .z))))), -1), ((.o (.o (.o (.o (.o (.o .z)))))), -1), ((.e (.e (.o (.o (.o (.o .z)))))), 2), ((.o (.o (.e (.o (.o (.o .z)))))), -2), ((.e (.o (.e (.o (.o (.o .z)))))), -2), ((.o (.o (.o (.e (.o (.o .z)))))), -2), ((.e (.e (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.o (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.e (.e (.o (.o (.e (.o .z)))))), 2), ((.o (.o (.e (.o (.e (.o .z)))))), -2), ((.e (.o (.e (.o (.e (.o .z)))))), -2), ((.o (.o (.o (.e (.e (.o .z)))))), -2), ((.e (.e (.o (.e (.e (.o .z)))))), 2), ((.o (.o (.e (.e (.e (.o .z)))))), -2), ((.e (.o (.e (.e (.e (.o .z)))))), -2), ((.o (.o (.o (.o (.o (.e .z)))))), -2), ((.e (.e (.o (.e (.o (.e .z)))))), 1), ((.o (.o (.e (.e (.o (.e .z)))))), -1), ((.e (.o (.e (.e (.o (.e .z)))))), -1), ((.o (.o (.o (.o (.e (.e .z)))))), -1), ((.e (.e (.o (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), -2), ((.e (.o (.e (.o (.o (.o (.o .z))))))), -2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), -2), ((.e (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k8 : List TermNat2 := [((0, 8), 1), ((1, 9), 1), ((2, 10), 1), ((3, 11), -1), ((4, 12), 1), ((5, 13), -1), ((6, 14), -1), ((7, 15), -1), ((8, 0), 1), ((9, 1), -1), ((10, 2), -1), ((11, 3), -1), ((12, 4), -1), ((13, 5), -1), ((14, 6), -1), ((15, 7), 1), ((16, 24), 1), ((17, 25), -1), ((18, 26), -1), ((19, 27), -1), ((20, 28), -1), ((21, 29), -1), ((22, 30), -1), ((23, 31), 1), ((24, 16), -1), ((25, 17), -1), ((26, 18), -1), ((27, 19), 1), ((28, 20), -1), ((29, 21), 1), ((30, 22), 1), ((31, 23), 1)]
private def w_k9 : List (BIdx × Int) := [((.o .z), 1), ((.e .z), 1), ((.o (.o .z)), -1), ((.o (.e .z)), -1), ((.o (.o (.o .z))), -1), ((.o (.e (.o (.o .z)))), -1), ((.e (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.o (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), 1), ((.o (.e (.o (.o (.o .z))))), -1), ((.e (.e (.o (.o (.o .z))))), -1), ((.o (.o (.e (.o (.o .z))))), 1), ((.o (.e (.e (.o (.o .z))))), 1), ((.o (.o (.o (.e (.o .z))))), 1), ((.o (.e (.o (.o (.e .z))))), -1), ((.e (.e (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), 1), ((.o (.e (.e (.o (.e .z))))), 1), ((.o (.o (.o (.e (.e .z))))), 1), ((.o (.e (.o (.e (.e .z))))), 1), ((.e (.e (.o (.e (.e .z))))), 1), ((.o (.o (.e (.e (.e .z))))), -1), ((.o (.e (.e (.e (.e .z))))), -1), ((.o (.o (.o (.o (.o (.o .z)))))), -1), ((.o (.e (.o (.o (.o (.o .z)))))), 2), ((.e (.e (.o (.o (.o (.o .z)))))), 2), ((.o (.o (.e (.o (.o (.o .z)))))), -2), ((.o (.e (.e (.o (.o (.o .z)))))), -2), ((.o (.o (.o (.e (.o (.o .z)))))), -2), ((.o (.e (.o (.e (.o (.o .z)))))), -1), ((.e (.e (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.o (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.o (.e (.o (.o (.e (.o .z)))))), 2), ((.e (.e (.o (.o (.e (.o .z)))))), 2), ((.o (.o (.e (.o (.e (.o .z)))))), -2), ((.o (.e (.e (.o (.e (.o .z)))))), -2), ((.o (.o (.o (.e (.e (.o .z)))))), -2), ((.o (.e (.o (.e (.e (.o .z)))))), 2), ((.e (.e (.o (.e (.e (.o .z)))))), 2), ((.o (.o (.e (.e (.e (.o .z)))))), -2), ((.o (.e (.e (.e (.e (.o .z)))))), -2), ((.o (.o (.o (.o (.o (.e .z)))))), -2), ((.o (.e (.o (.e (.o (.e .z)))))), 1), ((.e (.e (.o (.e (.o (.e .z)))))), 1), ((.o (.o (.e (.e (.o (.e .z)))))), -1), ((.o (.e (.e (.e (.o (.e .z)))))), -1), ((.o (.o (.o (.o (.e (.e .z)))))), -1), ((.o (.e (.o (.o (.o (.o (.o .z))))))), 2), ((.e (.e (.o (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), -2), ((.o (.e (.e (.o (.o (.o (.o .z))))))), -2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), -2), ((.o (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.e (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.e (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k9 : List TermNat2 := [((0, 9), 1), ((1, 8), 1), ((2, 11), -1), ((3, 10), 1), ((4, 13), -1), ((5, 12), 1), ((6, 15), -1), ((7, 14), -1), ((8, 1), -1), ((9, 0), 1), ((10, 3), -1), ((11, 2), -1), ((12, 5), -1), ((13, 4), -1), ((14, 7), 1), ((15, 6), -1), ((16, 25), -1), ((17, 24), 1), ((18, 27), -1), ((19, 26), -1), ((20, 29), -1), ((21, 28), -1), ((22, 31), 1), ((23, 30), -1), ((24, 17), -1), ((25, 16), -1), ((26, 19), 1), ((27, 18), -1), ((28, 21), 1), ((29, 20), -1), ((30, 23), 1), ((31, 22), 1)]
private def w_k10 : List (BIdx × Int) := [((.o .z), 1), ((.o (.o .z)), -1), ((.e (.e .z)), -1), ((.o (.o (.o .z))), 1), ((.o (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.e (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), -1), ((.o (.e (.o (.o (.o .z))))), -1), ((.o (.o (.e (.o (.o .z))))), 1), ((.e (.e (.e (.o (.o .z))))), 1), ((.o (.o (.o (.e (.o .z))))), -1), ((.o (.e (.o (.e (.o .z))))), -4), ((.o (.o (.e (.e (.o .z))))), 4), ((.e (.e (.e (.e (.o .z))))), 4), ((.o (.o (.o (.o (.e .z))))), -4), ((.o (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), 1), ((.o (.e (.o (.e (.e .z))))), -1), ((.o (.o (.e (.e (.e .z))))), 1), ((.e (.e (.e (.e (.e .z))))), 1), ((.o (.o (.o (.o (.o (.o .z)))))), -1), ((.o (.e (.o (.o (.o (.o .z)))))), 2), ((.o (.o (.e (.o (.o (.o .z)))))), -2), ((.e (.e (.e (.o (.o (.o .z)))))), -2), ((.o (.o (.o (.e (.o (.o .z)))))), 2), ((.o (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.e (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.o (.e (.o (.o (.e (.o .z)))))), 2), ((.o (.o (.e (.o (.e (.o .z)))))), -2), ((.e (.e (.e (.o (.e (.o .z)))))), -2), ((.o (.o (.o (.e (.e (.o .z)))))), 2), ((.o (.e (.o (.e (.e (.o .z)))))), -2), ((.o (.o (.e (.e (.e (.o .z)))))), 2), ((.e (.e (.e (.e (.e (.o .z)))))), 2), ((.o (.o (.o (.o (.o (.e .z)))))), -2), ((.o (.e (.o (.o (.o (.e .z)))))), 4), ((.o (.o (.e (.o (.o (.e .z)))))), -4), ((.e (.e (.e (.o (.o (.e .z)))))), -4), ((.o (.o (.o (.e (.o (.e .z)))))), 4), ((.o (.e (.o (.e (.o (.e .z)))))), -1), ((.o (.o (.e (.e (.o (.e .z)))))), 1), ((.e (.e (.e (.e (.o (.e .z)))))), 1), ((.o (.o (.o (.o (.e (.e .z)))))), -1), ((.o (.e (.o (.o (.o (.o (.o .z))))))), -2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), 2), ((.e (.e (.e (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), -2), ((.o (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k10 : List TermNat2 := [((0, 10), 1), ((1, 11), 1), ((2, 8), 1), ((3, 9), -1), ((4, 14), -1), ((5, 15), 1), ((6, 12), 1), ((7, 13), 1), ((8, 2), -1), ((9, 3), 1), ((10, 0), 1), ((11, 1), 1), ((12, 6), -1), ((13, 7), -1), ((14, 4), -1), ((15, 5), 1), ((16, 26), -1), ((17, 27), 1), ((18, 24), 1), ((19, 25), 1), ((20, 30), -1), ((21, 31), -1), ((22, 28), -1), ((23, 29), 1), ((24, 18), -1), ((25, 19), -1), ((26, 16), -1), ((27, 17), 1), ((28, 22), 1), ((29, 23), -1), ((30, 20), -1), ((31, 21), -1)]
private def w_k11 : List (BIdx × Int) := [(.z, -1), ((.o (.o .z)), -1), ((.e (.o .z)), 1), ((.e (.e .z)), -1), ((.o (.o (.o .z))), 1), ((.e (.o (.o (.o .z)))), 1), ((.o (.o (.e (.o .z)))), 1), ((.e (.o (.e (.o .z)))), -1), ((.e (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), -1), ((.e (.o (.o (.o (.o .z))))), 1), ((.o (.o (.e (.o (.o .z))))), 1), ((.e (.o (.e (.o (.o .z))))), -1), ((.e (.e (.e (.o (.o .z))))), 1), ((.o (.o (.o (.e (.o .z))))), -1), ((.e (.o (.o (.e (.o .z))))), 4), ((.o (.o (.e (.e (.o .z))))), 4), ((.e (.o (.e (.e (.o .z))))), -4), ((.e (.e (.e (.e (.o .z))))), 4), ((.o (.o (.o (.o (.e .z))))), -4), ((.e (.o (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.o (.e (.o (.e .z))))), 1), ((.e (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), 1), ((.e (.o (.o (.e (.e .z))))), 1), ((.o (.o (.e (.e (.e .z))))), 1), ((.e (.o (.e (.e (.e .z))))), -1), ((.e (.e (.e (.e (.e .z))))), 1), ((.o (.o (.o (.o (.o (.o .z)))))), -1), ((.e (.o (.o (.o (.o (.o .z)))))), -2), ((.o (.o (.e (.o (.o (.o .z)))))), -2), ((.e (.o (.e (.o (.o (.o .z)))))), 2), ((.e (.e (.e (.o (.o (.o .z)))))), -2), ((.o (.o (.o (.e (.o (.o .z)))))), 2), ((.e (.o (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.e (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.e (.o (.o (.o (.e (.o .z)))))), -2), ((.o (.o (.e (.o (.e (.o .z)))))), -2), ((.e (.o (.e (.o (.e (.o .z)))))), 2), ((.e (.e (.e (.o (.e (.o .z)))))), -2), ((.o (.o (.o (.e (.e (.o .z)))))), 2), ((.e (.o (.o (.e (.e (.o .z)))))), 2), ((.o (.o (.e (.e (.e (.o .z)))))), 2), ((.e (.o (.e (.e (.e (.o .z)))))), -2), ((.e (.e (.e (.e (.e (.o .z)))))), 2), ((.o (.o (.o (.o (.o (.e .z)))))), -2), ((.e (.o (.o (.o (.o (.e .z)))))), -4), ((.o (.o (.e (.o (.o (.e .z)))))), -4), ((.e (.o (.e (.o (.o (.e .z)))))), 4), ((.e (.e (.e (.o (.o (.e .z)))))), -4), ((.o (.o (.o (.e (.o (.e .z)))))), 4), ((.e (.o (.o (.e (.o (.e .z)))))), 1), ((.o (.o (.e (.e (.o (.e .z)))))), 1), ((.e (.o (.e (.e (.o (.e .z)))))), -1), ((.e (.e (.e (.e (.o (.e .z)))))), 1), ((.o (.o (.o (.o (.e (.e .z)))))), -1), ((.e (.o (.o (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), 2), ((.e (.o (.e (.o (.o (.o (.o .z))))))), -2), ((.e (.e (.e (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), -2), ((.e (.o (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k11 : List TermNat2 := [((0, 11), 1), ((1, 10), 1), ((2, 9), -1), ((3, 8), 1), ((4, 15), 1), ((5, 14), -1), ((6, 13), 1), ((7, 12), 1), ((8, 3), 1), ((9, 2), -1), ((10, 1), 1), ((11, 0), 1), ((12, 7), -1), ((13, 6), -1), ((14, 5), 1), ((15, 4), -1), ((16, 27), 1), ((17, 26), -1), ((18, 25), 1), ((19, 24), 1), ((20, 31), -1), ((21, 30), -1), ((22, 29), 1), ((23, 28), -1), ((24, 19), -1), ((25, 18), -1), ((26, 17), 1), ((27, 16), -1), ((28, 23), -1), ((29, 22), 1), ((30, 21), -1), ((31, 20), -1)]
private def w_k12 : List (BIdx × Int) := [((.o (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.e (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), -1), ((.o (.e (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), 1), ((.e (.e (.e (.o (.e .z))))), 1), ((.o (.o (.o (.e (.e .z))))), -1), ((.o (.e (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.o (.e (.o (.o (.e (.e .z)))))), -1), ((.o (.o (.e (.o (.e (.e .z)))))), 1), ((.e (.e (.e (.o (.e (.e .z)))))), 1), ((.o (.o (.o (.e (.e (.e .z)))))), -1), ((.o (.e (.o (.e (.e (.e .z)))))), -1), ((.o (.o (.e (.e (.e (.e .z)))))), 1), ((.e (.e (.e (.e (.e (.e .z)))))), 1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), -1), ((.o (.e (.o (.o (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), -1), ((.e (.e (.e (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), 1), ((.o (.e (.o (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), -1), ((.e (.e (.e (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k12 : List TermNat2 := [((0, 12), 1), ((1, 13), 1), ((2, 14), 1), ((3, 15), -1), ((4, 8), 1), ((5, 9), -1), ((6, 10), -1), ((7, 11), -1), ((8, 4), -1), ((9, 5), 1), ((10, 6), 1), ((11, 7), 1), ((12, 0), 1), ((13, 1), 1), ((14, 2), 1), ((15, 3), -1), ((16, 28), -1), ((17, 29), 1), ((18, 30), 1), ((19, 31), 1), ((20, 24), 1), ((21, 25), 1), ((22, 26), 1), ((23, 27), -1), ((24, 20), -1), ((25, 21), -1), ((26, 22), -1), ((27, 23), 1), ((28, 16), -1), ((29, 17), 1), ((30, 18), 1), ((31, 19), 1)]
private def w_k13 : List (BIdx × Int) := [((.e (.o (.o (.o .z)))), 1), ((.o (.o (.e (.o .z)))), 1), ((.e (.o (.e (.o .z)))), -1), ((.e (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), -1), ((.e (.o (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), 1), ((.e (.o (.e (.o (.e .z))))), -1), ((.e (.e (.e (.o (.e .z))))), 1), ((.o (.o (.o (.e (.e .z))))), -1), ((.e (.o (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.e (.o (.o (.o (.e (.e .z)))))), 1), ((.o (.o (.e (.o (.e (.e .z)))))), 1), ((.e (.o (.e (.o (.e (.e .z)))))), -1), ((.e (.e (.e (.o (.e (.e .z)))))), 1), ((.o (.o (.o (.e (.e (.e .z)))))), -1), ((.e (.o (.o (.e (.e (.e .z)))))), 1), ((.o (.o (.e (.e (.e (.e .z)))))), 1), ((.e (.o (.e (.e (.e (.e .z)))))), -1), ((.e (.e (.e (.e (.e (.e .z)))))), 1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), -1), ((.e (.o (.o (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), -1), ((.e (.o (.e (.o (.e (.o (.o .z))))))), 1), ((.e (.e (.e (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), 1), ((.e (.o (.o (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), -1), ((.e (.o (.e (.e (.e (.o (.o .z))))))), 1), ((.e (.e (.e (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), 1), ((.e (.o (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k13 : List TermNat2 := [((0, 13), 1), ((1, 12), 1), ((2, 15), -1), ((3, 14), 1), ((4, 9), -1), ((5, 8), 1), ((6, 11), -1), ((7, 10), -1), ((8, 5), 1), ((9, 4), -1), ((10, 7), 1), ((11, 6), 1), ((12, 1), 1), ((13, 0), 1), ((14, 3), -1), ((15, 2), 1), ((16, 29), 1), ((17, 28), -1), ((18, 31), 1), ((19, 30), 1), ((20, 25), 1), ((21, 24), 1), ((22, 27), -1), ((23, 26), 1), ((24, 21), -1), ((25, 20), -1), ((26, 23), 1), ((27, 22), -1), ((28, 17), 1), ((29, 16), -1), ((30, 19), 1), ((31, 18), 1)]
private def w_k14 : List (BIdx × Int) := [((.e (.e (.o (.o .z)))), 1), ((.o (.o (.e (.o .z)))), -1), ((.e (.o (.e (.o .z)))), -1), ((.o (.o (.o (.e .z)))), -1), ((.e (.e (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), 1), ((.e (.o (.e (.o (.e .z))))), 1), ((.o (.o (.o (.e (.e .z))))), 1), ((.e (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.o (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.e (.e (.o (.o (.e (.e .z)))))), 1), ((.o (.o (.e (.o (.e (.e .z)))))), -1), ((.e (.o (.e (.o (.e (.e .z)))))), -1), ((.o (.o (.o (.e (.e (.e .z)))))), -1), ((.e (.e (.o (.e (.e (.e .z)))))), -1), ((.o (.o (.e (.e (.e (.e .z)))))), 1), ((.e (.o (.e (.e (.e (.e .z)))))), 1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), 1), ((.e (.e (.o (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), 1), ((.e (.o (.e (.o (.e (.o (.o .z))))))), 1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), 1), ((.e (.e (.o (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), -1), ((.e (.o (.e (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), -1), ((.e (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k14 : List TermNat2 := [((0, 14), 1), ((1, 15), 1), ((2, 12), 1), ((3, 13), -1), ((4, 10), -1), ((5, 11), 1), ((6, 8), 1), ((7, 9), 1), ((8, 6), 1), ((9, 7), -1), ((10, 4), -1), ((11, 5), -1), ((12, 2), 1), ((13, 3), 1), ((14, 0), 1), ((15, 1), -1), ((16, 30), 1), ((17, 31), -1), ((18, 28), -1), ((19, 29), -1), ((20, 26), 1), ((21, 27), 1), ((22, 24), 1), ((23, 25), -1), ((24, 22), -1), ((25, 23), -1), ((26, 20), -1), ((27, 21), 1), ((28, 18), 1), ((29, 19), -1), ((30, 16), -1), ((31, 17), -1)]
private def w_k15 : List (BIdx × Int) := [((.o (.e (.o (.o .z)))), 1), ((.e (.e (.o (.o .z)))), 1), ((.o (.o (.e (.o .z)))), -1), ((.o (.e (.e (.o .z)))), -1), ((.o (.o (.o (.e .z)))), -1), ((.o (.e (.o (.o (.e .z))))), -1), ((.e (.e (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), 1), ((.o (.e (.e (.o (.e .z))))), 1), ((.o (.o (.o (.e (.e .z))))), 1), ((.o (.e (.o (.e (.o (.o .z)))))), 1), ((.e (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.o (.e (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.o (.e (.o (.o (.e (.e .z)))))), 1), ((.e (.e (.o (.o (.e (.e .z)))))), 1), ((.o (.o (.e (.o (.e (.e .z)))))), -1), ((.o (.e (.e (.o (.e (.e .z)))))), -1), ((.o (.o (.o (.e (.e (.e .z)))))), -1), ((.o (.e (.o (.e (.e (.e .z)))))), -1), ((.e (.e (.o (.e (.e (.e .z)))))), -1), ((.o (.o (.e (.e (.e (.e .z)))))), 1), ((.o (.e (.e (.e (.e (.e .z)))))), 1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), 1), ((.o (.e (.o (.o (.e (.o (.o .z))))))), -1), ((.e (.e (.o (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), 1), ((.o (.e (.e (.o (.e (.o (.o .z))))))), 1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), 1), ((.o (.e (.o (.e (.e (.o (.o .z))))))), 1), ((.e (.e (.o (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), -1), ((.o (.e (.e (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.e (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.e (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k15 : List TermNat2 := [((0, 15), 1), ((1, 14), 1), ((2, 13), -1), ((3, 12), 1), ((4, 11), 1), ((5, 10), -1), ((6, 9), 1), ((7, 8), 1), ((8, 7), -1), ((9, 6), 1), ((10, 5), -1), ((11, 4), -1), ((12, 3), 1), ((13, 2), 1), ((14, 1), -1), ((15, 0), 1), ((16, 31), -1), ((17, 30), 1), ((18, 29), -1), ((19, 28), -1), ((20, 27), 1), ((21, 26), 1), ((22, 25), -1), ((23, 24), 1), ((24, 23), -1), ((25, 22), -1), ((26, 21), 1), ((27, 20), -1), ((28, 19), -1), ((29, 18), 1), ((30, 17), -1), ((31, 16), -1)]
private def w_k16 : List (BIdx × Int) := [((.o .z), -1), ((.e .z), -1), ((.o (.o .z)), 1), ((.o (.e .z)), 1), ((.o (.o (.o .z))), 1), ((.o (.e (.o (.o .z)))), 1), ((.e (.e (.o (.o .z)))), 1), ((.o (.o (.e (.o .z)))), -1), ((.o (.e (.e (.o .z)))), -1), ((.o (.o (.o (.e .z)))), -1), ((.o (.e (.o (.o (.o .z))))), 1), ((.e (.e (.o (.o (.o .z))))), 1), ((.o (.o (.e (.o (.o .z))))), -1), ((.o (.e (.e (.o (.o .z))))), -1), ((.o (.o (.o (.e (.o .z))))), -1), ((.o (.e (.o (.o (.e .z))))), 1), ((.e (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.o (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), -1), ((.o (.e (.o (.e (.e .z))))), -1), ((.e (.e (.o (.e (.e .z))))), -1), ((.o (.o (.e (.e (.e .z))))), 1), ((.o (.e (.e (.e (.e .z))))), 1), ((.o (.o (.o (.o (.o (.o .z)))))), 1), ((.o (.e (.o (.e (.o (.o .z)))))), 1), ((.e (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.o (.e (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.o (.e (.o (.e (.o (.e .z)))))), -1), ((.e (.e (.o (.e (.o (.e .z)))))), -1), ((.o (.o (.e (.e (.o (.e .z)))))), 1), ((.o (.e (.e (.e (.o (.e .z)))))), 1), ((.o (.o (.o (.o (.e (.e .z)))))), 1), ((.o (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.e (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.e (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k16 : List TermNat2 := [((0, 16), 1), ((1, 17), 1), ((2, 18), 1), ((3, 19), -1), ((4, 20), 1), ((5, 21), -1), ((6, 22), -1), ((7, 23), -1), ((8, 24), 1), ((9, 25), -1), ((10, 26), -1), ((11, 27), -1), ((12, 28), -1), ((13, 29), -1), ((14, 30), -1), ((15, 31), 1), ((16, 0), 1), ((17, 1), -1), ((18, 2), -1), ((19, 3), -1), ((20, 4), -1), ((21, 5), -1), ((22, 6), -1), ((23, 7), 1), ((24, 8), -1), ((25, 9), -1), ((26, 10), -1), ((27, 11), 1), ((28, 12), -1), ((29, 13), 1), ((30, 14), 1), ((31, 15), 1)]
private def w_k17 : List (BIdx × Int) := [((.e .z), -1), ((.o (.o .z)), 1), ((.e (.o .z)), 1), ((.o (.o (.o .z))), 1), ((.e (.e (.o (.o .z)))), 1), ((.o (.o (.e (.o .z)))), -1), ((.e (.o (.e (.o .z)))), -1), ((.o (.o (.o (.e .z)))), -1), ((.e (.e (.o (.o (.o .z))))), 1), ((.o (.o (.e (.o (.o .z))))), -1), ((.e (.o (.e (.o (.o .z))))), -1), ((.o (.o (.o (.e (.o .z))))), -1), ((.e (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.o (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), -1), ((.e (.e (.o (.e (.e .z))))), -1), ((.o (.o (.e (.e (.e .z))))), 1), ((.e (.o (.e (.e (.e .z))))), 1), ((.o (.o (.o (.o (.o (.o .z)))))), 1), ((.e (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.o (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.e (.e (.o (.e (.o (.e .z)))))), -1), ((.o (.o (.e (.e (.o (.e .z)))))), 1), ((.e (.o (.e (.e (.o (.e .z)))))), 1), ((.o (.o (.o (.o (.e (.e .z)))))), 1), ((.e (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k17 : List TermNat2 := [((0, 17), 1), ((1, 16), 1), ((2, 19), -1), ((3, 18), 1), ((4, 21), -1), ((5, 20), 1), ((6, 23), -1), ((7, 22), -1), ((8, 25), -1), ((9, 24), 1), ((10, 27), -1), ((11, 26), -1), ((12, 29), -1), ((13, 28), -1), ((14, 31), 1), ((15, 30), -1), ((16, 1), -1), ((17, 0), 1), ((18, 3), -1), ((19, 2), -1), ((20, 5), -1), ((21, 4), -1), ((22, 7), 1), ((23, 6), -1), ((24, 9), -1), ((25, 8), -1), ((26, 11), 1), ((27, 10), -1), ((28, 13), 1), ((29, 12), -1), ((30, 15), 1), ((31, 14), 1)]
private def w_k18 : List (BIdx × Int) := [(.z, 1), ((.o (.o .z)), 1), ((.e (.o .z)), -1), ((.e (.e .z)), 1), ((.o (.o (.o .z))), -1), ((.e (.o (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), -1), ((.e (.o (.e (.o .z)))), 1), ((.e (.e (.e (.o .z)))), -1), ((.o (.o (.o (.e .z)))), 1), ((.e (.o (.o (.o (.o .z))))), 1), ((.o (.o (.e (.o (.o .z))))), 1), ((.e (.o (.e (.o (.o .z))))), -1), ((.e (.e (.e (.o (.o .z))))), 1), ((.o (.o (.o (.e (.o .z))))), -1), ((.e (.o (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), 1), ((.e (.o (.e (.o (.e .z))))), -1), ((.e (.e (.e (.o (.e .z))))), 1), ((.o (.o (.o (.e (.e .z))))), -1), ((.e (.o (.o (.e (.e .z))))), 1), ((.o (.o (.e (.e (.e .z))))), 1), ((.e (.o (.e (.e (.e .z))))), -1), ((.e (.e (.e (.e (.e .z))))), 1), ((.o (.o (.o (.o (.o (.o .z)))))), -1), ((.e (.o (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.e (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.e (.o (.o (.e (.o (.e .z)))))), -1), ((.o (.o (.e (.e (.o (.e .z)))))), -1), ((.e (.o (.e (.e (.o (.e .z)))))), 1), ((.e (.e (.e (.e (.o (.e .z)))))), -1), ((.o (.o (.o (.o (.e (.e .z)))))), 1), ((.e (.o (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k18 : List TermNat2 := [((0, 18), 1), ((1, 19), 1), ((2, 16), 1), ((3, 17), -1), ((4, 22), -1), ((5, 23), 1), ((6, 20), 1), ((7, 21), 1), ((8, 26), -1), ((9, 27), 1), ((10, 24), 1), ((11, 25), 1), ((12, 30), -1), ((13, 31), -1), ((14, 28), -1), ((15, 29), 1), ((16, 2), -1), ((17, 3), 1), ((18, 0), 1), ((19, 1), 1), ((20, 6), -1), ((21, 7), -1), ((22, 4), -1), ((23, 5), 1), ((24, 10), -1), ((25, 11), -1), ((26, 8), -1), ((27, 9), 1), ((28, 14), 1), ((29, 15), -1), ((30, 12), -1), ((31, 13), -1)]
private def w_k19 : List (BIdx × Int) := [((.o .z), -1), ((.o (.o .z)), 1), ((.e (.e .z)), 1), ((.o (.o (.o .z))), -1), ((.o (.e (.o (.o .z)))), 1), ((.o (.o (.e (.o .z)))), -1), ((.e (.e (.e (.o .z)))), -1), ((.o (.o (.o (.e .z)))), 1), ((.o (.e (.o (.o (.o .z))))), -1), ((.o (.o (.e (.o (.o .z))))), 1), ((.e (.e (.e (.o (.o .z))))), 1), ((.o (.o (.o (.e (.o .z))))), -1), ((.o (.e (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), 1), ((.e (.e (.e (.o (.e .z))))), 1), ((.o (.o (.o (.e (.e .z))))), -1), ((.o (.e (.o (.e (.e .z))))), -1), ((.o (.o (.e (.e (.e .z))))), 1), ((.e (.e (.e (.e (.e .z))))), 1), ((.o (.o (.o (.o (.o (.o .z)))))), -1), ((.o (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.e (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.o (.e (.o (.e (.o (.e .z)))))), 1), ((.o (.o (.e (.e (.o (.e .z)))))), -1), ((.e (.e (.e (.e (.o (.e .z)))))), -1), ((.o (.o (.o (.o (.e (.e .z)))))), 1), ((.o (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k19 : List TermNat2 := [((0, 19), 1), ((1, 18), 1), ((2, 17), -1), ((3, 16), 1), ((4, 23), 1), ((5, 22), -1), ((6, 21), 1), ((7, 20), 1), ((8, 27), 1), ((9, 26), -1), ((10, 25), 1), ((11, 24), 1), ((12, 31), -1), ((13, 30), -1), ((14, 29), 1), ((15, 28), -1), ((16, 3), 1), ((17, 2), -1), ((18, 1), 1), ((19, 0), 1), ((20, 7), -1), ((21, 6), -1), ((22, 5), 1), ((23, 4), -1), ((24, 11), -1), ((25, 10), -1), ((26, 9), 1), ((27, 8), -1), ((28, 15), -1), ((29, 14), 1), ((30, 13), -1), ((31, 12), -1)]
private def w_k20 : List (BIdx × Int) := [((.e (.o (.o .z))), 2), ((.o (.o (.e .z))), 2), ((.e (.o (.e .z))), -2), ((.e (.e (.e .z))), 2), ((.o (.o (.o (.o .z)))), -2), ((.e (.o (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), -1), ((.e (.o (.e (.o .z)))), 1), ((.e (.e (.e (.o .z)))), -1), ((.o (.o (.o (.e .z)))), 1), ((.e (.o (.o (.e .z)))), -2), ((.o (.o (.e (.e .z)))), -2), ((.e (.o (.e (.e .z)))), 2), ((.e (.e (.e (.e .z)))), -2), ((.o (.o (.o (.o (.o .z))))), 2), ((.e (.o (.o (.e (.o .z))))), -4), ((.o (.o (.e (.e (.o .z))))), -4), ((.e (.o (.e (.e (.o .z))))), 4), ((.e (.e (.e (.e (.o .z))))), -4), ((.o (.o (.o (.o (.e .z))))), 4), ((.e (.o (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.o (.e (.o (.e .z))))), 1), ((.e (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), 1), ((.e (.o (.o (.o (.o (.o .z)))))), 2), ((.o (.o (.e (.o (.o (.o .z)))))), 2), ((.e (.o (.e (.o (.o (.o .z)))))), -2), ((.e (.e (.e (.o (.o (.o .z)))))), 2), ((.o (.o (.o (.e (.o (.o .z)))))), -2), ((.e (.o (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.e (.o (.o (.e (.e (.o .z)))))), -2), ((.o (.o (.e (.e (.e (.o .z)))))), -2), ((.e (.o (.e (.e (.e (.o .z)))))), 2), ((.e (.e (.e (.e (.e (.o .z)))))), -2), ((.o (.o (.o (.o (.o (.e .z)))))), 2), ((.e (.o (.o (.o (.o (.e .z)))))), -4), ((.o (.o (.e (.o (.o (.e .z)))))), -4), ((.e (.o (.e (.o (.o (.e .z)))))), 4), ((.e (.e (.e (.o (.o (.e .z)))))), -4), ((.o (.o (.o (.e (.o (.e .z)))))), 4), ((.e (.o (.o (.o (.e (.e .z)))))), -1), ((.o (.o (.e (.o (.e (.e .z)))))), -1), ((.e (.o (.e (.o (.e (.e .z)))))), 1), ((.e (.e (.e (.o (.e (.e .z)))))), -1), ((.o (.o (.o (.e (.e (.e .z)))))), 1), ((.e (.o (.o (.e (.e (.e .z)))))), -1), ((.o (.o (.e (.e (.e (.e .z)))))), -1), ((.e (.o (.e (.e (.e (.e .z)))))), 1), ((.e (.e (.e (.e (.e (.e .z)))))), -1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), 1), ((.e (.o (.o (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), 2), ((.e (.o (.e (.o (.o (.o (.o .z))))))), -2), ((.e (.e (.e (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), -2), ((.e (.o (.o (.e (.o (.o (.o .z))))))), 4), ((.o (.o (.e (.e (.o (.o (.o .z))))))), 4), ((.e (.o (.e (.e (.o (.o (.o .z))))))), -4), ((.e (.e (.e (.e (.o (.o (.o .z))))))), 4), ((.o (.o (.o (.o (.e (.o (.o .z))))))), -4), ((.e (.o (.o (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), -1), ((.e (.o (.e (.o (.e (.o (.o .z))))))), 1), ((.e (.e (.e (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), 1), ((.e (.o (.o (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), -1), ((.e (.o (.e (.e (.e (.o (.o .z))))))), 1), ((.e (.e (.e (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), 1), ((.e (.o (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k20 : List TermNat2 := [((0, 20), 1), ((1, 21), 1), ((2, 22), 1), ((3, 23), -1), ((4, 16), 1), ((5, 17), -1), ((6, 18), -1), ((7, 19), -1), ((8, 28), -1), ((9, 29), 1), ((10, 30), 1), ((11, 31), 1), ((12, 24), 1), ((13, 25), 1), ((14, 26), 1), ((15, 27), -1), ((16, 4), -1), ((17, 5), 1), ((18, 6), 1), ((19, 7), 1), ((20, 0), 1), ((21, 1), 1), ((22, 2), 1), ((23, 3), -1), ((24, 12), -1), ((25, 13), -1), ((26, 14), -1), ((27, 15), 1), ((28, 8), -1), ((29, 9), 1), ((30, 10), 1), ((31, 11), 1)]
private def w_k21 : List (BIdx × Int) := [((.o (.e (.o .z))), -2), ((.o (.o (.e .z))), 2), ((.e (.e (.e .z))), 2), ((.o (.o (.o (.o .z)))), -2), ((.o (.e (.o (.o .z)))), 1), ((.o (.o (.e (.o .z)))), -1), ((.e (.e (.e (.o .z)))), -1), ((.o (.o (.o (.e .z)))), 1), ((.o (.e (.o (.e .z)))), 2), ((.o (.o (.e (.e .z)))), -2), ((.e (.e (.e (.e .z)))), -2), ((.o (.o (.o (.o (.o .z))))), 2), ((.o (.e (.o (.e (.o .z))))), 4), ((.o (.o (.e (.e (.o .z))))), -4), ((.e (.e (.e (.e (.o .z))))), -4), ((.o (.o (.o (.o (.e .z))))), 4), ((.o (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), 1), ((.o (.e (.o (.o (.o (.o .z)))))), -2), ((.o (.o (.e (.o (.o (.o .z)))))), 2), ((.e (.e (.e (.o (.o (.o .z)))))), 2), ((.o (.o (.o (.e (.o (.o .z)))))), -2), ((.o (.e (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.o (.e (.o (.e (.e (.o .z)))))), 2), ((.o (.o (.e (.e (.e (.o .z)))))), -2), ((.e (.e (.e (.e (.e (.o .z)))))), -2), ((.o (.o (.o (.o (.o (.e .z)))))), 2), ((.o (.e (.o (.o (.o (.e .z)))))), 4), ((.o (.o (.e (.o (.o (.e .z)))))), -4), ((.e (.e (.e (.o (.o (.e .z)))))), -4), ((.o (.o (.o (.e (.o (.e .z)))))), 4), ((.o (.e (.o (.o (.e (.e .z)))))), 1), ((.o (.o (.e (.o (.e (.e .z)))))), -1), ((.e (.e (.e (.o (.e (.e .z)))))), -1), ((.o (.o (.o (.e (.e (.e .z)))))), 1), ((.o (.e (.o (.e (.e (.e .z)))))), 1), ((.o (.o (.e (.e (.e (.e .z)))))), -1), ((.e (.e (.e (.e (.e (.e .z)))))), -1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), 1), ((.o (.e (.o (.o (.o (.o (.o .z))))))), -2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), 2), ((.e (.e (.e (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), -2), ((.o (.e (.o (.e (.o (.o (.o .z))))))), -4), ((.o (.o (.e (.e (.o (.o (.o .z))))))), 4), ((.e (.e (.e (.e (.o (.o (.o .z))))))), 4), ((.o (.o (.o (.o (.e (.o (.o .z))))))), -4), ((.o (.e (.o (.o (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), -1), ((.e (.e (.e (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), 1), ((.o (.e (.o (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), -1), ((.e (.e (.e (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k21 : List TermNat2 := [((0, 21), 1), ((1, 20), 1), ((2, 23), -1), ((3, 22), 1), ((4, 17), -1), ((5, 16), 1), ((6, 19), -1), ((7, 18), -1), ((8, 29), 1), ((9, 28), -1), ((10, 31), 1), ((11, 30), 1), ((12, 25), 1), ((13, 24), 1), ((14, 27), -1), ((15, 26), 1), ((16, 5), 1), ((17, 4), -1), ((18, 7), 1), ((19, 6), 1), ((20, 1), 1), ((21, 0), 1), ((22, 3), -1), ((23, 2), 1), ((24, 13), -1), ((25, 12), -1), ((26, 15), 1), ((27, 14), -1), ((28, 9), 1), ((29, 8), -1), ((30, 11), 1), ((31, 10), 1)]
private def w_k22 : List (BIdx × Int) := [((.o (.e (.o .z))), -2), ((.e (.e (.o .z))), -2), ((.o (.o (.e .z))), 2), ((.o (.e (.e .z))), 2), ((.o (.o (.o (.o .z)))), 2), ((.o (.e (.o (.o .z)))), -1), ((.e (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.o (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), 1), ((.o (.e (.o (.e .z)))), -2), ((.e (.e (.o (.e .z)))), -2), ((.o (.o (.e (.e .z)))), 2), ((.o (.e (.e (.e .z)))), 2), ((.o (.o (.o (.o (.o .z))))), 2), ((.o (.e (.o (.o (.e .z))))), 1), ((.e (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.o (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), -1), ((.o (.e (.o (.o (.o (.o .z)))))), 2), ((.e (.e (.o (.o (.o (.o .z)))))), 2), ((.o (.o (.e (.o (.o (.o .z)))))), -2), ((.o (.e (.e (.o (.o (.o .z)))))), -2), ((.o (.o (.o (.e (.o (.o .z)))))), -2), ((.o (.e (.o (.e (.o (.o .z)))))), -1), ((.e (.e (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.o (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.o (.e (.o (.e (.e (.o .z)))))), 2), ((.e (.e (.o (.e (.e (.o .z)))))), 2), ((.o (.o (.e (.e (.e (.o .z)))))), -2), ((.o (.e (.e (.e (.e (.o .z)))))), -2), ((.o (.o (.o (.o (.o (.e .z)))))), -2), ((.o (.e (.o (.o (.e (.e .z)))))), -1), ((.e (.e (.o (.o (.e (.e .z)))))), -1), ((.o (.o (.e (.o (.e (.e .z)))))), 1), ((.o (.e (.e (.o (.e (.e .z)))))), 1), ((.o (.o (.o (.e (.e (.e .z)))))), 1), ((.o (.e (.o (.e (.e (.e .z)))))), 1), ((.e (.e (.o (.e (.e (.e .z)))))), 1), ((.o (.o (.e (.e (.e (.e .z)))))), -1), ((.o (.e (.e (.e (.e (.e .z)))))), -1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), -1), ((.o (.e (.o (.o (.o (.o (.o .z))))))), -2), ((.e (.e (.o (.o (.o (.o (.o .z))))))), -2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), 2), ((.o (.e (.e (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), 2), ((.o (.e (.o (.o (.e (.o (.o .z))))))), 1), ((.e (.e (.o (.o (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), -1), ((.o (.e (.e (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), -1), ((.o (.e (.o (.e (.e (.o (.o .z))))))), -1), ((.e (.e (.o (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), 1), ((.o (.e (.e (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.e (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.e (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k22 : List TermNat2 := [((0, 22), 1), ((1, 23), 1), ((2, 20), 1), ((3, 21), -1), ((4, 18), -1), ((5, 19), 1), ((6, 16), 1), ((7, 17), 1), ((8, 30), 1), ((9, 31), -1), ((10, 28), -1), ((11, 29), -1), ((12, 26), 1), ((13, 27), 1), ((14, 24), 1), ((15, 25), -1), ((16, 6), 1), ((17, 7), -1), ((18, 4), -1), ((19, 5), -1), ((20, 2), 1), ((21, 3), 1), ((22, 0), 1), ((23, 1), -1), ((24, 14), -1), ((25, 15), -1), ((26, 12), -1), ((27, 13), 1), ((28, 10), 1), ((29, 11), -1), ((30, 8), -1), ((31, 9), -1)]
private def w_k23 : List (BIdx × Int) := [((.e (.e (.o .z))), -2), ((.o (.o (.e .z))), 2), ((.e (.o (.e .z))), 2), ((.o (.o (.o (.o .z)))), 2), ((.e (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.e (.o (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), 1), ((.e (.e (.o (.e .z)))), -2), ((.o (.o (.e (.e .z)))), 2), ((.e (.o (.e (.e .z)))), 2), ((.o (.o (.o (.o (.o .z))))), 2), ((.e (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.o (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), -1), ((.e (.e (.o (.o (.o (.o .z)))))), 2), ((.o (.o (.e (.o (.o (.o .z)))))), -2), ((.e (.o (.e (.o (.o (.o .z)))))), -2), ((.o (.o (.o (.e (.o (.o .z)))))), -2), ((.e (.e (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.o (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.e (.e (.o (.e (.e (.o .z)))))), 2), ((.o (.o (.e (.e (.e (.o .z)))))), -2), ((.e (.o (.e (.e (.e (.o .z)))))), -2), ((.o (.o (.o (.o (.o (.e .z)))))), -2), ((.e (.e (.o (.o (.e (.e .z)))))), -1), ((.o (.o (.e (.o (.e (.e .z)))))), 1), ((.e (.o (.e (.o (.e (.e .z)))))), 1), ((.o (.o (.o (.e (.e (.e .z)))))), 1), ((.e (.e (.o (.e (.e (.e .z)))))), 1), ((.o (.o (.e (.e (.e (.e .z)))))), -1), ((.e (.o (.e (.e (.e (.e .z)))))), -1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), -1), ((.e (.e (.o (.o (.o (.o (.o .z))))))), -2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), 2), ((.e (.o (.e (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), 2), ((.e (.e (.o (.o (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), -1), ((.e (.o (.e (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), -1), ((.e (.e (.o (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), 1), ((.e (.o (.e (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), 1), ((.e (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k23 : List TermNat2 := [((0, 23), 1), ((1, 22), 1), ((2, 21), -1), ((3, 20), 1), ((4, 19), 1), ((5, 18), -1), ((6, 17), 1), ((7, 16), 1), ((8, 31), -1), ((9, 30), 1), ((10, 29), -1), ((11, 28), -1), ((12, 27), 1), ((13, 26), 1), ((14, 25), -1), ((15, 24), 1), ((16, 7), -1), ((17, 6), 1), ((18, 5), -1), ((19, 4), -1), ((20, 3), 1), ((21, 2), 1), ((22, 1), -1), ((23, 0), 1), ((24, 15), -1), ((25, 14), -1), ((26, 13), 1), ((27, 12), -1), ((28, 11), -1), ((29, 10), 1), ((30, 9), -1), ((31, 8), -1)]
private def w_k24 : List (BIdx × Int) := [(.z, 1), ((.o (.o .z)), 1), ((.e (.o .z)), -1), ((.e (.e .z)), 1), ((.o (.o (.o .z))), -1), ((.e (.o (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), -1), ((.e (.o (.e (.o .z)))), 1), ((.e (.e (.e (.o .z)))), -1), ((.o (.o (.o (.e .z)))), 1), ((.e (.o (.o (.o (.o .z))))), -1), ((.o (.o (.e (.o (.o .z))))), -1), ((.e (.o (.e (.o (.o .z))))), 1), ((.e (.e (.e (.o (.o .z))))), -1), ((.o (.o (.o (.e (.o .z))))), 1), ((.e (.o (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.o (.e (.o (.e .z))))), 1), ((.e (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), 1), ((.e (.o (.o (.e (.e .z))))), 1), ((.o (.o (.e (.e (.e .z))))), 1), ((.e (.o (.e (.e (.e .z))))), -1), ((.e (.e (.e (.e (.e .z))))), 1), ((.o (.o (.o (.o (.o (.o .z)))))), -1), ((.e (.o (.o (.o (.o (.o .z)))))), 2), ((.o (.o (.e (.o (.o (.o .z)))))), 2), ((.e (.o (.e (.o (.o (.o .z)))))), -2), ((.e (.e (.e (.o (.o (.o .z)))))), 2), ((.o (.o (.o (.e (.o (.o .z)))))), -2), ((.e (.o (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.e (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.e (.o (.o (.o (.e (.o .z)))))), 2), ((.o (.o (.e (.o (.e (.o .z)))))), 2), ((.e (.o (.e (.o (.e (.o .z)))))), -2), ((.e (.e (.e (.o (.e (.o .z)))))), 2), ((.o (.o (.o (.e (.e (.o .z)))))), -2), ((.e (.o (.o (.e (.e (.o .z)))))), 2), ((.o (.o (.e (.e (.e (.o .z)))))), 2), ((.e (.o (.e (.e (.e (.o .z)))))), -2), ((.e (.e (.e (.e (.e (.o .z)))))), 2), ((.o (.o (.o (.o (.o (.e .z)))))), -2), ((.e (.o (.o (.e (.o (.e .z)))))), 1), ((.o (.o (.e (.e (.o (.e .z)))))), 1), ((.e (.o (.e (.e (.o (.e .z)))))), -1), ((.e (.e (.e (.e (.o (.e .z)))))), 1), ((.o (.o (.o (.o (.e (.e .z)))))), -1), ((.e (.o (.o (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), 2), ((.e (.o (.e (.o (.o (.o (.o .z))))))), -2), ((.e (.e (.e (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), -2), ((.e (.o (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k24 : List TermNat2 := [((0, 24), 1), ((1, 25), 1), ((2, 26), 1), ((3, 27), -1), ((4, 28), 1), ((5, 29), -1), ((6, 30), -1), ((7, 31), -1), ((8, 16), 1), ((9, 17), -1), ((10, 18), -1), ((11, 19), -1), ((12, 20), -1), ((13, 21), -1), ((14, 22), -1), ((15, 23), 1), ((16, 8), -1), ((17, 9), 1), ((18, 10), 1), ((19, 11), 1), ((20, 12), 1), ((21, 13), 1), ((22, 14), 1), ((23, 15), -1), ((24, 0), 1), ((25, 1), 1), ((26, 2), 1), ((27, 3), -1), ((28, 4), 1), ((29, 5), -1), ((30, 6), -1), ((31, 7), -1)]
private def w_k25 : List (BIdx × Int) := [((.o .z), -1), ((.o (.o .z)), 1), ((.e (.e .z)), 1), ((.o (.o (.o .z))), -1), ((.o (.e (.o (.o .z)))), 1), ((.o (.o (.e (.o .z)))), -1), ((.e (.e (.e (.o .z)))), -1), ((.o (.o (.o (.e .z)))), 1), ((.o (.e (.o (.o (.o .z))))), 1), ((.o (.o (.e (.o (.o .z))))), -1), ((.e (.e (.e (.o (.o .z))))), -1), ((.o (.o (.o (.e (.o .z))))), 1), ((.o (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), 1), ((.o (.e (.o (.e (.e .z))))), -1), ((.o (.o (.e (.e (.e .z))))), 1), ((.e (.e (.e (.e (.e .z))))), 1), ((.o (.o (.o (.o (.o (.o .z)))))), -1), ((.o (.e (.o (.o (.o (.o .z)))))), -2), ((.o (.o (.e (.o (.o (.o .z)))))), 2), ((.e (.e (.e (.o (.o (.o .z)))))), 2), ((.o (.o (.o (.e (.o (.o .z)))))), -2), ((.o (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.e (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.o (.e (.o (.o (.e (.o .z)))))), -2), ((.o (.o (.e (.o (.e (.o .z)))))), 2), ((.e (.e (.e (.o (.e (.o .z)))))), 2), ((.o (.o (.o (.e (.e (.o .z)))))), -2), ((.o (.e (.o (.e (.e (.o .z)))))), -2), ((.o (.o (.e (.e (.e (.o .z)))))), 2), ((.e (.e (.e (.e (.e (.o .z)))))), 2), ((.o (.o (.o (.o (.o (.e .z)))))), -2), ((.o (.e (.o (.e (.o (.e .z)))))), -1), ((.o (.o (.e (.e (.o (.e .z)))))), 1), ((.e (.e (.e (.e (.o (.e .z)))))), 1), ((.o (.o (.o (.o (.e (.e .z)))))), -1), ((.o (.e (.o (.o (.o (.o (.o .z))))))), -2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), 2), ((.e (.e (.e (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), -2), ((.o (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k25 : List TermNat2 := [((0, 25), 1), ((1, 24), 1), ((2, 27), -1), ((3, 26), 1), ((4, 29), -1), ((5, 28), 1), ((6, 31), -1), ((7, 30), -1), ((8, 17), -1), ((9, 16), 1), ((10, 19), -1), ((11, 18), -1), ((12, 21), -1), ((13, 20), -1), ((14, 23), 1), ((15, 22), -1), ((16, 9), 1), ((17, 8), -1), ((18, 11), 1), ((19, 10), 1), ((20, 13), 1), ((21, 12), 1), ((22, 15), -1), ((23, 14), 1), ((24, 1), 1), ((25, 0), 1), ((26, 3), -1), ((27, 2), 1), ((28, 5), -1), ((29, 4), 1), ((30, 7), -1), ((31, 6), -1)]
private def w_k26 : List (BIdx × Int) := [((.o .z), 1), ((.e .z), 1), ((.o (.o .z)), -1), ((.o (.e .z)), -1), ((.o (.o (.o .z))), -1), ((.o (.e (.o (.o .z)))), -1), ((.e (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.o (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), 1), ((.o (.e (.o (.o (.o .z))))), -1), ((.e (.e (.o (.o (.o .z))))), -1), ((.o (.o (.e (.o (.o .z))))), 1), ((.o (.e (.e (.o (.o .z))))), 1), ((.o (.o (.o (.e (.o .z))))), 1), ((.o (.e (.o (.e (.o .z))))), -4), ((.e (.e (.o (.e (.o .z))))), -4), ((.o (.o (.e (.e (.o .z))))), 4), ((.o (.e (.e (.e (.o .z))))), 4), ((.o (.o (.o (.o (.e .z))))), 4), ((.o (.e (.o (.o (.e .z))))), 1), ((.e (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.o (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), -1), ((.o (.e (.o (.e (.e .z))))), -1), ((.e (.e (.o (.e (.e .z))))), -1), ((.o (.o (.e (.e (.e .z))))), 1), ((.o (.e (.e (.e (.e .z))))), 1), ((.o (.o (.o (.o (.o (.o .z)))))), 1), ((.o (.e (.o (.o (.o (.o .z)))))), 2), ((.e (.e (.o (.o (.o (.o .z)))))), 2), ((.o (.o (.e (.o (.o (.o .z)))))), -2), ((.o (.e (.e (.o (.o (.o .z)))))), -2), ((.o (.o (.o (.e (.o (.o .z)))))), -2), ((.o (.e (.o (.e (.o (.o .z)))))), 1), ((.e (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.o (.e (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.o (.e (.o (.o (.e (.o .z)))))), 2), ((.e (.e (.o (.o (.e (.o .z)))))), 2), ((.o (.o (.e (.o (.e (.o .z)))))), -2), ((.o (.e (.e (.o (.e (.o .z)))))), -2), ((.o (.o (.o (.e (.e (.o .z)))))), -2), ((.o (.e (.o (.e (.e (.o .z)))))), -2), ((.e (.e (.o (.e (.e (.o .z)))))), -2), ((.o (.o (.e (.e (.e (.o .z)))))), 2), ((.o (.e (.e (.e (.e (.o .z)))))), 2), ((.o (.o (.o (.o (.o (.e .z)))))), 2), ((.o (.e (.o (.o (.o (.e .z)))))), 4), ((.e (.e (.o (.o (.o (.e .z)))))), 4), ((.o (.o (.e (.o (.o (.e .z)))))), -4), ((.o (.e (.e (.o (.o (.e .z)))))), -4), ((.o (.o (.o (.e (.o (.e .z)))))), -4), ((.o (.e (.o (.e (.o (.e .z)))))), -1), ((.e (.e (.o (.e (.o (.e .z)))))), -1), ((.o (.o (.e (.e (.o (.e .z)))))), 1), ((.o (.e (.e (.e (.o (.e .z)))))), 1), ((.o (.o (.o (.o (.e (.e .z)))))), 1), ((.o (.e (.o (.o (.o (.o (.o .z))))))), -2), ((.e (.e (.o (.o (.o (.o (.o .z))))))), -2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), 2), ((.o (.e (.e (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), 2), ((.o (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.e (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.e (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k26 : List TermNat2 := [((0, 26), 1), ((1, 27), 1), ((2, 24), 1), ((3, 25), -1), ((4, 30), -1), ((5, 31), 1), ((6, 28), 1), ((7, 29), 1), ((8, 18), -1), ((9, 19), 1), ((10, 16), 1), ((11, 17), 1), ((12, 22), -1), ((13, 23), -1), ((14, 20), -1), ((15, 21), 1), ((16, 10), 1), ((17, 11), -1), ((18, 8), -1), ((19, 9), -1), ((20, 14), 1), ((21, 15), 1), ((22, 12), 1), ((23, 13), -1), ((24, 2), 1), ((25, 3), 1), ((26, 0), 1), ((27, 1), -1), ((28, 6), -1), ((29, 7), 1), ((30, 4), 1), ((31, 5), 1)]
private def w_k27 : List (BIdx × Int) := [((.e .z), 1), ((.o (.o .z)), -1), ((.e (.o .z)), -1), ((.o (.o (.o .z))), -1), ((.e (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.e (.o (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), 1), ((.e (.e (.o (.o (.o .z))))), -1), ((.o (.o (.e (.o (.o .z))))), 1), ((.e (.o (.e (.o (.o .z))))), 1), ((.o (.o (.o (.e (.o .z))))), 1), ((.e (.e (.o (.e (.o .z))))), -4), ((.o (.o (.e (.e (.o .z))))), 4), ((.e (.o (.e (.e (.o .z))))), 4), ((.o (.o (.o (.o (.e .z))))), 4), ((.e (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.o (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), -1), ((.e (.e (.o (.e (.e .z))))), -1), ((.o (.o (.e (.e (.e .z))))), 1), ((.e (.o (.e (.e (.e .z))))), 1), ((.o (.o (.o (.o (.o (.o .z)))))), 1), ((.e (.e (.o (.o (.o (.o .z)))))), 2), ((.o (.o (.e (.o (.o (.o .z)))))), -2), ((.e (.o (.e (.o (.o (.o .z)))))), -2), ((.o (.o (.o (.e (.o (.o .z)))))), -2), ((.e (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.o (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.e (.e (.o (.o (.e (.o .z)))))), 2), ((.o (.o (.e (.o (.e (.o .z)))))), -2), ((.e (.o (.e (.o (.e (.o .z)))))), -2), ((.o (.o (.o (.e (.e (.o .z)))))), -2), ((.e (.e (.o (.e (.e (.o .z)))))), -2), ((.o (.o (.e (.e (.e (.o .z)))))), 2), ((.e (.o (.e (.e (.e (.o .z)))))), 2), ((.o (.o (.o (.o (.o (.e .z)))))), 2), ((.e (.e (.o (.o (.o (.e .z)))))), 4), ((.o (.o (.e (.o (.o (.e .z)))))), -4), ((.e (.o (.e (.o (.o (.e .z)))))), -4), ((.o (.o (.o (.e (.o (.e .z)))))), -4), ((.e (.e (.o (.e (.o (.e .z)))))), -1), ((.o (.o (.e (.e (.o (.e .z)))))), 1), ((.e (.o (.e (.e (.o (.e .z)))))), 1), ((.o (.o (.o (.o (.e (.e .z)))))), 1), ((.e (.e (.o (.o (.o (.o (.o .z))))))), -2), ((.o (.o (.e (.o (.o (.o (.o .z))))))), 2), ((.e (.o (.e (.o (.o (.o (.o .z))))))), 2), ((.o (.o (.o (.e (.o (.o (.o .z))))))), 2), ((.e (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), -1)]
private def t_k27 : List TermNat2 := [((0, 27), 1), ((1, 26), 1), ((2, 25), -1), ((3, 24), 1), ((4, 31), 1), ((5, 30), -1), ((6, 29), 1), ((7, 28), 1), ((8, 19), 1), ((9, 18), -1), ((10, 17), 1), ((11, 16), 1), ((12, 23), -1), ((13, 22), -1), ((14, 21), 1), ((15, 20), -1), ((16, 11), -1), ((17, 10), 1), ((18, 9), -1), ((19, 8), -1), ((20, 15), 1), ((21, 14), 1), ((22, 13), -1), ((23, 12), 1), ((24, 3), 1), ((25, 2), 1), ((26, 1), -1), ((27, 0), 1), ((28, 7), 1), ((29, 6), -1), ((30, 5), 1), ((31, 4), 1)]
private def w_k28 : List (BIdx × Int) := [((.o (.e (.o (.o .z)))), -1), ((.e (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.o (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), 1), ((.o (.e (.o (.o (.e .z))))), -1), ((.e (.e (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), 1), ((.o (.e (.e (.o (.e .z))))), 1), ((.o (.o (.o (.e (.e .z))))), 1), ((.o (.e (.o (.e (.o (.o .z)))))), -1), ((.e (.e (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.o (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.o (.e (.o (.o (.e (.e .z)))))), -1), ((.e (.e (.o (.o (.e (.e .z)))))), -1), ((.o (.o (.e (.o (.e (.e .z)))))), 1), ((.o (.e (.e (.o (.e (.e .z)))))), 1), ((.o (.o (.o (.e (.e (.e .z)))))), 1), ((.o (.e (.o (.e (.e (.e .z)))))), -1), ((.e (.e (.o (.e (.e (.e .z)))))), -1), ((.o (.o (.e (.e (.e (.e .z)))))), 1), ((.o (.e (.e (.e (.e (.e .z)))))), 1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), 1), ((.o (.e (.o (.o (.e (.o (.o .z))))))), 1), ((.e (.e (.o (.o (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), -1), ((.o (.e (.e (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), -1), ((.o (.e (.o (.e (.e (.o (.o .z))))))), 1), ((.e (.e (.o (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), -1), ((.o (.e (.e (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.e (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.e (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k28 : List TermNat2 := [((0, 28), 1), ((1, 29), 1), ((2, 30), 1), ((3, 31), -1), ((4, 24), 1), ((5, 25), -1), ((6, 26), -1), ((7, 27), -1), ((8, 20), -1), ((9, 21), 1), ((10, 22), 1), ((11, 23), 1), ((12, 16), 1), ((13, 17), 1), ((14, 18), 1), ((15, 19), -1), ((16, 12), 1), ((17, 13), -1), ((18, 14), -1), ((19, 15), -1), ((20, 8), -1), ((21, 9), -1), ((22, 10), -1), ((23, 11), 1), ((24, 4), 1), ((25, 5), 1), ((26, 6), 1), ((27, 7), -1), ((28, 0), 1), ((29, 1), -1), ((30, 2), -1), ((31, 3), -1)]
private def w_k29 : List (BIdx × Int) := [((.e (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.e (.o (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), 1), ((.e (.e (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), 1), ((.e (.o (.e (.o (.e .z))))), 1), ((.o (.o (.o (.e (.e .z))))), 1), ((.e (.e (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.o (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.e (.e (.o (.o (.e (.e .z)))))), -1), ((.o (.o (.e (.o (.e (.e .z)))))), 1), ((.e (.o (.e (.o (.e (.e .z)))))), 1), ((.o (.o (.o (.e (.e (.e .z)))))), 1), ((.e (.e (.o (.e (.e (.e .z)))))), -1), ((.o (.o (.e (.e (.e (.e .z)))))), 1), ((.e (.o (.e (.e (.e (.e .z)))))), 1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), 1), ((.e (.e (.o (.o (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), -1), ((.e (.o (.e (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), -1), ((.e (.e (.o (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), -1), ((.e (.o (.e (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), -1), ((.e (.e (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k29 : List TermNat2 := [((0, 29), 1), ((1, 28), 1), ((2, 31), -1), ((3, 30), 1), ((4, 25), -1), ((5, 24), 1), ((6, 27), -1), ((7, 26), -1), ((8, 21), 1), ((9, 20), -1), ((10, 23), 1), ((11, 22), 1), ((12, 17), 1), ((13, 16), 1), ((14, 19), -1), ((15, 18), 1), ((16, 13), -1), ((17, 12), 1), ((18, 15), -1), ((19, 14), -1), ((20, 9), -1), ((21, 8), -1), ((22, 11), 1), ((23, 10), -1), ((24, 5), 1), ((25, 4), 1), ((26, 7), -1), ((27, 6), 1), ((28, 1), -1), ((29, 0), 1), ((30, 3), -1), ((31, 2), -1)]
private def w_k30 : List (BIdx × Int) := [((.e (.o (.o (.o .z)))), 1), ((.o (.o (.e (.o .z)))), 1), ((.e (.o (.e (.o .z)))), -1), ((.e (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), -1), ((.e (.o (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.o (.e (.o (.e .z))))), 1), ((.e (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), 1), ((.e (.o (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.e (.o (.o (.o (.e (.e .z)))))), 1), ((.o (.o (.e (.o (.e (.e .z)))))), 1), ((.e (.o (.e (.o (.e (.e .z)))))), -1), ((.e (.e (.e (.o (.e (.e .z)))))), 1), ((.o (.o (.o (.e (.e (.e .z)))))), -1), ((.e (.o (.o (.e (.e (.e .z)))))), -1), ((.o (.o (.e (.e (.e (.e .z)))))), -1), ((.e (.o (.e (.e (.e (.e .z)))))), 1), ((.e (.e (.e (.e (.e (.e .z)))))), -1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), 1), ((.e (.o (.o (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), -1), ((.e (.o (.e (.o (.e (.o (.o .z))))))), 1), ((.e (.e (.e (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), 1), ((.e (.o (.o (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), 1), ((.e (.o (.e (.e (.e (.o (.o .z))))))), -1), ((.e (.e (.e (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), -1), ((.e (.o (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.o (.e (.o (.o (.e (.o .z))))))), 1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k30 : List TermNat2 := [((0, 30), 1), ((1, 31), 1), ((2, 28), 1), ((3, 29), -1), ((4, 26), -1), ((5, 27), 1), ((6, 24), 1), ((7, 25), 1), ((8, 22), 1), ((9, 23), -1), ((10, 20), -1), ((11, 21), -1), ((12, 18), 1), ((13, 19), 1), ((14, 16), 1), ((15, 17), -1), ((16, 14), -1), ((17, 15), 1), ((18, 12), 1), ((19, 13), 1), ((20, 10), -1), ((21, 11), -1), ((22, 8), -1), ((23, 9), 1), ((24, 6), 1), ((25, 7), 1), ((26, 4), 1), ((27, 5), -1), ((28, 2), -1), ((29, 3), 1), ((30, 0), 1), ((31, 1), 1)]
private def w_k31 : List (BIdx × Int) := [((.o (.e (.o (.o .z)))), -1), ((.o (.o (.e (.o .z)))), 1), ((.e (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), -1), ((.o (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.e (.e (.e (.o (.e .z))))), -1), ((.o (.o (.o (.e (.e .z))))), 1), ((.o (.e (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.o (.e (.o (.o (.e (.e .z)))))), -1), ((.o (.o (.e (.o (.e (.e .z)))))), 1), ((.e (.e (.e (.o (.e (.e .z)))))), 1), ((.o (.o (.o (.e (.e (.e .z)))))), -1), ((.o (.e (.o (.e (.e (.e .z)))))), 1), ((.o (.o (.e (.e (.e (.e .z)))))), -1), ((.e (.e (.e (.e (.e (.e .z)))))), -1), ((.o (.o (.o (.o (.o (.o (.o .z))))))), 1), ((.o (.e (.o (.o (.e (.o (.o .z))))))), 1), ((.o (.o (.e (.o (.e (.o (.o .z))))))), -1), ((.e (.e (.e (.o (.e (.o (.o .z))))))), -1), ((.o (.o (.o (.e (.e (.o (.o .z))))))), 1), ((.o (.e (.o (.e (.e (.o (.o .z))))))), -1), ((.o (.o (.e (.e (.e (.o (.o .z))))))), 1), ((.e (.e (.e (.e (.e (.o (.o .z))))))), 1), ((.o (.o (.o (.o (.o (.e (.o .z))))))), -1), ((.o (.e (.o (.o (.o (.e (.o .z))))))), 1), ((.o (.o (.e (.o (.o (.e (.o .z))))))), -1), ((.e (.e (.e (.o (.o (.e (.o .z))))))), -1), ((.o (.o (.o (.e (.o (.e (.o .z))))))), 1)]
private def t_k31 : List TermNat2 := [((0, 31), 1), ((1, 30), 1), ((2, 29), -1), ((3, 28), 1), ((4, 27), 1), ((5, 26), -1), ((6, 25), 1), ((7, 24), 1), ((8, 23), -1), ((9, 22), 1), ((10, 21), -1), ((11, 20), -1), ((12, 19), 1), ((13, 18), 1), ((14, 17), -1), ((15, 16), 1), ((16, 15), 1), ((17, 14), -1), ((18, 13), 1), ((19, 12), 1), ((20, 11), -1), ((21, 10), -1), ((22, 9), 1), ((23, 8), -1), ((24, 7), 1), ((25, 6), 1), ((26, 5), -1), ((27, 4), 1), ((28, 3), 1), ((29, 2), -1), ((30, 1), 1), ((31, 0), 1)]
def W_batch : List (List (BIdx × Int)) := [w_k0, w_k1, w_k2, w_k3, w_k4, w_k5, w_k6, w_k7, w_k8, w_k9, w_k10, w_k11, w_k12, w_k13, w_k14, w_k15, w_k16, w_k17, w_k18, w_k19, w_k20, w_k21, w_k22, w_k23, w_k24, w_k25, w_k26, w_k27, w_k28, w_k29, w_k30, w_k31]
def T_batch : List (List TermNat2) := [t_k0, t_k1, t_k2, t_k3, t_k4, t_k5, t_k6, t_k7, t_k8, t_k9, t_k10, t_k11, t_k12, t_k13, t_k14, t_k15, t_k16, t_k17, t_k18, t_k19, t_k20, t_k21, t_k22, t_k23, t_k24, t_k25, t_k26, t_k27, t_k28, t_k29, t_k30, t_k31]

private theorem cert_k0 : accumSparseMat U_trie V_trie 32 32 w_k0 = termsToMat 2 32 32 t_k0 := rfl
private theorem cert_k1 : accumSparseMat U_trie V_trie 32 32 w_k1 = termsToMat 2 32 32 t_k1 := rfl
private theorem cert_k2 : accumSparseMat U_trie V_trie 32 32 w_k2 = termsToMat 2 32 32 t_k2 := rfl
private theorem cert_k3 : accumSparseMat U_trie V_trie 32 32 w_k3 = termsToMat 2 32 32 t_k3 := rfl
private theorem cert_k4 : accumSparseMat U_trie V_trie 32 32 w_k4 = termsToMat 2 32 32 t_k4 := rfl
private theorem cert_k5 : accumSparseMat U_trie V_trie 32 32 w_k5 = termsToMat 2 32 32 t_k5 := rfl
private theorem cert_k6 : accumSparseMat U_trie V_trie 32 32 w_k6 = termsToMat 2 32 32 t_k6 := rfl
private theorem cert_k7 : accumSparseMat U_trie V_trie 32 32 w_k7 = termsToMat 2 32 32 t_k7 := rfl
private theorem cert_k8 : accumSparseMat U_trie V_trie 32 32 w_k8 = termsToMat 2 32 32 t_k8 := rfl
private theorem cert_k9 : accumSparseMat U_trie V_trie 32 32 w_k9 = termsToMat 2 32 32 t_k9 := rfl
private theorem cert_k10 : accumSparseMat U_trie V_trie 32 32 w_k10 = termsToMat 2 32 32 t_k10 := rfl
private theorem cert_k11 : accumSparseMat U_trie V_trie 32 32 w_k11 = termsToMat 2 32 32 t_k11 := rfl
private theorem cert_k12 : accumSparseMat U_trie V_trie 32 32 w_k12 = termsToMat 2 32 32 t_k12 := rfl
private theorem cert_k13 : accumSparseMat U_trie V_trie 32 32 w_k13 = termsToMat 2 32 32 t_k13 := rfl
private theorem cert_k14 : accumSparseMat U_trie V_trie 32 32 w_k14 = termsToMat 2 32 32 t_k14 := rfl
private theorem cert_k15 : accumSparseMat U_trie V_trie 32 32 w_k15 = termsToMat 2 32 32 t_k15 := rfl
private theorem cert_k16 : accumSparseMat U_trie V_trie 32 32 w_k16 = termsToMat 2 32 32 t_k16 := rfl
private theorem cert_k17 : accumSparseMat U_trie V_trie 32 32 w_k17 = termsToMat 2 32 32 t_k17 := rfl
private theorem cert_k18 : accumSparseMat U_trie V_trie 32 32 w_k18 = termsToMat 2 32 32 t_k18 := rfl
private theorem cert_k19 : accumSparseMat U_trie V_trie 32 32 w_k19 = termsToMat 2 32 32 t_k19 := rfl
private theorem cert_k20 : accumSparseMat U_trie V_trie 32 32 w_k20 = termsToMat 2 32 32 t_k20 := rfl
private theorem cert_k21 : accumSparseMat U_trie V_trie 32 32 w_k21 = termsToMat 2 32 32 t_k21 := rfl
private theorem cert_k22 : accumSparseMat U_trie V_trie 32 32 w_k22 = termsToMat 2 32 32 t_k22 := rfl
private theorem cert_k23 : accumSparseMat U_trie V_trie 32 32 w_k23 = termsToMat 2 32 32 t_k23 := rfl
private theorem cert_k24 : accumSparseMat U_trie V_trie 32 32 w_k24 = termsToMat 2 32 32 t_k24 := rfl
private theorem cert_k25 : accumSparseMat U_trie V_trie 32 32 w_k25 = termsToMat 2 32 32 t_k25 := rfl
private theorem cert_k26 : accumSparseMat U_trie V_trie 32 32 w_k26 = termsToMat 2 32 32 t_k26 := rfl
private theorem cert_k27 : accumSparseMat U_trie V_trie 32 32 w_k27 = termsToMat 2 32 32 t_k27 := rfl
private theorem cert_k28 : accumSparseMat U_trie V_trie 32 32 w_k28 = termsToMat 2 32 32 t_k28 := rfl
private theorem cert_k29 : accumSparseMat U_trie V_trie 32 32 w_k29 = termsToMat 2 32 32 t_k29 := rfl
private theorem cert_k30 : accumSparseMat U_trie V_trie 32 32 w_k30 = termsToMat 2 32 32 t_k30 := rfl
private theorem cert_k31 : accumSparseMat U_trie V_trie 32 32 w_k31 = termsToMat 2 32 32 t_k31 := rfl

private theorem cert_all : accumBatch U_trie V_trie 32 32 W_batch = termsBatch 2 32 32 T_batch :=
  congr (congrArg List.cons cert_k0) (congr (congrArg List.cons cert_k1) (congr (congrArg List.cons cert_k2) (congr (congrArg List.cons cert_k3) (congr (congrArg List.cons cert_k4) (congr (congrArg List.cons cert_k5) (congr (congrArg List.cons cert_k6) (congr (congrArg List.cons cert_k7) (congr (congrArg List.cons cert_k8) (congr (congrArg List.cons cert_k9) (congr (congrArg List.cons cert_k10) (congr (congrArg List.cons cert_k11) (congr (congrArg List.cons cert_k12) (congr (congrArg List.cons cert_k13) (congr (congrArg List.cons cert_k14) (congr (congrArg List.cons cert_k15) (congr (congrArg List.cons cert_k16) (congr (congrArg List.cons cert_k17) (congr (congrArg List.cons cert_k18) (congr (congrArg List.cons cert_k19) (congr (congrArg List.cons cert_k20) (congr (congrArg List.cons cert_k21) (congr (congrArg List.cons cert_k22) (congr (congrArg List.cons cert_k23) (congr (congrArg List.cons cert_k24) (congr (congrArg List.cons cert_k25) (congr (congrArg List.cons cert_k26) (congr (congrArg List.cons cert_k27) (congr (congrArg List.cons cert_k28) (congr (congrArg List.cons cert_k29) (congr (congrArg List.cons cert_k30) (congr (congrArg List.cons cert_k31) (rfl))))))))))))))))))))))))))))))))

def outToList {R : Type u} : OutC R → List R | ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩ => [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31]
theorem OutC_of_list {R : Type u} (x y : OutC R) (h : outToList x = outToList y) : x = y := by
  cases x; cases y; simp only [outToList, List.cons.injEq, and_true, OutC.mk.injEq] at h ⊢; exact h

theorem Cl41CgaS2R168_exact_ncring {R : Type u} [NCRing R] (p : InA R) (q : InB R) : fastMul p q = scaleOut 2 (refMul p q) :=
  OutC_of_list (fastMul p q) (scaleOut 2 (refMul p q)) (batch_cert_scaled (vecA p) (vecB q) U_trie V_trie 2 32 32 W_batch T_batch cert_all)

#print axioms Cl41CgaS2R168_exact_ncring
end RankRing.Cl41CgaS2R168
