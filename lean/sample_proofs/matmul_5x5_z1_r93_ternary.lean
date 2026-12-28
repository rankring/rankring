/-!
# Zero-Mathlib Standalone 93-Multiplication Certificate: Exact Division-Free Pure-Ternary 5x5 Matrix Multiplication <5,5,5> in 93 Multiplications
Dims: (25, 25, 25), Rank: 93, Scale: 1.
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

namespace RankRing.MatMul5x5Z1S1R93Ternary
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

def scaleOut {R : Type u} [NCRing R] (s : Int) (o : OutC R) : OutC R :=
  ⟨s ⊡ o.c0, s ⊡ o.c1, s ⊡ o.c2, s ⊡ o.c3, s ⊡ o.c4, s ⊡ o.c5, s ⊡ o.c6, s ⊡ o.c7, s ⊡ o.c8, s ⊡ o.c9, s ⊡ o.c10, s ⊡ o.c11, s ⊡ o.c12, s ⊡ o.c13, s ⊡ o.c14, s ⊡ o.c15, s ⊡ o.c16, s ⊡ o.c17, s ⊡ o.c18, s ⊡ o.c19, s ⊡ o.c20, s ⊡ o.c21, s ⊡ o.c22, s ⊡ o.c23, s ⊡ o.c24⟩

def refMul {R : Type u} [NCRing R] (p : InA R) (q : InB R) : OutC R :=
  let a0 := p.a0; let a1 := p.a1; let a2 := p.a2; let a3 := p.a3; let a4 := p.a4; let a5 := p.a5; let a6 := p.a6; let a7 := p.a7; let a8 := p.a8; let a9 := p.a9; let a10 := p.a10; let a11 := p.a11; let a12 := p.a12; let a13 := p.a13; let a14 := p.a14; let a15 := p.a15; let a16 := p.a16; let a17 := p.a17; let a18 := p.a18; let a19 := p.a19; let a20 := p.a20; let a21 := p.a21; let a22 := p.a22; let a23 := p.a23; let a24 := p.a24
  let b0 := q.b0; let b1 := q.b1; let b2 := q.b2; let b3 := q.b3; let b4 := q.b4; let b5 := q.b5; let b6 := q.b6; let b7 := q.b7; let b8 := q.b8; let b9 := q.b9; let b10 := q.b10; let b11 := q.b11; let b12 := q.b12; let b13 := q.b13; let b14 := q.b14; let b15 := q.b15; let b16 := q.b16; let b17 := q.b17; let b18 := q.b18; let b19 := q.b19; let b20 := q.b20; let b21 := q.b21; let b22 := q.b22; let b23 := q.b23; let b24 := q.b24
  let r0 : R := 1 ⊡ (a0 ⊠ b0) ⊞ 1 ⊡ (a1 ⊠ b5) ⊞ 1 ⊡ (a2 ⊠ b10) ⊞ 1 ⊡ (a3 ⊠ b15) ⊞ 1 ⊡ (a4 ⊠ b20)
  let r1 : R := 1 ⊡ (a0 ⊠ b1) ⊞ 1 ⊡ (a1 ⊠ b6) ⊞ 1 ⊡ (a2 ⊠ b11) ⊞ 1 ⊡ (a3 ⊠ b16) ⊞ 1 ⊡ (a4 ⊠ b21)
  let r2 : R := 1 ⊡ (a0 ⊠ b2) ⊞ 1 ⊡ (a1 ⊠ b7) ⊞ 1 ⊡ (a2 ⊠ b12) ⊞ 1 ⊡ (a3 ⊠ b17) ⊞ 1 ⊡ (a4 ⊠ b22)
  let r3 : R := 1 ⊡ (a0 ⊠ b3) ⊞ 1 ⊡ (a1 ⊠ b8) ⊞ 1 ⊡ (a2 ⊠ b13) ⊞ 1 ⊡ (a3 ⊠ b18) ⊞ 1 ⊡ (a4 ⊠ b23)
  let r4 : R := 1 ⊡ (a0 ⊠ b4) ⊞ 1 ⊡ (a1 ⊠ b9) ⊞ 1 ⊡ (a2 ⊠ b14) ⊞ 1 ⊡ (a3 ⊠ b19) ⊞ 1 ⊡ (a4 ⊠ b24)
  let r5 : R := 1 ⊡ (a5 ⊠ b0) ⊞ 1 ⊡ (a6 ⊠ b5) ⊞ 1 ⊡ (a7 ⊠ b10) ⊞ 1 ⊡ (a8 ⊠ b15) ⊞ 1 ⊡ (a9 ⊠ b20)
  let r6 : R := 1 ⊡ (a5 ⊠ b1) ⊞ 1 ⊡ (a6 ⊠ b6) ⊞ 1 ⊡ (a7 ⊠ b11) ⊞ 1 ⊡ (a8 ⊠ b16) ⊞ 1 ⊡ (a9 ⊠ b21)
  let r7 : R := 1 ⊡ (a5 ⊠ b2) ⊞ 1 ⊡ (a6 ⊠ b7) ⊞ 1 ⊡ (a7 ⊠ b12) ⊞ 1 ⊡ (a8 ⊠ b17) ⊞ 1 ⊡ (a9 ⊠ b22)
  let r8 : R := 1 ⊡ (a5 ⊠ b3) ⊞ 1 ⊡ (a6 ⊠ b8) ⊞ 1 ⊡ (a7 ⊠ b13) ⊞ 1 ⊡ (a8 ⊠ b18) ⊞ 1 ⊡ (a9 ⊠ b23)
  let r9 : R := 1 ⊡ (a5 ⊠ b4) ⊞ 1 ⊡ (a6 ⊠ b9) ⊞ 1 ⊡ (a7 ⊠ b14) ⊞ 1 ⊡ (a8 ⊠ b19) ⊞ 1 ⊡ (a9 ⊠ b24)
  let r10 : R := 1 ⊡ (a10 ⊠ b0) ⊞ 1 ⊡ (a11 ⊠ b5) ⊞ 1 ⊡ (a12 ⊠ b10) ⊞ 1 ⊡ (a13 ⊠ b15) ⊞ 1 ⊡ (a14 ⊠ b20)
  let r11 : R := 1 ⊡ (a10 ⊠ b1) ⊞ 1 ⊡ (a11 ⊠ b6) ⊞ 1 ⊡ (a12 ⊠ b11) ⊞ 1 ⊡ (a13 ⊠ b16) ⊞ 1 ⊡ (a14 ⊠ b21)
  let r12 : R := 1 ⊡ (a10 ⊠ b2) ⊞ 1 ⊡ (a11 ⊠ b7) ⊞ 1 ⊡ (a12 ⊠ b12) ⊞ 1 ⊡ (a13 ⊠ b17) ⊞ 1 ⊡ (a14 ⊠ b22)
  let r13 : R := 1 ⊡ (a10 ⊠ b3) ⊞ 1 ⊡ (a11 ⊠ b8) ⊞ 1 ⊡ (a12 ⊠ b13) ⊞ 1 ⊡ (a13 ⊠ b18) ⊞ 1 ⊡ (a14 ⊠ b23)
  let r14 : R := 1 ⊡ (a10 ⊠ b4) ⊞ 1 ⊡ (a11 ⊠ b9) ⊞ 1 ⊡ (a12 ⊠ b14) ⊞ 1 ⊡ (a13 ⊠ b19) ⊞ 1 ⊡ (a14 ⊠ b24)
  let r15 : R := 1 ⊡ (a15 ⊠ b0) ⊞ 1 ⊡ (a16 ⊠ b5) ⊞ 1 ⊡ (a17 ⊠ b10) ⊞ 1 ⊡ (a18 ⊠ b15) ⊞ 1 ⊡ (a19 ⊠ b20)
  let r16 : R := 1 ⊡ (a15 ⊠ b1) ⊞ 1 ⊡ (a16 ⊠ b6) ⊞ 1 ⊡ (a17 ⊠ b11) ⊞ 1 ⊡ (a18 ⊠ b16) ⊞ 1 ⊡ (a19 ⊠ b21)
  let r17 : R := 1 ⊡ (a15 ⊠ b2) ⊞ 1 ⊡ (a16 ⊠ b7) ⊞ 1 ⊡ (a17 ⊠ b12) ⊞ 1 ⊡ (a18 ⊠ b17) ⊞ 1 ⊡ (a19 ⊠ b22)
  let r18 : R := 1 ⊡ (a15 ⊠ b3) ⊞ 1 ⊡ (a16 ⊠ b8) ⊞ 1 ⊡ (a17 ⊠ b13) ⊞ 1 ⊡ (a18 ⊠ b18) ⊞ 1 ⊡ (a19 ⊠ b23)
  let r19 : R := 1 ⊡ (a15 ⊠ b4) ⊞ 1 ⊡ (a16 ⊠ b9) ⊞ 1 ⊡ (a17 ⊠ b14) ⊞ 1 ⊡ (a18 ⊠ b19) ⊞ 1 ⊡ (a19 ⊠ b24)
  let r20 : R := 1 ⊡ (a20 ⊠ b0) ⊞ 1 ⊡ (a21 ⊠ b5) ⊞ 1 ⊡ (a22 ⊠ b10) ⊞ 1 ⊡ (a23 ⊠ b15) ⊞ 1 ⊡ (a24 ⊠ b20)
  let r21 : R := 1 ⊡ (a20 ⊠ b1) ⊞ 1 ⊡ (a21 ⊠ b6) ⊞ 1 ⊡ (a22 ⊠ b11) ⊞ 1 ⊡ (a23 ⊠ b16) ⊞ 1 ⊡ (a24 ⊠ b21)
  let r22 : R := 1 ⊡ (a20 ⊠ b2) ⊞ 1 ⊡ (a21 ⊠ b7) ⊞ 1 ⊡ (a22 ⊠ b12) ⊞ 1 ⊡ (a23 ⊠ b17) ⊞ 1 ⊡ (a24 ⊠ b22)
  let r23 : R := 1 ⊡ (a20 ⊠ b3) ⊞ 1 ⊡ (a21 ⊠ b8) ⊞ 1 ⊡ (a22 ⊠ b13) ⊞ 1 ⊡ (a23 ⊠ b18) ⊞ 1 ⊡ (a24 ⊠ b23)
  let r24 : R := 1 ⊡ (a20 ⊠ b4) ⊞ 1 ⊡ (a21 ⊠ b9) ⊞ 1 ⊡ (a22 ⊠ b14) ⊞ 1 ⊡ (a23 ⊠ b19) ⊞ 1 ⊡ (a24 ⊠ b24)
  ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24⟩

def fastMul {R : Type u} [NCRing R] (p : InA R) (q : InB R) : OutC R :=
  let a0 := p.a0; let a1 := p.a1; let a2 := p.a2; let a3 := p.a3; let a4 := p.a4; let a5 := p.a5; let a6 := p.a6; let a7 := p.a7; let a8 := p.a8; let a9 := p.a9; let a10 := p.a10; let a11 := p.a11; let a12 := p.a12; let a13 := p.a13; let a14 := p.a14; let a15 := p.a15; let a16 := p.a16; let a17 := p.a17; let a18 := p.a18; let a19 := p.a19; let a20 := p.a20; let a21 := p.a21; let a22 := p.a22; let a23 := p.a23; let a24 := p.a24
  let b0 := q.b0; let b1 := q.b1; let b2 := q.b2; let b3 := q.b3; let b4 := q.b4; let b5 := q.b5; let b6 := q.b6; let b7 := q.b7; let b8 := q.b8; let b9 := q.b9; let b10 := q.b10; let b11 := q.b11; let b12 := q.b12; let b13 := q.b13; let b14 := q.b14; let b15 := q.b15; let b16 := q.b16; let b17 := q.b17; let b18 := q.b18; let b19 := q.b19; let b20 := q.b20; let b21 := q.b21; let b22 := q.b22; let b23 := q.b23; let b24 := q.b24
  let m0 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a23 ⊞ 1 ⊡ a24) ⊠ (1 ⊡ b1 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b6 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b24)
  let m1 : R := (1 ⊡ a12 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ 1 ⊡ a19) ⊠ ((-1) ⊡ b5 ⊞ 1 ⊡ b7 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b14)
  let m2 : R := (1 ⊡ a3 ⊞ 1 ⊡ a8) ⊠ (1 ⊡ b3 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b18 ⊞ 1 ⊡ b23)
  let m3 : R := ((-1) ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a7 ⊞ (-1) ⊡ a8 ⊞ (-1) ⊡ a23) ⊠ ((-1) ⊡ b10 ⊞ (-1) ⊡ b11 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b22)
  let m4 : R := (1 ⊡ a5 ⊞ 1 ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ 1 ⊡ a17) ⊠ (1 ⊡ b3 ⊞ (-1) ⊡ b9)
  let m5 : R := (1 ⊡ a3 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b15 ⊞ (-1) ⊡ b20 ⊞ (-1) ⊡ b23)
  let m6 : R := (1 ⊡ a3 ⊞ (-1) ⊡ a4 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9) ⊠ ((-1) ⊡ b20 ⊞ 1 ⊡ b22)
  let m7 : R := (1 ⊡ a5 ⊞ 1 ⊡ a6 ⊞ 1 ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ 1 ⊡ a20 ⊞ 1 ⊡ a21) ⊠ ((-1) ⊡ b1 ⊞ 1 ⊡ b11 ⊞ (-1) ⊡ b16 ⊞ (-1) ⊡ b21)
  let m8 : R := ((-1) ⊡ a0 ⊞ (-1) ⊡ a5) ⊠ (1 ⊡ b3 ⊞ (-1) ⊡ b4 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ 1 ⊡ b23 ⊞ (-1) ⊡ b24)
  let m9 : R := ((-1) ⊡ a3 ⊞ (-1) ⊡ a8 ⊞ (-1) ⊡ a23) ⊠ ((-1) ⊡ b1 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b11 ⊞ (-1) ⊡ b13 ⊞ (-1) ⊡ b16 ⊞ 1 ⊡ b18 ⊞ (-1) ⊡ b21 ⊞ 1 ⊡ b23)
  let m10 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a5 ⊞ 1 ⊡ a8) ⊠ (1 ⊡ b3 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ 1 ⊡ b23 ⊞ (-1) ⊡ b24)
  let m11 : R := (1 ⊡ a3 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9) ⊠ ((-1) ⊡ b3 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b23)
  let m12 : R := ((-1) ⊡ a10 ⊞ (-1) ⊡ a12) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b2 ⊞ 1 ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ 1 ⊡ b7 ⊞ (-1) ⊡ b9)
  let m13 : R := ((-1) ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19) ⊠ (1 ⊡ b5 ⊞ 1 ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b20 ⊞ 1 ⊡ b24)
  let m14 : R := (1 ⊡ a7 ⊞ 1 ⊡ a9 ⊞ 1 ⊡ a22 ⊞ 1 ⊡ a24) ⊠ ((-1) ⊡ b10 ⊞ (-1) ⊡ b11)
  let m15 : R := (1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ (-1) ⊡ a19) ⊠ ((-1) ⊡ b5 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b14)
  let m16 : R := (1 ⊡ a12 ⊞ 1 ⊡ a14 ⊞ 1 ⊡ a17 ⊞ 1 ⊡ a19) ⊠ (1 ⊡ b12)
  let m17 : R := (1 ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a12) ⊠ (1 ⊡ b5 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b9)
  let m18 : R := ((-1) ⊡ a2 ⊞ (-1) ⊡ a4 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ 1 ⊡ a17) ⊠ (1 ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b14)
  let m19 : R := (1 ⊡ a12 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19) ⊠ (1 ⊡ b15 ⊞ (-1) ⊡ b17 ⊞ (-1) ⊡ b21)
  let m20 : R := ((-1) ⊡ a5 ⊞ (-1) ⊡ a10 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a21) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b4 ⊞ 1 ⊡ b5 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b9)
  let m21 : R := ((-1) ⊡ a6 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a16 ⊞ (-1) ⊡ a21) ⊠ ((-1) ⊡ b7)
  let m22 : R := (1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ 1 ⊡ a17) ⊠ (1 ⊡ b10 ⊞ 1 ⊡ b14)
  let m23 : R := (1 ⊡ a12 ⊞ 1 ⊡ a14) ⊠ (1 ⊡ b20 ⊞ 1 ⊡ b21 ⊞ (-1) ⊡ b22)
  let m24 : R := (1 ⊡ a2 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a7 ⊞ (-1) ⊡ a13 ⊞ (-1) ⊡ a18) ⊠ ((-1) ⊡ b12 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b22)
  let m25 : R := (1 ⊡ a5 ⊞ 1 ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ 1 ⊡ a17) ⊠ ((-1) ⊡ b9)
  let m26 : R := (1 ⊡ a19) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b3 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b20)
  let m27 : R := (1 ⊡ a3 ⊞ (-1) ⊡ a18) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b3 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b15 ⊞ 1 ⊡ b18 ⊞ 1 ⊡ b20 ⊞ 1 ⊡ b23)
  let m28 : R := (1 ⊡ a2 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a8) ⊠ ((-1) ⊡ b10 ⊞ 1 ⊡ b17 ⊞ 1 ⊡ b22)
  let m29 : R := (1 ⊡ a5 ⊞ 1 ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ 1 ⊡ a17) ⊠ (1 ⊡ b3)
  let m30 : R := ((-1) ⊡ a5 ⊞ (-1) ⊡ a10 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a20) ⊠ (1 ⊡ b2)
  let m31 : R := (1 ⊡ a0 ⊞ 1 ⊡ a1 ⊞ 1 ⊡ a2 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ (-1) ⊡ a17) ⊠ (1 ⊡ b8 ⊞ (-1) ⊡ b9)
  let m32 : R := ((-1) ⊡ a18 ⊞ 1 ⊡ a19) ⊠ ((-1) ⊡ b21)
  let m33 : R := (1 ⊡ a12 ⊞ 1 ⊡ a13) ⊠ (1 ⊡ b15 ⊞ 1 ⊡ b16 ⊞ (-1) ⊡ b17)
  let m34 : R := (1 ⊡ a21) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b4 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b9)
  let m35 : R := (1 ⊡ a2 ⊞ 1 ⊡ a4) ⊠ (1 ⊡ b10 ⊞ 1 ⊡ b13)
  let m36 : R := ((-1) ⊡ a6 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a16 ⊞ (-1) ⊡ a21) ⊠ (1 ⊡ b1 ⊞ (-1) ⊡ b6)
  let m37 : R := (1 ⊡ a0) ⊠ ((-1) ⊡ b3 ⊞ 1 ⊡ b4 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b24)
  let m38 : R := ((-1) ⊡ a3 ⊞ 1 ⊡ a4 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a23 ⊞ 1 ⊡ a24) ⊠ (1 ⊡ b20 ⊞ 1 ⊡ b21 ⊞ (-1) ⊡ b22)
  let m39 : R := ((-1) ⊡ a7 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ (-1) ⊡ a17) ⊠ ((-1) ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b14)
  let m40 : R := (1 ⊡ a12 ⊞ 1 ⊡ a14 ⊞ 1 ⊡ a19) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b2 ⊞ 1 ⊡ b3 ⊞ (-1) ⊡ b10 ⊞ 1 ⊡ b12 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b20 ⊞ (-1) ⊡ b22)
  let m41 : R := ((-1) ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a6 ⊞ (-1) ⊡ a13 ⊞ (-1) ⊡ a18) ⊠ ((-1) ⊡ b5 ⊞ 1 ⊡ b7 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b14 ⊞ (-1) ⊡ b15 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b20 ⊞ (-1) ⊡ b24)
  let m42 : R := ((-1) ⊡ a3) ⊠ (1 ⊡ b18)
  let m43 : R := ((-1) ⊡ a23) ⊠ ((-1) ⊡ b15 ⊞ (-1) ⊡ b16 ⊞ 1 ⊡ b17)
  let m44 : R := ((-1) ⊡ a21) ⊠ ((-1) ⊡ b3 ⊞ 1 ⊡ b8)
  let m45 : R := (1 ⊡ a3) ⊠ ((-1) ⊡ b19)
  let m46 : R := (1 ⊡ a24) ⊠ ((-1) ⊡ b20 ⊞ (-1) ⊡ b21 ⊞ 1 ⊡ b22)
  let m47 : R := (1 ⊡ a6 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a16 ⊞ 1 ⊡ a21) ⊠ (1 ⊡ b3 ⊞ (-1) ⊡ b8)
  let m48 : R := (1 ⊡ a7 ⊞ 1 ⊡ a9 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a17 ⊞ 1 ⊡ a22 ⊞ 1 ⊡ a24) ⊠ ((-1) ⊡ b1 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b14)
  let m49 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19) ⊠ ((-1) ⊡ b0 ⊞ 1 ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b5 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b24)
  let m50 : R := (1 ⊡ a0 ⊞ 1 ⊡ a1 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a23 ⊞ 1 ⊡ a24) ⊠ ((-1) ⊡ b6 ⊞ 1 ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b20 ⊞ 1 ⊡ b24)
  let m51 : R := ((-1) ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19) ⊠ (1 ⊡ b15 ⊞ (-1) ⊡ b17)
  let m52 : R := (1 ⊡ a20 ⊞ 1 ⊡ a21) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b4 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b9)
  let m53 : R := (1 ⊡ a2 ⊞ 1 ⊡ a4 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a17) ⊠ (1 ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b14)
  let m54 : R := (1 ⊡ a5 ⊞ 1 ⊡ a10 ⊞ 1 ⊡ a15) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b2 ⊞ 1 ⊡ b4 ⊞ (-1) ⊡ b5 ⊞ 1 ⊡ b7 ⊞ (-1) ⊡ b9)
  let m55 : R := ((-1) ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ 1 ⊡ a4) ⊠ ((-1) ⊡ b8 ⊞ 1 ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b20 ⊞ 1 ⊡ b24)
  let m56 : R := (1 ⊡ a7 ⊞ 1 ⊡ a9 ⊞ 1 ⊡ a17 ⊞ 1 ⊡ a18 ⊞ 1 ⊡ a22 ⊞ 1 ⊡ a24) ⊠ (1 ⊡ b16 ⊞ 1 ⊡ b21)
  let m57 : R := (1 ⊡ a18 ⊞ (-1) ⊡ a19) ⊠ (1 ⊡ b15)
  let m58 : R := ((-1) ⊡ a22) ⊠ (1 ⊡ b10 ⊞ 1 ⊡ b11 ⊞ (-1) ⊡ b12)
  let m59 : R := ((-1) ⊡ a11) ⊠ ((-1) ⊡ b8 ⊞ 1 ⊡ b9)
  let m60 : R := (1 ⊡ a0 ⊞ 1 ⊡ a1 ⊞ (-1) ⊡ a3 ⊞ 1 ⊡ a5 ⊞ 1 ⊡ a6 ⊞ 1 ⊡ a18) ⊠ ((-1) ⊡ b5 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b14 ⊞ (-1) ⊡ b15 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b20 ⊞ (-1) ⊡ b24)
  let m61 : R := ((-1) ⊡ a7 ⊞ (-1) ⊡ a9) ⊠ (1 ⊡ b10)
  let m62 : R := (1 ⊡ a12) ⊠ ((-1) ⊡ b0 ⊞ 1 ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b10 ⊞ (-1) ⊡ b12 ⊞ (-1) ⊡ b15 ⊞ 1 ⊡ b17 ⊞ (-1) ⊡ b20 ⊞ 1 ⊡ b22)
  let m63 : R := (1 ⊡ a5 ⊞ 1 ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a12 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ 1 ⊡ a17 ⊞ 1 ⊡ a20 ⊞ 1 ⊡ a21 ⊞ 1 ⊡ a22) ⊠ (1 ⊡ b11 ⊞ (-1) ⊡ b16 ⊞ (-1) ⊡ b21)
  let m64 : R := ((-1) ⊡ a5 ⊞ (-1) ⊡ a15) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b4 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b9)
  let m65 : R := (1 ⊡ a2 ⊞ 1 ⊡ a4) ⊠ (1 ⊡ b22)
  let m66 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a4) ⊠ (1 ⊡ b8 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b23 ⊞ (-1) ⊡ b24)
  let m67 : R := (1 ⊡ a8 ⊞ (-1) ⊡ a9 ⊞ 1 ⊡ a23 ⊞ (-1) ⊡ a24) ⊠ (1 ⊡ b16)
  let m68 : R := ((-1) ⊡ a20) ⊠ ((-1) ⊡ b1 ⊞ 1 ⊡ b4 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b9)
  let m69 : R := (1 ⊡ a7 ⊞ 1 ⊡ a9 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ 1 ⊡ a17 ⊞ 1 ⊡ a22 ⊞ 1 ⊡ a24) ⊠ (1 ⊡ b6 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b14)
  let m70 : R := (1 ⊡ a12 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a15 ⊞ 1 ⊡ a19) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b2 ⊞ 1 ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ 1 ⊡ b7 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b14)
  let m71 : R := ((-1) ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19) ⊠ (1 ⊡ b5 ⊞ (-1) ⊡ b7 ⊞ 1 ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b20 ⊞ 1 ⊡ b24)
  let m72 : R := (1 ⊡ a3 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19) ⊠ ((-1) ⊡ b0 ⊞ 1 ⊡ b2 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b10 ⊞ (-1) ⊡ b12 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b15 ⊞ 1 ⊡ b17 ⊞ (-1) ⊡ b20 ⊞ 1 ⊡ b22 ⊞ (-1) ⊡ b23)
  let m73 : R := (1 ⊡ a0 ⊞ 1 ⊡ a1 ⊞ (-1) ⊡ a3 ⊞ 1 ⊡ a5 ⊞ 1 ⊡ a6 ⊞ (-1) ⊡ a8 ⊞ (-1) ⊡ a23) ⊠ (1 ⊡ b6 ⊞ (-1) ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b14 ⊞ (-1) ⊡ b15 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b20 ⊞ (-1) ⊡ b24)
  let m74 : R := ((-1) ⊡ a7 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a17) ⊠ (1 ⊡ b3 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b14)
  let m75 : R := ((-1) ⊡ a5 ⊞ (-1) ⊡ a6 ⊞ (-1) ⊡ a7 ⊞ (-1) ⊡ a11 ⊞ (-1) ⊡ a15 ⊞ (-1) ⊡ a16 ⊞ (-1) ⊡ a17 ⊞ (-1) ⊡ a20 ⊞ (-1) ⊡ a21 ⊞ (-1) ⊡ a22) ⊠ ((-1) ⊡ b1 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b9)
  let m76 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b5 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b24)
  let m77 : R := ((-1) ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a23 ⊞ 1 ⊡ a24) ⊠ (1 ⊡ b10 ⊞ 1 ⊡ b11 ⊞ (-1) ⊡ b22)
  let m78 : R := (1 ⊡ a3 ⊞ (-1) ⊡ a13 ⊞ (-1) ⊡ a18) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b2 ⊞ 1 ⊡ b3 ⊞ (-1) ⊡ b10 ⊞ 1 ⊡ b12 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b15 ⊞ (-1) ⊡ b17 ⊞ 1 ⊡ b18 ⊞ 1 ⊡ b20 ⊞ (-1) ⊡ b22 ⊞ 1 ⊡ b23)
  let m79 : R := ((-1) ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a8) ⊠ ((-1) ⊡ b9 ⊞ 1 ⊡ b10 ⊞ 1 ⊡ b14 ⊞ (-1) ⊡ b15 ⊞ (-1) ⊡ b19 ⊞ (-1) ⊡ b20 ⊞ (-1) ⊡ b24)
  let m80 : R := ((-1) ⊡ a7 ⊞ (-1) ⊡ a9 ⊞ (-1) ⊡ a17) ⊠ (1 ⊡ b3 ⊞ (-1) ⊡ b13)
  let m81 : R := (1 ⊡ a15 ⊞ (-1) ⊡ a19) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b14)
  let m82 : R := (1 ⊡ a2 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a13 ⊞ 1 ⊡ a14 ⊞ (-1) ⊡ a18 ⊞ 1 ⊡ a19) ⊠ ((-1) ⊡ b12 ⊞ 1 ⊡ b22)
  let m83 : R := (1 ⊡ a5 ⊞ 1 ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ 1 ⊡ a17 ⊞ 1 ⊡ a20 ⊞ 1 ⊡ a21 ⊞ 1 ⊡ a22) ⊠ ((-1) ⊡ b6 ⊞ 1 ⊡ b9)
  let m84 : R := ((-1) ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9) ⊠ ((-1) ⊡ b10 ⊞ 1 ⊡ b22)
  let m85 : R := (1 ⊡ a5 ⊞ 1 ⊡ a6 ⊞ 1 ⊡ a7 ⊞ 1 ⊡ a10 ⊞ 1 ⊡ a11 ⊞ 1 ⊡ a15 ⊞ 1 ⊡ a16 ⊞ 1 ⊡ a17 ⊞ 1 ⊡ a20 ⊞ 1 ⊡ a21 ⊞ 1 ⊡ a22) ⊠ ((-1) ⊡ b1 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b11 ⊞ (-1) ⊡ b16 ⊞ (-1) ⊡ b21)
  let m86 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a18) ⊠ ((-1) ⊡ b0 ⊞ (-1) ⊡ b3 ⊞ 1 ⊡ b5 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b18 ⊞ 1 ⊡ b19 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b24)
  let m87 : R := ((-1) ⊡ a3 ⊞ (-1) ⊡ a8 ⊞ 1 ⊡ a9 ⊞ (-1) ⊡ a23 ⊞ 1 ⊡ a24) ⊠ (1 ⊡ b1 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b11 ⊞ 1 ⊡ b13 ⊞ 1 ⊡ b16 ⊞ 1 ⊡ b21 ⊞ (-1) ⊡ b23)
  let m88 : R := (1 ⊡ a0 ⊞ (-1) ⊡ a3 ⊞ 1 ⊡ a5 ⊞ (-1) ⊡ a8 ⊞ (-1) ⊡ a23) ⊠ ((-1) ⊡ b1 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ 1 ⊡ b23 ⊞ (-1) ⊡ b24)
  let m89 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9) ⊠ ((-1) ⊡ b3 ⊞ 1 ⊡ b9 ⊞ 1 ⊡ b13 ⊞ (-1) ⊡ b14 ⊞ (-1) ⊡ b23 ⊞ 1 ⊡ b24)
  let m90 : R := ((-1) ⊡ a0 ⊞ 1 ⊡ a3 ⊞ (-1) ⊡ a5 ⊞ (-1) ⊡ a13 ⊞ (-1) ⊡ a18) ⊠ (1 ⊡ b0 ⊞ (-1) ⊡ b2 ⊞ 1 ⊡ b3 ⊞ (-1) ⊡ b5 ⊞ 1 ⊡ b7 ⊞ (-1) ⊡ b9 ⊞ (-1) ⊡ b13 ⊞ 1 ⊡ b14 ⊞ 1 ⊡ b18 ⊞ (-1) ⊡ b19 ⊞ 1 ⊡ b23 ⊞ (-1) ⊡ b24)
  let m91 : R := ((-1) ⊡ a0 ⊞ (-1) ⊡ a1 ⊞ 1 ⊡ a3 ⊞ 1 ⊡ a8 ⊞ (-1) ⊡ a9) ⊠ (1 ⊡ b9 ⊞ (-1) ⊡ b10 ⊞ (-1) ⊡ b14 ⊞ 1 ⊡ b20 ⊞ 1 ⊡ b24)
  let m92 : R := (1 ⊡ a7 ⊞ 1 ⊡ a9 ⊞ 1 ⊡ a17 ⊞ 1 ⊡ a22 ⊞ 1 ⊡ a24) ⊠ ((-1) ⊡ b1 ⊞ 1 ⊡ b3 ⊞ 1 ⊡ b11 ⊞ (-1) ⊡ b13 ⊞ (-1) ⊡ b16 ⊞ (-1) ⊡ b21)
  let c0 : R := (-1) ⊡ m5 ⊞ 1 ⊡ m6 ⊞ 1 ⊡ m11 ⊞ (-1) ⊡ m13 ⊞ 1 ⊡ m57 ⊞ 1 ⊡ m65 ⊞ 1 ⊡ m76 ⊞ 1 ⊡ m84 ⊞ (-1) ⊡ m89 ⊞ 1 ⊡ m91
  let c1 : R := 1 ⊡ m0 ⊞ (-1) ⊡ m6 ⊞ (-1) ⊡ m11 ⊞ 1 ⊡ m38 ⊞ (-1) ⊡ m50 ⊞ (-1) ⊡ m67 ⊞ (-1) ⊡ m77 ⊞ (-1) ⊡ m84 ⊞ (-1) ⊡ m87 ⊞ 1 ⊡ m89 ⊞ (-1) ⊡ m91
  let c2 : R := (-1) ⊡ m5 ⊞ (-1) ⊡ m13 ⊞ (-1) ⊡ m49 ⊞ 1 ⊡ m51 ⊞ 1 ⊡ m57 ⊞ 1 ⊡ m65 ⊞ 1 ⊡ m71 ⊞ 1 ⊡ m72 ⊞ 1 ⊡ m76 ⊞ (-1) ⊡ m82
  let c3 : R := (-1) ⊡ m6 ⊞ (-1) ⊡ m11 ⊞ 1 ⊡ m35 ⊞ (-1) ⊡ m42 ⊞ 1 ⊡ m55 ⊞ (-1) ⊡ m65 ⊞ 1 ⊡ m66 ⊞ (-1) ⊡ m84 ⊞ 1 ⊡ m89 ⊞ (-1) ⊡ m91
  let c4 : R := (-1) ⊡ m6 ⊞ (-1) ⊡ m11 ⊞ (-1) ⊡ m18 ⊞ 1 ⊡ m22 ⊞ (-1) ⊡ m31 ⊞ 1 ⊡ m37 ⊞ (-1) ⊡ m45 ⊞ 1 ⊡ m55 ⊞ (-1) ⊡ m65 ⊞ (-1) ⊡ m84 ⊞ 1 ⊡ m89 ⊞ (-1) ⊡ m91
  let c5 : R := (-1) ⊡ m2 ⊞ 1 ⊡ m5 ⊞ 1 ⊡ m10 ⊞ (-1) ⊡ m11 ⊞ 1 ⊡ m13 ⊞ 1 ⊡ m27 ⊞ (-1) ⊡ m57 ⊞ (-1) ⊡ m60 ⊞ (-1) ⊡ m61 ⊞ (-1) ⊡ m76 ⊞ (-1) ⊡ m79 ⊞ 1 ⊡ m86 ⊞ 1 ⊡ m89 ⊞ (-1) ⊡ m91
  let c6 : R := (-1) ⊡ m0 ⊞ 1 ⊡ m2 ⊞ 1 ⊡ m3 ⊞ 1 ⊡ m9 ⊞ (-1) ⊡ m10 ⊞ 1 ⊡ m11 ⊞ 1 ⊡ m28 ⊞ (-1) ⊡ m43 ⊞ 1 ⊡ m46 ⊞ 1 ⊡ m50 ⊞ 1 ⊡ m67 ⊞ 1 ⊡ m73 ⊞ 1 ⊡ m77 ⊞ 1 ⊡ m79 ⊞ 1 ⊡ m84 ⊞ 1 ⊡ m87 ⊞ (-1) ⊡ m88 ⊞ (-1) ⊡ m89 ⊞ 1 ⊡ m91
  let c7 : R := 1 ⊡ m5 ⊞ 1 ⊡ m13 ⊞ (-1) ⊡ m24 ⊞ 1 ⊡ m27 ⊞ 1 ⊡ m28 ⊞ (-1) ⊡ m41 ⊞ 1 ⊡ m49 ⊞ (-1) ⊡ m51 ⊞ (-1) ⊡ m57 ⊞ (-1) ⊡ m60 ⊞ (-1) ⊡ m61 ⊞ (-1) ⊡ m71 ⊞ (-1) ⊡ m72 ⊞ (-1) ⊡ m76 ⊞ (-1) ⊡ m78 ⊞ 1 ⊡ m82 ⊞ 1 ⊡ m84 ⊞ 1 ⊡ m86 ⊞ 1 ⊡ m90
  let c8 : R := 1 ⊡ m2 ⊞ 1 ⊡ m4 ⊞ 1 ⊡ m11 ⊞ (-1) ⊡ m18 ⊞ (-1) ⊡ m25 ⊞ (-1) ⊡ m35 ⊞ (-1) ⊡ m39 ⊞ 1 ⊡ m42 ⊞ 1 ⊡ m44 ⊞ (-1) ⊡ m47 ⊞ (-1) ⊡ m53 ⊞ (-1) ⊡ m59 ⊞ 1 ⊡ m61 ⊞ 1 ⊡ m74
  let c9 : R := 1 ⊡ m2 ⊞ 1 ⊡ m8 ⊞ (-1) ⊡ m10 ⊞ 1 ⊡ m11 ⊞ (-1) ⊡ m22 ⊞ (-1) ⊡ m25 ⊞ (-1) ⊡ m37 ⊞ (-1) ⊡ m39 ⊞ 1 ⊡ m45 ⊞ 1 ⊡ m61 ⊞ (-1) ⊡ m89
  let c10 : R := 1 ⊡ m1 ⊞ 1 ⊡ m4 ⊞ (-1) ⊡ m5 ⊞ (-1) ⊡ m12 ⊞ (-1) ⊡ m13 ⊞ 1 ⊡ m15 ⊞ 1 ⊡ m17 ⊞ 1 ⊡ m20 ⊞ 1 ⊡ m21 ⊞ (-1) ⊡ m25 ⊞ (-1) ⊡ m26 ⊞ (-1) ⊡ m27 ⊞ (-1) ⊡ m29 ⊞ 1 ⊡ m34 ⊞ 1 ⊡ m40 ⊞ 1 ⊡ m41 ⊞ (-1) ⊡ m49 ⊞ (-1) ⊡ m54 ⊞ 1 ⊡ m60 ⊞ 1 ⊡ m62 ⊞ (-1) ⊡ m70 ⊞ 1 ⊡ m71 ⊞ 1 ⊡ m72 ⊞ 1 ⊡ m76 ⊞ 1 ⊡ m78 ⊞ (-1) ⊡ m81 ⊞ (-1) ⊡ m86 ⊞ (-1) ⊡ m90
  let c11 : R := (-1) ⊡ m4 ⊞ (-1) ⊡ m19 ⊞ 1 ⊡ m25 ⊞ 1 ⊡ m29 ⊞ 1 ⊡ m32 ⊞ 1 ⊡ m33 ⊞ 1 ⊡ m51 ⊞ 1 ⊡ m63 ⊞ (-1) ⊡ m75 ⊞ 1 ⊡ m83 ⊞ (-1) ⊡ m85
  let c12 : R := 1 ⊡ m1 ⊞ (-1) ⊡ m5 ⊞ (-1) ⊡ m13 ⊞ 1 ⊡ m15 ⊞ (-1) ⊡ m19 ⊞ 1 ⊡ m20 ⊞ 1 ⊡ m21 ⊞ (-1) ⊡ m23 ⊞ (-1) ⊡ m26 ⊞ (-1) ⊡ m27 ⊞ 1 ⊡ m32 ⊞ 1 ⊡ m34 ⊞ 1 ⊡ m40 ⊞ 1 ⊡ m41 ⊞ (-1) ⊡ m49 ⊞ 1 ⊡ m51 ⊞ (-1) ⊡ m54 ⊞ 1 ⊡ m60 ⊞ (-1) ⊡ m70 ⊞ 1 ⊡ m71 ⊞ 1 ⊡ m72 ⊞ 1 ⊡ m76 ⊞ 1 ⊡ m78 ⊞ (-1) ⊡ m81 ⊞ (-1) ⊡ m86 ⊞ (-1) ⊡ m90
  let c13 : R := (-1) ⊡ m4 ⊞ 1 ⊡ m5 ⊞ 1 ⊡ m25 ⊞ 1 ⊡ m26 ⊞ 1 ⊡ m27 ⊞ 1 ⊡ m29 ⊞ (-1) ⊡ m40 ⊞ 1 ⊡ m59 ⊞ (-1) ⊡ m62 ⊞ (-1) ⊡ m72 ⊞ (-1) ⊡ m78
  let c14 : R := (-1) ⊡ m4 ⊞ 1 ⊡ m5 ⊞ 1 ⊡ m12 ⊞ 1 ⊡ m25 ⊞ 1 ⊡ m26 ⊞ 1 ⊡ m27 ⊞ 1 ⊡ m29 ⊞ (-1) ⊡ m40 ⊞ 1 ⊡ m49 ⊞ 1 ⊡ m54 ⊞ (-1) ⊡ m62 ⊞ 1 ⊡ m64 ⊞ 1 ⊡ m70 ⊞ (-1) ⊡ m72 ⊞ (-1) ⊡ m76 ⊞ (-1) ⊡ m78 ⊞ 1 ⊡ m81 ⊞ 1 ⊡ m86 ⊞ 1 ⊡ m90
  let c15 : R := (-1) ⊡ m15 ⊞ 1 ⊡ m26 ⊞ (-1) ⊡ m39 ⊞ 1 ⊡ m57 ⊞ 1 ⊡ m61 ⊞ 1 ⊡ m74 ⊞ (-1) ⊡ m80 ⊞ 1 ⊡ m81
  let c16 : R := 1 ⊡ m14 ⊞ (-1) ⊡ m32 ⊞ 1 ⊡ m39 ⊞ (-1) ⊡ m48 ⊞ 1 ⊡ m56 ⊞ (-1) ⊡ m61 ⊞ 1 ⊡ m69 ⊞ (-1) ⊡ m74 ⊞ 1 ⊡ m80 ⊞ 1 ⊡ m92
  let c17 : R := (-1) ⊡ m1 ⊞ (-1) ⊡ m15 ⊞ 1 ⊡ m16 ⊞ 1 ⊡ m19 ⊞ 1 ⊡ m23 ⊞ 1 ⊡ m26 ⊞ (-1) ⊡ m32 ⊞ (-1) ⊡ m40 ⊞ 1 ⊡ m57 ⊞ 1 ⊡ m70 ⊞ 1 ⊡ m81
  let c18 : R := (-1) ⊡ m5 ⊞ 1 ⊡ m18 ⊞ (-1) ⊡ m26 ⊞ (-1) ⊡ m27 ⊞ 1 ⊡ m35 ⊞ 1 ⊡ m39 ⊞ (-1) ⊡ m42 ⊞ 1 ⊡ m53 ⊞ (-1) ⊡ m61 ⊞ (-1) ⊡ m74 ⊞ 1 ⊡ m80
  let c19 : R := (-1) ⊡ m5 ⊞ (-1) ⊡ m8 ⊞ 1 ⊡ m22 ⊞ (-1) ⊡ m26 ⊞ (-1) ⊡ m27 ⊞ 1 ⊡ m37 ⊞ 1 ⊡ m39 ⊞ (-1) ⊡ m45 ⊞ (-1) ⊡ m61 ⊞ (-1) ⊡ m64 ⊞ (-1) ⊡ m74 ⊞ 1 ⊡ m76 ⊞ 1 ⊡ m80 ⊞ (-1) ⊡ m81 ⊞ (-1) ⊡ m86
  let c20 : R := (-1) ⊡ m0 ⊞ 1 ⊡ m2 ⊞ (-1) ⊡ m4 ⊞ 1 ⊡ m7 ⊞ 1 ⊡ m9 ⊞ (-1) ⊡ m10 ⊞ 1 ⊡ m11 ⊞ 1 ⊡ m25 ⊞ 1 ⊡ m29 ⊞ (-1) ⊡ m34 ⊞ (-1) ⊡ m36 ⊞ 1 ⊡ m39 ⊞ (-1) ⊡ m48 ⊞ 1 ⊡ m50 ⊞ 1 ⊡ m52 ⊞ 1 ⊡ m68 ⊞ 1 ⊡ m69 ⊞ 1 ⊡ m73 ⊞ (-1) ⊡ m74 ⊞ (-1) ⊡ m75 ⊞ 1 ⊡ m79 ⊞ 1 ⊡ m80 ⊞ 1 ⊡ m83 ⊞ (-1) ⊡ m85 ⊞ 1 ⊡ m87 ⊞ (-1) ⊡ m88 ⊞ (-1) ⊡ m89 ⊞ 1 ⊡ m91 ⊞ 1 ⊡ m92
  let c21 : R := 1 ⊡ m0 ⊞ (-1) ⊡ m2 ⊞ (-1) ⊡ m3 ⊞ 1 ⊡ m4 ⊞ (-1) ⊡ m7 ⊞ (-1) ⊡ m9 ⊞ 1 ⊡ m10 ⊞ (-1) ⊡ m11 ⊞ (-1) ⊡ m14 ⊞ (-1) ⊡ m25 ⊞ (-1) ⊡ m28 ⊞ (-1) ⊡ m29 ⊞ 1 ⊡ m36 ⊞ (-1) ⊡ m39 ⊞ 1 ⊡ m43 ⊞ (-1) ⊡ m46 ⊞ 1 ⊡ m48 ⊞ (-1) ⊡ m50 ⊞ 1 ⊡ m61 ⊞ (-1) ⊡ m69 ⊞ (-1) ⊡ m73 ⊞ 1 ⊡ m74 ⊞ 1 ⊡ m75 ⊞ (-1) ⊡ m77 ⊞ (-1) ⊡ m79 ⊞ (-1) ⊡ m80 ⊞ (-1) ⊡ m83 ⊞ (-1) ⊡ m84 ⊞ 1 ⊡ m85 ⊞ (-1) ⊡ m87 ⊞ 1 ⊡ m88 ⊞ 1 ⊡ m89 ⊞ (-1) ⊡ m91 ⊞ (-1) ⊡ m92
  let c22 : R := (-1) ⊡ m3 ⊞ (-1) ⊡ m14 ⊞ (-1) ⊡ m20 ⊞ (-1) ⊡ m28 ⊞ (-1) ⊡ m30 ⊞ (-1) ⊡ m34 ⊞ 1 ⊡ m54 ⊞ 1 ⊡ m58 ⊞ 1 ⊡ m61 ⊞ (-1) ⊡ m77 ⊞ (-1) ⊡ m84
  let c23 : R := (-1) ⊡ m2 ⊞ (-1) ⊡ m7 ⊞ (-1) ⊡ m9 ⊞ (-1) ⊡ m11 ⊞ (-1) ⊡ m29 ⊞ (-1) ⊡ m44 ⊞ (-1) ⊡ m80 ⊞ 1 ⊡ m85 ⊞ (-1) ⊡ m87 ⊞ (-1) ⊡ m92
  let c24 : R := 1 ⊡ m0 ⊞ (-1) ⊡ m2 ⊞ 1 ⊡ m4 ⊞ (-1) ⊡ m7 ⊞ (-1) ⊡ m9 ⊞ 1 ⊡ m10 ⊞ (-1) ⊡ m11 ⊞ (-1) ⊡ m29 ⊞ 1 ⊡ m36 ⊞ 1 ⊡ m48 ⊞ (-1) ⊡ m68 ⊞ 1 ⊡ m74 ⊞ 1 ⊡ m75 ⊞ (-1) ⊡ m80 ⊞ 1 ⊡ m85 ⊞ (-1) ⊡ m87 ⊞ 1 ⊡ m88 ⊞ 1 ⊡ m89 ⊞ (-1) ⊡ m92
  ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24⟩

def vecA {R : Type u} (p : InA R) : List R := [p.a0, p.a1, p.a2, p.a3, p.a4, p.a5, p.a6, p.a7, p.a8, p.a9, p.a10, p.a11, p.a12, p.a13, p.a14, p.a15, p.a16, p.a17, p.a18, p.a19, p.a20, p.a21, p.a22, p.a23, p.a24]
def vecB {R : Type u} (q : InB R) : List R := [q.b0, q.b1, q.b2, q.b3, q.b4, q.b5, q.b6, q.b7, q.b8, q.b9, q.b10, q.b11, q.b12, q.b13, q.b14, q.b15, q.b16, q.b17, q.b18, q.b19, q.b20, q.b21, q.b22, q.b23, q.b24]
private def u_r0 : List (Nat × Int) := [(0, 1), (3, -1), (8, -1), (9, 1), (23, -1), (24, 1)]
private def v_r0 : List (Nat × Int) := [(1, 1), (3, -1), (6, -1), (9, 1), (13, 1), (14, -1), (23, -1), (24, 1)]
private def u_r1 : List (Nat × Int) := [(12, 1), (14, 1), (15, -1), (16, -1), (19, 1)]
private def v_r1 : List (Nat × Int) := [(5, -1), (7, 1), (9, -1), (10, 1), (14, 1)]
private def u_r2 : List (Nat × Int) := [(3, 1), (8, 1)]
private def v_r2 : List (Nat × Int) := [(3, 1), (13, -1), (18, 1), (23, 1)]
private def u_r3 : List (Nat × Int) := [(2, -1), (3, -1), (7, -1), (8, -1), (23, -1)]
private def v_r3 : List (Nat × Int) := [(10, -1), (11, -1), (17, 1), (22, 1)]
private def u_r4 : List (Nat × Int) := [(5, 1), (6, 1), (7, 1), (11, 1), (15, 1), (16, 1), (17, 1)]
private def v_r4 : List (Nat × Int) := [(3, 1), (9, -1)]
private def u_r5 : List (Nat × Int) := [(3, 1), (18, -1), (19, 1)]
private def v_r5 : List (Nat × Int) := [(0, -1), (3, -1), (10, 1), (13, 1), (15, -1), (20, -1), (23, -1)]
private def u_r6 : List (Nat × Int) := [(3, 1), (4, -1), (8, 1), (9, -1)]
private def v_r6 : List (Nat × Int) := [(20, -1), (22, 1)]
private def u_r7 : List (Nat × Int) := [(5, 1), (6, 1), (10, 1), (11, 1), (15, 1), (16, 1), (20, 1), (21, 1)]
private def v_r7 : List (Nat × Int) := [(1, -1), (11, 1), (16, -1), (21, -1)]
private def u_r8 : List (Nat × Int) := [(0, -1), (5, -1)]
private def v_r8 : List (Nat × Int) := [(3, 1), (4, -1), (13, -1), (14, 1), (18, 1), (19, -1), (23, 1), (24, -1)]
private def u_r9 : List (Nat × Int) := [(3, -1), (8, -1), (23, -1)]
private def v_r9 : List (Nat × Int) := [(1, -1), (3, 1), (11, 1), (13, -1), (16, -1), (18, 1), (21, -1), (23, 1)]
private def u_r10 : List (Nat × Int) := [(0, -1), (3, 1), (5, -1), (8, 1)]
private def v_r10 : List (Nat × Int) := [(3, 1), (9, -1), (13, -1), (14, 1), (18, 1), (19, -1), (23, 1), (24, -1)]
private def u_r11 : List (Nat × Int) := [(3, 1), (8, 1), (9, -1)]
private def v_r11 : List (Nat × Int) := [(3, -1), (13, 1), (23, -1)]
private def u_r12 : List (Nat × Int) := [(10, -1), (12, -1)]
private def v_r12 : List (Nat × Int) := [(0, 1), (2, -1), (3, 1), (5, -1), (7, 1), (9, -1)]
private def u_r13 : List (Nat × Int) := [(0, -1), (1, -1), (3, 1), (18, -1), (19, 1)]
private def v_r13 : List (Nat × Int) := [(5, 1), (9, 1), (10, -1), (14, -1), (20, 1), (24, 1)]
private def u_r14 : List (Nat × Int) := [(7, 1), (9, 1), (22, 1), (24, 1)]
private def v_r14 : List (Nat × Int) := [(10, -1), (11, -1)]
private def u_r15 : List (Nat × Int) := [(15, 1), (16, 1), (19, -1)]
private def v_r15 : List (Nat × Int) := [(5, -1), (9, -1), (10, 1), (14, 1)]
private def u_r16 : List (Nat × Int) := [(12, 1), (14, 1), (17, 1), (19, 1)]
private def v_r16 : List (Nat × Int) := [(12, 1)]
private def u_r17 : List (Nat × Int) := [(10, 1), (11, 1), (12, 1)]
private def v_r17 : List (Nat × Int) := [(5, 1), (7, -1), (9, 1)]
private def u_r18 : List (Nat × Int) := [(2, -1), (4, -1), (15, 1), (16, 1), (17, 1)]
private def v_r18 : List (Nat × Int) := [(8, 1), (9, -1), (10, 1), (14, 1)]
private def u_r19 : List (Nat × Int) := [(12, 1), (14, 1), (18, -1), (19, 1)]
private def v_r19 : List (Nat × Int) := [(15, 1), (17, -1), (21, -1)]
private def u_r20 : List (Nat × Int) := [(5, -1), (10, -1), (15, -1), (21, 1)]
private def v_r20 : List (Nat × Int) := [(0, -1), (4, -1), (5, 1), (7, -1), (9, 1)]
private def u_r21 : List (Nat × Int) := [(6, -1), (11, -1), (16, -1), (21, -1)]
private def v_r21 : List (Nat × Int) := [(7, -1)]
private def u_r22 : List (Nat × Int) := [(15, 1), (16, 1), (17, 1)]
private def v_r22 : List (Nat × Int) := [(10, 1), (14, 1)]
private def u_r23 : List (Nat × Int) := [(12, 1), (14, 1)]
private def v_r23 : List (Nat × Int) := [(20, 1), (21, 1), (22, -1)]
private def u_r24 : List (Nat × Int) := [(2, 1), (3, 1), (7, 1), (13, -1), (18, -1)]
private def v_r24 : List (Nat × Int) := [(12, -1), (17, 1), (22, 1)]
private def u_r25 : List (Nat × Int) := [(5, 1), (6, 1), (7, 1), (15, 1), (16, 1), (17, 1)]
private def v_r25 : List (Nat × Int) := [(9, -1)]
private def u_r26 : List (Nat × Int) := [(19, 1)]
private def v_r26 : List (Nat × Int) := [(0, 1), (3, 1), (10, -1), (13, -1), (15, 1), (20, 1)]
private def u_r27 : List (Nat × Int) := [(3, 1), (18, -1)]
private def v_r27 : List (Nat × Int) := [(0, 1), (3, 1), (10, -1), (13, -1), (15, 1), (18, 1), (20, 1), (23, 1)]
private def u_r28 : List (Nat × Int) := [(2, 1), (3, 1), (7, 1), (8, 1)]
private def v_r28 : List (Nat × Int) := [(10, -1), (17, 1), (22, 1)]
private def u_r29 : List (Nat × Int) := [(5, 1), (6, 1), (7, 1), (10, 1), (11, 1), (15, 1), (16, 1), (17, 1)]
private def v_r29 : List (Nat × Int) := [(3, 1)]
private def u_r30 : List (Nat × Int) := [(5, -1), (10, -1), (15, -1), (20, -1)]
private def v_r30 : List (Nat × Int) := [(2, 1)]
private def u_r31 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (15, -1), (16, -1), (17, -1)]
private def v_r31 : List (Nat × Int) := [(8, 1), (9, -1)]
private def u_r32 : List (Nat × Int) := [(18, -1), (19, 1)]
private def v_r32 : List (Nat × Int) := [(21, -1)]
private def u_r33 : List (Nat × Int) := [(12, 1), (13, 1)]
private def v_r33 : List (Nat × Int) := [(15, 1), (16, 1), (17, -1)]
private def u_r34 : List (Nat × Int) := [(21, 1)]
private def v_r34 : List (Nat × Int) := [(0, 1), (4, 1), (5, -1), (9, -1)]
private def u_r35 : List (Nat × Int) := [(2, 1), (4, 1)]
private def v_r35 : List (Nat × Int) := [(10, 1), (13, 1)]
private def u_r36 : List (Nat × Int) := [(6, -1), (11, -1), (16, -1), (21, -1)]
private def v_r36 : List (Nat × Int) := [(1, 1), (6, -1)]
private def u_r37 : List (Nat × Int) := [(0, 1)]
private def v_r37 : List (Nat × Int) := [(3, -1), (4, 1), (13, 1), (14, -1), (23, -1), (24, 1)]
private def u_r38 : List (Nat × Int) := [(3, -1), (4, 1), (8, -1), (9, 1), (23, -1), (24, 1)]
private def v_r38 : List (Nat × Int) := [(20, 1), (21, 1), (22, -1)]
private def u_r39 : List (Nat × Int) := [(7, -1), (9, -1), (15, -1), (16, -1), (17, -1)]
private def v_r39 : List (Nat × Int) := [(9, -1), (10, 1), (14, 1)]
private def u_r40 : List (Nat × Int) := [(12, 1), (14, 1), (19, 1)]
private def v_r40 : List (Nat × Int) := [(0, 1), (2, -1), (3, 1), (10, -1), (12, 1), (13, -1), (15, 1), (17, -1), (20, 1), (22, -1)]
private def u_r41 : List (Nat × Int) := [(0, -1), (1, -1), (3, 1), (5, -1), (6, -1), (13, -1), (18, -1)]
private def v_r41 : List (Nat × Int) := [(5, -1), (7, 1), (9, -1), (10, 1), (14, 1), (15, -1), (19, -1), (20, -1), (24, -1)]
private def u_r42 : List (Nat × Int) := [(3, -1)]
private def v_r42 : List (Nat × Int) := [(18, 1)]
private def u_r43 : List (Nat × Int) := [(23, -1)]
private def v_r43 : List (Nat × Int) := [(15, -1), (16, -1), (17, 1)]
private def u_r44 : List (Nat × Int) := [(21, -1)]
private def v_r44 : List (Nat × Int) := [(3, -1), (8, 1)]
private def u_r45 : List (Nat × Int) := [(3, 1)]
private def v_r45 : List (Nat × Int) := [(19, -1)]
private def u_r46 : List (Nat × Int) := [(24, 1)]
private def v_r46 : List (Nat × Int) := [(20, -1), (21, -1), (22, 1)]
private def u_r47 : List (Nat × Int) := [(6, 1), (11, 1), (16, 1), (21, 1)]
private def v_r47 : List (Nat × Int) := [(3, 1), (8, -1)]
private def u_r48 : List (Nat × Int) := [(7, 1), (9, 1), (15, 1), (17, 1), (22, 1), (24, 1)]
private def v_r48 : List (Nat × Int) := [(1, -1), (3, 1), (6, 1), (9, -1), (13, -1), (14, 1)]
private def u_r49 : List (Nat × Int) := [(0, -1), (3, 1), (13, -1), (14, 1), (18, -1), (19, 1)]
private def v_r49 : List (Nat × Int) := [(0, -1), (2, 1), (3, -1), (5, 1), (7, -1), (9, 1), (13, 1), (14, -1), (23, -1), (24, 1)]
private def u_r50 : List (Nat × Int) := [(0, 1), (1, 1), (3, -1), (8, -1), (9, 1), (23, -1), (24, 1)]
private def v_r50 : List (Nat × Int) := [(6, -1), (9, 1), (10, -1), (14, -1), (20, 1), (24, 1)]
private def u_r51 : List (Nat × Int) := [(13, -1), (14, 1), (18, -1), (19, 1)]
private def v_r51 : List (Nat × Int) := [(15, 1), (17, -1)]
private def u_r52 : List (Nat × Int) := [(20, 1), (21, 1)]
private def v_r52 : List (Nat × Int) := [(0, 1), (4, 1), (6, 1), (9, -1)]
private def u_r53 : List (Nat × Int) := [(2, 1), (4, 1), (15, -1), (17, -1)]
private def v_r53 : List (Nat × Int) := [(8, 1), (9, -1), (13, -1), (14, 1)]
private def u_r54 : List (Nat × Int) := [(5, 1), (10, 1), (15, 1)]
private def v_r54 : List (Nat × Int) := [(0, 1), (2, -1), (4, 1), (5, -1), (7, 1), (9, -1)]
private def u_r55 : List (Nat × Int) := [(0, -1), (1, -1), (4, 1)]
private def v_r55 : List (Nat × Int) := [(8, -1), (9, 1), (10, -1), (14, -1), (20, 1), (24, 1)]
private def u_r56 : List (Nat × Int) := [(7, 1), (9, 1), (17, 1), (18, 1), (22, 1), (24, 1)]
private def v_r56 : List (Nat × Int) := [(16, 1), (21, 1)]
private def u_r57 : List (Nat × Int) := [(18, 1), (19, -1)]
private def v_r57 : List (Nat × Int) := [(15, 1)]
private def u_r58 : List (Nat × Int) := [(22, -1)]
private def v_r58 : List (Nat × Int) := [(10, 1), (11, 1), (12, -1)]
private def u_r59 : List (Nat × Int) := [(11, -1)]
private def v_r59 : List (Nat × Int) := [(8, -1), (9, 1)]
private def u_r60 : List (Nat × Int) := [(0, 1), (1, 1), (3, -1), (5, 1), (6, 1), (18, 1)]
private def v_r60 : List (Nat × Int) := [(5, -1), (9, -1), (10, 1), (14, 1), (15, -1), (19, -1), (20, -1), (24, -1)]
private def u_r61 : List (Nat × Int) := [(7, -1), (9, -1)]
private def v_r61 : List (Nat × Int) := [(10, 1)]
private def u_r62 : List (Nat × Int) := [(12, 1)]
private def v_r62 : List (Nat × Int) := [(0, -1), (2, 1), (3, -1), (10, 1), (12, -1), (15, -1), (17, 1), (20, -1), (22, 1)]
private def u_r63 : List (Nat × Int) := [(5, 1), (6, 1), (7, 1), (10, 1), (11, 1), (12, 1), (15, 1), (16, 1), (17, 1), (20, 1), (21, 1), (22, 1)]
private def v_r63 : List (Nat × Int) := [(11, 1), (16, -1), (21, -1)]
private def u_r64 : List (Nat × Int) := [(5, -1), (15, -1)]
private def v_r64 : List (Nat × Int) := [(0, 1), (4, 1), (5, -1), (9, -1)]
private def u_r65 : List (Nat × Int) := [(2, 1), (4, 1)]
private def v_r65 : List (Nat × Int) := [(22, 1)]
private def u_r66 : List (Nat × Int) := [(0, -1), (4, 1)]
private def v_r66 : List (Nat × Int) := [(8, 1), (9, -1), (13, -1), (14, 1), (23, 1), (24, -1)]
private def u_r67 : List (Nat × Int) := [(8, 1), (9, -1), (23, 1), (24, -1)]
private def v_r67 : List (Nat × Int) := [(16, 1)]
private def u_r68 : List (Nat × Int) := [(20, -1)]
private def v_r68 : List (Nat × Int) := [(1, -1), (4, 1), (6, 1), (9, -1)]
private def u_r69 : List (Nat × Int) := [(7, 1), (9, 1), (15, 1), (16, 1), (17, 1), (22, 1), (24, 1)]
private def v_r69 : List (Nat × Int) := [(6, 1), (9, -1), (10, 1), (14, 1)]
private def u_r70 : List (Nat × Int) := [(12, 1), (14, 1), (15, -1), (19, 1)]
private def v_r70 : List (Nat × Int) := [(0, 1), (2, -1), (3, 1), (5, -1), (7, 1), (9, -1), (13, -1), (14, 1)]
private def u_r71 : List (Nat × Int) := [(0, -1), (1, -1), (3, 1), (13, -1), (14, 1), (18, -1), (19, 1)]
private def v_r71 : List (Nat × Int) := [(5, 1), (7, -1), (9, 1), (10, -1), (14, -1), (20, 1), (24, 1)]
private def u_r72 : List (Nat × Int) := [(3, 1), (13, -1), (14, 1), (18, -1), (19, 1)]
private def v_r72 : List (Nat × Int) := [(0, -1), (2, 1), (3, -1), (10, 1), (12, -1), (13, 1), (15, -1), (17, 1), (20, -1), (22, 1), (23, -1)]
private def u_r73 : List (Nat × Int) := [(0, 1), (1, 1), (3, -1), (5, 1), (6, 1), (8, -1), (23, -1)]
private def v_r73 : List (Nat × Int) := [(6, 1), (9, -1), (10, 1), (14, 1), (15, -1), (19, -1), (20, -1), (24, -1)]
private def u_r74 : List (Nat × Int) := [(7, -1), (9, -1), (15, -1), (17, -1)]
private def v_r74 : List (Nat × Int) := [(3, 1), (9, -1), (13, -1), (14, 1)]
private def u_r75 : List (Nat × Int) := [(5, -1), (6, -1), (7, -1), (11, -1), (15, -1), (16, -1), (17, -1), (20, -1), (21, -1), (22, -1)]
private def v_r75 : List (Nat × Int) := [(1, -1), (3, 1), (6, 1), (9, -1)]
private def u_r76 : List (Nat × Int) := [(0, -1), (3, 1), (18, -1), (19, 1)]
private def v_r76 : List (Nat × Int) := [(0, -1), (3, -1), (5, 1), (9, 1), (13, 1), (14, -1), (23, -1), (24, 1)]
private def u_r77 : List (Nat × Int) := [(2, -1), (3, -1), (8, -1), (9, 1), (23, -1), (24, 1)]
private def v_r77 : List (Nat × Int) := [(10, 1), (11, 1), (22, -1)]
private def u_r78 : List (Nat × Int) := [(3, 1), (13, -1), (18, -1)]
private def v_r78 : List (Nat × Int) := [(0, 1), (2, -1), (3, 1), (10, -1), (12, 1), (13, -1), (15, 1), (17, -1), (18, 1), (20, 1), (22, -1), (23, 1)]
private def u_r79 : List (Nat × Int) := [(0, -1), (1, -1), (3, 1), (5, -1), (6, -1), (8, 1)]
private def v_r79 : List (Nat × Int) := [(9, -1), (10, 1), (14, 1), (15, -1), (19, -1), (20, -1), (24, -1)]
private def u_r80 : List (Nat × Int) := [(7, -1), (9, -1), (17, -1)]
private def v_r80 : List (Nat × Int) := [(3, 1), (13, -1)]
private def u_r81 : List (Nat × Int) := [(15, 1), (19, -1)]
private def v_r81 : List (Nat × Int) := [(0, 1), (3, 1), (5, -1), (9, -1), (13, -1), (14, 1)]
private def u_r82 : List (Nat × Int) := [(2, 1), (3, 1), (13, -1), (14, 1), (18, -1), (19, 1)]
private def v_r82 : List (Nat × Int) := [(12, -1), (22, 1)]
private def u_r83 : List (Nat × Int) := [(5, 1), (6, 1), (7, 1), (15, 1), (16, 1), (17, 1), (20, 1), (21, 1), (22, 1)]
private def v_r83 : List (Nat × Int) := [(6, -1), (9, 1)]
private def u_r84 : List (Nat × Int) := [(2, -1), (3, -1), (8, -1), (9, 1)]
private def v_r84 : List (Nat × Int) := [(10, -1), (22, 1)]
private def u_r85 : List (Nat × Int) := [(5, 1), (6, 1), (7, 1), (10, 1), (11, 1), (15, 1), (16, 1), (17, 1), (20, 1), (21, 1), (22, 1)]
private def v_r85 : List (Nat × Int) := [(1, -1), (3, 1), (11, 1), (16, -1), (21, -1)]
private def u_r86 : List (Nat × Int) := [(0, -1), (3, 1), (5, -1), (18, -1)]
private def v_r86 : List (Nat × Int) := [(0, -1), (3, -1), (5, 1), (9, 1), (13, 1), (14, -1), (18, -1), (19, 1), (23, -1), (24, 1)]
private def u_r87 : List (Nat × Int) := [(3, -1), (8, -1), (9, 1), (23, -1), (24, 1)]
private def v_r87 : List (Nat × Int) := [(1, 1), (3, -1), (11, -1), (13, 1), (16, 1), (21, 1), (23, -1)]
private def u_r88 : List (Nat × Int) := [(0, 1), (3, -1), (5, 1), (8, -1), (23, -1)]
private def v_r88 : List (Nat × Int) := [(1, -1), (3, 1), (6, 1), (9, -1), (13, -1), (14, 1), (18, 1), (19, -1), (23, 1), (24, -1)]
private def u_r89 : List (Nat × Int) := [(0, -1), (3, 1), (8, 1), (9, -1)]
private def v_r89 : List (Nat × Int) := [(3, -1), (9, 1), (13, 1), (14, -1), (23, -1), (24, 1)]
private def u_r90 : List (Nat × Int) := [(0, -1), (3, 1), (5, -1), (13, -1), (18, -1)]
private def v_r90 : List (Nat × Int) := [(0, 1), (2, -1), (3, 1), (5, -1), (7, 1), (9, -1), (13, -1), (14, 1), (18, 1), (19, -1), (23, 1), (24, -1)]
private def u_r91 : List (Nat × Int) := [(0, -1), (1, -1), (3, 1), (8, 1), (9, -1)]
private def v_r91 : List (Nat × Int) := [(9, 1), (10, -1), (14, -1), (20, 1), (24, 1)]
private def u_r92 : List (Nat × Int) := [(7, 1), (9, 1), (17, 1), (22, 1), (24, 1)]
private def v_r92 : List (Nat × Int) := [(1, -1), (3, 1), (11, 1), (13, -1), (16, -1), (21, -1)]
def U_trie : BTrie (List (Nat × Int)) := (.node u_r0 (.node u_r1 (.node u_r3 (.node u_r7 (.node u_r15 (.node u_r31 (.node u_r63 .empty .empty) .empty) (.node u_r47 (.node u_r79 .empty .empty) .empty)) (.node u_r23 (.node u_r39 (.node u_r71 .empty .empty) .empty) (.node u_r55 (.node u_r87 .empty .empty) .empty))) (.node u_r11 (.node u_r19 (.node u_r35 (.node u_r67 .empty .empty) .empty) (.node u_r51 (.node u_r83 .empty .empty) .empty)) (.node u_r27 (.node u_r43 (.node u_r75 .empty .empty) .empty) (.node u_r59 (.node u_r91 .empty .empty) .empty)))) (.node u_r5 (.node u_r9 (.node u_r17 (.node u_r33 (.node u_r65 .empty .empty) .empty) (.node u_r49 (.node u_r81 .empty .empty) .empty)) (.node u_r25 (.node u_r41 (.node u_r73 .empty .empty) .empty) (.node u_r57 (.node u_r89 .empty .empty) .empty))) (.node u_r13 (.node u_r21 (.node u_r37 (.node u_r69 .empty .empty) .empty) (.node u_r53 (.node u_r85 .empty .empty) .empty)) (.node u_r29 (.node u_r45 (.node u_r77 .empty .empty) .empty) (.node u_r61 .empty .empty))))) (.node u_r2 (.node u_r4 (.node u_r8 (.node u_r16 (.node u_r32 (.node u_r64 .empty .empty) .empty) (.node u_r48 (.node u_r80 .empty .empty) .empty)) (.node u_r24 (.node u_r40 (.node u_r72 .empty .empty) .empty) (.node u_r56 (.node u_r88 .empty .empty) .empty))) (.node u_r12 (.node u_r20 (.node u_r36 (.node u_r68 .empty .empty) .empty) (.node u_r52 (.node u_r84 .empty .empty) .empty)) (.node u_r28 (.node u_r44 (.node u_r76 .empty .empty) .empty) (.node u_r60 (.node u_r92 .empty .empty) .empty)))) (.node u_r6 (.node u_r10 (.node u_r18 (.node u_r34 (.node u_r66 .empty .empty) .empty) (.node u_r50 (.node u_r82 .empty .empty) .empty)) (.node u_r26 (.node u_r42 (.node u_r74 .empty .empty) .empty) (.node u_r58 (.node u_r90 .empty .empty) .empty))) (.node u_r14 (.node u_r22 (.node u_r38 (.node u_r70 .empty .empty) .empty) (.node u_r54 (.node u_r86 .empty .empty) .empty)) (.node u_r30 (.node u_r46 (.node u_r78 .empty .empty) .empty) (.node u_r62 .empty .empty))))))
def V_trie : BTrie (List (Nat × Int)) := (.node v_r0 (.node v_r1 (.node v_r3 (.node v_r7 (.node v_r15 (.node v_r31 (.node v_r63 .empty .empty) .empty) (.node v_r47 (.node v_r79 .empty .empty) .empty)) (.node v_r23 (.node v_r39 (.node v_r71 .empty .empty) .empty) (.node v_r55 (.node v_r87 .empty .empty) .empty))) (.node v_r11 (.node v_r19 (.node v_r35 (.node v_r67 .empty .empty) .empty) (.node v_r51 (.node v_r83 .empty .empty) .empty)) (.node v_r27 (.node v_r43 (.node v_r75 .empty .empty) .empty) (.node v_r59 (.node v_r91 .empty .empty) .empty)))) (.node v_r5 (.node v_r9 (.node v_r17 (.node v_r33 (.node v_r65 .empty .empty) .empty) (.node v_r49 (.node v_r81 .empty .empty) .empty)) (.node v_r25 (.node v_r41 (.node v_r73 .empty .empty) .empty) (.node v_r57 (.node v_r89 .empty .empty) .empty))) (.node v_r13 (.node v_r21 (.node v_r37 (.node v_r69 .empty .empty) .empty) (.node v_r53 (.node v_r85 .empty .empty) .empty)) (.node v_r29 (.node v_r45 (.node v_r77 .empty .empty) .empty) (.node v_r61 .empty .empty))))) (.node v_r2 (.node v_r4 (.node v_r8 (.node v_r16 (.node v_r32 (.node v_r64 .empty .empty) .empty) (.node v_r48 (.node v_r80 .empty .empty) .empty)) (.node v_r24 (.node v_r40 (.node v_r72 .empty .empty) .empty) (.node v_r56 (.node v_r88 .empty .empty) .empty))) (.node v_r12 (.node v_r20 (.node v_r36 (.node v_r68 .empty .empty) .empty) (.node v_r52 (.node v_r84 .empty .empty) .empty)) (.node v_r28 (.node v_r44 (.node v_r76 .empty .empty) .empty) (.node v_r60 (.node v_r92 .empty .empty) .empty)))) (.node v_r6 (.node v_r10 (.node v_r18 (.node v_r34 (.node v_r66 .empty .empty) .empty) (.node v_r50 (.node v_r82 .empty .empty) .empty)) (.node v_r26 (.node v_r42 (.node v_r74 .empty .empty) .empty) (.node v_r58 (.node v_r90 .empty .empty) .empty))) (.node v_r14 (.node v_r22 (.node v_r38 (.node v_r70 .empty .empty) .empty) (.node v_r54 (.node v_r86 .empty .empty) .empty)) (.node v_r30 (.node v_r46 (.node v_r78 .empty .empty) .empty) (.node v_r62 .empty .empty))))))
private def w_k0 : List (BIdx × Int) := [((.o (.e .z)), -1), ((.e (.e .z)), 1), ((.o (.o (.e .z))), 1), ((.o (.e (.e .z))), -1), ((.o (.e (.o (.e (.e .z))))), 1), ((.o (.e (.o (.o (.o (.o .z)))))), 1), ((.e (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.o (.e (.o (.e (.o .z)))))), 1), ((.o (.e (.o (.e (.e (.o .z)))))), -1), ((.o (.o (.e (.e (.e (.o .z)))))), 1)]
private def t_k0 : List TermNat2 := [((0, 0), 1), ((1, 5), 1), ((2, 10), 1), ((3, 15), 1), ((4, 20), 1)]
private def w_k1 : List (BIdx × Int) := [(.z, 1), ((.e (.e .z)), -1), ((.o (.o (.e .z))), -1), ((.e (.e (.e (.o (.o .z))))), 1), ((.e (.e (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.o (.o .z)))))), -1), ((.o (.e (.e (.e (.o (.o .z)))))), -1), ((.e (.o (.e (.o (.e (.o .z)))))), -1), ((.o (.o (.o (.e (.e (.o .z)))))), -1), ((.o (.e (.o (.e (.e (.o .z)))))), 1), ((.o (.o (.e (.e (.e (.o .z)))))), -1)]
private def t_k1 : List TermNat2 := [((0, 1), 1), ((1, 6), 1), ((2, 11), 1), ((3, 16), 1), ((4, 21), 1)]
private def w_k2 : List (BIdx × Int) := [((.o (.e .z)), -1), ((.o (.e (.e .z))), -1), ((.o (.e (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), 1), ((.o (.e (.o (.e (.e .z))))), 1), ((.o (.e (.o (.o (.o (.o .z)))))), 1), ((.o (.o (.o (.e (.o (.o .z)))))), 1), ((.e (.o (.o (.e (.o (.o .z)))))), 1), ((.e (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.e (.o (.o (.e (.o .z)))))), -1)]
private def t_k2 : List TermNat2 := [((0, 2), 1), ((1, 7), 1), ((2, 12), 1), ((3, 17), 1), ((4, 22), 1)]
private def w_k3 : List (BIdx × Int) := [((.e (.e .z)), -1), ((.o (.o (.e .z))), -1), ((.o (.o (.e (.o (.o .z))))), 1), ((.e (.e (.o (.e (.o .z))))), -1), ((.o (.o (.o (.e (.e .z))))), 1), ((.o (.e (.o (.o (.o (.o .z)))))), -1), ((.e (.e (.o (.o (.o (.o .z)))))), 1), ((.e (.o (.e (.o (.e (.o .z)))))), -1), ((.o (.e (.o (.e (.e (.o .z)))))), 1), ((.o (.o (.e (.e (.e (.o .z)))))), -1)]
private def t_k3 : List TermNat2 := [((0, 3), 1), ((1, 8), 1), ((2, 13), 1), ((3, 18), 1), ((4, 23), 1)]
private def w_k4 : List (BIdx × Int) := [((.e (.e .z)), -1), ((.o (.o (.e .z))), -1), ((.e (.e (.o (.o .z)))), -1), ((.e (.e (.e (.o .z)))), 1), ((.o (.o (.o (.o (.o .z))))), -1), ((.o (.e (.e (.o (.o .z))))), 1), ((.o (.e (.e (.e (.o .z))))), -1), ((.o (.o (.o (.e (.e .z))))), 1), ((.o (.e (.o (.o (.o (.o .z)))))), -1), ((.e (.o (.e (.o (.e (.o .z)))))), -1), ((.o (.e (.o (.e (.e (.o .z)))))), 1), ((.o (.o (.e (.e (.e (.o .z)))))), -1)]
private def t_k4 : List TermNat2 := [((0, 4), 1), ((1, 9), 1), ((2, 14), 1), ((3, 19), 1), ((4, 24), 1)]
private def w_k5 : List (BIdx × Int) := [((.e .z), -1), ((.o (.e .z)), 1), ((.e (.e (.o .z))), 1), ((.o (.o (.e .z))), -1), ((.o (.e (.e .z))), 1), ((.o (.o (.e (.e .z)))), 1), ((.o (.e (.o (.e (.e .z))))), -1), ((.e (.o (.e (.e (.e .z))))), -1), ((.o (.e (.e (.e (.e .z))))), -1), ((.e (.o (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.e (.e (.e (.o (.e (.o .z)))))), 1), ((.o (.e (.o (.e (.e (.o .z)))))), 1), ((.o (.o (.e (.e (.e (.o .z)))))), -1)]
private def t_k5 : List TermNat2 := [((5, 0), 1), ((6, 5), 1), ((7, 10), 1), ((8, 15), 1), ((9, 20), 1)]
private def w_k6 : List (BIdx × Int) := [(.z, -1), ((.e .z), 1), ((.o (.o .z)), 1), ((.o (.e (.o .z))), 1), ((.e (.e (.o .z))), -1), ((.o (.o (.e .z))), 1), ((.e (.o (.e (.e .z)))), 1), ((.o (.o (.e (.e (.o .z))))), -1), ((.e (.e (.e (.e (.o .z))))), 1), ((.e (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.o (.o .z)))))), 1), ((.o (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.e (.o (.e (.o (.e (.o .z)))))), 1), ((.o (.o (.o (.e (.e (.o .z)))))), 1), ((.e (.o (.o (.e (.e (.o .z)))))), -1), ((.o (.e (.o (.e (.e (.o .z)))))), -1), ((.o (.o (.e (.e (.e (.o .z)))))), 1)]
private def t_k6 : List TermNat2 := [((5, 1), 1), ((6, 6), 1), ((7, 11), 1), ((8, 16), 1), ((9, 21), 1)]
private def w_k7 : List (BIdx × Int) := [((.o (.e .z)), 1), ((.o (.e (.e .z))), 1), ((.e (.o (.o (.e .z)))), -1), ((.o (.o (.e (.e .z)))), 1), ((.e (.o (.e (.e .z)))), 1), ((.o (.e (.o (.e (.o .z))))), -1), ((.o (.e (.o (.o (.e .z))))), 1), ((.o (.o (.e (.o (.e .z))))), -1), ((.o (.e (.o (.e (.e .z))))), -1), ((.e (.o (.e (.e (.e .z))))), -1), ((.o (.e (.e (.e (.e .z))))), -1), ((.o (.o (.o (.e (.o (.o .z)))))), -1), ((.e (.o (.o (.e (.o (.o .z)))))), -1), ((.e (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.e (.e (.e (.o (.o .z)))))), -1), ((.e (.e (.o (.o (.e (.o .z)))))), 1), ((.e (.o (.e (.o (.e (.o .z)))))), 1), ((.e (.e (.e (.o (.e (.o .z)))))), 1), ((.e (.e (.o (.e (.e (.o .z)))))), 1)]
private def t_k7 : List TermNat2 := [((5, 2), 1), ((6, 7), 1), ((7, 12), 1), ((8, 17), 1), ((9, 22), 1)]
private def w_k8 : List (BIdx × Int) := [((.e .z), 1), ((.e (.o .z)), 1), ((.o (.o (.e .z))), 1), ((.e (.e (.o (.o .z)))), -1), ((.o (.e (.o (.e .z)))), -1), ((.o (.o (.e (.o (.o .z))))), -1), ((.o (.o (.o (.e (.o .z))))), -1), ((.e (.e (.o (.e (.o .z))))), 1), ((.e (.o (.e (.e (.o .z))))), 1), ((.o (.o (.o (.o (.e .z))))), -1), ((.o (.e (.e (.o (.e .z))))), -1), ((.o (.o (.e (.e (.e .z))))), -1), ((.o (.e (.e (.e (.e .z))))), 1), ((.e (.e (.o (.e (.o (.o .z)))))), 1)]
private def t_k8 : List TermNat2 := [((5, 3), 1), ((6, 8), 1), ((7, 13), 1), ((8, 18), 1), ((9, 23), 1)]
private def w_k9 : List (BIdx × Int) := [((.e .z), 1), ((.e (.o (.o .z))), 1), ((.e (.e (.o .z))), -1), ((.o (.o (.e .z))), 1), ((.e (.e (.e (.o .z)))), -1), ((.o (.e (.o (.e .z)))), -1), ((.o (.e (.e (.o (.o .z))))), -1), ((.o (.o (.o (.e (.o .z))))), -1), ((.o (.e (.e (.e (.o .z))))), 1), ((.o (.e (.e (.e (.e .z))))), 1), ((.o (.e (.o (.e (.e (.o .z)))))), -1)]
private def t_k9 : List TermNat2 := [((5, 4), 1), ((6, 9), 1), ((7, 14), 1), ((8, 19), 1), ((9, 24), 1)]
private def w_k10 : List (BIdx × Int) := [((.o .z), 1), ((.e (.o .z)), 1), ((.o (.e .z)), -1), ((.e (.o (.e .z))), -1), ((.o (.e (.e .z))), -1), ((.o (.o (.o (.o .z)))), 1), ((.o (.e (.o (.o .z)))), 1), ((.e (.o (.e (.o .z)))), 1), ((.o (.e (.e (.o .z)))), 1), ((.o (.e (.o (.e .z)))), -1), ((.e (.e (.o (.e .z)))), -1), ((.o (.o (.e (.e .z)))), -1), ((.o (.e (.e (.e .z)))), -1), ((.e (.e (.o (.o (.o .z))))), 1), ((.e (.o (.o (.e (.o .z))))), 1), ((.o (.e (.o (.e (.o .z))))), 1), ((.o (.e (.o (.o (.e .z))))), -1), ((.e (.e (.e (.o (.e .z))))), -1), ((.e (.o (.e (.e (.e .z))))), 1), ((.e (.e (.e (.e (.e .z))))), 1), ((.e (.e (.e (.o (.o (.o .z)))))), -1), ((.o (.o (.o (.e (.o (.o .z)))))), 1), ((.e (.o (.o (.e (.o (.o .z)))))), 1), ((.e (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.e (.o (.o (.e (.o .z)))))), -1), ((.e (.e (.e (.o (.e (.o .z)))))), -1), ((.e (.e (.o (.e (.e (.o .z)))))), -1)]
private def t_k10 : List TermNat2 := [((10, 0), 1), ((11, 5), 1), ((12, 10), 1), ((13, 15), 1), ((14, 20), 1)]
private def w_k11 : List (BIdx × Int) := [((.e (.o .z)), -1), ((.o (.o (.e (.o .z)))), -1), ((.o (.e (.o (.e .z)))), 1), ((.o (.e (.e (.e .z)))), 1), ((.e (.o (.o (.o (.o .z))))), 1), ((.o (.e (.o (.o (.o .z))))), 1), ((.o (.o (.e (.o (.e .z))))), 1), ((.o (.o (.o (.o (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.o (.e (.o .z)))))), 1), ((.o (.e (.e (.o (.e (.o .z)))))), -1)]
private def t_k11 : List TermNat2 := [((10, 1), 1), ((11, 6), 1), ((12, 11), 1), ((13, 16), 1), ((14, 21), 1)]
private def w_k12 : List (BIdx × Int) := [((.o .z), 1), ((.o (.e .z)), -1), ((.o (.e (.e .z))), -1), ((.o (.o (.o (.o .z)))), 1), ((.o (.o (.e (.o .z)))), -1), ((.e (.o (.e (.o .z)))), 1), ((.o (.e (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), -1), ((.e (.e (.o (.e .z)))), -1), ((.o (.o (.e (.e .z)))), -1), ((.e (.o (.o (.o (.o .z))))), 1), ((.e (.e (.o (.o (.o .z))))), 1), ((.e (.o (.o (.e (.o .z))))), 1), ((.o (.e (.o (.e (.o .z))))), 1), ((.o (.e (.o (.o (.e .z))))), -1), ((.o (.o (.e (.o (.e .z))))), 1), ((.e (.e (.e (.o (.e .z))))), -1), ((.e (.o (.e (.e (.e .z))))), 1), ((.e (.e (.e (.o (.o (.o .z)))))), -1), ((.o (.o (.o (.e (.o (.o .z)))))), 1), ((.e (.o (.o (.e (.o (.o .z)))))), 1), ((.e (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.e (.e (.e (.o (.o .z)))))), 1), ((.o (.e (.o (.o (.e (.o .z)))))), -1), ((.e (.e (.e (.o (.e (.o .z)))))), -1), ((.e (.e (.o (.e (.e (.o .z)))))), -1)]
private def t_k12 : List TermNat2 := [((10, 2), 1), ((11, 7), 1), ((12, 12), 1), ((13, 17), 1), ((14, 22), 1)]
private def w_k13 : List (BIdx × Int) := [((.e (.o .z)), -1), ((.o (.e .z)), 1), ((.o (.e (.o (.e .z)))), 1), ((.e (.e (.o (.e .z)))), 1), ((.o (.o (.e (.e .z)))), 1), ((.o (.e (.e (.e .z)))), 1), ((.e (.o (.o (.e (.o .z))))), -1), ((.o (.o (.e (.e (.e .z))))), 1), ((.e (.e (.e (.e (.e .z))))), -1), ((.e (.o (.o (.e (.o (.o .z)))))), -1), ((.e (.e (.e (.e (.o (.o .z)))))), -1)]
private def t_k13 : List TermNat2 := [((10, 3), 1), ((11, 8), 1), ((12, 13), 1), ((13, 18), 1), ((14, 23), 1)]
private def w_k14 : List (BIdx × Int) := [((.e (.o .z)), -1), ((.o (.e .z)), 1), ((.e (.o (.e .z))), 1), ((.o (.e (.o (.e .z)))), 1), ((.e (.e (.o (.e .z)))), 1), ((.o (.o (.e (.e .z)))), 1), ((.o (.e (.e (.e .z)))), 1), ((.e (.o (.o (.e (.o .z))))), -1), ((.o (.e (.o (.o (.e .z))))), 1), ((.e (.e (.e (.o (.e .z))))), 1), ((.e (.e (.e (.e (.e .z))))), -1), ((.e (.o (.o (.o (.o (.o .z)))))), 1), ((.e (.e (.e (.o (.o (.o .z)))))), 1), ((.e (.o (.o (.e (.o (.o .z)))))), -1), ((.e (.o (.e (.e (.o (.o .z)))))), -1), ((.e (.e (.e (.e (.o (.o .z)))))), -1), ((.o (.e (.o (.o (.e (.o .z)))))), 1), ((.e (.e (.e (.o (.e (.o .z)))))), 1), ((.e (.e (.o (.e (.e (.o .z)))))), 1)]
private def t_k14 : List TermNat2 := [((10, 4), 1), ((11, 9), 1), ((12, 14), 1), ((13, 19), 1), ((14, 24), 1)]
private def w_k15 : List (BIdx × Int) := [((.o (.o (.o (.o .z)))), -1), ((.e (.e (.o (.e .z)))), 1), ((.o (.o (.o (.e (.o .z))))), -1), ((.o (.e (.o (.e (.e .z))))), 1), ((.o (.e (.e (.e (.e .z))))), 1), ((.e (.e (.o (.e (.o (.o .z)))))), 1), ((.e (.o (.o (.o (.e (.o .z)))))), -1), ((.o (.e (.o (.o (.e (.o .z)))))), 1)]
private def t_k15 : List TermNat2 := [((15, 0), 1), ((16, 5), 1), ((17, 10), 1), ((18, 15), 1), ((19, 20), 1)]
private def w_k16 : List (BIdx × Int) := [((.e (.e (.e .z))), 1), ((.e (.o (.o (.o (.o .z))))), -1), ((.o (.o (.o (.e (.o .z))))), 1), ((.e (.o (.o (.o (.e .z))))), -1), ((.e (.o (.o (.e (.e .z))))), 1), ((.o (.e (.e (.e (.e .z))))), -1), ((.o (.e (.e (.o (.o (.o .z)))))), 1), ((.e (.e (.o (.e (.o (.o .z)))))), -1), ((.e (.o (.o (.o (.e (.o .z)))))), 1), ((.e (.o (.e (.e (.e (.o .z)))))), 1)]
private def t_k16 : List TermNat2 := [((15, 1), 1), ((16, 6), 1), ((17, 11), 1), ((18, 16), 1), ((19, 21), 1)]
private def w_k17 : List (BIdx × Int) := [((.o .z), -1), ((.o (.o (.o (.o .z)))), -1), ((.e (.o (.o (.o .z)))), 1), ((.o (.o (.e (.o .z)))), 1), ((.o (.o (.o (.e .z)))), 1), ((.e (.e (.o (.e .z)))), 1), ((.e (.o (.o (.o (.o .z))))), -1), ((.e (.o (.o (.e (.o .z))))), -1), ((.o (.e (.o (.e (.e .z))))), 1), ((.e (.e (.e (.o (.o (.o .z)))))), 1), ((.o (.e (.o (.o (.e (.o .z)))))), 1)]
private def t_k17 : List TermNat2 := [((15, 2), 1), ((16, 7), 1), ((17, 12), 1), ((18, 17), 1), ((19, 22), 1)]
private def w_k18 : List (BIdx × Int) := [((.o (.e .z)), -1), ((.e (.e (.o (.o .z)))), 1), ((.e (.e (.o (.e .z)))), -1), ((.o (.o (.e (.e .z)))), -1), ((.o (.o (.e (.o (.o .z))))), 1), ((.o (.o (.o (.e (.o .z))))), 1), ((.e (.e (.o (.e (.o .z))))), -1), ((.o (.e (.e (.o (.e .z))))), 1), ((.o (.e (.e (.e (.e .z))))), -1), ((.e (.e (.o (.e (.o (.o .z)))))), -1), ((.e (.o (.o (.o (.e (.o .z)))))), 1)]
private def t_k18 : List TermNat2 := [((15, 3), 1), ((16, 8), 1), ((17, 13), 1), ((18, 18), 1), ((19, 23), 1)]
private def w_k19 : List (BIdx × Int) := [((.o (.e .z)), -1), ((.e (.o (.o .z))), -1), ((.e (.e (.e (.o .z)))), 1), ((.e (.e (.o (.e .z)))), -1), ((.o (.o (.e (.e .z)))), -1), ((.o (.e (.e (.o (.o .z))))), 1), ((.o (.o (.o (.e (.o .z))))), 1), ((.o (.e (.e (.e (.o .z))))), -1), ((.o (.e (.e (.e (.e .z))))), -1), ((.e (.o (.o (.o (.o (.o .z)))))), -1), ((.e (.e (.o (.e (.o (.o .z)))))), -1), ((.e (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.o (.o (.o (.e (.o .z)))))), 1), ((.o (.e (.o (.o (.e (.o .z)))))), -1), ((.e (.e (.e (.o (.e (.o .z)))))), -1)]
private def t_k19 : List TermNat2 := [((15, 4), 1), ((16, 9), 1), ((17, 14), 1), ((18, 19), 1), ((19, 24), 1)]
private def w_k20 : List (BIdx × Int) := [(.z, -1), ((.e .z), 1), ((.e (.o .z)), -1), ((.o (.o (.o .z))), 1), ((.o (.e (.o .z))), 1), ((.e (.e (.o .z))), -1), ((.o (.o (.e .z))), 1), ((.o (.e (.o (.e .z)))), 1), ((.o (.e (.e (.e .z)))), 1), ((.e (.e (.o (.o (.o .z))))), -1), ((.e (.o (.e (.o (.o .z))))), -1), ((.o (.o (.o (.e (.o .z))))), 1), ((.e (.o (.o (.o (.e .z))))), -1), ((.e (.e (.o (.o (.e .z))))), 1), ((.e (.o (.e (.o (.e .z))))), 1), ((.e (.o (.e (.o (.o (.o .z)))))), 1), ((.o (.e (.e (.o (.o (.o .z)))))), 1), ((.o (.e (.o (.e (.o (.o .z)))))), 1), ((.e (.e (.o (.e (.o (.o .z)))))), -1), ((.o (.o (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), 1), ((.e (.o (.o (.o (.e (.o .z)))))), 1), ((.o (.o (.e (.o (.e (.o .z)))))), 1), ((.o (.e (.e (.o (.e (.o .z)))))), -1), ((.o (.o (.o (.e (.e (.o .z)))))), 1), ((.e (.o (.o (.e (.e (.o .z)))))), -1), ((.o (.e (.o (.e (.e (.o .z)))))), -1), ((.o (.o (.e (.e (.e (.o .z)))))), 1), ((.e (.o (.e (.e (.e (.o .z)))))), 1)]
private def t_k20 : List TermNat2 := [((20, 0), 1), ((21, 5), 1), ((22, 10), 1), ((23, 15), 1), ((24, 20), 1)]
private def w_k21 : List (BIdx × Int) := [(.z, 1), ((.e .z), -1), ((.o (.o .z)), -1), ((.e (.o .z)), 1), ((.o (.o (.o .z))), -1), ((.o (.e (.o .z))), -1), ((.e (.e (.o .z))), 1), ((.o (.o (.e .z))), -1), ((.e (.e (.e .z))), -1), ((.o (.e (.o (.e .z)))), -1), ((.e (.o (.e (.e .z)))), -1), ((.o (.e (.e (.e .z)))), -1), ((.e (.o (.e (.o (.o .z))))), 1), ((.o (.o (.o (.e (.o .z))))), -1), ((.o (.o (.e (.e (.o .z))))), 1), ((.e (.e (.e (.e (.o .z))))), -1), ((.e (.o (.o (.o (.e .z))))), 1), ((.e (.e (.o (.o (.e .z))))), -1), ((.o (.e (.e (.e (.e .z))))), 1), ((.o (.e (.e (.o (.o (.o .z)))))), -1), ((.o (.e (.o (.e (.o (.o .z)))))), -1), ((.e (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.o (.e (.e (.e (.o (.o .z)))))), -1), ((.o (.o (.o (.o (.e (.o .z)))))), -1), ((.e (.o (.o (.o (.e (.o .z)))))), -1), ((.o (.o (.e (.o (.e (.o .z)))))), -1), ((.e (.o (.e (.o (.e (.o .z)))))), -1), ((.o (.e (.e (.o (.e (.o .z)))))), 1), ((.o (.o (.o (.e (.e (.o .z)))))), -1), ((.e (.o (.o (.e (.e (.o .z)))))), 1), ((.o (.e (.o (.e (.e (.o .z)))))), 1), ((.o (.o (.e (.e (.e (.o .z)))))), -1), ((.e (.o (.e (.e (.e (.o .z)))))), -1)]
private def t_k21 : List TermNat2 := [((20, 1), 1), ((21, 6), 1), ((22, 11), 1), ((23, 16), 1), ((24, 21), 1)]
private def w_k22 : List (BIdx × Int) := [((.o (.o .z)), -1), ((.e (.e (.e .z))), -1), ((.e (.o (.e (.o .z)))), -1), ((.e (.o (.e (.e .z)))), -1), ((.e (.e (.e (.e .z)))), -1), ((.e (.e (.o (.o (.o .z))))), -1), ((.e (.e (.e (.o (.e .z))))), 1), ((.e (.e (.o (.e (.e .z))))), 1), ((.o (.e (.e (.e (.e .z))))), 1), ((.o (.e (.e (.e (.o (.o .z)))))), -1), ((.e (.o (.e (.o (.e (.o .z)))))), -1)]
private def t_k22 : List TermNat2 := [((20, 2), 1), ((21, 7), 1), ((22, 12), 1), ((23, 17), 1), ((24, 22), 1)]
private def w_k23 : List (BIdx × Int) := [((.e .z), -1), ((.o (.o (.o .z))), -1), ((.o (.e (.o .z))), -1), ((.o (.o (.e .z))), -1), ((.o (.e (.e (.e .z)))), -1), ((.e (.o (.e (.e (.o .z))))), -1), ((.e (.o (.o (.o (.e (.o .z)))))), -1), ((.o (.e (.e (.o (.e (.o .z)))))), 1), ((.o (.o (.o (.e (.e (.o .z)))))), -1), ((.e (.o (.e (.e (.e (.o .z)))))), -1)]
private def t_k23 : List TermNat2 := [((20, 3), 1), ((21, 8), 1), ((22, 13), 1), ((23, 18), 1), ((24, 23), 1)]
private def w_k24 : List (BIdx × Int) := [(.z, 1), ((.e .z), -1), ((.e (.o .z)), 1), ((.o (.o (.o .z))), -1), ((.o (.e (.o .z))), -1), ((.e (.e (.o .z))), 1), ((.o (.o (.e .z))), -1), ((.o (.e (.e (.e .z)))), -1), ((.e (.o (.e (.o (.o .z))))), 1), ((.e (.o (.o (.o (.e .z))))), 1), ((.e (.o (.e (.o (.o (.o .z)))))), -1), ((.e (.e (.o (.e (.o (.o .z)))))), 1), ((.o (.o (.e (.e (.o (.o .z)))))), 1), ((.e (.o (.o (.o (.e (.o .z)))))), -1), ((.o (.e (.e (.o (.e (.o .z)))))), 1), ((.o (.o (.o (.e (.e (.o .z)))))), -1), ((.e (.o (.o (.e (.e (.o .z)))))), 1), ((.o (.e (.o (.e (.e (.o .z)))))), 1), ((.e (.o (.e (.e (.e (.o .z)))))), -1)]
private def t_k24 : List TermNat2 := [((20, 4), 1), ((21, 9), 1), ((22, 14), 1), ((23, 19), 1), ((24, 24), 1)]
def W_batch : List (List (BIdx × Int)) := [w_k0, w_k1, w_k2, w_k3, w_k4, w_k5, w_k6, w_k7, w_k8, w_k9, w_k10, w_k11, w_k12, w_k13, w_k14, w_k15, w_k16, w_k17, w_k18, w_k19, w_k20, w_k21, w_k22, w_k23, w_k24]
def T_batch : List (List TermNat2) := [t_k0, t_k1, t_k2, t_k3, t_k4, t_k5, t_k6, t_k7, t_k8, t_k9, t_k10, t_k11, t_k12, t_k13, t_k14, t_k15, t_k16, t_k17, t_k18, t_k19, t_k20, t_k21, t_k22, t_k23, t_k24]

private theorem cert_k0 : accumSparseMat U_trie V_trie 25 25 w_k0 = termsToMat 1 25 25 t_k0 := rfl
private theorem cert_k1 : accumSparseMat U_trie V_trie 25 25 w_k1 = termsToMat 1 25 25 t_k1 := rfl
private theorem cert_k2 : accumSparseMat U_trie V_trie 25 25 w_k2 = termsToMat 1 25 25 t_k2 := rfl
private theorem cert_k3 : accumSparseMat U_trie V_trie 25 25 w_k3 = termsToMat 1 25 25 t_k3 := rfl
private theorem cert_k4 : accumSparseMat U_trie V_trie 25 25 w_k4 = termsToMat 1 25 25 t_k4 := rfl
private theorem cert_k5 : accumSparseMat U_trie V_trie 25 25 w_k5 = termsToMat 1 25 25 t_k5 := rfl
private theorem cert_k6 : accumSparseMat U_trie V_trie 25 25 w_k6 = termsToMat 1 25 25 t_k6 := rfl
private theorem cert_k7 : accumSparseMat U_trie V_trie 25 25 w_k7 = termsToMat 1 25 25 t_k7 := rfl
private theorem cert_k8 : accumSparseMat U_trie V_trie 25 25 w_k8 = termsToMat 1 25 25 t_k8 := rfl
private theorem cert_k9 : accumSparseMat U_trie V_trie 25 25 w_k9 = termsToMat 1 25 25 t_k9 := rfl
private theorem cert_k10 : accumSparseMat U_trie V_trie 25 25 w_k10 = termsToMat 1 25 25 t_k10 := rfl
private theorem cert_k11 : accumSparseMat U_trie V_trie 25 25 w_k11 = termsToMat 1 25 25 t_k11 := rfl
private theorem cert_k12 : accumSparseMat U_trie V_trie 25 25 w_k12 = termsToMat 1 25 25 t_k12 := rfl
private theorem cert_k13 : accumSparseMat U_trie V_trie 25 25 w_k13 = termsToMat 1 25 25 t_k13 := rfl
private theorem cert_k14 : accumSparseMat U_trie V_trie 25 25 w_k14 = termsToMat 1 25 25 t_k14 := rfl
private theorem cert_k15 : accumSparseMat U_trie V_trie 25 25 w_k15 = termsToMat 1 25 25 t_k15 := rfl
private theorem cert_k16 : accumSparseMat U_trie V_trie 25 25 w_k16 = termsToMat 1 25 25 t_k16 := rfl
private theorem cert_k17 : accumSparseMat U_trie V_trie 25 25 w_k17 = termsToMat 1 25 25 t_k17 := rfl
private theorem cert_k18 : accumSparseMat U_trie V_trie 25 25 w_k18 = termsToMat 1 25 25 t_k18 := rfl
private theorem cert_k19 : accumSparseMat U_trie V_trie 25 25 w_k19 = termsToMat 1 25 25 t_k19 := rfl
private theorem cert_k20 : accumSparseMat U_trie V_trie 25 25 w_k20 = termsToMat 1 25 25 t_k20 := rfl
private theorem cert_k21 : accumSparseMat U_trie V_trie 25 25 w_k21 = termsToMat 1 25 25 t_k21 := rfl
private theorem cert_k22 : accumSparseMat U_trie V_trie 25 25 w_k22 = termsToMat 1 25 25 t_k22 := rfl
private theorem cert_k23 : accumSparseMat U_trie V_trie 25 25 w_k23 = termsToMat 1 25 25 t_k23 := rfl
private theorem cert_k24 : accumSparseMat U_trie V_trie 25 25 w_k24 = termsToMat 1 25 25 t_k24 := rfl

private theorem cert_all : accumBatch U_trie V_trie 25 25 W_batch = termsBatch 1 25 25 T_batch :=
  congr (congrArg List.cons cert_k0) (congr (congrArg List.cons cert_k1) (congr (congrArg List.cons cert_k2) (congr (congrArg List.cons cert_k3) (congr (congrArg List.cons cert_k4) (congr (congrArg List.cons cert_k5) (congr (congrArg List.cons cert_k6) (congr (congrArg List.cons cert_k7) (congr (congrArg List.cons cert_k8) (congr (congrArg List.cons cert_k9) (congr (congrArg List.cons cert_k10) (congr (congrArg List.cons cert_k11) (congr (congrArg List.cons cert_k12) (congr (congrArg List.cons cert_k13) (congr (congrArg List.cons cert_k14) (congr (congrArg List.cons cert_k15) (congr (congrArg List.cons cert_k16) (congr (congrArg List.cons cert_k17) (congr (congrArg List.cons cert_k18) (congr (congrArg List.cons cert_k19) (congr (congrArg List.cons cert_k20) (congr (congrArg List.cons cert_k21) (congr (congrArg List.cons cert_k22) (congr (congrArg List.cons cert_k23) (congr (congrArg List.cons cert_k24) (rfl)))))))))))))))))))))))))

def outToList {R : Type u} : OutC R → List R | ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24⟩ => [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24]
theorem OutC_of_list {R : Type u} (x y : OutC R) (h : outToList x = outToList y) : x = y := by
  cases x; cases y; simp only [outToList, List.cons.injEq, and_true, OutC.mk.injEq] at h ⊢; exact h

theorem MatMul5x5Z1S1R93Ternary_exact_ncring {R : Type u} [NCRing R] (p : InA R) (q : InB R) : fastMul p q = refMul p q :=
  OutC_of_list (fastMul p q) (refMul p q) (batch_cert_unit (vecA p) (vecB q) U_trie V_trie 25 25 W_batch T_batch cert_all)

#print axioms MatMul5x5Z1S1R93Ternary_exact_ncring
end RankRing.MatMul5x5Z1S1R93Ternary
