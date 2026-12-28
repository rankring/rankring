/-!
# Zero-Mathlib Standalone 19-Multiplication Certificate: Exact Rational 8D Lie Algebra sl_3 Chevalley Bracket in 19 Multiplications
Dims: (8, 8, 8), Rank: 19, Scale: 2941848625322880.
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

namespace RankRing.Sl3QR19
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
  let r0 : R := 1 ⊡ (a2 ⊠ b5) ⊞ 1 ⊡ (a4 ⊠ b7) ⊞ (-1) ⊡ (a5 ⊠ b2) ⊞ (-1) ⊡ (a7 ⊠ b4)
  let r1 : R := 1 ⊡ (a3 ⊠ b6) ⊞ 1 ⊡ (a4 ⊠ b7) ⊞ (-1) ⊡ (a6 ⊠ b3) ⊞ (-1) ⊡ (a7 ⊠ b4)
  let r2 : R := 2 ⊡ (a0 ⊠ b2) ⊞ (-1) ⊡ (a1 ⊠ b2) ⊞ (-2) ⊡ (a2 ⊠ b0) ⊞ 1 ⊡ (a2 ⊠ b1) ⊞ 1 ⊡ (a4 ⊠ b6) ⊞ (-1) ⊡ (a6 ⊠ b4)
  let r3 : R := (-1) ⊡ (a0 ⊠ b3) ⊞ 2 ⊡ (a1 ⊠ b3) ⊞ 1 ⊡ (a3 ⊠ b0) ⊞ (-2) ⊡ (a3 ⊠ b1) ⊞ (-1) ⊡ (a4 ⊠ b5) ⊞ 1 ⊡ (a5 ⊠ b4)
  let r4 : R := 1 ⊡ (a0 ⊠ b4) ⊞ 1 ⊡ (a1 ⊠ b4) ⊞ 1 ⊡ (a2 ⊠ b3) ⊞ (-1) ⊡ (a3 ⊠ b2) ⊞ (-1) ⊡ (a4 ⊠ b0) ⊞ (-1) ⊡ (a4 ⊠ b1)
  let r5 : R := (-2) ⊡ (a0 ⊠ b5) ⊞ 1 ⊡ (a1 ⊠ b5) ⊞ 1 ⊡ (a3 ⊠ b7) ⊞ 2 ⊡ (a5 ⊠ b0) ⊞ (-1) ⊡ (a5 ⊠ b1) ⊞ (-1) ⊡ (a7 ⊠ b3)
  let r6 : R := 1 ⊡ (a0 ⊠ b6) ⊞ (-2) ⊡ (a1 ⊠ b6) ⊞ (-1) ⊡ (a2 ⊠ b7) ⊞ (-1) ⊡ (a6 ⊠ b0) ⊞ 2 ⊡ (a6 ⊠ b1) ⊞ 1 ⊡ (a7 ⊠ b2)
  let r7 : R := (-1) ⊡ (a0 ⊠ b7) ⊞ (-1) ⊡ (a1 ⊠ b7) ⊞ (-1) ⊡ (a5 ⊠ b6) ⊞ 1 ⊡ (a6 ⊠ b5) ⊞ 1 ⊡ (a7 ⊠ b0) ⊞ 1 ⊡ (a7 ⊠ b1)
  ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩

def fastMul {R : Type u} [NCRing R] (p : InA R) (q : InB R) : OutC R :=
  let a0 := p.a0; let a1 := p.a1; let a2 := p.a2; let a3 := p.a3; let a4 := p.a4; let a5 := p.a5; let a6 := p.a6; let a7 := p.a7
  let b0 := q.b0; let b1 := q.b1; let b2 := q.b2; let b3 := q.b3; let b4 := q.b4; let b5 := q.b5; let b6 := q.b6; let b7 := q.b7
  let m0 : R := (1 ⊡ a2 ⊞ (-1) ⊡ a4) ⊠ ((-1) ⊡ b3 ⊞ 1 ⊡ b5)
  let m1 : R := ((-82) ⊡ a0 ⊞ 68 ⊡ a1 ⊞ 100 ⊡ a2 ⊞ (-36) ⊡ a3 ⊞ (-72) ⊡ a4 ⊞ (-16) ⊡ a5 ⊞ 25 ⊡ a6 ⊞ (-8) ⊡ a7) ⊠ (82 ⊡ b0 ⊞ (-68) ⊡ b1 ⊞ (-36) ⊡ b4 ⊞ 48 ⊡ b5 ⊞ (-25) ⊡ b6 ⊞ 8 ⊡ b7)
  let m2 : R := ((-2) ⊡ a0 ⊞ 4 ⊡ a1 ⊞ 4 ⊡ a4 ⊞ 3 ⊡ a6) ⊠ (2 ⊡ b0 ⊞ (-4) ⊡ b1 ⊞ (-4) ⊡ b2 ⊞ 4 ⊡ b3 ⊞ 8 ⊡ b4 ⊞ (-3) ⊡ b6)
  let m3 : R := (12 ⊡ a0 ⊞ (-12) ⊡ a1 ⊞ (-8) ⊡ a4 ⊞ 6 ⊡ a5 ⊞ (-4) ⊡ a6 ⊞ 1 ⊡ a7) ⊠ ((-12) ⊡ b0 ⊞ 12 ⊡ b1 ⊞ 16 ⊡ b2 ⊞ (-8) ⊡ b3 ⊞ (-16) ⊡ b4 ⊞ (-2) ⊡ b5 ⊞ 4 ⊡ b6 ⊞ (-1) ⊡ b7)
  let m4 : R := (10 ⊡ a0 ⊞ (-8) ⊡ a1 ⊞ 4 ⊡ a3 ⊞ (-4) ⊡ a4 ⊞ 2 ⊡ a5 ⊞ (-3) ⊡ a6 ⊞ 1 ⊡ a7) ⊠ ((-10) ⊡ b0 ⊞ 8 ⊡ b1 ⊞ 12 ⊡ b2 ⊞ (-8) ⊡ b4 ⊞ (-6) ⊡ b5 ⊞ 3 ⊡ b6 ⊞ (-1) ⊡ b7)
  let m5 : R := ((-4) ⊡ a0 ⊞ (-4) ⊡ a1 ⊞ 8 ⊡ a3 ⊞ 16 ⊡ a4 ⊞ (-2) ⊡ a5 ⊞ (-7) ⊡ a7) ⊠ (4 ⊡ b0 ⊞ 4 ⊡ b1 ⊞ 8 ⊡ b4 ⊞ 6 ⊡ b5 ⊞ 7 ⊡ b7)
  let m6 : R := ((-60) ⊡ a0 ⊞ 75 ⊡ a1 ⊞ 30 ⊡ a2 ⊞ (-38) ⊡ a3 ⊞ (-13) ⊡ a5 ⊞ 53 ⊡ a6 ⊞ (-19) ⊡ a7) ⊠ ((-60) ⊡ b0 ⊞ 75 ⊡ b1 ⊞ 60 ⊡ b2 ⊞ (-22) ⊡ b3 ⊞ (-60) ⊡ b4 ⊞ (-17) ⊡ b5 ⊞ 53 ⊡ b6 ⊞ (-19) ⊡ b7)
  let m7 : R := (6 ⊡ a0 ⊞ 4 ⊡ a4 ⊞ 6 ⊡ a5 ⊞ (-1) ⊡ a6 ⊞ 1 ⊡ a7) ⊠ ((-6) ⊡ b0 ⊞ 4 ⊡ b2 ⊞ 4 ⊡ b3 ⊞ 8 ⊡ b4 ⊞ (-2) ⊡ b5 ⊞ 1 ⊡ b6 ⊞ (-1) ⊡ b7)
  let m8 : R := ((-136432) ⊡ a0 ⊞ 170540 ⊡ a1 ⊞ 81000 ⊡ a2 ⊞ (-66880) ⊡ a3 ⊞ (-25568) ⊡ a4 ⊞ (-34442) ⊡ a5 ⊞ 89802 ⊡ a6 ⊞ (-27847) ⊡ a7) ⊠ ((-136432) ⊡ b0 ⊞ 170540 ⊡ b1 ⊞ 123648 ⊡ b2 ⊞ (-69552) ⊡ b3 ⊞ (-110864) ⊡ b4 ⊞ (-33774) ⊡ b5 ⊞ 89802 ⊡ b6 ⊞ (-27847) ⊡ b7)
  let m9 : R := (8 ⊡ a0 ⊞ (-4) ⊡ a1 ⊞ (-8) ⊡ a2 ⊞ 6 ⊡ a5 ⊞ (-2) ⊡ a6 ⊞ 1 ⊡ a7) ⊠ (8 ⊡ b0 ⊞ (-4) ⊡ b1 ⊞ 2 ⊡ b5 ⊞ (-2) ⊡ b6 ⊞ 1 ⊡ b7)
  let m10 : R := ((-12) ⊡ a0 ⊞ 12 ⊡ a1 ⊞ (-8) ⊡ a3 ⊞ 8 ⊡ a4 ⊞ (-2) ⊡ a5 ⊞ 12 ⊡ a6 ⊞ (-7) ⊡ a7) ⊠ (12 ⊡ b0 ⊞ (-12) ⊡ b1 ⊞ (-16) ⊡ b2 ⊞ 16 ⊡ b4 ⊞ 6 ⊡ b5 ⊞ (-12) ⊡ b6 ⊞ 7 ⊡ b7)
  let m11 : R := (1 ⊡ a7) ⊠ (1 ⊡ b0 ⊞ 1 ⊡ b1 ⊞ (-1) ⊡ b3 ⊞ (-1) ⊡ b4 ⊞ 1 ⊡ b5 ⊞ 1 ⊡ b7)
  let m12 : R := (58 ⊡ a0 ⊞ (-104) ⊡ a1 ⊞ (-108) ⊡ a2 ⊞ 100 ⊡ a3 ⊞ 200 ⊡ a4 ⊞ 2 ⊡ a5 ⊞ (-27) ⊡ a6 ⊞ 1 ⊡ a7) ⊠ ((-58) ⊡ b0 ⊞ 104 ⊡ b1 ⊞ 100 ⊡ b4 ⊞ (-6) ⊡ b5 ⊞ 27 ⊡ b6 ⊞ (-1) ⊡ b7)
  let m13 : R := (14 ⊡ a0 ⊞ (-4) ⊡ a1 ⊞ (-4) ⊡ a3 ⊞ 4 ⊡ a4 ⊞ 4 ⊡ a5 ⊞ (-9) ⊡ a6 ⊞ 14 ⊡ a7) ⊠ (14 ⊡ b0 ⊞ (-4) ⊡ b1 ⊞ (-12) ⊡ b2 ⊞ (-8) ⊡ b4 ⊞ 12 ⊡ b5 ⊞ (-9) ⊡ b6 ⊞ 14 ⊡ b7)
  let m14 : R := ((-60) ⊡ a0 ⊞ 75 ⊡ a1 ⊞ 60 ⊡ a2 ⊞ (-22) ⊡ a3 ⊞ (-60) ⊡ a4 ⊞ (-17) ⊡ a5 ⊞ 53 ⊡ a6 ⊞ (-19) ⊡ a7) ⊠ ((-60) ⊡ b0 ⊞ 75 ⊡ b1 ⊞ 30 ⊡ b2 ⊞ (-38) ⊡ b3 ⊞ (-13) ⊡ b5 ⊞ 53 ⊡ b6 ⊞ (-19) ⊡ b7)
  let m15 : R := ((-60) ⊡ a0 ⊞ 75 ⊡ a1 ⊞ 30 ⊡ a2 ⊞ (-22) ⊡ a3 ⊞ (-17) ⊡ a5 ⊞ 37 ⊡ a6 ⊞ (-11) ⊡ a7) ⊠ ((-60) ⊡ b0 ⊞ 75 ⊡ b1 ⊞ 60 ⊡ b2 ⊞ (-38) ⊡ b3 ⊞ (-60) ⊡ b4 ⊞ (-13) ⊡ b5 ⊞ 37 ⊡ b6 ⊞ (-11) ⊡ b7)
  let m16 : R := (1 ⊡ a5) ⊠ (1 ⊡ b2)
  let m17 : R := ((-1) ⊡ a0 ⊞ 2 ⊡ a1 ⊞ 1 ⊡ a2 ⊞ (-1) ⊡ a3 ⊞ (-1) ⊡ a4 ⊞ 1 ⊡ a6) ⊠ (1 ⊡ b6)
  let m18 : R := ((-60) ⊡ a0 ⊞ 75 ⊡ a1 ⊞ 60 ⊡ a2 ⊞ (-38) ⊡ a3 ⊞ (-60) ⊡ a4 ⊞ (-13) ⊡ a5 ⊞ 37 ⊡ a6 ⊞ (-11) ⊡ a7) ⊠ ((-60) ⊡ b0 ⊞ 75 ⊡ b1 ⊞ 30 ⊡ b2 ⊞ (-22) ⊡ b3 ⊞ (-17) ⊡ b5 ⊞ 37 ⊡ b6 ⊞ (-11) ⊡ b7)
  let c0 : R := 1339334680320 ⊡ m1 ⊞ 61288513027560 ⊡ m3 ⊞ (-81718017370080) ⊡ m4 ⊞ 20429504342520 ⊡ m5 ⊞ 7824065492880 ⊡ m6 ⊞ 49030810422048 ⊡ m7 ⊞ (-6514628) ⊡ m8 ⊞ 91932769541340 ⊡ m9 ⊞ 36773107816536 ⊡ m10 ⊞ 61120431840 ⊡ m12 ⊞ 10895735649344 ⊡ m13 ⊞ (-2175923539440) ⊡ m14 ⊞ 21631239892080 ⊡ m15 ⊞ (-5883697250645760) ⊡ m16 ⊞ 8969050686960 ⊡ m18
  let c1 : R := (-753375757680) ⊡ m1 ⊞ (-367731078165360) ⊡ m2 ⊞ (-61288513027560) ⊡ m3 ⊞ 40859008685040 ⊡ m4 ⊞ 20429504342520 ⊡ m5 ⊞ (-15648130985760) ⊡ m6 ⊞ 24515405211024 ⊡ m7 ⊞ 13029256 ⊡ m8 ⊞ (-36773107816536) ⊡ m10 ⊞ (-764005398000) ⊡ m12 ⊞ 2723933912336 ⊡ m13 ⊞ 4351847078880 ⊡ m14 ⊞ (-43262479784160) ⊡ m15 ⊞ (-17938101373920) ⊡ m18
  let c2 : R := 669667340160 ⊡ m1 ⊞ 91932769541340 ⊡ m3 ⊞ (-40859008685040) ⊡ m4 ⊞ 10214752171260 ⊡ m5 ⊞ 6780856760496 ⊡ m6 ⊞ 73546215633072 ⊡ m7 ⊞ (-6578422) ⊡ m8 ⊞ 137899154312010 ⊡ m9 ⊞ 18386553908268 ⊡ m10 ⊞ 30560215920 ⊡ m12 ⊞ 5447867824672 ⊡ m13 ⊞ (-2466046678032) ⊡ m14 ⊞ 24515405211024 ⊡ m15 ⊞ (-5883697250645760) ⊡ m16 ⊞ 7773177262032 ⊡ m18
  let c3 : R := 5883697250645760 ⊡ m0 ⊞ (-3139065657000) ⊡ m1 ⊞ (-183865539082680) ⊡ m2 ⊞ (-183865539082680) ⊡ m3 ⊞ 183865539082680 ⊡ m4 ⊞ (-19299361549104) ⊡ m6 ⊞ (-36773107816536) ⊡ m7 ⊞ 21935586 ⊡ m8 ⊞ (-137899154312010) ⊡ m9 ⊞ (-36773107816536) ⊡ m10 ⊞ (-1237688744760) ⊡ m12 ⊞ (-4085900868504) ⊡ m13 ⊞ 5367278063952 ⊡ m14 ⊞ (-76430380952016) ⊡ m15 ⊞ 5883697250645760 ⊡ m16 ⊞ (-31690645760592) ⊡ m18
  let c4 : R := (-5883697250645760) ⊡ m0 ⊞ 2343835690560 ⊡ m1 ⊞ 107254897798230 ⊡ m3 ⊞ (-143006530397640) ⊡ m4 ⊞ 5107376085630 ⊡ m5 ⊞ 5737648028112 ⊡ m6 ⊞ 85803918238584 ⊡ m7 ⊞ (-7710479) ⊡ m8 ⊞ 160882346697345 ⊡ m9 ⊞ 9193276954134 ⊡ m10 ⊞ 106960755720 ⊡ m12 ⊞ 2723933912336 ⊡ m13 ⊞ (-1595677262256) ⊡ m14 ⊞ 27399570529968 ⊡ m15 ⊞ (-5883697250645760) ⊡ m16 ⊞ 11360797536816 ⊡ m18
  let c5 : R := (-735462156330720) ⊡ m2 ⊞ (-245154052110240) ⊡ m3 ⊞ 245154052110240 ⊡ m4 ⊞ (-31296261971520) ⊡ m6 ⊞ (-49030810422048) ⊡ m7 ⊞ 23616768 ⊡ m8 ⊞ (-147092431266144) ⊡ m10 ⊞ (-16343603474016) ⊡ m13 ⊞ 4351847078880 ⊡ m14 ⊞ (-86524959568320) ⊡ m15 ⊞ 5883697250645760 ⊡ m16 ⊞ (-17938101373920) ⊡ m18
  let c6 : R := 1506751515360 ⊡ m1 ⊞ (-81718017370080) ⊡ m4 ⊞ (-40859008685040) ⊡ m5 ⊞ 19820965915296 ⊡ m6 ⊞ (-12774080) ⊡ m8 ⊞ 73546215633072 ⊡ m10 ⊞ 1528010796000 ⊡ m12 ⊞ (-5447867824672) ⊡ m13 ⊞ (-3191354524512) ⊡ m14 ⊞ 31725818508384 ⊡ m15 ⊞ (-5883697250645760) ⊡ m17 ⊞ 22721595073632 ⊡ m18
  let c7 : R := (-1506751515360) ⊡ m1 ⊞ 1470924312661440 ⊡ m2 ⊞ 245154052110240 ⊡ m3 ⊞ (-163436034740160) ⊡ m4 ⊞ 40859008685040 ⊡ m5 ⊞ 31296261971520 ⊡ m6 ⊞ (-98061620844096) ⊡ m7 ⊞ (-21175024) ⊡ m8 ⊞ 147092431266144 ⊡ m10 ⊞ 5883697250645760 ⊡ m11 ⊞ (-1528010796000) ⊡ m12 ⊞ (-10895735649344) ⊡ m13 ⊞ 86524959568320 ⊡ m15
  ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩

def vecA {R : Type u} (p : InA R) : List R := [p.a0, p.a1, p.a2, p.a3, p.a4, p.a5, p.a6, p.a7]
def vecB {R : Type u} (q : InB R) : List R := [q.b0, q.b1, q.b2, q.b3, q.b4, q.b5, q.b6, q.b7]
private def u_r0 : List (Nat × Int) := [(2, 1), (4, -1)]
private def v_r0 : List (Nat × Int) := [(3, -1), (5, 1)]
private def u_r1 : List (Nat × Int) := [(0, -82), (1, 68), (2, 100), (3, -36), (4, -72), (5, -16), (6, 25), (7, -8)]
private def v_r1 : List (Nat × Int) := [(0, 82), (1, -68), (4, -36), (5, 48), (6, -25), (7, 8)]
private def u_r2 : List (Nat × Int) := [(0, -2), (1, 4), (4, 4), (6, 3)]
private def v_r2 : List (Nat × Int) := [(0, 2), (1, -4), (2, -4), (3, 4), (4, 8), (6, -3)]
private def u_r3 : List (Nat × Int) := [(0, 12), (1, -12), (4, -8), (5, 6), (6, -4), (7, 1)]
private def v_r3 : List (Nat × Int) := [(0, -12), (1, 12), (2, 16), (3, -8), (4, -16), (5, -2), (6, 4), (7, -1)]
private def u_r4 : List (Nat × Int) := [(0, 10), (1, -8), (3, 4), (4, -4), (5, 2), (6, -3), (7, 1)]
private def v_r4 : List (Nat × Int) := [(0, -10), (1, 8), (2, 12), (4, -8), (5, -6), (6, 3), (7, -1)]
private def u_r5 : List (Nat × Int) := [(0, -4), (1, -4), (3, 8), (4, 16), (5, -2), (7, -7)]
private def v_r5 : List (Nat × Int) := [(0, 4), (1, 4), (4, 8), (5, 6), (7, 7)]
private def u_r6 : List (Nat × Int) := [(0, -60), (1, 75), (2, 30), (3, -38), (5, -13), (6, 53), (7, -19)]
private def v_r6 : List (Nat × Int) := [(0, -60), (1, 75), (2, 60), (3, -22), (4, -60), (5, -17), (6, 53), (7, -19)]
private def u_r7 : List (Nat × Int) := [(0, 6), (4, 4), (5, 6), (6, -1), (7, 1)]
private def v_r7 : List (Nat × Int) := [(0, -6), (2, 4), (3, 4), (4, 8), (5, -2), (6, 1), (7, -1)]
private def u_r8 : List (Nat × Int) := [(0, -136432), (1, 170540), (2, 81000), (3, -66880), (4, -25568), (5, -34442), (6, 89802), (7, -27847)]
private def v_r8 : List (Nat × Int) := [(0, -136432), (1, 170540), (2, 123648), (3, -69552), (4, -110864), (5, -33774), (6, 89802), (7, -27847)]
private def u_r9 : List (Nat × Int) := [(0, 8), (1, -4), (2, -8), (5, 6), (6, -2), (7, 1)]
private def v_r9 : List (Nat × Int) := [(0, 8), (1, -4), (5, 2), (6, -2), (7, 1)]
private def u_r10 : List (Nat × Int) := [(0, -12), (1, 12), (3, -8), (4, 8), (5, -2), (6, 12), (7, -7)]
private def v_r10 : List (Nat × Int) := [(0, 12), (1, -12), (2, -16), (4, 16), (5, 6), (6, -12), (7, 7)]
private def u_r11 : List (Nat × Int) := [(7, 1)]
private def v_r11 : List (Nat × Int) := [(0, 1), (1, 1), (3, -1), (4, -1), (5, 1), (7, 1)]
private def u_r12 : List (Nat × Int) := [(0, 58), (1, -104), (2, -108), (3, 100), (4, 200), (5, 2), (6, -27), (7, 1)]
private def v_r12 : List (Nat × Int) := [(0, -58), (1, 104), (4, 100), (5, -6), (6, 27), (7, -1)]
private def u_r13 : List (Nat × Int) := [(0, 14), (1, -4), (3, -4), (4, 4), (5, 4), (6, -9), (7, 14)]
private def v_r13 : List (Nat × Int) := [(0, 14), (1, -4), (2, -12), (4, -8), (5, 12), (6, -9), (7, 14)]
private def u_r14 : List (Nat × Int) := [(0, -60), (1, 75), (2, 60), (3, -22), (4, -60), (5, -17), (6, 53), (7, -19)]
private def v_r14 : List (Nat × Int) := [(0, -60), (1, 75), (2, 30), (3, -38), (5, -13), (6, 53), (7, -19)]
private def u_r15 : List (Nat × Int) := [(0, -60), (1, 75), (2, 30), (3, -22), (5, -17), (6, 37), (7, -11)]
private def v_r15 : List (Nat × Int) := [(0, -60), (1, 75), (2, 60), (3, -38), (4, -60), (5, -13), (6, 37), (7, -11)]
private def u_r16 : List (Nat × Int) := [(5, 1)]
private def v_r16 : List (Nat × Int) := [(2, 1)]
private def u_r17 : List (Nat × Int) := [(0, -1), (1, 2), (2, 1), (3, -1), (4, -1), (6, 1)]
private def v_r17 : List (Nat × Int) := [(6, 1)]
private def u_r18 : List (Nat × Int) := [(0, -60), (1, 75), (2, 60), (3, -38), (4, -60), (5, -13), (6, 37), (7, -11)]
private def v_r18 : List (Nat × Int) := [(0, -60), (1, 75), (2, 30), (3, -22), (5, -17), (6, 37), (7, -11)]
def U_trie : BTrie (List (Nat × Int)) := (.node u_r0 (.node u_r1 (.node u_r3 (.node u_r7 (.node u_r15 .empty .empty) .empty) (.node u_r11 .empty .empty)) (.node u_r5 (.node u_r9 (.node u_r17 .empty .empty) .empty) (.node u_r13 .empty .empty))) (.node u_r2 (.node u_r4 (.node u_r8 (.node u_r16 .empty .empty) .empty) (.node u_r12 .empty .empty)) (.node u_r6 (.node u_r10 (.node u_r18 .empty .empty) .empty) (.node u_r14 .empty .empty))))
def V_trie : BTrie (List (Nat × Int)) := (.node v_r0 (.node v_r1 (.node v_r3 (.node v_r7 (.node v_r15 .empty .empty) .empty) (.node v_r11 .empty .empty)) (.node v_r5 (.node v_r9 (.node v_r17 .empty .empty) .empty) (.node v_r13 .empty .empty))) (.node v_r2 (.node v_r4 (.node v_r8 (.node v_r16 .empty .empty) .empty) (.node v_r12 .empty .empty)) (.node v_r6 (.node v_r10 (.node v_r18 .empty .empty) .empty) (.node v_r14 .empty .empty))))
private def w_k0 : List (BIdx × Int) := [((.o .z), 1339334680320), ((.o (.o .z)), 61288513027560), ((.e (.o .z)), -81718017370080), ((.o (.e .z)), 20429504342520), ((.e (.e .z)), 7824065492880), ((.o (.o (.o .z))), 49030810422048), ((.e (.o (.o .z))), -6514628), ((.o (.e (.o .z))), 91932769541340), ((.e (.e (.o .z))), 36773107816536), ((.e (.o (.e .z))), 61120431840), ((.o (.e (.e .z))), 10895735649344), ((.e (.e (.e .z))), -2175923539440), ((.o (.o (.o (.o .z)))), 21631239892080), ((.e (.o (.o (.o .z)))), -5883697250645760), ((.e (.e (.o (.o .z)))), 8969050686960)]
private def t_k0 : List TermNat2 := [((2, 5), 1), ((4, 7), 1), ((5, 2), -1), ((7, 4), -1)]
private def w_k1 : List (BIdx × Int) := [((.o .z), -753375757680), ((.e .z), -367731078165360), ((.o (.o .z)), -61288513027560), ((.e (.o .z)), 40859008685040), ((.o (.e .z)), 20429504342520), ((.e (.e .z)), -15648130985760), ((.o (.o (.o .z))), 24515405211024), ((.e (.o (.o .z))), 13029256), ((.e (.e (.o .z))), -36773107816536), ((.e (.o (.e .z))), -764005398000), ((.o (.e (.e .z))), 2723933912336), ((.e (.e (.e .z))), 4351847078880), ((.o (.o (.o (.o .z)))), -43262479784160), ((.e (.e (.o (.o .z)))), -17938101373920)]
private def t_k1 : List TermNat2 := [((3, 6), 1), ((4, 7), 1), ((6, 3), -1), ((7, 4), -1)]
private def w_k2 : List (BIdx × Int) := [((.o .z), 669667340160), ((.o (.o .z)), 91932769541340), ((.e (.o .z)), -40859008685040), ((.o (.e .z)), 10214752171260), ((.e (.e .z)), 6780856760496), ((.o (.o (.o .z))), 73546215633072), ((.e (.o (.o .z))), -6578422), ((.o (.e (.o .z))), 137899154312010), ((.e (.e (.o .z))), 18386553908268), ((.e (.o (.e .z))), 30560215920), ((.o (.e (.e .z))), 5447867824672), ((.e (.e (.e .z))), -2466046678032), ((.o (.o (.o (.o .z)))), 24515405211024), ((.e (.o (.o (.o .z)))), -5883697250645760), ((.e (.e (.o (.o .z)))), 7773177262032)]
private def t_k2 : List TermNat2 := [((0, 2), 2), ((1, 2), -1), ((2, 0), -2), ((2, 1), 1), ((4, 6), 1), ((6, 4), -1)]
private def w_k3 : List (BIdx × Int) := [(.z, 5883697250645760), ((.o .z), -3139065657000), ((.e .z), -183865539082680), ((.o (.o .z)), -183865539082680), ((.e (.o .z)), 183865539082680), ((.e (.e .z)), -19299361549104), ((.o (.o (.o .z))), -36773107816536), ((.e (.o (.o .z))), 21935586), ((.o (.e (.o .z))), -137899154312010), ((.e (.e (.o .z))), -36773107816536), ((.e (.o (.e .z))), -1237688744760), ((.o (.e (.e .z))), -4085900868504), ((.e (.e (.e .z))), 5367278063952), ((.o (.o (.o (.o .z)))), -76430380952016), ((.e (.o (.o (.o .z)))), 5883697250645760), ((.e (.e (.o (.o .z)))), -31690645760592)]
private def t_k3 : List TermNat2 := [((0, 3), -1), ((1, 3), 2), ((3, 0), 1), ((3, 1), -2), ((4, 5), -1), ((5, 4), 1)]
private def w_k4 : List (BIdx × Int) := [(.z, -5883697250645760), ((.o .z), 2343835690560), ((.o (.o .z)), 107254897798230), ((.e (.o .z)), -143006530397640), ((.o (.e .z)), 5107376085630), ((.e (.e .z)), 5737648028112), ((.o (.o (.o .z))), 85803918238584), ((.e (.o (.o .z))), -7710479), ((.o (.e (.o .z))), 160882346697345), ((.e (.e (.o .z))), 9193276954134), ((.e (.o (.e .z))), 106960755720), ((.o (.e (.e .z))), 2723933912336), ((.e (.e (.e .z))), -1595677262256), ((.o (.o (.o (.o .z)))), 27399570529968), ((.e (.o (.o (.o .z)))), -5883697250645760), ((.e (.e (.o (.o .z)))), 11360797536816)]
private def t_k4 : List TermNat2 := [((0, 4), 1), ((1, 4), 1), ((2, 3), 1), ((3, 2), -1), ((4, 0), -1), ((4, 1), -1)]
private def w_k5 : List (BIdx × Int) := [((.e .z), -735462156330720), ((.o (.o .z)), -245154052110240), ((.e (.o .z)), 245154052110240), ((.e (.e .z)), -31296261971520), ((.o (.o (.o .z))), -49030810422048), ((.e (.o (.o .z))), 23616768), ((.e (.e (.o .z))), -147092431266144), ((.o (.e (.e .z))), -16343603474016), ((.e (.e (.e .z))), 4351847078880), ((.o (.o (.o (.o .z)))), -86524959568320), ((.e (.o (.o (.o .z)))), 5883697250645760), ((.e (.e (.o (.o .z)))), -17938101373920)]
private def t_k5 : List TermNat2 := [((0, 5), -2), ((1, 5), 1), ((3, 7), 1), ((5, 0), 2), ((5, 1), -1), ((7, 3), -1)]
private def w_k6 : List (BIdx × Int) := [((.o .z), 1506751515360), ((.e (.o .z)), -81718017370080), ((.o (.e .z)), -40859008685040), ((.e (.e .z)), 19820965915296), ((.e (.o (.o .z))), -12774080), ((.e (.e (.o .z))), 73546215633072), ((.e (.o (.e .z))), 1528010796000), ((.o (.e (.e .z))), -5447867824672), ((.e (.e (.e .z))), -3191354524512), ((.o (.o (.o (.o .z)))), 31725818508384), ((.o (.e (.o (.o .z)))), -5883697250645760), ((.e (.e (.o (.o .z)))), 22721595073632)]
private def t_k6 : List TermNat2 := [((0, 6), 1), ((1, 6), -2), ((2, 7), -1), ((6, 0), -1), ((6, 1), 2), ((7, 2), 1)]
private def w_k7 : List (BIdx × Int) := [((.o .z), -1506751515360), ((.e .z), 1470924312661440), ((.o (.o .z)), 245154052110240), ((.e (.o .z)), -163436034740160), ((.o (.e .z)), 40859008685040), ((.e (.e .z)), 31296261971520), ((.o (.o (.o .z))), -98061620844096), ((.e (.o (.o .z))), -21175024), ((.e (.e (.o .z))), 147092431266144), ((.o (.o (.e .z))), 5883697250645760), ((.e (.o (.e .z))), -1528010796000), ((.o (.e (.e .z))), -10895735649344), ((.o (.o (.o (.o .z)))), 86524959568320)]
private def t_k7 : List TermNat2 := [((0, 7), -1), ((1, 7), -1), ((5, 6), -1), ((6, 5), 1), ((7, 0), 1), ((7, 1), 1)]
def W_batch : List (List (BIdx × Int)) := [w_k0, w_k1, w_k2, w_k3, w_k4, w_k5, w_k6, w_k7]
def T_batch : List (List TermNat2) := [t_k0, t_k1, t_k2, t_k3, t_k4, t_k5, t_k6, t_k7]

private theorem cert_k0 : accumSparseMat U_trie V_trie 8 8 w_k0 = termsToMat 2941848625322880 8 8 t_k0 := rfl
private theorem cert_k1 : accumSparseMat U_trie V_trie 8 8 w_k1 = termsToMat 2941848625322880 8 8 t_k1 := rfl
private theorem cert_k2 : accumSparseMat U_trie V_trie 8 8 w_k2 = termsToMat 2941848625322880 8 8 t_k2 := rfl
private theorem cert_k3 : accumSparseMat U_trie V_trie 8 8 w_k3 = termsToMat 2941848625322880 8 8 t_k3 := rfl
private theorem cert_k4 : accumSparseMat U_trie V_trie 8 8 w_k4 = termsToMat 2941848625322880 8 8 t_k4 := rfl
private theorem cert_k5 : accumSparseMat U_trie V_trie 8 8 w_k5 = termsToMat 2941848625322880 8 8 t_k5 := rfl
private theorem cert_k6 : accumSparseMat U_trie V_trie 8 8 w_k6 = termsToMat 2941848625322880 8 8 t_k6 := rfl
private theorem cert_k7 : accumSparseMat U_trie V_trie 8 8 w_k7 = termsToMat 2941848625322880 8 8 t_k7 := rfl

private theorem cert_all : accumBatch U_trie V_trie 8 8 W_batch = termsBatch 2941848625322880 8 8 T_batch :=
  congr (congrArg List.cons cert_k0) (congr (congrArg List.cons cert_k1) (congr (congrArg List.cons cert_k2) (congr (congrArg List.cons cert_k3) (congr (congrArg List.cons cert_k4) (congr (congrArg List.cons cert_k5) (congr (congrArg List.cons cert_k6) (congr (congrArg List.cons cert_k7) (rfl))))))))

def outToList {R : Type u} : OutC R → List R | ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ => [c0, c1, c2, c3, c4, c5, c6, c7]
theorem OutC_of_list {R : Type u} (x y : OutC R) (h : outToList x = outToList y) : x = y := by
  cases x; cases y; simp only [outToList, List.cons.injEq, and_true, OutC.mk.injEq] at h ⊢; exact h

theorem Sl3QR19_exact_ncring {R : Type u} [NCRing R] (p : InA R) (q : InB R) : fastMul p q = scaleOut 2941848625322880 (refMul p q) :=
  OutC_of_list (fastMul p q) (scaleOut 2941848625322880 (refMul p q)) (batch_cert_scaled (vecA p) (vecB q) U_trie V_trie 2941848625322880 8 8 W_batch T_batch cert_all)

#print axioms Sl3QR19_exact_ncring
end RankRing.Sl3QR19
