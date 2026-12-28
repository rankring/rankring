/-!
# Zero-Mathlib Standalone 18-Multiplication Certificate: Exact Rational 7D Octonionic Cross Product phi_7 in 18 Multiplications
Dims: (7, 7, 7), Rank: 18, Scale: 367130400.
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

namespace RankRing.Phi7QR18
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
structure InB (R : Type u) where
  b0 : R
  b1 : R
  b2 : R
  b3 : R
  b4 : R
  b5 : R
  b6 : R
structure OutC (R : Type u) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R
  c6 : R

def scaleOut {R : Type u} [NCRing R] (s : Int) (o : OutC R) : OutC R :=
  ⟨s ⊡ o.c0, s ⊡ o.c1, s ⊡ o.c2, s ⊡ o.c3, s ⊡ o.c4, s ⊡ o.c5, s ⊡ o.c6⟩

def refMul {R : Type u} [NCRing R] (p : InA R) (q : InB R) : OutC R :=
  let a0 := p.a0; let a1 := p.a1; let a2 := p.a2; let a3 := p.a3; let a4 := p.a4; let a5 := p.a5; let a6 := p.a6
  let b0 := q.b0; let b1 := q.b1; let b2 := q.b2; let b3 := q.b3; let b4 := q.b4; let b5 := q.b5; let b6 := q.b6
  let r0 : R := 1 ⊡ (a1 ⊠ b2) ⊞ (-1) ⊡ (a2 ⊠ b1) ⊞ 1 ⊡ (a3 ⊠ b4) ⊞ (-1) ⊡ (a4 ⊠ b3) ⊞ (-1) ⊡ (a5 ⊠ b6) ⊞ 1 ⊡ (a6 ⊠ b5)
  let r1 : R := (-1) ⊡ (a0 ⊠ b2) ⊞ 1 ⊡ (a2 ⊠ b0) ⊞ 1 ⊡ (a3 ⊠ b5) ⊞ 1 ⊡ (a4 ⊠ b6) ⊞ (-1) ⊡ (a5 ⊠ b3) ⊞ (-1) ⊡ (a6 ⊠ b4)
  let r2 : R := 1 ⊡ (a0 ⊠ b1) ⊞ (-1) ⊡ (a1 ⊠ b0) ⊞ 1 ⊡ (a3 ⊠ b6) ⊞ (-1) ⊡ (a4 ⊠ b5) ⊞ 1 ⊡ (a5 ⊠ b4) ⊞ (-1) ⊡ (a6 ⊠ b3)
  let r3 : R := (-1) ⊡ (a0 ⊠ b4) ⊞ (-1) ⊡ (a1 ⊠ b5) ⊞ (-1) ⊡ (a2 ⊠ b6) ⊞ 1 ⊡ (a4 ⊠ b0) ⊞ 1 ⊡ (a5 ⊠ b1) ⊞ 1 ⊡ (a6 ⊠ b2)
  let r4 : R := 1 ⊡ (a0 ⊠ b3) ⊞ (-1) ⊡ (a1 ⊠ b6) ⊞ 1 ⊡ (a2 ⊠ b5) ⊞ (-1) ⊡ (a3 ⊠ b0) ⊞ (-1) ⊡ (a5 ⊠ b2) ⊞ 1 ⊡ (a6 ⊠ b1)
  let r5 : R := 1 ⊡ (a0 ⊠ b6) ⊞ 1 ⊡ (a1 ⊠ b3) ⊞ (-1) ⊡ (a2 ⊠ b4) ⊞ (-1) ⊡ (a3 ⊠ b1) ⊞ 1 ⊡ (a4 ⊠ b2) ⊞ (-1) ⊡ (a6 ⊠ b0)
  let r6 : R := (-1) ⊡ (a0 ⊠ b5) ⊞ 1 ⊡ (a1 ⊠ b4) ⊞ 1 ⊡ (a2 ⊠ b3) ⊞ (-1) ⊡ (a3 ⊠ b2) ⊞ (-1) ⊡ (a4 ⊠ b1) ⊞ 1 ⊡ (a5 ⊠ b0)
  ⟨r0, r1, r2, r3, r4, r5, r6⟩

def fastMul {R : Type u} [NCRing R] (p : InA R) (q : InB R) : OutC R :=
  let a0 := p.a0; let a1 := p.a1; let a2 := p.a2; let a3 := p.a3; let a4 := p.a4; let a5 := p.a5; let a6 := p.a6
  let b0 := q.b0; let b1 := q.b1; let b2 := q.b2; let b3 := q.b3; let b4 := q.b4; let b5 := q.b5; let b6 := q.b6
  let m0 : R := (3 ⊡ a5 ⊞ 1 ⊡ a6) ⊠ (2 ⊡ b1 ⊞ (-3) ⊡ b6)
  let m1 : R := (1 ⊡ a6) ⊠ (40 ⊡ b1 ⊞ (-120) ⊡ b2 ⊞ (-27) ⊡ b3 ⊞ (-9) ⊡ b4 ⊞ (-60) ⊡ b6)
  let m2 : R := ((-9) ⊡ a2 ⊞ 40 ⊡ a3) ⊠ (40 ⊡ b2 ⊞ 9 ⊡ b3 ⊞ 3 ⊡ b4 ⊞ (-6) ⊡ b5 ⊞ 18 ⊡ b6)
  let m3 : R := (40 ⊡ a2 ⊞ 9 ⊡ a3 ⊞ 3 ⊡ a4 ⊞ (-6) ⊡ a5 ⊞ 18 ⊡ a6) ⊠ ((-9) ⊡ b2 ⊞ 40 ⊡ b3)
  let m4 : R := (40 ⊡ a2 ⊞ 9 ⊡ a3 ⊞ 3 ⊡ a4) ⊠ ((-6) ⊡ b0 ⊞ (-9) ⊡ b2 ⊞ 40 ⊡ b3)
  let m5 : R := (40 ⊡ a0 ⊞ 9 ⊡ a5 ⊞ 3 ⊡ a6) ⊠ (1 ⊡ b6)
  let m6 : R := ((-120) ⊡ a1 ⊞ 1681 ⊡ a3 ⊞ 27 ⊡ a4) ⊠ (54 ⊡ b0 ⊞ 1681 ⊡ b2 ⊞ (-240) ⊡ b5 ⊞ 720 ⊡ b6)
  let m7 : R := (10 ⊡ a0 ⊞ (-5) ⊡ a1 ⊞ 40 ⊡ a2 ⊞ (-32) ⊡ a3 ⊞ (-4) ⊡ a4 ⊞ (-8) ⊡ a5 ⊞ 64 ⊡ a6) ⊠ (4 ⊡ b0 ⊞ (-8) ⊡ b1 ⊞ 40 ⊡ b2 ⊞ 50 ⊡ b3 ⊞ 10 ⊡ b4 ⊞ 5 ⊡ b5 ⊞ 25 ⊡ b6)
  let m8 : R := (40 ⊡ a0 ⊞ (-20) ⊡ a1 ⊞ (-4) ⊡ a2 ⊞ (-5) ⊡ a3 ⊞ 25 ⊡ a4 ⊞ 50 ⊡ a5 ⊞ 10 ⊡ a6) ⊠ (20 ⊡ b0 ⊞ (-40) ⊡ b1 ⊞ (-5) ⊡ b2 ⊞ 4 ⊡ b3 ⊞ (-32) ⊡ b4 ⊞ (-16) ⊡ b5 ⊞ 248 ⊡ b6)
  let m9 : R := (20 ⊡ a0 ⊞ 25 ⊡ a1 ⊞ (-200) ⊡ a2 ⊞ 160 ⊡ a3 ⊞ 20 ⊡ a4 ⊞ (-16) ⊡ a5 ⊞ 128 ⊡ a6) ⊠ (20 ⊡ b0 ⊞ 16 ⊡ b1 ⊞ (-80) ⊡ b2 ⊞ (-100) ⊡ b3 ⊞ (-20) ⊡ b4 ⊞ 25 ⊡ b5 ⊞ (-43) ⊡ b6)
  let m10 : R := (16 ⊡ a0 ⊞ 20 ⊡ a1 ⊞ 4 ⊡ a2 ⊞ 5 ⊡ a3 ⊞ (-25) ⊡ a4 ⊞ 20 ⊡ a5 ⊞ 4 ⊡ a6) ⊠ (50 ⊡ b0 ⊞ 40 ⊡ b1 ⊞ 5 ⊡ b2 ⊞ (-4) ⊡ b3 ⊞ 32 ⊡ b4 ⊞ (-40) ⊡ b5 ⊞ 200 ⊡ b6)
  let m11 : R := (4 ⊡ a0 ⊞ (-8) ⊡ a1 ⊞ 40 ⊡ a2 ⊞ 50 ⊡ a3 ⊞ 10 ⊡ a4 ⊞ 5 ⊡ a5 ⊞ (-25) ⊡ a6) ⊠ (10 ⊡ b0 ⊞ (-5) ⊡ b1 ⊞ 40 ⊡ b2 ⊞ (-32) ⊡ b3 ⊞ (-4) ⊡ b4 ⊞ (-8) ⊡ b5 ⊞ 14 ⊡ b6)
  let m12 : R := (20 ⊡ a0 ⊞ (-40) ⊡ a1 ⊞ (-5) ⊡ a2 ⊞ 4 ⊡ a3 ⊞ (-32) ⊡ a4 ⊞ (-16) ⊡ a5 ⊞ (-2) ⊡ a6) ⊠ (40 ⊡ b0 ⊞ (-20) ⊡ b1 ⊞ (-4) ⊡ b2 ⊞ (-5) ⊡ b3 ⊞ 25 ⊡ b4 ⊞ 50 ⊡ b5 ⊞ (-190) ⊡ b6)
  let m13 : R := (20 ⊡ a0 ⊞ 16 ⊡ a1 ⊞ (-80) ⊡ a2 ⊞ (-100) ⊡ a3 ⊞ (-20) ⊡ a4 ⊞ 25 ⊡ a5 ⊞ (-125) ⊡ a6) ⊠ (20 ⊡ b0 ⊞ 25 ⊡ b1 ⊞ (-200) ⊡ b2 ⊞ 160 ⊡ b3 ⊞ 20 ⊡ b4 ⊞ (-16) ⊡ b5 ⊞ (-77) ⊡ b6)
  let m14 : R := (50 ⊡ a0 ⊞ 40 ⊡ a1 ⊞ 5 ⊡ a2 ⊞ (-4) ⊡ a3 ⊞ 32 ⊡ a4 ⊞ (-40) ⊡ a5 ⊞ (-5) ⊡ a6) ⊠ (16 ⊡ b0 ⊞ 20 ⊡ b1 ⊞ 4 ⊡ b2 ⊞ 5 ⊡ b3 ⊞ (-25) ⊡ b4 ⊞ 20 ⊡ b5 ⊞ (-160) ⊡ b6)
  let m15 : R := (4 ⊡ a1 ⊞ (-5) ⊡ a4) ⊠ ((-5) ⊡ b0 ⊞ 4 ⊡ b5 ⊞ (-12) ⊡ b6)
  let m16 : R := (5 ⊡ a1 ⊞ 4 ⊡ a4) ⊠ (4 ⊡ b0 ⊞ 5 ⊡ b5 ⊞ (-15) ⊡ b6)
  let m17 : R := (9 ⊡ a1 ⊞ 40 ⊡ a4) ⊠ (40 ⊡ b0 ⊞ 9 ⊡ b5 ⊞ (-27) ⊡ b6)
  let c0 : R := 6118840 ⊡ m2 ⊞ (-3640) ⊡ m6 ⊞ 196800 ⊡ m7 ⊞ (-9840) ⊡ m8 ⊞ 49200 ⊡ m9 ⊞ (-24600) ⊡ m10 ⊞ 492000 ⊡ m11 ⊞ (-24600) ⊡ m12 ⊞ 19680 ⊡ m13 ⊞ (-9840) ⊡ m14 ⊞ (-65520) ⊡ m17
  let c1 : R := 3059420 ⊡ m3 ⊞ (-3059420) ⊡ m4 ⊞ (-246000) ⊡ m7 ⊞ 12300 ⊡ m8 ⊞ 24600 ⊡ m9 ⊞ (-12300) ⊡ m10 ⊞ (-393600) ⊡ m11 ⊞ 19680 ⊡ m12 ⊞ 39360 ⊡ m13 ⊞ (-19680) ⊡ m14 ⊞ 1048320 ⊡ m15 ⊞ 1638000 ⊡ m16 ⊞ (-32760) ⊡ m17
  let c2 : R := (-27534780) ⊡ m0 ⊞ 27534780 ⊡ m5 ⊞ (-49200) ⊡ m7 ⊞ (-98400) ⊡ m8 ⊞ 4920 ⊡ m9 ⊞ 98400 ⊡ m10 ⊞ (-49200) ⊡ m11 ⊞ (-98400) ⊡ m12 ⊞ 4920 ⊡ m13 ⊞ 98400 ⊡ m14 ⊞ 17472000 ⊡ m15 ⊞ (-17472000) ⊡ m16 ⊞ (-98280) ⊡ m17
  let c3 : R := 122376800 ⊡ m0 ⊞ (-6118840) ⊡ m1 ⊞ (-61500) ⊡ m7 ⊞ 78720 ⊡ m8 ⊞ 6150 ⊡ m9 ⊞ (-78720) ⊡ m10 ⊞ 39360 ⊡ m11 ⊞ (-123000) ⊡ m12 ⊞ (-3936) ⊡ m13 ⊞ 123000 ⊡ m14 ⊞ (-10754016) ⊡ m15 ⊞ (-26876850) ⊡ m16 ⊞ 436800 ⊡ m17
  let c4 : R := 18356520 ⊡ m1 ⊞ 307500 ⊡ m7 ⊞ 9840 ⊡ m8 ⊞ (-30750) ⊡ m9 ⊞ (-9840) ⊡ m10 ⊞ (-314880) ⊡ m11 ⊞ (-24600) ⊡ m12 ⊞ 31488 ⊡ m13 ⊞ 24600 ⊡ m14 ⊞ 1074528 ⊡ m15 ⊞ (-1678950) ⊡ m16
  let c5 : R := 1376739 ⊡ m4 ⊞ 18356520 ⊡ m5 ⊞ (-819) ⊡ m6 ⊞ (-157440) ⊡ m7 ⊞ (-12300) ⊡ m8 ⊞ (-39360) ⊡ m9 ⊞ (-30750) ⊡ m10 ⊞ 615000 ⊡ m11 ⊞ 19680 ⊡ m12 ⊞ 24600 ⊡ m13 ⊞ 7872 ⊡ m14 ⊞ (-2620800) ⊡ m15 ⊞ 2620800 ⊡ m16
  let c6 : R := 458913 ⊡ m4 ⊞ (-55069560) ⊡ m5 ⊞ (-273) ⊡ m6 ⊞ (-19680) ⊡ m7 ⊞ 61500 ⊡ m8 ⊞ (-4920) ⊡ m9 ⊞ 153750 ⊡ m10 ⊞ 123000 ⊡ m11 ⊞ (-157440) ⊡ m12 ⊞ 4920 ⊡ m13 ⊞ (-62976) ⊡ m14 ⊞ 6289920 ⊡ m15 ⊞ (-10319400) ⊡ m16
  ⟨c0, c1, c2, c3, c4, c5, c6⟩

def vecA {R : Type u} (p : InA R) : List R := [p.a0, p.a1, p.a2, p.a3, p.a4, p.a5, p.a6]
def vecB {R : Type u} (q : InB R) : List R := [q.b0, q.b1, q.b2, q.b3, q.b4, q.b5, q.b6]
private def u_r0 : List (Nat × Int) := [(5, 3), (6, 1)]
private def v_r0 : List (Nat × Int) := [(1, 2), (6, -3)]
private def u_r1 : List (Nat × Int) := [(6, 1)]
private def v_r1 : List (Nat × Int) := [(1, 40), (2, -120), (3, -27), (4, -9), (6, -60)]
private def u_r2 : List (Nat × Int) := [(2, -9), (3, 40)]
private def v_r2 : List (Nat × Int) := [(2, 40), (3, 9), (4, 3), (5, -6), (6, 18)]
private def u_r3 : List (Nat × Int) := [(2, 40), (3, 9), (4, 3), (5, -6), (6, 18)]
private def v_r3 : List (Nat × Int) := [(2, -9), (3, 40)]
private def u_r4 : List (Nat × Int) := [(2, 40), (3, 9), (4, 3)]
private def v_r4 : List (Nat × Int) := [(0, -6), (2, -9), (3, 40)]
private def u_r5 : List (Nat × Int) := [(0, 40), (5, 9), (6, 3)]
private def v_r5 : List (Nat × Int) := [(6, 1)]
private def u_r6 : List (Nat × Int) := [(1, -120), (3, 1681), (4, 27)]
private def v_r6 : List (Nat × Int) := [(0, 54), (2, 1681), (5, -240), (6, 720)]
private def u_r7 : List (Nat × Int) := [(0, 10), (1, -5), (2, 40), (3, -32), (4, -4), (5, -8), (6, 64)]
private def v_r7 : List (Nat × Int) := [(0, 4), (1, -8), (2, 40), (3, 50), (4, 10), (5, 5), (6, 25)]
private def u_r8 : List (Nat × Int) := [(0, 40), (1, -20), (2, -4), (3, -5), (4, 25), (5, 50), (6, 10)]
private def v_r8 : List (Nat × Int) := [(0, 20), (1, -40), (2, -5), (3, 4), (4, -32), (5, -16), (6, 248)]
private def u_r9 : List (Nat × Int) := [(0, 20), (1, 25), (2, -200), (3, 160), (4, 20), (5, -16), (6, 128)]
private def v_r9 : List (Nat × Int) := [(0, 20), (1, 16), (2, -80), (3, -100), (4, -20), (5, 25), (6, -43)]
private def u_r10 : List (Nat × Int) := [(0, 16), (1, 20), (2, 4), (3, 5), (4, -25), (5, 20), (6, 4)]
private def v_r10 : List (Nat × Int) := [(0, 50), (1, 40), (2, 5), (3, -4), (4, 32), (5, -40), (6, 200)]
private def u_r11 : List (Nat × Int) := [(0, 4), (1, -8), (2, 40), (3, 50), (4, 10), (5, 5), (6, -25)]
private def v_r11 : List (Nat × Int) := [(0, 10), (1, -5), (2, 40), (3, -32), (4, -4), (5, -8), (6, 14)]
private def u_r12 : List (Nat × Int) := [(0, 20), (1, -40), (2, -5), (3, 4), (4, -32), (5, -16), (6, -2)]
private def v_r12 : List (Nat × Int) := [(0, 40), (1, -20), (2, -4), (3, -5), (4, 25), (5, 50), (6, -190)]
private def u_r13 : List (Nat × Int) := [(0, 20), (1, 16), (2, -80), (3, -100), (4, -20), (5, 25), (6, -125)]
private def v_r13 : List (Nat × Int) := [(0, 20), (1, 25), (2, -200), (3, 160), (4, 20), (5, -16), (6, -77)]
private def u_r14 : List (Nat × Int) := [(0, 50), (1, 40), (2, 5), (3, -4), (4, 32), (5, -40), (6, -5)]
private def v_r14 : List (Nat × Int) := [(0, 16), (1, 20), (2, 4), (3, 5), (4, -25), (5, 20), (6, -160)]
private def u_r15 : List (Nat × Int) := [(1, 4), (4, -5)]
private def v_r15 : List (Nat × Int) := [(0, -5), (5, 4), (6, -12)]
private def u_r16 : List (Nat × Int) := [(1, 5), (4, 4)]
private def v_r16 : List (Nat × Int) := [(0, 4), (5, 5), (6, -15)]
private def u_r17 : List (Nat × Int) := [(1, 9), (4, 40)]
private def v_r17 : List (Nat × Int) := [(0, 40), (5, 9), (6, -27)]
def U_trie : BTrie (List (Nat × Int)) := (.node u_r0 (.node u_r1 (.node u_r3 (.node u_r7 (.node u_r15 .empty .empty) .empty) (.node u_r11 .empty .empty)) (.node u_r5 (.node u_r9 (.node u_r17 .empty .empty) .empty) (.node u_r13 .empty .empty))) (.node u_r2 (.node u_r4 (.node u_r8 (.node u_r16 .empty .empty) .empty) (.node u_r12 .empty .empty)) (.node u_r6 (.node u_r10 .empty .empty) (.node u_r14 .empty .empty))))
def V_trie : BTrie (List (Nat × Int)) := (.node v_r0 (.node v_r1 (.node v_r3 (.node v_r7 (.node v_r15 .empty .empty) .empty) (.node v_r11 .empty .empty)) (.node v_r5 (.node v_r9 (.node v_r17 .empty .empty) .empty) (.node v_r13 .empty .empty))) (.node v_r2 (.node v_r4 (.node v_r8 (.node v_r16 .empty .empty) .empty) (.node v_r12 .empty .empty)) (.node v_r6 (.node v_r10 .empty .empty) (.node v_r14 .empty .empty))))
private def w_k0 : List (BIdx × Int) := [((.e .z), 6118840), ((.e (.e .z)), -3640), ((.o (.o (.o .z))), 196800), ((.e (.o (.o .z))), -9840), ((.o (.e (.o .z))), 49200), ((.e (.e (.o .z))), -24600), ((.o (.o (.e .z))), 492000), ((.e (.o (.e .z))), -24600), ((.o (.e (.e .z))), 19680), ((.e (.e (.e .z))), -9840), ((.o (.e (.o (.o .z)))), -65520)]
private def t_k0 : List TermNat2 := [((1, 2), 1), ((2, 1), -1), ((3, 4), 1), ((4, 3), -1), ((5, 6), -1), ((6, 5), 1)]
private def w_k1 : List (BIdx × Int) := [((.o (.o .z)), 3059420), ((.e (.o .z)), -3059420), ((.o (.o (.o .z))), -246000), ((.e (.o (.o .z))), 12300), ((.o (.e (.o .z))), 24600), ((.e (.e (.o .z))), -12300), ((.o (.o (.e .z))), -393600), ((.e (.o (.e .z))), 19680), ((.o (.e (.e .z))), 39360), ((.e (.e (.e .z))), -19680), ((.o (.o (.o (.o .z)))), 1048320), ((.e (.o (.o (.o .z)))), 1638000), ((.o (.e (.o (.o .z)))), -32760)]
private def t_k1 : List TermNat2 := [((0, 2), -1), ((2, 0), 1), ((3, 5), 1), ((4, 6), 1), ((5, 3), -1), ((6, 4), -1)]
private def w_k2 : List (BIdx × Int) := [(.z, -27534780), ((.o (.e .z)), 27534780), ((.o (.o (.o .z))), -49200), ((.e (.o (.o .z))), -98400), ((.o (.e (.o .z))), 4920), ((.e (.e (.o .z))), 98400), ((.o (.o (.e .z))), -49200), ((.e (.o (.e .z))), -98400), ((.o (.e (.e .z))), 4920), ((.e (.e (.e .z))), 98400), ((.o (.o (.o (.o .z)))), 17472000), ((.e (.o (.o (.o .z)))), -17472000), ((.o (.e (.o (.o .z)))), -98280)]
private def t_k2 : List TermNat2 := [((0, 1), 1), ((1, 0), -1), ((3, 6), 1), ((4, 5), -1), ((5, 4), 1), ((6, 3), -1)]
private def w_k3 : List (BIdx × Int) := [(.z, 122376800), ((.o .z), -6118840), ((.o (.o (.o .z))), -61500), ((.e (.o (.o .z))), 78720), ((.o (.e (.o .z))), 6150), ((.e (.e (.o .z))), -78720), ((.o (.o (.e .z))), 39360), ((.e (.o (.e .z))), -123000), ((.o (.e (.e .z))), -3936), ((.e (.e (.e .z))), 123000), ((.o (.o (.o (.o .z)))), -10754016), ((.e (.o (.o (.o .z)))), -26876850), ((.o (.e (.o (.o .z)))), 436800)]
private def t_k3 : List TermNat2 := [((0, 4), -1), ((1, 5), -1), ((2, 6), -1), ((4, 0), 1), ((5, 1), 1), ((6, 2), 1)]
private def w_k4 : List (BIdx × Int) := [((.o .z), 18356520), ((.o (.o (.o .z))), 307500), ((.e (.o (.o .z))), 9840), ((.o (.e (.o .z))), -30750), ((.e (.e (.o .z))), -9840), ((.o (.o (.e .z))), -314880), ((.e (.o (.e .z))), -24600), ((.o (.e (.e .z))), 31488), ((.e (.e (.e .z))), 24600), ((.o (.o (.o (.o .z)))), 1074528), ((.e (.o (.o (.o .z)))), -1678950)]
private def t_k4 : List TermNat2 := [((0, 3), 1), ((1, 6), -1), ((2, 5), 1), ((3, 0), -1), ((5, 2), -1), ((6, 1), 1)]
private def w_k5 : List (BIdx × Int) := [((.e (.o .z)), 1376739), ((.o (.e .z)), 18356520), ((.e (.e .z)), -819), ((.o (.o (.o .z))), -157440), ((.e (.o (.o .z))), -12300), ((.o (.e (.o .z))), -39360), ((.e (.e (.o .z))), -30750), ((.o (.o (.e .z))), 615000), ((.e (.o (.e .z))), 19680), ((.o (.e (.e .z))), 24600), ((.e (.e (.e .z))), 7872), ((.o (.o (.o (.o .z)))), -2620800), ((.e (.o (.o (.o .z)))), 2620800)]
private def t_k5 : List TermNat2 := [((0, 6), 1), ((1, 3), 1), ((2, 4), -1), ((3, 1), -1), ((4, 2), 1), ((6, 0), -1)]
private def w_k6 : List (BIdx × Int) := [((.e (.o .z)), 458913), ((.o (.e .z)), -55069560), ((.e (.e .z)), -273), ((.o (.o (.o .z))), -19680), ((.e (.o (.o .z))), 61500), ((.o (.e (.o .z))), -4920), ((.e (.e (.o .z))), 153750), ((.o (.o (.e .z))), 123000), ((.e (.o (.e .z))), -157440), ((.o (.e (.e .z))), 4920), ((.e (.e (.e .z))), -62976), ((.o (.o (.o (.o .z)))), 6289920), ((.e (.o (.o (.o .z)))), -10319400)]
private def t_k6 : List TermNat2 := [((0, 5), -1), ((1, 4), 1), ((2, 3), 1), ((3, 2), -1), ((4, 1), -1), ((5, 0), 1)]
def W_batch : List (List (BIdx × Int)) := [w_k0, w_k1, w_k2, w_k3, w_k4, w_k5, w_k6]
def T_batch : List (List TermNat2) := [t_k0, t_k1, t_k2, t_k3, t_k4, t_k5, t_k6]

private theorem cert_k0 : accumSparseMat U_trie V_trie 7 7 w_k0 = termsToMat 367130400 7 7 t_k0 := rfl
private theorem cert_k1 : accumSparseMat U_trie V_trie 7 7 w_k1 = termsToMat 367130400 7 7 t_k1 := rfl
private theorem cert_k2 : accumSparseMat U_trie V_trie 7 7 w_k2 = termsToMat 367130400 7 7 t_k2 := rfl
private theorem cert_k3 : accumSparseMat U_trie V_trie 7 7 w_k3 = termsToMat 367130400 7 7 t_k3 := rfl
private theorem cert_k4 : accumSparseMat U_trie V_trie 7 7 w_k4 = termsToMat 367130400 7 7 t_k4 := rfl
private theorem cert_k5 : accumSparseMat U_trie V_trie 7 7 w_k5 = termsToMat 367130400 7 7 t_k5 := rfl
private theorem cert_k6 : accumSparseMat U_trie V_trie 7 7 w_k6 = termsToMat 367130400 7 7 t_k6 := rfl

private theorem cert_all : accumBatch U_trie V_trie 7 7 W_batch = termsBatch 367130400 7 7 T_batch :=
  congr (congrArg List.cons cert_k0) (congr (congrArg List.cons cert_k1) (congr (congrArg List.cons cert_k2) (congr (congrArg List.cons cert_k3) (congr (congrArg List.cons cert_k4) (congr (congrArg List.cons cert_k5) (congr (congrArg List.cons cert_k6) (rfl)))))))

def outToList {R : Type u} : OutC R → List R | ⟨c0, c1, c2, c3, c4, c5, c6⟩ => [c0, c1, c2, c3, c4, c5, c6]
theorem OutC_of_list {R : Type u} (x y : OutC R) (h : outToList x = outToList y) : x = y := by
  cases x; cases y; simp only [outToList, List.cons.injEq, and_true, OutC.mk.injEq] at h ⊢; exact h

theorem Phi7QR18_exact_ncring {R : Type u} [NCRing R] (p : InA R) (q : InB R) : fastMul p q = scaleOut 367130400 (refMul p q) :=
  OutC_of_list (fastMul p q) (scaleOut 367130400 (refMul p q)) (batch_cert_scaled (vecA p) (vecB q) U_trie V_trie 367130400 7 7 W_batch T_batch cert_all)

#print axioms Phi7QR18_exact_ncring
end RankRing.Phi7QR18
