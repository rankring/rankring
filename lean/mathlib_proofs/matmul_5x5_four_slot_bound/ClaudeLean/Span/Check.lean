/-! Executable checker for step 1 of Astra's BOUND.md (span forcing).
Rows are sparse lists of (code, value) with code = i*128+j for a pair i<j of products
and values mod 3. Nothing here is trusted: `SpanSound.lean` proves that a `true`
answer implies the mathematical statement. -/
namespace Span

abbrev Row := List (Nat × Nat)

def coef : Row → Nat → Nat
  | [], _ => 0
  | p :: r, q => if p.1 = q then p.2 else coef r q

def scaleRow (k : Nat) (b : Row) : Row :=
  b.filterMap fun p => if (k * p.2) % 3 = 0 then none else some (p.1, (k * p.2) % 3)

/-- Merge of sorted rows, a + k*b. Its correctness is never used: `addOK` checks the result. -/
def addRow (k : Nat) : Nat → Row → Row → Row
  | 0, _, _ => []
  | _+1, [], b => scaleRow k b
  | _+1, a, [] => a
  | f+1, (q, v) :: a, (q', v') :: b =>
    if q < q' then (q, v) :: addRow k f a ((q', v') :: b)
    else if q' < q then
      (if (k * v') % 3 = 0 then addRow k f ((q, v) :: a) b
       else (q', (k * v') % 3) :: addRow k f ((q, v) :: a) b)
    else
      (if (v + k * v') % 3 = 0 then addRow k f a b
       else (q, (v + k * v') % 3) :: addRow k f a b)

def addOK (k : Nat) (a b d : Row) : Bool :=
  (a ++ b ++ d).all fun p => coef d p.1 % 3 == (coef a p.1 + k * coef b p.1) % 3

inductive Tr (α : Type) where
  | nil : Tr α
  | node : Tr α → α → Tr α → Tr α

def Tr.get {α : Type} (d : α) : Nat → Tr α → Nat → α
  | _, .nil, _ => d
  | 0, .node _ v _, _ => v
  | f+1, .node l _ r, n => if n % 2 = 0 then Tr.get d f l (n / 2) else Tr.get d f r (n / 2)

def Tr.set {α : Type} (d : α) : Nat → Tr α → Nat → α → Tr α
  | 0, .nil, _, x => .node .nil x .nil
  | 0, .node l _ r, _, x => .node l x r
  | f+1, .nil, n, x =>
    if n % 2 = 0 then .node (Tr.set d f .nil (n / 2) x) d .nil
    else .node .nil d (Tr.set d f .nil (n / 2) x)
  | f+1, .node l v r, n, x =>
    if n % 2 = 0 then .node (Tr.set d f l (n / 2) x) v r
    else .node l v (Tr.set d f r (n / 2) x)

def depth : Nat := 14

/-- entry of a product's form, mod 3 -/
def ent (U : List (List Nat)) (i a : Nat) : Nat := (U.getD i []).getD a 0

/-- coefficient of c_i c_j in the 2x2 minor (rows a b, cols d e), as a Nat mod 3 -/
def mcN (U V : List (List Nat)) (a b d e i j : Nat) : Nat :=
  ((ent U i a * ent U j b + 2 * (ent U i b * ent U j a)) *
   (ent V i d * ent V j e + 2 * (ent V i e * ent V j d))) % 3

def supp (n : Nat) (U V : List (List Nat)) (a b d e : Nat) : List Nat :=
  (List.range n).filter fun i =>
    (ent U i a % 3 != 0 || ent U i b % 3 != 0) && (ent V i d % 3 != 0 || ent V i e % 3 != 0)

def genRow (n : Nat) (U V : List (List Nat)) (a b d e : Nat) : Row :=
  let S := supp n U V a b d e
  S.flatMap fun i => S.filterMap fun j =>
    if i < j ∧ mcN U V a b d e i j ≠ 0 then some (i * 128 + j, mcN U V a b d e i j) else none

def rowOK (n : Nat) (U V : List (List Nat)) (a b d e : Nat) (r : Row) : Bool :=
  let S := supp n U V a b d e
  (S.all fun i => S.all fun j => !(decide (i < j)) || coef r (i * 128 + j) % 3 == mcN U V a b d e i j % 3)
  && r.all fun p => S.contains (p.1 / 128) && S.contains (p.1 % 128)

def build (n : Nat) (U V : List (List Nat)) :
    Nat → List (Nat × Nat × Nat × Nat) → Tr Row → Option (Tr Row)
  | _, [], t => some t
  | idx, (a, b, d, e) :: rest, t =>
    let r := genRow n U V a b d e
    if rowOK n U V a b d e r then build n U V (idx + 1) rest (t.set [] depth idx r) else none

def elim (pr : Row) (c : Nat) : List Nat → Tr Row → Option (Tr Row)
  | [], t => some t
  | o :: os, t =>
    let ro := t.get [] depth o
    let k := (3 - (coef ro c % 3 * (coef pr c % 3)) % 3) % 3
    let d := addRow k (ro.length + pr.length + 1) ro pr
    if addOK k ro pr d then elim pr c os (t.set [] depth o d) else none

def run : List (Nat × Nat × List Nat) → Tr Row → Option (Tr Row)
  | [], t => some t
  | (r, c, tg) :: ops, t =>
    match elim (t.get [] depth r) c tg t with
    | none => none
    | some t' => run ops t'

def none' : Nat := 1000000

def mkTrees : Nat → List (Nat × Nat) → Tr Nat → Tr Nat → Tr Nat × Tr Nat
  | _, [], ca, po => (ca, po)
  | k, (_, c) :: rest, ca, po => mkTrees (k + 1) rest (ca.set none' depth k c) (po.set 0 depth c (k + 1))

def triOK (t : Tr Row) (ca po : Tr Nat) (N : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | k, (r, c) :: rest =>
    let R := t.get [] depth r
    (ca.get none' depth k == c) && decide (c < 16384) && decide (k < N) && (coef R c % 3 != 0) &&
    (R.all fun p => coef R p.1 % 3 == 0 ||
        (decide (k + 1 ≤ po.get 0 depth p.1) && decide (po.get 0 depth p.1 ≤ N) &&
          ca.get none' depth (po.get 0 depth p.1 - 1) == p.1)) &&
    triOK t ca po N (k + 1) rest

def crossOK (n : Nat) (comp : List Nat) (ca po : Tr Nat) (N : Nat) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    !(decide (i < j)) || comp.getD i 0 == comp.getD j 0 ||
      (decide (1 ≤ po.get 0 depth (i * 128 + j)) && decide (po.get 0 depth (i * 128 + j) ≤ N) &&
        ca.get none' depth (po.get 0 depth (i * 128 + j) - 1) == i * 128 + j)

structure Cert where
  n : Nat
  U : List (List Nat)
  V : List (List Nat)
  sel : List (Nat × Nat × Nat × Nat)
  ops : List (Nat × Nat × List Nat)
  piv : List (Nat × Nat)
  comp : List Nat

def check (C : Cert) : Bool :=
  decide (C.n ≤ 128) &&
  match build C.n C.U C.V 0 C.sel .nil with
  | none => false
  | some t0 =>
    match run C.ops t0 with
    | none => false
    | some t =>
      let tr := mkTrees 0 C.piv .nil .nil
      triOK t tr.1 tr.2 C.piv.length 0 C.piv && crossOK C.n C.comp tr.1 tr.2 C.piv.length

end Span

namespace Span
/-- parse a string of decimal numbers separated by single spaces (fuel-free, structural). -/
def parseAux : List Char → Nat → Bool → List Nat → List Nat
  | [], acc, has, out => if has then (acc :: out).reverse else out.reverse
  | ch :: cs, acc, has, out =>
    if ch = ' ' then parseAux cs 0 false (if has then acc :: out else out)
    else parseAux cs (acc * 10 + (ch.toNat - 48)) true out

def nums (s : String) : List Nat := parseAux s.toList 0 false []

def chunks (k : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | f+1, l => if l.isEmpty then [] else l.take k :: chunks k f (l.drop k)

def quads : List Nat → List (Nat × Nat × Nat × Nat)
  | a :: b :: d :: e :: rest => (a, b, d, e) :: quads rest
  | _ => []

def pairsL : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: pairsL rest
  | _ => []

/-- ops encoded as r c len t_1 .. t_len -/
def opsL : Nat → List Nat → List (Nat × Nat × List Nat)
  | 0, _ => []
  | f+1, r :: c :: len :: rest => (r, c, rest.take len) :: opsL f (rest.drop len)
  | _+1, _ => []

def mkCertL (n : Nat) (u v sel ops piv comp : List Nat) : Cert :=
  ⟨n, chunks 25 n u, chunks 25 n v, quads sel,
   opsL 100000 ops, pairsL piv, comp⟩
end Span

namespace Span
/-! Chunked form: the kernel checks literal intermediate states one chunk at a time. -/
def rowsOf : Nat → List Nat → List Row
  | 0, _ => []
  | _+1, [] => []
  | f+1, len :: rest => pairsL (rest.take (2 * len)) :: rowsOf f (rest.drop (2 * len))

def toTreeAux : Nat → List Row → Tr Row → Tr Row
  | _, [], t => t
  | i, r :: rs, t => toTreeAux (i + 1) rs (t.set [] depth i r)

def toTree (L : List Row) : Tr Row := toTreeAux 0 L .nil

def fromTree (t : Tr Row) (N : Nat) : List Row := (List.range N).map fun i => t.get [] depth i

def stepOK (ops : List (Nat × Nat × List Nat)) (S S' : List Row) : Bool :=
  match run ops (toTree S) with
  | none => false
  | some t => decide (fromTree t S.length = S')

def origOK (n : Nat) (U V : List (List Nat)) (ch : List ((Nat × Nat × Nat × Nat) × Row)) : Bool :=
  decide (n ≤ 128) && ch.all fun x => rowOK n U V x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2

def finalOK (n : Nat) (comp : List Nat) (piv : List (Nat × Nat)) (S : List Row) : Bool :=
  decide (n ≤ 128) &&
  let t := toTree S
  let tr := mkTrees 0 piv .nil .nil
  triOK t tr.1 tr.2 piv.length 0 piv && crossOK n comp tr.1 tr.2 piv.length
end Span

namespace Span
/-! Local form: every row's history is checked against literal final rows. -/
def applyOps (F : Tr Row) : Row → List (Nat × Nat) → Row → Bool
  | cur, [], fin => decide (cur = fin)
  | cur, (k, r) :: rest, fin =>
    addOK k cur (F.get [] depth r) (addRow k (cur.length + (F.get [] depth r).length + 1) cur (F.get [] depth r)) &&
    applyOps F (addRow k (cur.length + (F.get [] depth r).length + 1) cur (F.get [] depth r)) rest fin

abbrev RowData := Nat × (Nat × Nat × Nat × Nat) × Row × List (Nat × Nat)

def rowDataOK (n N : Nat) (U V : List (List Nat)) (F : Tr Row) (tau : Tr Nat) (x : RowData) : Bool :=
  rowOK n U V x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2 x.2.2.1 &&
  x.2.2.2.all (fun p => decide (p.2 < N) && decide (tau.get 0 depth p.2 < tau.get 0 depth x.1)) &&
  applyOps F x.2.2.1 x.2.2.2 (F.get [] depth x.1)

def chunkOK (n N : Nat) (U V : List (List Nat)) (F : Tr Row) (tau : Tr Nat) : Nat → List RowData → Bool
  | _, [] => true
  | s, x :: xs => (x.1 == s) && rowDataOK n N U V F tau x && chunkOK n N U V F tau (s + 1) xs

def finalOK2 (n N : Nat) (comp : List Nat) (piv : List (Nat × Nat)) (F : Tr Row) : Bool :=
  decide (n ≤ 128) &&
  piv.all (fun p => decide (p.1 < N)) &&
  let tr := mkTrees 0 piv .nil .nil
  triOK F tr.1 tr.2 piv.length 0 piv && crossOK n comp tr.1 tr.2 piv.length
end Span
