import Lean
import ClaudeLean.Span.Check
/-! `nat_list% "1 2 3"` elaborates to a `List Nat` built from raw literals, chunked as a
list of lists (flattened with `List.flatten`) so that no term is deeper than ~2000. -/
open Lean Elab Term Meta

def Span.natListExpr (xs : List Nat) : Expr :=
  xs.foldr (fun n acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkRawNatLit n) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat))

partial def Span.chunkL (k : Nat) (xs : List Nat) : List (List Nat) :=
  if xs.isEmpty then [] else xs.take k :: Span.chunkL k (xs.drop k)

elab "nat_list% " s:str : term => do
  let xs := (s.getString.splitOn " ").filter (· ≠ "") |>.map String.toNat!
  let ch := Span.chunkL 1000 xs
  let lnat := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  let outer := ch.foldr (fun c acc => mkApp3 (mkConst ``List.cons [Level.zero]) lnat (Span.natListExpr c) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) lnat)
  return mkApp2 (mkConst ``List.flatten [Level.zero]) (mkConst ``Nat) outer

namespace Span.LitE
def nat : Expr := mkConst ``Nat
def natNat : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat nat
def mkList (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)
def mkPair (a b : Expr) (ta tb : Expr) : Expr :=
  mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) ta tb a b
def lit (n : Nat) : Expr := mkRawNatLit n
def parse (s : String) : List Nat := (s.splitOn " ").filter (· ≠ "") |>.map String.toNat!
def rowTy : Expr := mkApp (mkConst ``List [Level.zero]) natNat
/-- rows: len q1 v1 ... -/
partial def rows : List Nat → List Expr
  | [] => []
  | len :: rest =>
    let body := rest.take (2 * len)
    let rec prs : List Nat → List Expr
      | a :: b :: t => mkPair (lit a) (lit b) nat nat :: prs t
      | _ => []
    mkList natNat (prs body) :: rows (rest.drop (2 * len))
def listNatTy : Expr := mkApp (mkConst ``List [Level.zero]) nat
partial def ops : List Nat → List Expr
  | r :: c :: len :: rest =>
    let t := mkList nat ((rest.take len).map lit)
    mkPair (lit r) (mkPair (lit c) t nat listNatTy) nat (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat listNatTy)
      :: ops (rest.drop len)
  | _ => []
end Span.LitE

elab "rows% " s:str : term => do
  return Span.LitE.mkList Span.LitE.rowTy (Span.LitE.rows (Span.LitE.parse s.getString))
elab "ops% " s:str : term => do
  let ty := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) Span.LitE.nat
    (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) Span.LitE.nat Span.LitE.listNatTy)
  return Span.LitE.mkList ty (Span.LitE.ops (Span.LitE.parse s.getString))
elab "pairs% " s:str : term => do
  let rec go : List Nat → List Expr
    | a :: b :: t => Span.LitE.mkPair (Span.LitE.lit a) (Span.LitE.lit b) Span.LitE.nat Span.LitE.nat :: go t
    | _ => []
  return Span.LitE.mkList Span.LitE.natNat (go (Span.LitE.parse s.getString))
elab "plain% " s:str : term => do
  return Span.LitE.mkList Span.LitE.nat ((Span.LitE.parse s.getString).map Span.LitE.lit)
elab "rows25% " s:str : term => do
  let xs := Span.LitE.parse s.getString
  let rec go : Nat → List Nat → List Expr
    | 0, _ => []
    | f+1, l => if l.isEmpty then [] else Span.LitE.mkList Span.LitE.nat ((l.take 25).map Span.LitE.lit) :: go f (l.drop 25)
  return Span.LitE.mkList Span.LitE.listNatTy (go 1000 xs)
open Span.LitE in
elab "quads% " s:str : term => do
  let t2 := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat natNat
  let t3 := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat t2
  let rec go : List Nat → List Expr
    | a :: b :: d :: e :: t => mkPair (lit a) (mkPair (lit b) (mkPair (lit d) (lit e) nat nat) nat natNat) nat t2 :: go t
    | _ => []
  return mkList t3 (go (parse s.getString))

namespace Span.LitE
def trTy (α : Expr) : Expr := mkApp (mkConst ``Span.Tr) α
partial def mkTree (α dflt : Expr) : Nat → List (Nat × Expr) → Expr
  | f, items =>
    if items.isEmpty then mkApp (mkConst ``Span.Tr.nil) α
    else if f = 0 then
      mkApp4 (mkConst ``Span.Tr.node) α (mkApp (mkConst ``Span.Tr.nil) α) (items.head!.2) (mkApp (mkConst ``Span.Tr.nil) α)
    else
      let ev := items.filter (fun p => p.1 % 2 = 0) |>.map fun p => (p.1 / 2, p.2)
      let od := items.filter (fun p => p.1 % 2 = 1) |>.map fun p => (p.1 / 2, p.2)
      mkApp4 (mkConst ``Span.Tr.node) α (mkTree α dflt (f - 1) ev) dflt (mkTree α dflt (f - 1) od)
end Span.LitE

namespace Span.LitE
partial def prs : List Nat → List Expr
  | a :: b :: t => mkPair (lit a) (lit b) nat nat :: prs t
  | _ => []
partial def rowItems : List Nat → List (Nat × Expr)
  | i :: len :: rest => (i, mkList natNat (prs (rest.take (2 * len)))) :: rowItems (rest.drop (2 * len))
  | _ => []
partial def natItems : List Nat → List (Nat × Expr)
  | i :: v :: rest => (i, lit v) :: natItems rest
  | _ => []
def t2 : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat natNat
def t3 : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat t2
def histTy : Expr := mkApp (mkConst ``List [Level.zero]) natNat
def innerTy : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) rowTy histTy
def midTy : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) t3 innerTy
partial def rowData : List Nat → List Expr
  | i :: a :: b :: d :: e :: len :: rest =>
    let row := mkList natNat (prs (rest.take (2 * len)))
    match rest.drop (2 * len) with
    | hl :: rest2 =>
      let hist := mkList natNat (prs (rest2.take (2 * hl)))
      let q := mkPair (lit a) (mkPair (lit b) (mkPair (lit d) (lit e) nat nat) nat natNat) nat t2
      mkPair (lit i) (mkPair q (mkPair row hist rowTy histTy) t3 innerTy) nat midTy :: rowData (rest2.drop (2 * hl))
    | [] => []
  | _ => []
end Span.LitE

open Span.LitE in
elab "rowtree% " s:str : term =>
  return mkTree rowTy (mkApp (mkConst ``List.nil [Level.zero]) natNat) 14 (rowItems (parse s.getString))

open Span.LitE in
elab "nattree% " s:str : term =>
  return mkTree nat (lit 0) 14 (natItems (parse s.getString))

open Span.LitE in
elab "rowdata% " s:str : term =>
  return mkList (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat midTy) (rowData (parse s.getString))
