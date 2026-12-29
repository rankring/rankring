import ClaudeLean.Span.Lit
open Lean Elab Term Meta

namespace Span.LitE
def t3n : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat natNat
partial def trips : List Nat → List Expr
  | a :: b :: c :: t => mkPair (lit a) (mkPair (lit b) (lit c) nat nat) nat natNat :: trips t
  | _ => []
partial def tripRows : List Nat → List Expr
  | len :: rest => mkList t3n (trips (rest.take (3 * len))) :: tripRows (rest.drop (3 * len))
  | _ => []
end Span.LitE

open Span.LitE in
elab "triprows% " s:str : term =>
  return mkList (mkApp (mkConst ``List [Level.zero]) t3n) (tripRows (parse s.getString))
