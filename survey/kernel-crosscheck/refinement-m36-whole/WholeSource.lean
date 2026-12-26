import GenuineConversion
open Lean StockSource
namespace WholeSource

inductive Mode where | T | A | E | C deriving DecidableEq, Repr
structure Frame where
 id : Nat
 parent : Nat
 mode : Mode
 left : Nat
 right : Nat
 result : Nat
 actualType : Nat
 children : List Nat
 marker : String
 memo : Option Nat
 deriving DecidableEq

structure Target where
 name : Name
 typeExpr : Nat
 valueExpr : Nat
 typeVal : Nat
 valueVal : Nat
 typeSort : Nat
 inferred : Nat
 headerId : Nat
 valueId : Nat
end WholeSource