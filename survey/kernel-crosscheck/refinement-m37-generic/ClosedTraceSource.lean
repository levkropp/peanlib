import ClosedEdges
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
 scope : Nat
 locals : List (Nat×Nat)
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
structure Data where
 terms : List StockSource.ExprRow
 envs : List EnvArena.Row
 values : List StockSource.ValueRow
 subs : StockSource.Subs
 frames : List Frame
 target : Target
 contexts : List (Nat×List Nat)

structure Authority where
 targetName : Name
 expectedType : Expr
 witnessPrefix : Name
 outputName : Name
end WholeSource