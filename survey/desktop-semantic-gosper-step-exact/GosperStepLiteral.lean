import GosperLiteral
import Lean.Elab.Command
namespace Peanlib.GosperStepExact
open Peanlib.GosperEndExact Peanlib.RatCoreBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatAdditionBridge
abbrev CleanStep (ac : AddCert) (pc : ProductCert) : Prop := ∀ {n i : Nat}, i ≤ n →
  rsub ac (cleanG ac pc (n+1) (i+1)) (cleanG ac pc (n+1) i) =
  rdiv pc (rmul pc (rdiv pc (rnat (Nat.centralBinom i)) (radd ac (rnat i) (rnat 1))) (rnat (Nat.centralBinom (n-i)))) (radd ac (rsub ac (rnat n) (rnat i)) (rnat 1))
abbrev CleanGeneral : Prop := ∀ ac : AddCert, ∀ pc : ProductCert, CleanStep ac pc
#print axioms CleanStep
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let raw ← getConstInfo (Name.str (Name.num `_private.Mathlib.Combinatorics.Enumerative.Catalan.Basic 0) "gosper_trick")
 let ty := Expr.forallE `ac (mkConst `Peanlib.RatAdditionBridge.AddCert) (Expr.forallE `pc (mkConst `Peanlib.RatProductBridge.ProductCert) raw.type .default) .default
 let .ok true := Kernel.isDefEq env {} ty (mkConst `Peanlib.GosperStepExact.CleanGeneral) | throwError "literal native Gosper step type differs from clean rational operations"
 IO.println "literal native Gosper step type defeq with arbitrary proof certificates"
end Peanlib.GosperStepExact
