import RatSignedFractionAddSupport
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Lean.Elab.Command
namespace Peanlib.GosperEndExact
open Peanlib.RatCoreBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatAdditionBridge
abbrev cleanG (ac : AddCert) (pc : ProductCert) (n j : Nat) : Rat :=
  rdiv pc (rmul pc (rmul pc (rnat (Nat.centralBinom j)) (rnat (Nat.centralBinom (n-j))))
    (rsub ac (rmul pc (rnat 2) (rnat j)) (rnat n)))
    (rmul pc (rmul pc (rnat 2) (rnat n)) (radd ac (rnat n) (rnat 1)))
abbrev CleanEnd (ac : AddCert) (pc : ProductCert) : Prop :=
  ∀ n : Nat, rsub ac (cleanG ac pc (n+1) (n+1)) (cleanG ac pc (n+1) 0) =
    rdiv pc (rnat (Nat.centralBinom (n+1))) (radd ac (rnat n) (rnat 2))
abbrev CleanGeneral : Prop := ∀ ac : AddCert, ∀ pc : ProductCert, CleanEnd ac pc
#print axioms cleanG
#print axioms CleanEnd
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let raw ← getConstInfo (Name.str (Name.num `_private.Mathlib.Combinatorics.Enumerative.Catalan.Basic 0) "gosper_catalan_sub_eq_central_binom_div")
 let ty := Expr.forallE `ac (mkConst `Peanlib.RatAdditionBridge.AddCert) (Expr.forallE `pc (mkConst `Peanlib.RatProductBridge.ProductCert) raw.type .default) .default
 let .ok true := Kernel.isDefEq env {} ty (mkConst `Peanlib.GosperEndExact.CleanGeneral) | throwError "literal native Gosper endpoint type differs from clean rational operations"
 IO.println "literal native Gosper endpoint type defeq with arbitrary proof certificates"
end Peanlib.GosperEndExact

