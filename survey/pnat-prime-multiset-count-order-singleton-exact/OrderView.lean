import CountView
namespace Peanlib.PNatFactorsOrderView
open Peanlib.ScopeListSum Peanlib.PNatFactorsView Peanlib.PNatFactorFactory Peanlib.PNatFactorCountView
abbrev LeType := ∀ {m n:PNat}, List.Subperm (factorPrimeList m) (factorPrimeList n) ↔ pDvd m n
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let ty := (← getConstInfo `PNat.factorMultiset_le_iff).type
  let .ok b := Kernel.isDefEq env {} ty (mkConst `Peanlib.PNatFactorsOrderView.LeType) | throwError "kernel exception"
  IO.println s!"Order kernel defeq {b}"
end Peanlib.PNatFactorsOrderView
#print axioms Peanlib.PNatFactorsOrderView.LeType
