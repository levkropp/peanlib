import CountView
import FactorSingleExact
namespace Peanlib.PNatFactorSingleExact
open Peanlib.ScopeListSum Peanlib.PNatFactorsView Peanlib.PNatFactorFactory Peanlib.PNatFactorCountView
set_option maxHeartbeats 64000000
open Lean Elab Command in
run_cmd liftTermElabM do
  let t ← Elab.Term.elabType (← `(∀ {p:Nat}, factorPrime p → cleanPrimeFactorsList p=[p]))
  let t ← instantiateMVars t
  addDecl (.thmDecl {name := `Peanlib.PNatFactorSingleExact.singleUnified,levelParams := [],type := t,value := mkConst `FactorSinglePA.ScopeListSum.digits_exact_prime})
theorem fromNatOne (l:List Nat) (h:∀ p:Nat,p∈l → factorPrime p) (p:CleanPrimes) (e:l=[p.val]) :
    fromNat l h=[p] := by
  subst l
  cases p
  rfl
theorem singleFactor (p:CleanPrimes) : (factorPrimeList (primeToP p):Multiset CleanPrimes)=([p]:Multiset CleanPrimes) := by
  apply congrArg (fun l:List CleanPrimes => (l:Multiset CleanPrimes))
  exact fromNatOne (cleanPrimeFactorsList p.val) (factorMembership (primeToP p)) p (singleUnified p.property)
end Peanlib.PNatFactorSingleExact
#print axioms Peanlib.PNatFactorSingleExact.singleFactor
