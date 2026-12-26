import RootFactorSupport
import Mathlib.Data.Nat.Factorization.Root
import Lean.Util.CollectAxioms
open Lean Elab Command
namespace RootExtract.NatRoots
open RootExtract.ScopeListSum
def floorRootCF (n a:Nat) : Nat := if n=0∨a=0 then 0 else prodNat ((cleanPrimeFactorsList a).dedup.map (fun p=>Nat.pow p (RootExtract.FactorizationView.scalarFactor a p/n)))
def ceilRootCF (n a:Nat) : Nat := if n=0∨a=0 then 0 else prodNat ((cleanPrimeFactorsList a).dedup.map (fun p=>Nat.pow p ((RootExtract.FactorizationView.scalarFactor a p+n-1)/n)))
end RootExtract.NatRoots
#print axioms RootExtract.NatRoots.floorRootCF
#print axioms RootExtract.NatRoots.ceilRootCF
set_option maxHeartbeats 64000000 in
run_cmd liftTermElabM do
  let env ← getEnv
  match Kernel.isDefEq env {} (mkConst `Nat.floorRoot) (mkConst `RootExtract.NatRoots.floorRootCF) with
  | .ok b => IO.println s!"floor defeq {b}"
  | .error _ => throwError "floor exception"
  match Kernel.isDefEq env {} (mkConst `Nat.ceilRoot) (mkConst `RootExtract.NatRoots.ceilRootCF) with
  | .ok b => IO.println s!"ceil defeq {b}"
  | .error _ => throwError "ceil exception"
