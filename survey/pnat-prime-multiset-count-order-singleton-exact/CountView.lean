import Factory
namespace Peanlib.PNatFactorCountView
open Peanlib.ScopeListSum Peanlib.PNatFactorsView Peanlib.PNatFactorFactory
set_option maxHeartbeats 64000000
theorem powPositive (a:Nat) (h:0<a) (k:Nat) : 0<Nat.pow a k := by
  induction k with
  | zero => exact Nat.succ_pos 0
  | succ k ih => exact Nat.mul_pos ih h
def pPow (p:PNat) (k:Nat) : PNat := ⟨Nat.pow p.val k,powPositive _ p.property k⟩
def primeCount (p:CleanPrimes) (l:List CleanPrimes) : Nat := l.countP (fun q=>decide (p=q))
def factorPrimeList (n:PNat) : List CleanPrimes := fromNat (cleanPrimeFactorsList n.val) (factorMembership n)
abbrev CountType := ∀ (m:PNat) (p:CleanPrimes) (k:Nat), pDvd (pPow (primeToP p) k) m ↔ k≤primeCount p (factorPrimeList m)
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let ty := (← getConstInfo `PNat.count_factorMultiset).type
  let .ok b := Kernel.isDefEq env {} ty (mkConst `Peanlib.PNatFactorCountView.CountType) | throwError "kernel exception"
  IO.println s!"Count kernel defeq {b}"
end Peanlib.PNatFactorCountView
#print axioms Peanlib.PNatFactorCountView.CountType
