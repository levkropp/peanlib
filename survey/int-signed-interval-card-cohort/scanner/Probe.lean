import Mathlib.Data.Int.Interval
import Lean.Util.CollectAxioms
def rawIcoLen (a b:Int) : Nat := (Finset.Ico a b).card
def cleanIcoLen (a b:Int) : Nat := ((List.range (b-a).toNat).map (fun n=>a+Int.ofNat n)).length
def cleanIcoLen' (a b:Int) : Nat := (List.range (b-a).toNat).length
def rawIccLen (a b:Int) : Nat := (Finset.Icc a b).card
def cleanIccLen (a b:Int) : Nat := ((List.range (b+1-a).toNat).map (fun n=>a+Int.ofNat n)).length
def rawIcoSet (a b:Int) : Finset Int := Finset.Ico a b
#print axioms rawIcoLen
#print axioms cleanIcoLen
#print axioms cleanIcoLen'
#print axioms rawIccLen
#print axioms cleanIccLen
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  for (a,b) in [(``rawIcoLen,``cleanIcoLen),(``rawIcoLen,``cleanIcoLen'),(``rawIccLen,``cleanIccLen)] do
    let .ok t:=Kernel.isDefEq (← getEnv) {} (mkConst a) (mkConst b) | throwError "kernel error"
    logInfo m!"{a} defeq {b}: {t}"
