import LcmView
import GatewayValExact
namespace Peanlib.LcmProductValNative
open Peanlib.ScopeListSum Peanlib.Compare
abbrev nValue := Peanlib.LcmProductValuationView.nVal
abbrev nLog := Peanlib.LcmProductCompare.nLog
abbrev cleanFactor := Peanlib.LcmProductFactorizationView.scalarFactor
abbrev cleanLog := Peanlib.LcmProductCompare.floorLog
theorem powTotal (app : AppendLaw) (a n : Nat) : Peanlib.LcmProductCompare.nEx (Peanlib.LcmProductCompare.nTrace (fun _ x=>x*a) n) := by
  intro deny
  apply deny (Nat.pow a n)
  intro no; apply tableExists app (Nat.pow a) (n+1)
  intro c cx; apply cx; intro d tf
  apply no c; intro nd; apply nd d
  intro first; apply first (firstCell tf)
  intro rest; apply rest
  · intro i x hi hx
    have h := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h)))
    rw [ex]
    exact tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
  · exact lastCell tf
theorem valWitness (app:AppendLaw) (p n:Nat) (hp:factorPrime p) : nValue p n (cleanFactor n p) := by
  have pv:Peanlib.LcmProductCompare.primeNat p := (Peanlib.LcmProductCompare.nPrimeIff p).mp (primePAFromValue _ hp)
  apply (Peanlib.LcmProductValuationView.nValIff (powTotal app) p n (cleanFactor n p)).mpr
  exact (Peanlib.LcmProductFactorizationView.scalarFactorEq n p).trans (by
    unfold Peanlib.LcmProductValuationView.scalarFactor
    exact if_pos pv)
theorem logWitness (app:AppendLaw) (p n:Nat) : nLog p n (cleanLog p n) :=
  (Peanlib.LcmProductCompare.nLogIff (powTotal app) p n (cleanLog p n)).mpr rfl
end Peanlib.LcmProductValNative
#print axioms Peanlib.LcmProductValNative.powTotal
#print axioms Peanlib.LcmProductValNative.valWitness
#print axioms Peanlib.LcmProductValNative.logWitness
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Nat.log) (mkConst `Peanlib.LcmProductCompare.floorLog) | throwError "log exact conversion rejected"
  IO.println "actual Nat.log kernel-defeq"
