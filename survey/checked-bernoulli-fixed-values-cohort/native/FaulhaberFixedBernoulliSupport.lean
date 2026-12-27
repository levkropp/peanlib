import FaulhaberOddConventionSupport
namespace Peanlib.FaulhaberFixedBernoulliSupport
open Peanlib.FaulhaberOddSupport Peanlib.FaulhaberOddConventionSupport Peanlib.BernoulliMirror Peanlib.BernGraph Peanlib.BernInterpret Peanlib.BernRational Peanlib.FaulhaberGraph Peanlib.FaulhaberNativeSupport Peanlib.FaulhaberPositiveNative Peanlib.FaulhaberSignedSumSupport
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport
open RatCFPriorPeanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev FixedCert := NX fun F=>NX fun A=>NX fun B=>NX fun C=>NX fun D=>NX fun p0=>NX fun p1=>NX fun p2=>NX fun p3=>NX fun p4=>NX fun q0=>NX fun q1=>NX fun q2=>NX fun q3=>NX fun q4=>
  NC (Uniform 5 F A B C D)
  (NC (Entry A B 0 p0) (NC (Entry A B 1 p1) (NC (Entry A B 2 p2) (NC (Entry A B 3 p3) (NC (Entry A B 4 p4)
  (NC (Entry C D 0 q0) (NC (Entry C D 1 q1) (NC (Entry C D 2 q2) (NC (Entry C D 3 q3) (NC (Entry C D 4 q4)
  (NC (p0=q0+F) (NC (2*p1=2*q1+F) (NC (6*p2=6*q2+F) (NC (p3=q3) (30*p4+F=30*q4)))))))))))))))
theorem scaledValue (k p q:Nat):Int.mul (value p q) (Int.ofNat k)=value (k*p) (k*q) := by
  rw [Nat.mul_comm k p,Nat.mul_comm k q]
  exact (scale k p q).symm
theorem eqFracPos {k F p q:Nat}(hk:0<k)(hF:0<F)(e:k*p=k*q+F):frac (value p q) F=frac 1 k := by
  apply divEqCross cross (natNZ hF) (natNZ hk)
  change Int.mul (value p q) (Int.ofNat k)=Int.mul 1 (Int.ofNat F)
  rw [scaledValue,intMulComm 1,intMulOne]
  exact ((RatCFPriorPeanis.Analysis.Difference.eq _ _ _ _).mpr (by rw [e,Nat.add_zero,Nat.add_comm])).trans (pos F)
theorem eqFracNeg {k F p q:Nat}(hk:0<k)(hF:0<F)(e:k*p+F=k*q):frac (value p q) F=frac (-1) k := by
  apply divEqCross cross (natNZ hF) (natNZ hk)
  change Int.mul (value p q) (Int.ofNat k)=Int.mul (Int.neg 1) (Int.ofNat F)
  rw [scaledValue,intNegMul,intMulComm 1,intMulOne]
  have ep:value (k*q) (k*p)=Int.ofNat F := ((RatCFPriorPeanis.Analysis.Difference.eq _ _ _ _).mpr (by rw [←e,Nat.add_zero,Nat.add_comm])).trans (pos F)
  exact (flip (k*q) (k*p)).trans (congrArg Int.neg ep)
def FixedNative : Prop := cleanBern 0=rnat 1 ∧ cleanBern 1=frac 1 2 ∧ cleanBern 2=frac 1 6 ∧ cleanBern 3=rzero ∧ cleanBern 4=frac (-1) 30 ∧ cleanSignedBern 0=rnat 1 ∧ cleanSignedBern 1=frac (-1) 2 ∧ cleanSignedBern 2=frac 1 6
theorem exactAll (cert:Cert)(all:FixedCert):FixedNative := by
  unfold FixedNative
  apply Decidable.byContradiction; intro no; apply all
  intro F hf; apply hf; intro A ha; apply ha; intro B hb; apply hb; intro C hc; apply hc; intro D hd; apply hd; intro p0 hp0; apply hp0; intro p1 hp1; apply hp1; intro p2 hp2; apply hp2; intro p3 hp3; apply hp3; intro p4 hp4; apply hp4; intro q0 hq0; apply hq0; intro q1 hq1; apply hq1; intro q2 hq2; apply hq2; intro q3 hq3; apply hq3; intro q4 hq4; apply hq4
  intro uniform rest; apply rest; intro ep0 rest; apply rest; intro ep1 rest; apply rest; intro ep2 rest; apply rest; intro ep3 rest; apply rest; intro ep4 rest; apply rest; intro eq0 rest; apply rest; intro eq1 rest; apply rest; intro eq2 rest; apply rest; intro eq3 rest; apply rest; intro eq4 rest; apply rest; intro rel0 rest; apply rest; intro rel1 rest; apply rest; intro rel2 rest; apply rest; intro rel3 rel4
  have hF:0<F:=Eq.mpr (congrArg (fun x=>0<x) (uniformDen uniform)) (facPos _)
  have b0:cleanBern 0=frac (value p0 q0) F := by rw [uniformBase cert uniform 0 (by decide),←cellValue ep0,←cellValue eq0]
  have b1:cleanBern 1=frac (value p1 q1) F := by rw [uniformBase cert uniform 1 (by decide),←cellValue ep1,←cellValue eq1]
  have b2:cleanBern 2=frac (value p2 q2) F := by rw [uniformBase cert uniform 2 (by decide),←cellValue ep2,←cellValue eq2]
  have b3:cleanBern 3=frac (value p3 q3) F := by rw [uniformBase cert uniform 3 (by decide),←cellValue ep3,←cellValue eq3]
  have b4:cleanBern 4=frac (value p4 q4) F := by rw [uniformBase cert uniform 4 (by decide),←cellValue ep4,←cellValue eq4]
  have s0:cleanSignedBern 0=frac (value p0 q0) F := by unfold cleanSignedBern;rw [b0,signMultiply 0 p0 q0 F hF]; all_goals rfl
  have s1:cleanSignedBern 1=frac (value q1 p1) F := by unfold cleanSignedBern;rw [b1,signMultiply 1 p1 q1 F hF]; all_goals rfl
  have s2:cleanSignedBern 2=frac (value p2 q2) F := by unfold cleanSignedBern;rw [b2,signMultiply 2 p2 q2 F hF]; all_goals rfl
  exact no ⟨b0.trans (eqFracOne hF rel0),b1.trans (eqFracPos (by decide) hF rel1),b2.trans (eqFracPos (by decide) hF rel2),b3.trans (eqFracZero rel3),b4.trans (eqFracNeg (by decide) hF rel4),s0.trans (eqFracOne hF rel0),s1.trans (eqFracNeg (by decide) hF rel1.symm),s2.trans (eqFracPos (by decide) hF rel2)⟩
end Peanlib.FaulhaberFixedBernoulliSupport
#print axioms Peanlib.FaulhaberFixedBernoulliSupport.eqFracPos
#print axioms Peanlib.FaulhaberFixedBernoulliSupport.eqFracNeg
#print axioms Peanlib.FaulhaberFixedBernoulliSupport.exactAll

namespace Peanlib.FaulhaberFixedBernoulliSupport
open Peanlib.BernoulliMirror Peanlib.BernRational Peanlib.BernInterpret Peanlib.BernGraph Peanlib.FaulhaberGraph Peanlib.RatCoreBridge
theorem natZero (c:Cert)(f:FixedCert):cleanBern 0=rnat 1 := (exactAll c f).1
theorem natOne (c:Cert)(f:FixedCert):cleanBern 1=frac 1 2 := (exactAll c f).2.1
theorem natTwo (c:Cert)(f:FixedCert):cleanBern 2=frac 1 6 := (exactAll c f).2.2.1
theorem natThree (c:Cert)(f:FixedCert):cleanBern 3=rzero := (exactAll c f).2.2.2.1
theorem natFour (c:Cert)(f:FixedCert):cleanBern 4=frac (-1) 30 := (exactAll c f).2.2.2.2.1
theorem signedZero (c:Cert)(f:FixedCert):cleanSignedBern 0=rnat 1 := (exactAll c f).2.2.2.2.2.1
theorem signedOne (c:Cert)(f:FixedCert):cleanSignedBern 1=frac (-1) 2 := (exactAll c f).2.2.2.2.2.2.1
theorem signedTwo (c:Cert)(f:FixedCert):cleanSignedBern 2=frac 1 6 := (exactAll c f).2.2.2.2.2.2.2
end Peanlib.FaulhaberFixedBernoulliSupport
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`bernoulli'_zero,`Peanlib.FaulhaberFixedBernoulliSupport.natZero),(`bernoulli'_one,`Peanlib.FaulhaberFixedBernoulliSupport.natOne),(`bernoulli'_two,`Peanlib.FaulhaberFixedBernoulliSupport.natTwo),(`bernoulli'_three,`Peanlib.FaulhaberFixedBernoulliSupport.natThree),(`bernoulli'_four,`Peanlib.FaulhaberFixedBernoulliSupport.natFour),(`bernoulli_zero,`Peanlib.FaulhaberFixedBernoulliSupport.signedZero),(`bernoulli_one,`Peanlib.FaulhaberFixedBernoulliSupport.signedOne),(`bernoulli_two,`Peanlib.FaulhaberFixedBernoulliSupport.signedTwo)] do
    let some (.thmInfo raw) := env.find? source | throwError "missing raw theorem"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved"
    let t := match saved.type with | .forallE _ _ (.forallE _ _ tail _) _ => tail | _ => .sort .zero
    let .ok true := Kernel.isDefEq env {} raw.type t | throwError "actual fixed original type mismatch {source}"
    unless (← collectAxioms proof).isEmpty do throwError "conditional fixed theorem axioms {proof}"
    logInfo m!"actual fixed original type {source}: true"
