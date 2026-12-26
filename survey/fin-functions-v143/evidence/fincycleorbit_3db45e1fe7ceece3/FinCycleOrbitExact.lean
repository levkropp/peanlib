import FinCycleOrbitClean
import FinCycleIntervalExact
import FinTableBase
namespace Peanlib.CycleOrbitExact
open Peanlib.FinTableBase
open Peanlib.CycleOrbitCF Peanlib.CycleRangeCF Peanlib.CycleRangeExact Peanlib.CycleIntervalCF Peanlib.CycleIntervalExact
set_option linter.unusedVariables false
abbrev StepTrace (l r n a b:Nat) := ∀ q u:Nat, NLt q n→Cell a b q u→NLe l u→NLt u r→Cell a b q.succ u.succ
abbrev OrbitLaw := ∀ l r n a b:Nat, Cell a b 0 l→StepTrace l r n a b→NLe (l+n) r→Cell a b n (l+n)
abbrev Cert4 := NPair Cert3 (NPair AppendLaw OrbitLaw)
theorem cycleCert (c:Cert4) : Cert3 := fun no=>c (fun law _=>law no)
private theorem appendCert (c:Cert4) : AppendLaw := fun a b n y no=>c (fun _ r=>r (fun law _=>law a b n y no))
private theorem endpointCert (c:Cert4) : OrbitLaw := fun l r n a b hz hs hh no=>c (fun _ rest=>rest (fun _ law=>law l r n a b hz hs hh no))
theorem iterEndpoint (c:Cert4) {N:Nat} (f:Fin N→Fin N) (x:Fin N) (r n:Nat)
    (hb:x.val+n ≤ r) (step:∀ z:Fin N,x.val ≤ z.val→z.val < r→(f z).val=z.val+1) :
    (iterCF f n x).val=x.val+n := by
  let fn : Nat→Nat := fun t=>(iterCF f t x).val
  apply Decidable.byContradiction
  intro no
  apply tableExists (appendCert c) fn n.succ
  intro a ta
  apply ta
  intro b table
  have hz : Cell a b 0 x.val := table 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ n))
  have hs : StepTrace x.val r n a b := by
    intro t u ht cu hu hr
    have ht' := (nLtIff _ _).mp ht
    have ct := table t ((nLtIff _ _).mpr (Nat.lt_trans ht' (Nat.lt_succ_self n)))
    have eqv : fn t=u := cellUnique ct cu
    have hlo : x.val ≤ (iterCF f t x).val := by
      change x.val ≤ fn t
      rw [eqv]
      exact (nLeIff _ _).mp hu
    have hhi : (iterCF f t x).val < r := by
      change fn t < r
      rw [eqv]
      exact (nLtIff _ _).mp hr
    have es : fn t.succ=u.succ := (congrArg Fin.val (iterStepCF f t x)).trans ((step (iterCF f t x) hlo hhi).trans (congrArg Nat.succ eqv))
    exact es ▸ table t.succ ((nLtIff _ _).mpr (Nat.succ_lt_succ ht'))
  have out := endpointCert c x.val r n a b hz hs ((nLeIff _ _).mpr hb)
  exact no (cellUnique (table n ((nLtIff _ _).mpr (Nat.lt_succ_self n))) out)
theorem rangeCycle (c:Cert4) {n:Nat} {i:Fin n} (h:i ≠ zeroCF i) : isCycleCF (cyclePermCF i) := by
  let x := zeroCF i
  let rc := Peanlib.CycleIntervalExact.base (cycleCert c)
  have hx : x.val=0 := zeroVal rc i
  have hip : 0 < i.val := by
    apply Nat.lt_of_le_of_ne (Nat.zero_le _)
    intro e
    exact h (Fin.eq_of_val_eq (e.symm.trans hx.symm))
  have hxi : x.val < i.val := Eq.mpr (congrArg (fun a=>a < i.val) hx) hip
  refine ⟨x,?_,?_⟩
  · intro he
    have e := coeLt rc hxi
    have eqv := congrArg Fin.val he
    exact Nat.succ_ne_self _ (e.symm.trans eqv)
  · intro y hy
    have hi : y.val ≤ i.val := by
      by_cases hh:i.val < y.val
      · exact (hy (gt rc hh)).elim
      · exact Nat.le_of_not_lt hh
    have hb : x.val+y.val ≤ i.val := by rw [hx,Nat.zero_add]; exact hi
    have es := iterEndpoint c (cycleFwdCF i) x i.val y.val hb (fun z _ hz=>coeLt rc hz)
    refine ⟨Int.ofNat y.val,Fin.eq_of_val_eq ?_⟩
    change (iterCF (cycleFwdCF i) y.val x).val=y.val
    exact es.trans ((congrArg (fun z=>z+y.val) hx).trans (Nat.zero_add _))
private theorem intervalStep (c:Cert4) {n:Nat} {i j k:Fin n} (lo:i.val ≤ k.val) (hi:k.val < j.val) :
    (intervalApplyCF i j k).val=k.val+1 :=
  (congrArg Fin.val (ofGeLt (cycleCert c) lo hi)).trans (addVal (Peanlib.CycleIntervalExact.base (cycleCert c)) hi)
theorem intervalCycle (c:Cert4) {n:Nat} {i j:Fin n} (h:i.val < j.val) : isCycleCF (intervalPermCF i j) := by
  refine ⟨i,?_,?_⟩
  · intro he
    exact Nat.succ_ne_self _ ((intervalStep c (i:=i) (j:=j) (k:=i) (Nat.le_refl i.val) h).symm.trans (congrArg Fin.val he))
  · intro y hy
    have hlo : i.val ≤ y.val := by
      by_cases e:y.val < i.val
      · exact (hy (ofLt (cycleCert c) (j:=j) e)).elim
      · exact Nat.le_of_not_lt e
    have hhi : y.val ≤ j.val := by
      by_cases e:j.val < y.val
      · exact (hy (ofGt (cycleCert c) (i:=i) e)).elim
      · exact Nat.le_of_not_lt e
    obtain ⟨d,hd⟩ := Nat.le.dest hlo
    have hb : i.val+d ≤ j.val := hd.symm ▸ hhi
    have es := iterEndpoint c (intervalApplyCF i j) i j.val d hb (fun z lo hi=>intervalStep c (i:=i) (j:=j) (k:=z) lo hi)
    refine ⟨Int.ofNat d,Fin.eq_of_val_eq ?_⟩
    change (iterCF (intervalApplyCF i j) d i).val=y.val
    exact es.trans hd
end Peanlib.CycleOrbitExact
#print axioms Peanlib.CycleOrbitExact.iterEndpoint
#print axioms Peanlib.CycleOrbitExact.rangeCycle
#print axioms Peanlib.CycleOrbitExact.intervalCycle