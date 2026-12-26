import NatCountExtra
import Mathlib.Data.Nat.Periodic
namespace Peanlib.NatPeriodicCount
open Peanlib.FinCountClean
open Peanlib.FinTableBase
def intervalCount (p:Nat→Prop) [DecidablePred p] (n len:Nat) : Nat :=
  ((List.range' n len).filter (fun i=>decide (p i))).length
theorem intervalShift (cert:NatCountExtra.Cert) (p:Nat→Prop) [DecidablePred p] (start len:Nat) :
    intervalCount p start len=Nat.count (fun i=>p (start+i)) len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih =>
    change ((start::List.range' (start+1) len).filter (fun i=>decide (p i))).length=_
    rw [filterStep]
    change (if decide (p start)=true then 1 else 0)+intervalCount p (start+1) len=_
    rw [ih,NatCountExtra.succHead cert]
    have e := NatCountExtra.congrCount (fun i=>p ((start+1)+i)) (fun i=>p (start+(i+1))) len (fun i _=>
      let h := (Nat.add_assoc start 1 i).trans (congrArg (Nat.add start) (Nat.add_comm 1 i))
      ⟨Eq.mp (congrArg p h),Eq.mpr (congrArg p h)⟩)
    rw [e]
    change (if decide (p start)=true then 1 else 0)+_ = _+(if p (start+0) then 1 else 0)
    rw [Nat.add_zero start]
    by_cases hp:p start
    · rw [if_pos (decide_eq_true hp),if_pos hp]
      exact Nat.add_comm _ _
    · rw [if_neg (fun h=>hp (of_decide_eq_true h)),if_neg hp]
      exact Nat.add_comm _ _
theorem periodicShift (cert:NatCountExtra.Cert) (p:Nat→Prop) [DecidablePred p] (n a:Nat)
    (pp:∀ i,p (i+a)=p i) : Nat.count (fun i=>p (n+i)) a=Nat.count p a := by
  have e1 := NatCountExtra.addCount cert p n a
  have e2 := NatCountExtra.addCountFlip cert p n a
  have ec := NatCountExtra.congrCount (fun i=>p (i+a)) p n (fun i _=>⟨Eq.mp (pp i),Eq.mpr (pp i)⟩)
  have e : Nat.count p n+Nat.count (fun i=>p (n+i)) a=Nat.count p n+Nat.count p a :=
    e1.symm.trans (e2.trans (congrArg (fun z=>z+Nat.count p a) ec))
  exact (undo _ _).symm.trans ((congrArg (fun z=>z-Nat.count p n) e).trans (undo _ _))
theorem intervalPeriod (cert:NatCountExtra.Cert) (p:Nat→Prop) [DecidablePred p] (n a:Nat)
    (pp:∀ i,p (i+a)=p i) : intervalCount p n (n+a-n)=Nat.count p a :=
  (congrArg (intervalCount p n) (undo n a)).trans ((intervalShift cert p n a).trans (periodicShift cert p n a pp))
end Peanlib.NatPeriodicCount
#print axioms Peanlib.NatPeriodicCount.intervalCount
#print axioms Peanlib.NatPeriodicCount.intervalShift
#print axioms Peanlib.NatPeriodicCount.periodicShift
#print axioms Peanlib.NatPeriodicCount.intervalPeriod
