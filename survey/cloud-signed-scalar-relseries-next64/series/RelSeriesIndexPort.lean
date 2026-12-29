import MonotoneGap
import Mathlib.Order.RelSeries
namespace Peanlib.CloudRelSeriesIndex
open Peanlib.MonotoneGap
universe u
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

private theorem positivePred (n:Nat) (h:n≠0) :
    ∃ k:Nat, k.succ=n := by
  have pos:0<n := by cases n with | zero=>exact False.elim (h rfl) | succ n=>exact Nat.succ_pos n
  obtain ⟨k,e⟩ := natGapLT pos
  exact ⟨k,(Nat.zero_add _).symm.trans e⟩

theorem eraseLastStep {α:Type u} {r:SetRel α α} (p:RelSeries r) (h:p.length≠0) :
    (p.eraseLast.last,p.last)∈r := by
  obtain ⟨k,e⟩ := positivePred p.length h
  have hk : k<p.length := e ▸ Nat.lt_succ_self k
  let i : Fin p.length := ⟨k,hk⟩
  have hL : p.eraseLast.last=p.toFun i.castSucc := by
    change p.toFun ⟨p.length-1,_⟩=p.toFun i.castSucc
    apply congrArg p.toFun
    apply Fin.ext
    change p.length-1=k
    rw [←e]
    rfl
  have hR : p.last=p.toFun i.succ := by
    change p.toFun (Fin.last p.length)=p.toFun i.succ
    apply congrArg p.toFun
    exact Fin.ext e.symm
  rw [hL,hR]
  exact p.step i

private theorem cancelLeftNat (a b c:Nat) (h:a+b=a+c) : b=c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

private theorem subAddViaGap {i n:Nat} (h:i≤n) : n-i+i=n := by
  obtain ⟨k,e⟩ := natGapLE h
  have hs : i+(n-i)=i+k := (Peanlib.Compare.addSub h).trans e.symm
  have he : n-i=k := cancelLeftNat _ _ _ hs
  rw [he,Nat.add_comm k i]
  exact e

private theorem dropLastBound {i n:Nat} (h:i<n+1) : n-i+i<n+1 := by
  have e := subAddViaGap (Nat.le_of_lt_succ h)
  rw [e]
  exact Nat.lt_succ_self _

theorem lastDropNormalized {α:Type u} {r:SetRel α α} (p:RelSeries r) (i:Fin (p.length+1)) :
    p.toFun ⟨p.length-i.val+i.val,dropLastBound i.isLt⟩=p.last := by
  change p.toFun ⟨p.length-i.val+i.val,dropLastBound i.isLt⟩=p.toFun (Fin.last p.length)
  apply congrArg p.toFun
  exact Fin.ext (subAddViaGap (Nat.le_of_lt_succ i.isLt))
end Peanlib.CloudRelSeriesIndex
