import GroupedPort
namespace Peanlib.SigmaKeyPort
open Peanlib.ScopeListSum
universe u v
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000

theorem eraseAbsent {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∉l) : l.erase a=l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have e : b≠a := fun e=>h (e ▸ List.Mem.head _)
    have hn : a∉l := fun e=> h (.tail _ e)
    change (bif b==a then l else b::l.erase a)=b::l
    have eb : (b==a)=false := by
      cases hx:b==a
      · rfl
      · exact False.elim (e (eq_of_beq hx))
    rw [eb]
    exact congrArg (List.cons b) (ih hn)

theorem eraseAt {α:Type u} [DecidableEq α] (a:α) (pre suf:List α) (h:a∉pre) :
    (pre++a::suf).erase a=pre++suf := by
  induction pre with
  | nil =>
    change (bif a==a then suf else a::suf.erase a)=suf
    rw [beq_self_eq_true];rfl
  | cons b l ih =>
    have e : b≠a := fun e=>h (e ▸ List.Mem.head _)
    have hn : a∉l := fun e=> h (.tail _ e)
    change (bif b==a then l++a::suf else b::(l++a::suf).erase a)=b::(l++suf)
    have eb : (b==a)=false := by
      cases hx:b==a
      · rfl
      · exact False.elim (e (eq_of_beq hx))
    rw [eb]
    exact congrArg (List.cons b) (ih hn)

theorem keysErase : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} {l:List (Sigma β)},
    (List.kerase a l).keys = l.keys.erase a := by
  intro α β inst a l
  letI : Decidable (a∈l.keys) := sigmaDecMemCF a l.keys
  by_cases h:a∈l.keys
  · obtain ⟨b,pre,suf,no,e,er⟩:=scopeExact_sigma_res_eraseSplit h
    rw [er,sigmaKeyAppendCF,e,sigmaKeyAppendCF]
    change pre.keys++suf.keys = (pre.keys++a::suf.keys).erase a
    exact (eraseAt a pre.keys suf.keys no).symm
  · have shift : VecShift := by
      intro n i h bad
      apply Replay.exportedNegative
      intro _ rest
      apply rest
      intro _ rest
      apply rest
      intro law _
      exact law n i h bad
    have unshift : VecUnshift := by
      intro n i h bad
      apply Replay.exportedNegative
      intro _ rest
      apply rest
      intro _ rest
      apply rest
      intro _ rest
      apply rest
      intro law _
      exact law n i h bad
    have zero : VecZero := by
      intro n bad
      apply Replay.exportedNegative
      intro _ rest
      apply rest
      intro _ rest
      apply rest
      intro _ rest
      apply rest
      intro _ rest
      apply rest
      intro law _
      exact law n bad
    rw [sigmaEraseAbsentPA shift unshift zero a l h]
    exact (eraseAbsent a l.keys h).symm
end Peanlib.SigmaKeyPort
#print axioms Peanlib.SigmaKeyPort.keysErase
