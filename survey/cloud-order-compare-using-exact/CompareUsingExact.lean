import Arithmetic
import Mathlib.Data.Ordering.Lemmas
namespace Peanlib.CompareUsingExact
private abbrev A := Replay.arithmetic
private def code : Ordering → Nat | .lt => 0 | .eq => 1 | .gt => 2
private theorem codeInj {x y : Ordering} (h : code x=code y) : x=y := by cases x <;> cases y <;> first | rfl | contradiction
private def bit (P : Prop) [Decidable P] : Nat := if P then 1 else 0
private def effective (P Q : Prop) [Decidable P] [Decidable Q] : Nat := if P then 0 else bit Q
private theorem graph {α : Type u} {lt : α → α → Prop} [DecidableRel lt] (a b : α) :
    code (cmpUsing lt a b) + bit (lt a b) = 1 + effective (lt a b) (lt b a) := by
  by_cases h : lt a b
  · rw [cmpUsing,bit,effective,if_pos h,if_pos h,if_pos h]; rfl
  · by_cases k : lt b a
    · rw [cmpUsing,bit,effective,if_neg h,if_neg h,if_neg h,if_pos k,bit,if_pos k]; rfl
    · rw [cmpUsing,bit,effective,if_neg h,if_neg h,if_neg h,if_neg k,bit,if_neg k]; rfl
private theorem tagLT {α : Type u} {lt : α → α → Prop} [DecidableRel lt] {a b : α} (h : lt a b) : cmpUsing lt a b = .lt := by
  have e := graph (lt := lt) a b
  rw [bit,effective,if_pos h,if_pos h] at e
  exact codeInj (A.2.2.2.2.2.2.1 _ e)
private theorem tagGT {α : Type u} {lt : α → α → Prop} [DecidableRel lt] {a b : α} (h : ¬lt a b) (k : lt b a) : cmpUsing lt a b = .gt := by
  have e := graph (lt := lt) a b
  rw [bit,effective,if_neg h,if_neg h,bit,if_pos k] at e
  exact codeInj (A.2.2.2.2.2.2.2.2.1 _ e)
private theorem tagEQ {α : Type u} {lt : α → α → Prop} [DecidableRel lt] {a b : α} (h : ¬lt a b) (k : ¬lt b a) : cmpUsing lt a b = .eq := by
  have e := graph (lt := lt) a b
  rw [bit,effective,if_neg h,if_neg h,bit,if_neg k] at e
  exact codeInj (A.2.2.2.2.2.2.2.1 _ 0 e)

theorem cmpUsingGtCF {α : Type u} {lt : α → α → Prop} [DecidableRel lt] [IsStrictOrder α lt] (a b : α) : cmpUsing lt a b = .gt ↔ lt b a := by
  constructor
  · intro h
    by_cases k : lt b a
    · exact k
    · by_cases p : lt a b
      · exact False.elim (Ordering.noConfusion (h.symm.trans (tagLT p)))
      · exact False.elim (Ordering.noConfusion (h.symm.trans (tagEQ p k)))
  · intro h
    have k : ¬lt a b := fun p => (irrefl a) (_root_.trans p h)
    exact tagGT k h

theorem cmpUsingEqCF {α : Type u} {lt : α → α → Prop} [DecidableRel lt] (a b : α) : cmpUsing lt a b = .eq ↔ ¬lt a b ∧ ¬lt b a := by
  constructor
  · intro h
    have p : ¬lt a b := fun k => Ordering.noConfusion (h.symm.trans (tagLT k))
    exact ⟨p,fun k => Ordering.noConfusion (h.symm.trans (tagGT p k))⟩
  · intro h; exact tagEQ h.1 h.2
end Peanlib.CompareUsingExact
#print axioms Peanlib.CompareUsingExact.cmpUsingGtCF
#print axioms Peanlib.CompareUsingExact.cmpUsingEqCF
