import ListBoolCount
import Mathlib.Data.Bool.AllAny
namespace Peanlib.BoolListQuantifiersExact
open Peanlib.ListBoolCount
open Peanlib.FinCountClean hiding Cert
abbrev Cert := Peanlib.ListBoolCount.Cert

theorem countHead {α:Type u} (p:α → Bool) (a:α) (l:List α) : (a::l).countP p=bit p a+l.countP p :=
  (countTally p (a::l)).trans ((tallyCons p a l l.length).trans (congrArg (Nat.add (bit p a)) (countTally p l).symm))
theorem allCount (c:Cert) {α:Type u} (p:α → Bool) (l:List α) : l.all p=true ↔ l.countP p=l.length := by
  induction l with
  | nil=>exact ⟨fun _=>rfl,fun _=>rfl⟩
  | cons a l ih=>
    cases hp:p a with
    | false=>
      constructor
      · intro h;change (p a&&l.all p)=true at h;rw [hp] at h;exact False.elim (Bool.noConfusion h)
      · intro h
        have head:=countHead p a l
        unfold bit at head
        rw [hp,if_neg Bool.noConfusion,Nat.zero_add] at head
        have e:l.countP p=l.length+1:=head.symm.trans h
        have bound:=countBound c p l
        rw [e] at bound
        exact False.elim (Nat.not_succ_le_self l.length bound)
    | true=>
      have head:=countHead p a l
      unfold bit at head
      rw [hp,if_pos rfl,Nat.one_add] at head
      constructor
      · intro h
        change (p a&&l.all p)=true at h
        rw [hp] at h
        exact head.trans (congrArg Nat.succ (ih.mp h))
      · intro h
        change (p a&&l.all p)=true
        rw [hp]
        exact ih.mpr (Nat.succ.inj (head.symm.trans h))

theorem allTruth (c:Cert) {α:Type u} (p:α → Bool) (l:List α) : l.all p=true ↔ ∀ a∈l,p a=true := by
 constructor
 · intro h a ha
   have eq: l.countP p=l.length:=(allCount c p l).mp h
   cases hp:p a with
   | true=>rfl
   | false=>exact False.elim (Nat.ne_of_lt ((ltLength c l p).mpr ⟨a,ha,hp⟩) eq)
 · intro h;exact (allCount c p l).mpr (fullEq c p l h)

theorem anyNotAll {α:Type u} (p:α → Bool) (l:List α) : l.any p= !(l.all (fun a=>!p a)) := by
 induction l with
 | nil=>rfl
 | cons a l ih=>
   change (p a||l.any p)= !( (!p a)&&l.all (fun a=>!p a))
   rw [ih]
   cases p a <;> cases l.all (fun a=>!p a) <;> rfl

theorem anyTruth (c:Cert) {α:Type u} (p:α → Bool) (l:List α) : l.any p=true ↔ ∃ a∈l,p a=true := by
 rw [anyNotAll]
 constructor
 · intro h
   have ne:¬l.all (fun a=>!p a)=true:=fun e=>Bool.noConfusion (e ▸ h)
   have hcount: l.countP (fun a=>!p a)≠l.length:=fun eq=>ne ((allCount c (fun a=>!p a) l).mpr eq)
   have lt:=Nat.lt_of_le_of_ne (countBound c (fun a=>!p a) l) hcount
   obtain ⟨a,ha,hp⟩:=(ltLength c l (fun a=>!p a)).mp lt
   have hpa:p a=true:=by
     cases he:p a with
     | true=>rfl
     | false=>rw [he] at hp;exact False.elim (Bool.noConfusion hp)
   exact ⟨a,ha,hpa⟩
 · intro h;obtain ⟨a,ha,hp⟩:=h
   have hp':(!p a)=false:=by rw [hp];rfl
   have lt: l.countP (fun a=>!p a)<l.length:=(ltLength c l (fun a=>!p a)).mpr ⟨a,ha,hp'⟩
   have ne:¬l.all (fun a=>!p a)=true:=fun h=>Nat.ne_of_lt lt ((allCount c (fun a=>!p a) l).mp h)
   cases he:l.all (fun a=>!p a) with
   | false=>rfl
   | true=>exact False.elim (ne he)

theorem allProp (c:Cert) {α:Type u} (p:α → Prop) [DecidablePred p] (l:List α) : l.all (fun a=>decide (p a))=true ↔ ∀ a∈l,p a := by
 constructor
 · intro h a ha;exact of_decide_eq_true ((allTruth c (fun a=>decide (p a)) l).mp h a ha)
 · intro h;exact (allTruth c (fun a=>decide (p a)) l).mpr (fun a ha=>decide_eq_true (h a ha))

theorem anyProp (c:Cert) {α:Type u} (p:α → Prop) [DecidablePred p] (l:List α) : l.any (fun a=>decide (p a))=true ↔ ∃ a∈l,p a := by
 constructor
 · intro h;obtain ⟨a,ha,e⟩:=(anyTruth c (fun a=>decide (p a)) l).mp h;exact ⟨a,ha,of_decide_eq_true e⟩
 · intro h;obtain ⟨a,ha,e⟩:=h;exact (anyTruth c (fun a=>decide (p a)) l).mpr ⟨a,ha,decide_eq_true e⟩

theorem anyMem (c:Cert) {α:Type u} (p:α → Bool) (l:List α) (a:α) (ha:a∈l) (h:p a=true):l.any p=true := (anyTruth c p l).mpr ⟨a,ha,h⟩
end Peanlib.BoolListQuantifiersExact
#print axioms Peanlib.BoolListQuantifiersExact.countHead
#print axioms Peanlib.BoolListQuantifiersExact.allCount
#print axioms Peanlib.BoolListQuantifiersExact.allTruth
#print axioms Peanlib.BoolListQuantifiersExact.anyNotAll
#print axioms Peanlib.BoolListQuantifiersExact.anyTruth
#print axioms Peanlib.BoolListQuantifiersExact.allProp
#print axioms Peanlib.BoolListQuantifiersExact.anyProp
#print axioms Peanlib.BoolListQuantifiersExact.anyMem