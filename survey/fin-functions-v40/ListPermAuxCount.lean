import ListCountMap
import Mathlib.Data.List.Permutation
namespace Peanlib.ListPermAuxCount
set_option linter.style.haveILetI false
open Peanlib.ListNodupCount
open Peanlib.ListCountMap
open Peanlib.ListCountErase
theorem mapOrigin {α:Type u} {β:Type v} (f:α→β) (l:List α) (b:β) (h:b∈l.map f) : ∃ a∈l,f a=b := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons a l ih =>
    change b∈f a::l.map f at h
    cases h with
    | head=>exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h' =>
      obtain ⟨x,hx,e⟩:=ih h'; exact ⟨x,List.Mem.tail _ hx,e⟩

theorem listBeqRefl {α:Type u} [BEq α] [LawfulBEq α] (l:List α) : (l==l)=true := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change ((a==a) && (l==l))=true
    rw [beq_self_eq_true a,ih]; rfl
theorem listEqOfBeq {α:Type u} [BEq α] [LawfulBEq α] (l1 l2:List α) (h:(l1==l2)=true) : l1=l2 := by
  induction l1 generalizing l2 with
  | nil=>cases l2 with | nil=>rfl | cons b l2=>exact False.elim (Bool.noConfusion h)
  | cons a l1 ih =>
    cases l2 with
    | nil=>exact False.elim (Bool.noConfusion h)
    | cons b l2 =>
      change ((a==b) && (l1==l2))=true at h
      by_cases e:a==b
      · rw [e] at h
        exact (congrArg (fun z=>z::l1) (eq_of_beq e)).trans (congrArg (List.cons b) (ih l2 h))
      · have he:(a==b)=false:=by cases hh:a==b; rfl; exact False.elim (e hh)
        rw [he] at h
        exact False.elim (Bool.noConfusion h)
theorem listLawful {α:Type u} [BEq α] [LawfulBEq α] : LawfulBEq (List α) :=
  { rfl := listBeqRefl _, eq_of_beq := fun h=>listEqOfBeq _ _ h }
theorem auxCount (c:Peanlib.ListCountErase.Cert) {α:Type u} [DecidableEq α] (l:List α) (x:α) :
    (List.permutations'Aux x l).count (x::l)=(l.takeWhile (fun y=>decide (x=y))).length+1 := by
  letI : LawfulBEq (List α) := listLawful
  induction l with
  | nil =>
    change ([ [x] ]:List (List α)).count [x]=1
    rw [countStep,if_pos (beq_self_eq_true _)]; rfl
  | cons y l ih =>
    change ((x::y::l)::(List.permutations'Aux x l).map (List.cons y)).count (x::y::l)=_
    rw [countStep,if_pos (beq_self_eq_true _)]
    by_cases h:x=y
    · subst y
      have hc:=countMap c (List.permutations'Aux x l) (List.cons x) (fun s t e=> (List.cons.inj e).2) (x::l)
      rw [hc,ih]
      change 1+((l.takeWhile (fun y=>decide (x=y))).length+1)=(match decide (x=x) with | true=>x::l.takeWhile (fun y=>decide (x=y)) | false=>[]).length+1
      rw [decide_eq_true rfl, Nat.one_add]; rfl
    · have hn:(x::y::l)∉(List.permutations'Aux x l).map (List.cons y) := by
        intro hm
        obtain ⟨s,hs,e⟩:=mapOrigin (List.cons y) _ _ hm
        exact h (List.cons.inj e).1.symm
      rw [(countZero (listCert c) (x::y::l) _).mpr hn]
      change 1=(match decide (x=y) with | true=>y::l.takeWhile (fun z=>decide (x=z)) | false=>[]).length+1
      rw [decide_eq_false h]; rfl
end Peanlib.ListPermAuxCount
#print axioms Peanlib.ListPermAuxCount.mapOrigin
#print axioms Peanlib.ListPermAuxCount.listBeqRefl
#print axioms Peanlib.ListPermAuxCount.listEqOfBeq
#print axioms Peanlib.ListPermAuxCount.listLawful
#print axioms Peanlib.ListPermAuxCount.auxCount


