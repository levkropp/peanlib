import ListCountErase
import Mathlib.Data.List.Perm.Subperm
namespace Peanlib.ListSubpermCount
open Peanlib.ListCountErase
open Peanlib.ListNodupCount
open Peanlib.ListDedupCount
open Peanlib.FinTableBase
set_option linter.style.haveILetI false
theorem permRefl {α:Type u} (l:List α) : l.Perm l := by induction l with | nil=>exact List.Perm.nil | cons b l ih=>exact List.Perm.cons b ih
theorem permSymm {α:Type u} {l1 l2:List α} (h:l1.Perm l2) : l2.Perm l1 := by
  induction h with
  | nil=>exact List.Perm.nil
  | cons x h ih=>exact List.Perm.cons x ih
  | swap x y l=>exact List.Perm.swap y x l
  | trans _ _ ih1 ih2=>exact List.Perm.trans ih2 ih1
theorem erasePerm {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (h:a∈l) :
    (a::l.erase a).Perm l := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons b l ih =>
    by_cases e:b==a
    · have he:b=a:=eq_of_beq e
      change (a::(match b==a with | true=>l | false=>b::l.erase a)).Perm (b::l)
      rw [e,he]
    · have hm:a∈l := by cases h with
        | head=>exact False.elim (e (beq_self_eq_true _))
        | tail _ hh=>exact hh
      change (a::(match b==a with | true=>l | false=>b::l.erase a)).Perm (b::l)
      have hf:(b==a)=false:=by cases hh:b==a; rfl; exact False.elim (e hh)
      rw [hf]
      exact List.Perm.trans (List.Perm.swap b a _) (List.Perm.cons b (ih hm))
theorem cancelStep (k n m:Nat) (h:k+n≤k+m) : n≤m := by
  obtain ⟨d,hd⟩:=Nat.le.dest h
  have e:k+(n+d)=k+m := (Nat.add_assoc _ _ _).symm.trans hd
  exact Nat.le.intro ((undo k (n+d)).symm.trans ((congrArg (fun z=>z-k) e).trans (undo k m)))
theorem countSubpermConverse (c:Peanlib.ListCountErase.Cert) {α:Type u} [BEq α] [LawfulBEq α] (l1 l2:List α) (h:∀ a,l1.count a≤l2.count a) :
    l1.Subperm l2 := by
  induction l2 generalizing l1 with
  | nil =>
    cases l1 with
    | nil=>exact ⟨[],List.Perm.nil,List.Sublist.slnil⟩
    | cons b l1 =>
      have hb:=h b
      rw [countStep,if_pos (beq_self_eq_true b)] at hb
      exact False.elim (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right 1 _) hb))
  | cons b l2 ih =>
    cases memOrNot b l1 with
    | inl hm =>
      have hl:∀ a,(l1.erase b).count a≤l2.count a := by
        intro a
        have ha:=h a
        rw [countStep] at ha
        rw [eraseSingle c]
        by_cases hb:b==a
        · have h' : l1.count a-1≤l2.count a := by
            rw [if_pos hb] at ha
            have hu:(l1.count a-1)+1≤l1.count a := by
              have eq : b=a:=eq_of_beq hb
              have hp:=lower (listCert c) a l1 (eq ▸ hm)
              obtain ⟨z,hz⟩:=Nat.le.dest hp
              have e : l1.count a=z+1 := hz.symm.trans (Nat.add_comm 1 z)
              rw [e]
              exact Nat.le_refl _
            exact cancelStep 1 _ _ (Nat.le_trans ((Nat.add_comm _ _) ▸ hu) ha)
          rw [if_pos hb]; exact h'
        · rw [if_neg hb,Nat.zero_add] at ha; rw [if_neg hb,Nat.sub_zero]; exact ha
      obtain ⟨m,hp,hs⟩:=ih (l1.erase b) hl
      exact ⟨b::m,List.Perm.trans (List.Perm.cons b hp) (erasePerm l1 b hm),List.Sublist.cons_cons b hs⟩
    | inr hm =>
      have hl:∀ a,l1.count a≤l2.count a := by
        intro a
        by_cases hb:b==a
        · have e:b=a:=eq_of_beq hb
          have hn:a∉l1 := fun hh=>hm (e.symm ▸ hh)
          rw [(countZero (listCert c) a l1).mpr hn];exact Nat.zero_le _
        · have ha:=h a;rw [countStep,if_neg hb,Nat.zero_add] at ha; exact ha
      obtain ⟨m,hp,hs⟩:=ih l1 hl
      exact ⟨m,hp,List.Sublist.cons b hs⟩
theorem subpermIff (c:Peanlib.ListCountErase.Cert) {α:Type u} [DecidableEq α] (l1 l2:List α) :
    l1.Subperm l2↔∀ a,l1.count a≤l2.count a := ⟨fun h a=>countSubperm a h,countSubpermConverse c l1 l2⟩
theorem permConverse (c:Peanlib.ListCountErase.Cert) {α:Type u} [BEq α] [LawfulBEq α] (l1 l2:List α) (h:∀ a,l1.count a=l2.count a) :
    l1.Perm l2 := by
  induction l2 generalizing l1 with
  | nil =>
    cases l1 with
    | nil=>exact List.Perm.nil
    | cons b l1 =>
      have hb:=h b;rw [countStep,if_pos (beq_self_eq_true b)] at hb
      exact False.elim (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_of_eq hb)))
  | cons b l2 ih =>
    have hm:b∈l1 := by
      cases memOrNot b l1 with
      | inl hm=>exact hm
      | inr hn=>
        have hb:=h b;rw [countStep,if_pos (beq_self_eq_true b),(countZero (listCert c) b l1).mpr hn] at hb
        exact False.elim (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_of_eq hb.symm)))
    have hl:∀ a,(l1.erase b).count a=l2.count a := by
      intro a
      have he:=h a
      rw [countStep] at he
      rw [eraseSingle c,he]
      exact undo _ _
    exact List.Perm.trans (permSymm (erasePerm l1 b hm)) (List.Perm.cons b (ih _ hl))
end Peanlib.ListSubpermCount
#print axioms Peanlib.ListSubpermCount.permRefl
#print axioms Peanlib.ListSubpermCount.permSymm
#print axioms Peanlib.ListSubpermCount.erasePerm
#print axioms Peanlib.ListSubpermCount.cancelStep
#print axioms Peanlib.ListSubpermCount.countSubpermConverse
#print axioms Peanlib.ListSubpermCount.subpermIff
#print axioms Peanlib.ListSubpermCount.permConverse

namespace Peanlib.ListSubpermCount
open Peanlib.ListCountErase
open Peanlib.ListNodupCount
theorem countReplicate {α:Type u} [BEq α] (a b:α) (n:Nat) :
    (List.replicate n b).count a=if b==a then n else 0 := by
  induction n with
  | zero=>cases h:b==a <;> rfl
  | succ n ih=>
    change (b::List.replicate n b).count a=_
    rw [countStep,ih]
    by_cases h:b==a
    · rw [if_pos h,if_pos h,if_pos h];exact Nat.one_add _
    · rw [if_neg h,if_neg h,if_neg h]
theorem countAppend {α:Type u} [BEq α] (a:α) (l1 l2:List α) :
    (l1++l2).count a=l1.count a+l2.count a := by
  induction l1 with
  | nil=>exact (Nat.zero_add _).symm
  | cons b l1 ih=>
    change (b::(l1++l2)).count a=(b::l1).count a+l2.count a
    rw [countStep,ih,countStep]
    exact (Nat.add_assoc _ _ _).symm
theorem pairCounts {α:Type u} [BEq α] (x a b:α) (m n:Nat) :
    (List.replicate m a++List.replicate n b).count x=(if a==x then m else 0)+(if b==x then n else 0) :=
  (countAppend x _ _).trans ((congrArg (fun z=>z+(List.replicate n b).count x) (countReplicate x a m)).trans (congrArg (Nat.add _) (countReplicate x b n)))
theorem pairCountA {α:Type u} [BEq α] [LawfulBEq α] (a b:α) (m n:Nat) (h:a≠b) :
    (List.replicate m a++List.replicate n b).count a=m := by
  rw [pairCounts,if_pos (beq_self_eq_true a),if_neg (fun he=>h (eq_of_beq he).symm),Nat.add_zero]
theorem pairCountB {α:Type u} [BEq α] [LawfulBEq α] (a b:α) (m n:Nat) (h:a≠b) :
    (List.replicate m a++List.replicate n b).count b=n := by
  rw [pairCounts,if_pos (beq_self_eq_true b),if_neg (fun he=>h (eq_of_beq he)),Nat.zero_add]
theorem pairCountNo {α:Type u} [BEq α] [LawfulBEq α] (x a b:α) (m n:Nat) (ha:x≠a) (hb:x≠b) :
    (List.replicate m a++List.replicate n b).count x=0 := by
  rw [pairCounts,if_neg (fun he=>ha (eq_of_beq he).symm),if_neg (fun he=>hb (eq_of_beq he).symm)]
theorem permReplicatePair (c:Peanlib.ListCountErase.Cert) {α:Type u} [DecidableEq α] (l:List α) (a b:α) (m n:Nat) (h:a≠b) :
    l.Perm (List.replicate m a++List.replicate n b) ↔ l.count a=m ∧ l.count b=n ∧ l⊆[a,b] := by
  constructor
  · intro hp
    refine ⟨(countPerm a hp).trans (pairCountA a b m n h),(countPerm b hp).trans (pairCountB a b m n h),?_⟩
    intro x hx
    by_cases ha:x=a
    · exact ha.symm ▸ List.Mem.head _
    · by_cases hb:x=b
      · exact hb.symm ▸ List.Mem.tail a (List.Mem.head _)
      · exact False.elim ((countZero (listCert c) x l).mp ((countPerm x hp).trans (pairCountNo x a b m n ha hb)) hx)
  · intro hh
    apply permConverse c
    intro x
    by_cases ha:x=a
    · exact ha.symm ▸ hh.1.trans (pairCountA a b m n h).symm
    · by_cases hb:x=b
      · exact hb.symm ▸ hh.2.1.trans (pairCountB a b m n h).symm
      · have hn:x∉l := by
          intro hx
          have hw:=hh.2.2 hx
          cases hw with
          | head=>exact ha rfl
          | tail _ hw' =>
            cases hw' with
            | head=>exact hb rfl
            | tail _ hw''=>exact nomatch hw''
        exact ((countZero (listCert c) x l).mpr hn).trans (pairCountNo x a b m n ha hb).symm
end Peanlib.ListSubpermCount
#print axioms Peanlib.ListSubpermCount.countReplicate
#print axioms Peanlib.ListSubpermCount.countAppend
#print axioms Peanlib.ListSubpermCount.pairCounts
#print axioms Peanlib.ListSubpermCount.pairCountA
#print axioms Peanlib.ListSubpermCount.pairCountB
#print axioms Peanlib.ListSubpermCount.pairCountNo
#print axioms Peanlib.ListSubpermCount.permReplicatePair

