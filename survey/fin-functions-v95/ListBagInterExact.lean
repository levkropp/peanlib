import ListCountErase
import ListBagClean
import Mathlib.Data.List.Lattice
namespace Peanlib.ListBagInterExact
open Peanlib.ListCountErase Peanlib.ListNodupCount Peanlib.ListDedupCount Peanlib.ListBagClean
abbrev Cert := Peanlib.ListCountErase.Cert
set_option linter.style.haveILetI false

theorem countPositiveMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) (h:1≤l.count a) : a∈l := by
  cases memOrNot a l with
  | inl h=>exact h
  | inr hn=>exact False.elim (Nat.not_succ_le_zero _ (((countZero (listCert c) a l).mpr hn) ▸ h))
theorem elemPositive (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : l.elem a=true↔1≤l.count a :=
  ⟨fun h=>lower (listCert c) a l ((elemIff a l).mp h),fun h=>(elemIff a l).mpr (countPositiveMem c a l h)⟩
theorem elemZero (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) (h:l.count a=0) : l.elem a=false := by
  cases e:l.elem a with
  | false=>rfl
  | true=>exact False.elim (Nat.not_succ_le_zero _ (h ▸ (elemPositive c a l).mp e))
theorem bagPositive (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:1≤r.count a) :
    bagCF (a::l) r=a::bagCF l (r.erase a) := by
  have e: r.elem a=true:=(elemPositive c a r).mpr h
  cases r with
  | nil=>exact False.elim (Nat.not_succ_le_zero _ h)
  | cons b r=>
    change (if (b::r).elem a then a::bagCF l ((b::r).erase a) else bagCF l (b::r)) = _
    rw [if_pos e]
theorem bagZero (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:r.count a=0) :
    bagCF (a::l) r=bagCF l r := by
  have e:=elemZero c a r h
  cases r with
  | nil=>cases l <;> rfl
  | cons b r=>
    change (if (b::r).elem a then a::bagCF l ((b::r).erase a) else bagCF l (b::r)) = _
    rw [if_neg (fun ht=>Bool.noConfusion (e.symm.trans ht))]
theorem consMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∈r) :
    bagCF (a::l) r=a::bagCF l (r.erase a) := bagPositive c a l r (lower (listCert c) a r h)
theorem consNotMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∉r) :
    bagCF (a::l) r=bagCF l r := bagZero c a l r ((countZero (listCert c) a r).mpr h)
theorem consIf (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l r:List α) :
    bagCF (a::l) r=@ite (List α) (a∈r) (decMemCF a r) (a::bagCF l (r.erase a)) (bagCF l r) := by
  letI := decMemCF a r
  by_cases h:a∈r
  · rw [if_pos h];exact consMem c a l r h
  · rw [if_neg h];exact consNotMem c a l r h

theorem minRight {a b:Nat} (h:b≤a) : Nat.min a b=b := by
  by_cases e:a≤b
  · exact (Nat.min_eq_left e).trans (Nat.le_antisymm e h)
  · exact if_neg e
theorem minLELeft (a b:Nat) : Nat.min a b≤a := by
  by_cases h:a≤b
  · exact (show Nat.min a b=a from Nat.min_eq_left h).symm ▸ Nat.le_refl _
  · exact (show Nat.min a b=b from if_neg h).symm ▸ Nat.le_of_lt (Nat.lt_of_not_ge h)
theorem minLERight (a b:Nat) : Nat.min a b≤b := by
  by_cases h:a≤b
  · exact (show Nat.min a b=a from Nat.min_eq_left h).symm ▸ h
  · exact (show Nat.min a b=b from if_neg h).symm ▸ Nat.le_refl _
theorem leMin {a b k:Nat} (h:k≤a) (g:k≤b) : k≤Nat.min a b := by
  by_cases e:a≤b
  · exact (show Nat.min a b=a from Nat.min_eq_left e).symm ▸ h
  · exact (show Nat.min a b=b from if_neg e).symm ▸ g
theorem minSucc (a b:Nat) : Nat.min (a+1) (b+1)=Nat.min a b+1 := by
  by_cases h:a≤b
  · exact (show Nat.min (a+1) (b+1)=a+1 from Nat.min_eq_left (Nat.succ_le_succ h)).trans (congrArg Nat.succ (show Nat.min a b=a from Nat.min_eq_left h)).symm
  · have hn:b≤a:=Nat.le_of_lt (Nat.lt_of_not_ge h)
    exact (minRight (Nat.succ_le_succ hn)).trans (congrArg Nat.succ (minRight hn)).symm
theorem minDec {n:Nat} (a:Nat) (h:1≤n) : 1+Nat.min a (n-1)=Nat.min (1+a) n := by
  cases n with
  | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n=>rw [Nat.succ_sub_succ,Nat.sub_zero,Nat.one_add,Nat.one_add];exact (minSucc a n).symm
theorem bagCount (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) :
    (bagCF l r).count a=Nat.min (l.count a) (r.count a) := by
  induction l generalizing r with
  | nil=>exact (show Nat.min 0 (r.count a)=0 from Nat.min_eq_left (Nat.zero_le _)).symm
  | cons b l ih=>
    letI := decMemCF b r
    by_cases hb:b∈r
    · rw [consMem c b l r hb,countStep,ih,eraseSingle c,countStep]
      by_cases e:b==a
      · rw [if_pos e];exact minDec _ (lower (listCert c) a r ((eq_of_beq e) ▸ hb))
      · rw [if_neg e]
        exact (Nat.zero_add _).trans ((congrArg (Nat.min (l.count a)) (Nat.sub_zero _)).trans (congrArg (fun n=>Nat.min n (r.count a)) (Nat.zero_add _)).symm)
    · rw [consNotMem c b l r hb,ih,countStep]
      by_cases e:b==a
      · have ha:a∉r:=fun x=>hb ((eq_of_beq e).symm ▸ x)
        rw [(countZero (listCert c) a r).mpr ha,if_pos e]
        exact (minRight (Nat.zero_le _)).trans (minRight (Nat.zero_le _)).symm
      · rw [if_neg e,Nat.zero_add]
theorem bagMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) :
    a∈bagCF l r↔a∈l ∧ a∈r := by
  constructor
  · intro h
    have q:=lower (listCert c) a (bagCF l r) h
    rw [bagCount c] at q
    exact ⟨countPositiveMem c a l (Nat.le_trans q (minLELeft _ _)),countPositiveMem c a r (Nat.le_trans q (minLERight _ _))⟩
  · intro h
    apply countPositiveMem c
    rw [bagCount c]
    exact leMin (lower (listCert c) a l h.1) (lower (listCert c) a r h.2)
theorem nodupLeft (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (h:l.Nodup) : (bagCF l r).Nodup := by
  apply boundNodup (listCert c);intro a;rw [bagCount c]
  exact Nat.le_trans (minLELeft _ _) (nodupBound (listCert c) l h a)
theorem nodupRight (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (h:r.Nodup) : (bagCF l r).Nodup := by
  apply boundNodup (listCert c);intro a;rw [bagCount c]
  exact Nat.le_trans (minLERight _ _) (nodupBound (listCert c) r h a)
theorem bagSublist (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) : (bagCF l r).Sublist l := by
  induction l generalizing r with
  | nil=>exact .slnil
  | cons a l ih=>cases e:r.count a with
    | zero=>rw [bagZero c a l r e];exact .cons a (ih _)
    | succ n=>rw [bagPositive c a l r (e.symm ▸ Nat.succ_le_succ (Nat.zero_le n))];exact .cons_cons a (ih _)
theorem noMemNil {α:Type u} (l:List α) (h:∀ a,a∉l) : l=[] := by cases l with | nil=>rfl | cons a l=>exact False.elim (h a (.head _))
theorem bagDisjoint (c:Cert) {α:Type u} [DecidableEq α] (l r:List α) : bagCF l r=[]↔l.Disjoint r := by
  constructor
  · intro e a hl hr;exact (show a∉([]:List α) from fun h=>nomatch h) (e ▸ (bagMem c a l r).mpr ⟨hl,hr⟩)
  · intro h;apply noMemNil;intro a hm;have e:=(bagMem c a l r).mp hm;exact h e.1 e.2
end Peanlib.ListBagInterExact
#print axioms Peanlib.ListBagInterExact.consMem
#print axioms Peanlib.ListBagInterExact.consNotMem
#print axioms Peanlib.ListBagInterExact.consIf
#print axioms Peanlib.ListBagInterExact.bagCount
#print axioms Peanlib.ListBagInterExact.bagMem
#print axioms Peanlib.ListBagInterExact.nodupLeft
#print axioms Peanlib.ListBagInterExact.nodupRight
#print axioms Peanlib.ListBagInterExact.bagSublist
#print axioms Peanlib.ListBagInterExact.bagDisjoint
