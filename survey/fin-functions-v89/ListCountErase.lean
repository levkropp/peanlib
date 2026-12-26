import ListDedupCount
import ListEraseIndex
namespace Peanlib.ListCountErase
open Peanlib.FinTableBase
open Peanlib.FinCountClean
open Peanlib.FinSumClean hiding Cert
open Peanlib.ListBoolCount hiding Cert
open Peanlib.ListEraseIndex
open Peanlib.ListNodupCount
open Peanlib.ListDedupCount
set_option linter.style.haveILetI false
abbrev Cert := NPair Peanlib.FinSumClean.Cert Peanlib.ListBoolCount.Cert
theorem sumCert (c:Cert) : Peanlib.FinSumClean.Cert := fun no=>c (fun x _=>x no)
theorem listCert (c:Cert) : Peanlib.ListBoolCount.Cert := fun no=>c (fun _ x=>x no)
def mask (F:Nat→Nat) (k j:Nat) : Nat := if j=k then 0 else F j
theorem bitHit {α:Type u} (p:α→Bool) (a:α) (h:bit p a=1) : p a=true := by
  cases e:p a with
  | false => exact False.elim (Nat.noConfusion ((if_neg (fun ht=>Bool.noConfusion (e.symm.trans ht))).symm.trans h))
  | true => rfl
theorem bitMiss {α:Type u} (p:α→Bool) (a:α) (h:bit p a≠1) : p a=false := by
  cases e:p a with
  | false=>rfl
  | true=>exact False.elim (h (if_pos e))
theorem firstMark {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (h:a∈l) :
    ∃ k,k<l.length ∧ readBool (fun b=>b==a) l k=1 ∧ ∀ j<k,readBool (fun b=>b==a) l j≠1 := by
  induction l with
  | nil => exact False.elim (nomatch h)
  | cons b l ih =>
    by_cases e:b==a
    · exact ⟨0,Nat.succ_pos _,if_pos e,fun j hj=>False.elim (Nat.not_lt_zero _ hj)⟩
    · have hm:a∈l := by cases h with
        | head => exact False.elim (e (beq_self_eq_true _))
        | tail _ h'=>exact h'
      obtain ⟨k,hk,hit,prior⟩:=ih hm
      refine ⟨k+1,Nat.succ_lt_succ hk,hit,?_⟩
      intro j hj
      cases j with
      | zero => exact fun h=>Nat.noConfusion ((if_neg e).symm.trans h)
      | succ j=>exact prior j (Nat.lt_of_succ_lt_succ hj)
theorem markedValue {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (p:α→Bool) (a:α) (k:Nat)
    (hk:k<l.length) (hit:readBool (fun b=>b==a) l k=1) : readBool p l k=bit p a := by
  induction l generalizing k with
  | nil=>exact False.elim (Nat.not_lt_zero _ hk)
  | cons b l ih =>
    cases k with
    | zero => exact congrArg (bit p) (eq_of_beq (bitHit (fun b=>b==a) b hit))
    | succ k=>exact ih k (Nat.lt_of_succ_lt_succ hk) hit
theorem countPStep {α:Type u} (p:α→Bool) (b:α) (l:List α) : (b::l).countP p=bit p b+l.countP p :=
  (countTally p (b::l)).trans ((tallyCons p b l l.length).trans (congrArg (Nat.add (bit p b)) (countTally p l).symm))
theorem maskZeroShift (F:Nat→Nat) (j:Nat) : mask F 0 (j+1)=F (j+1) := rfl
theorem maskSuccShift (F:Nat→Nat) (k j:Nat) : mask F (k+1) (j+1)=mask (fun j=>F (j+1)) k j := by
  unfold mask
  by_cases h:j=k
  · rw [if_pos (congrArg Nat.succ h),if_pos h]
  · rw [if_neg (fun e=>h (Nat.succ.inj e)),if_neg h]
theorem eraseMask {α:Type u} [BEq α] [LawfulBEq α] (p:α→Bool) (l:List α) (a:α) (k:Nat) (hk:k<l.length)
    (hit:readBool (fun b=>b==a) l k=1) (prior:∀ j<k,readBool (fun b=>b==a) l j≠1) :
    (l.erase a).countP p=tally (mask (readBool p l) k) l.length := by
  induction l generalizing k with
  | nil => exact False.elim (Nat.not_lt_zero _ hk)
  | cons b l ih =>
    cases k with
    | zero =>
      have hb:=bitHit (fun b=>b==a) b hit
      change (match b==a with | true=>l | false=>b::l.erase a).countP p=tally (mask (readBool p (b::l)) 0) (l.length+1)
      rw [hb,ListEraseIndex.tallyHead]
      change l.countP p=0+tally (fun j=>mask (readBool p (b::l)) 0 (j+1)) l.length
      exact (countTally p l).trans ((Nat.zero_add _).symm.trans (congrArg (Nat.add 0) (tallyCongr (readBool p l) (fun j=>mask (readBool p (b::l)) 0 (j+1)) l.length (fun j _=>(maskZeroShift (readBool p (b::l)) j).symm))))
    | succ k =>
      have hb:=bitMiss (fun b=>b==a) b (prior 0 (Nat.succ_pos k))
      change (match b==a with | true=>l | false=>b::l.erase a).countP p=tally (mask (readBool p (b::l)) (k+1)) (l.length+1)
      rw [hb,countPStep,ih k (Nat.lt_of_succ_lt_succ hk) hit (fun j hj=>prior (j+1) (Nat.succ_lt_succ hj)),ListEraseIndex.tallyHead]
      exact congrArg (Nat.add (bit p b)) (tallyCongr (mask (readBool p l) k) (fun j=>mask (readBool p (b::l)) (k+1) (j+1)) l.length (fun j _=>(maskSuccShift (readBool p (b::l)) k j).symm))
theorem maskCode (F:Nat→Nat) (n k:Nat) {a b e f:Nat} (t:Table a b n F) (u:Table e f n (mask F k)) :
    Relation a b e f n k (F k) := by
  intro j x y hj hx hy no
  have ex:=cellUnique hx (t j hj)
  have ey:=cellUnique hy (u j hj)
  apply no
  · intro h; subst j
    exact ex.trans ((Nat.zero_add _).symm.trans (congrArg (fun z=>z+F k) (ey.trans (if_pos rfl)).symm))
  · intro h
    exact ex.trans (ey.trans (if_neg h)).symm
theorem maskDelta (c:Peanlib.FinSumClean.Cert) (F:Nat→Nat) (n k:Nat) (hk:k<n) :
    tally F n=tally (mask F k) n+F k := by
  apply Decidable.byContradiction
  intro no
  let G:=mask F k
  apply tableExists (sumAppend c) F n
  intro a ha; apply ha; intro b t
  apply tableExists (sumAppend c) (tally F) (n+1)
  intro x hx; apply hx; intro y u
  apply tableExists (sumAppend c) G n
  intro e he; apply he; intro f v
  apply tableExists (sumAppend c) (tally G) (n+1)
  intro g hg; apply hg; intro h w
  exact deltaLaw c a b x y e f g h n k (F k) (stepsCode F t u) (stepsCode G v w)
    (u 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (w 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (maskCode F n k t v)
    n (tally G n) (tally F n) ((nLeIff _ _).mpr (Nat.le_refl _))
    (w n ((nLtIff _ _).mpr (Nat.lt_succ_self n))) (u n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))
    (fun _ changed=>no (changed ((nLtIff _ _).mpr hk)))
theorem eraseNo {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (h:a∉l) : l.erase a=l := by
  induction l with
  | nil=>rfl
  | cons b l ih =>
    have hb:(b==a)=false := by
      cases e:b==a with
      | false=>rfl
      | true=>exact False.elim (h ((eq_of_beq e) ▸ List.Mem.head _))
    change (match b==a with | true=>l | false=>b::l.erase a)=_
    rw [hb,ih (fun h'=>h (List.Mem.tail _ h'))]
theorem eraseCountDelta (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (p:α→Bool) (l:List α) (a:α) (ha:a∈l) :
    l.countP p=(l.erase a).countP p+bit p a := by
  obtain ⟨k,hk,hit,prior⟩:=firstMark l a ha
  exact (countTally p l).trans ((maskDelta (sumCert c) (readBool p l) l.length k hk).trans
    ((congrArg (fun z=>z+readBool p l k) (eraseMask p l a k hk hit prior).symm).trans (congrArg (Nat.add ((l.erase a).countP p)) (markedValue l p a k hk hit))))
def eraseDecision {α:Type u} [BEq α] [LawfulBEq α] (p:α→Bool) (l:List α) (a:α) : Decidable (a∈l ∧ p a=true) :=
  @instDecidableAnd (a∈l) (p a=true) (decMemCF a l) (instDecidableEqBool _ _)
theorem eraseCount (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (p:α→Bool) (l:List α) (a:α) :
    (l.erase a).countP p=l.countP p-@ite Nat (a∈l ∧ p a=true) (eraseDecision p l a) 1 0 := by
  letI := decMemCF a l
  letI := eraseDecision p l a
  by_cases hm:a∈l
  · have h:=eraseCountDelta c p l a hm
    by_cases hp:p a
    · rw [if_pos ⟨hm,hp⟩]
      have e := h.trans (congrArg (Nat.add ((l.erase a).countP p)) (if_pos hp))
      exact (congrArg (fun z=>z-1) e).symm
    · rw [if_neg (fun h=>hp h.2),Nat.sub_zero]
      exact (h.trans ((congrArg (Nat.add ((l.erase a).countP p)) (if_neg hp)).trans (Nat.add_zero _))).symm
  · rw [eraseNo l a hm,if_neg (fun h=>hm h.1),Nat.sub_zero]
end Peanlib.ListCountErase
#print axioms Peanlib.ListCountErase.sumCert
#print axioms Peanlib.ListCountErase.listCert
#print axioms Peanlib.ListCountErase.bitHit
#print axioms Peanlib.ListCountErase.bitMiss
#print axioms Peanlib.ListCountErase.firstMark
#print axioms Peanlib.ListCountErase.markedValue
#print axioms Peanlib.ListCountErase.countPStep
#print axioms Peanlib.ListCountErase.maskZeroShift
#print axioms Peanlib.ListCountErase.maskSuccShift
#print axioms Peanlib.ListCountErase.eraseMask
#print axioms Peanlib.ListCountErase.maskCode
#print axioms Peanlib.ListCountErase.maskDelta
#print axioms Peanlib.ListCountErase.eraseNo
#print axioms Peanlib.ListCountErase.eraseCountDelta
#print axioms Peanlib.ListCountErase.eraseDecision
#print axioms Peanlib.ListCountErase.eraseCount

namespace Peanlib.ListCountErase
open Peanlib.ListNodupCount Peanlib.ListDedupCount
set_option linter.style.haveILetI false
theorem eraseSingle (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a b:α) :
    (l.erase b).count a=l.count a-(if b==a then 1 else 0) := by
  letI := decMemCF b l
  have h:=eraseCount c (fun x=>x==a) l b
  change (l.erase b).count a=l.count a-@ite Nat (b∈l ∧ (b==a)=true) (eraseDecision (fun x=>x==a) l b) 1 0 at h
  by_cases hb:b==a
  · by_cases hm:b∈l
    · exact h.trans (congrArg (fun z=>l.count a-z) ((if_pos ⟨hm,hb⟩).trans (if_pos hb).symm))
    · have hn:a∉l := fun hh=>hm ((eq_of_beq hb).symm ▸ hh)
      rw [eraseNo l b hm,(countZero (listCert c) a l).mpr hn,if_pos hb]
  · exact h.trans (congrArg (fun z=>l.count a-z) ((if_neg (fun h=>hb h.2)).trans (if_neg hb).symm))

theorem diffStepCF {α:Type u} [BEq α] [LawfulBEq α] (l1 l2:List α) (b:α) :
    l1.diff (b::l2)=(l1.erase b).diff l2 := by
  change (if l1.elem b then (l1.erase b).diff l2 else l1.diff l2)=_
  by_cases h:l1.elem b
  · exact if_pos h
  · exact (if_neg h).trans (congrArg (fun z:List α=>z.diff l2) (eraseNo l1 b (fun hm=>h ((elemIff b l1).mpr hm))).symm)
theorem subSubCF (x y z:Nat) : x-y-z=x-(y+z) := by
  induction z with
  | zero=>exact (Nat.sub_zero _).trans (congrArg (Nat.sub x) (Nat.add_zero y).symm)
  | succ z ih=>exact (Nat.sub_succ (x-y) z).trans ((congrArg Nat.pred ih).trans (Nat.sub_succ x (y+z)).symm)
theorem countDiff (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l1 l2:List α) :
    (l1.diff l2).count a=l1.count a-l2.count a := by
  induction l2 generalizing l1 with
  | nil=>rfl
  | cons b l2 ih=>
    rw [diffStepCF,ih,eraseSingle c,countStep]
    exact subSubCF _ _ _
end Peanlib.ListCountErase
#print axioms Peanlib.ListCountErase.eraseSingle
#print axioms Peanlib.ListCountErase.diffStepCF
#print axioms Peanlib.ListCountErase.subSubCF
#print axioms Peanlib.ListCountErase.countDiff
namespace Peanlib.ListCountErase
open Peanlib.ListNodupCount Peanlib.ListDedupCount Peanlib.FinTableBase Peanlib.ListBoolCount
theorem leSubCF {a b c:Nat} (h:a+b≤c) : a≤c-b := by
  obtain ⟨k,e⟩:=Nat.le.dest h
  have he:b+(a+k)=c := ((Nat.add_assoc b a k).symm.trans (congrArg (fun z=>z+k) (Nat.add_comm b a))).trans e
  exact (readSub he) ▸ Nat.le_add_right a k
theorem countPerm {α:Type u} [BEq α] (a:α) {l1 l2:List α} (h:l1.Perm l2) : l1.count a=l2.count a := by
  induction h with
  | nil=>rfl
  | cons b h ih=>exact (countStep a b _).trans ((congrArg (Nat.add _) ih).trans (countStep a b _).symm)
  | swap x y l =>
    rw [countStep a y, countStep a x, countStep a x, countStep a y]
    exact (Nat.add_assoc _ _ _).symm.trans ((congrArg (fun z=>z+l.count a) (Nat.add_comm _ _)).trans (Nat.add_assoc _ _ _))
  | trans _ _ ih1 ih2=>exact ih1.trans ih2
theorem countSublist {α:Type u} [BEq α] (a:α) {l1 l2:List α} (h:l1.Sublist l2) : l1.count a≤l2.count a := by
  induction h with
  | slnil=>exact Nat.le_refl _
  | cons b h ih=>exact Nat.le_trans ih ((countStep a b _).symm ▸ Nat.le_add_left _ _)
  | cons_cons b h ih =>
    rw [countStep a b,countStep a b]
    exact Nat.add_le_add_left ih _
theorem countSubperm {α:Type u} [BEq α] (a:α) {l1 l2:List α} (h:l1.Subperm l2) : l1.count a≤l2.count a := by
  obtain ⟨l,hp,hs⟩:=h
  exact (countPerm a hp) ▸ countSublist a hs
theorem countPDiffBounds (c:Peanlib.ListCountErase.Cert) {α:Type u} [BEq α] [LawfulBEq α] (p:α→Bool) (l1 l2:List α)
    (h:∀ a,l2.count a≤l1.count a) : (l1.diff l2).countP p=l1.countP p-l2.countP p := by
  induction l2 generalizing l1 with
  | nil=>rfl
  | cons b l2 ih =>
    have hm:b∈l1 := by
      cases memOrNot b l1 with
      | inl hm=>exact hm
      | inr hn=>
        have hb:=h b
        rw [countStep,if_pos (beq_self_eq_true b),(countZero (listCert c) b l1).mpr hn] at hb
        exact False.elim (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right 1 _) hb))
    have hc : ∀ a,l2.count a≤(l1.erase b).count a := by
      intro a
      have ha:=h a
      rw [countStep] at ha
      rw [eraseSingle c]
      exact leSubCF ((Nat.add_comm _ _) ▸ ha)
    rw [diffStepCF,ih _ hc,countPStep]
    have he:=eraseCountDelta c p l1 b hm
    have hs : (l1.erase b).countP p=l1.countP p-bit p b := by
      have h' : bit p b+(l1.erase b).countP p=l1.countP p := (Nat.add_comm _ _).trans he.symm
      exact readSub h'
    rw [hs]
    exact subSubCF _ _ _
theorem countPDiff (c:Peanlib.ListCountErase.Cert) {α:Type u} [BEq α] [LawfulBEq α] (p:α→Bool) (l1 l2:List α)
    (h:l2.Subperm l1) : (l1.diff l2).countP p=l1.countP p-l2.countP p :=
  countPDiffBounds c p l1 l2 (fun a=>countSubperm a h)
end Peanlib.ListCountErase
#print axioms Peanlib.ListCountErase.leSubCF
#print axioms Peanlib.ListCountErase.countPerm
#print axioms Peanlib.ListCountErase.countSublist
#print axioms Peanlib.ListCountErase.countSubperm
#print axioms Peanlib.ListCountErase.countPDiffBounds
#print axioms Peanlib.ListCountErase.countPDiff
