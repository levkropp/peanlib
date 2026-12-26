import NatRangeExact
import Mathlib.Data.List.Destutter
namespace Peanlib.DestutterExact
open Peanlib.NatRangeExact
set_option linter.unusedVariables false
set_option warn.classDefReducibility false
set_option linter.defProp false
set_option linter.style.haveILetI false
abbrev NegRel {α:Type u} (R:α→α→Prop) : α→α→Prop := fun a b=>¬R a b
theorem leStep (c:RangeCert) {a b:Nat} (h:a≤b) : a≤b+1 :=
  Nat.le_of_lt_succ ((cut c a (b+1)).mpr (Or.inr (Nat.lt_succ_of_le h)))
theorem cotrans (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] [IsTrans α (NegRel R)] (l:List α) (a b:α) (hba:¬R b a) :
    (l.destutter' R b).length≤(l.destutter' R a).length := by
  induction l generalizing a b with
  | nil=>exact Nat.le_refl _
  | cons x l ih=>
    rw [List.destutter',List.destutter']
    by_cases hbx:R b x
    · by_cases hax:R a x
      · rw [if_pos hbx,if_pos hax];exact Nat.le_refl _
      · exact False.elim ((IsTrans.trans (r := NegRel R) b a x hba hax) hbx)
    · rw [if_neg hbx]
      by_cases hax:R a x
      · rw [if_pos hax];exact leStep c (ih x b hbx)
      · rw [if_neg hax];exact ih a b hba
theorem congrLength (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] [IsEquiv α (NegRel R)] (l:List α) (a b:α) (hab:¬R a b) :
    (l.destutter' R a).length=(l.destutter' R b).length :=
  Nat.le_antisymm (cotrans c R l b a hab) (cotrans c R l a b (symm (r := NegRel R) hab))
theorem consMono (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] [IsEquiv α (NegRel R)] (l:List α) (a b:α) :
    (l.destutter' R b).length≤((b::l).destutter' R a).length := by
  rw [List.destutter']
  by_cases h:R a b
  · rw [if_pos h];exact leStep c (Nat.le_refl _)
  · rw [if_neg h];exact Nat.le_of_eq (congrLength c R l a b h).symm
theorem mono (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] [IsEquiv α (NegRel R)] (l:List α) (a:α) :
    (l.destutter R).length≤((a::l).destutter R).length := by
  cases l with
  | nil=>exact Nat.zero_le _
  | cons b l=>exact consMono c R l a b
theorem neNegEq {α:Type u} [DecidableEq α] {a b:α} (h:¬a≠b) : a=b := Decidable.byContradiction h
def neEquiv {α:Type u} [DecidableEq α] : IsEquiv α (NegRel (fun a b:α=>a≠b)) where
  refl := fun a h=>h rfl
  symm := fun a b h z=>z (neNegEq h).symm
  trans := fun a b d h g z=>z ((neNegEq h).trans (neNegEq g))
theorem monoNe (c:RangeCert) {α:Type u} [DecidableEq α] (l:List α) (a:α) :
    (l.destutter (·≠·)).length≤((a::l).destutter (·≠·)).length := by
  letI := neEquiv (α:=α)
  exact mono c _ l a
theorem chainTail {α:Type u} {R:α→α→Prop} {a:α} {l:List α} (h:(a::l).IsChain R) : l.IsChain R := by cases h with | singleton=>exact .nil | cons_cons _ h=>exact h
theorem chainHead {α:Type u} {R:α→α→Prop} {a b:α} {l:List α} (h:(a::b::l).IsChain R) : R a b := by cases h with | cons_cons h _=>exact h
theorem boundAux (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] [IsEquiv α (NegRel R)] (k:Nat) {l r:List α}
    (fuel:r.length≤k) (h:List.Sublist l r) (chain:l.IsChain R) : l.length≤(r.destutter R).length := by
  induction k generalizing l r with
  | zero=>cases h with
    | slnil=>exact Nat.le_refl _
    | cons a h=>exact False.elim (Nat.not_succ_le_zero _ fuel)
    | cons_cons a h=>exact False.elim (Nat.not_succ_le_zero _ fuel)
  | succ k ih=>
    cases h with
    | slnil=>exact Nat.le_refl _
    | @cons l r a h=>
      exact Nat.le_trans (ih (Nat.le_of_succ_le_succ fuel) h chain) (mono c R r a)
    | @cons_cons l r a h=>
      cases h with
      | slnil=>exact Nat.le_refl _
      | @cons l r b h=>
        have fuel' : (b::r).length≤k:=Nat.le_of_succ_le_succ fuel
        change (a::l).length≤List.length (List.destutter' R a (b::r))
        rw [List.destutter']
        by_cases hab:R a b
        · rw [if_pos hab]
          exact Nat.succ_le_succ (ih fuel' (List.Sublist.cons b h) (chainTail chain))
        · rw [if_neg hab]
          exact ih (show (a::r).length≤k from fuel') (List.Sublist.cons_cons a h) chain
      | @cons_cons l r b h=>
        have fuel' : (b::r).length≤k:=Nat.le_of_succ_le_succ fuel
        have hab:=chainHead chain
        change (a::b::l).length≤List.length (List.destutter' R a (b::r))
        rw [List.destutter',if_pos hab]
        exact Nat.succ_le_succ (ih fuel' (List.Sublist.cons_cons b h) (chainTail chain))
theorem bound (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] [IsEquiv α (NegRel R)] {l r:List α}
    (h:List.Sublist l r) (chain:l.IsChain R) : l.length≤(r.destutter R).length := boundAux c R r.length (Nat.le_refl _) h chain
theorem boundNe (c:RangeCert) {α:Type u} [DecidableEq α] {l r:List α} (h:List.Sublist l r) (chain:l.IsChain (·≠·)) : l.length≤(r.destutter (·≠·)).length := by
  letI := neEquiv (α:=α)
  exact bound c _ h chain
open Peanlib.ListUnitShape Peanlib.FinCountClean

theorem posLen (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) : 0<(l.destutter' R a).length := by
  induction l generalizing a with
  | nil=>exact Nat.succ_pos _
  | cons x l ih=>
    rw [List.destutter']
    by_cases h:R a x
    · rw [if_pos h];exact leStep c (ih x)
    · rw [if_neg h];exact ih a
theorem nonempty (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) : l.destutter' R a≠[] :=
  fun e=>Nat.not_lt_zero _ (e ▸ posLen c R l a)
theorem getZeroCongr {α:Type u} {l r:List α} (e:l=r) (hl:0<l.length) (hr:0<r.length) : l.get ⟨0,hl⟩=r.get ⟨0,hr⟩ := by cases e;rfl
theorem headAt (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) (hl:0<(l.destutter' R a).length) :
    (l.destutter' R a).get ⟨0,hl⟩=a := by
  induction l generalizing a with
  | nil=>rfl
  | cons x l ih=>
    by_cases h:R a x
    · have e:(x::l).destutter' R a=a::l.destutter' R x:=if_pos h
      exact getZeroCongr e hl (Nat.succ_pos _)
    · have e:(x::l).destutter' R a=l.destutter' R a:=if_neg h
      exact (getZeroCongr e hl (posLen c R l a)).trans (ih a (posLen c R l a))
theorem getMem {α:Type u} (l:List α) (i:Fin l.length) : l.get i∈l := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih=>obtain ⟨k,hk⟩:=i;cases k with | zero=>exact .head _ | succ k=>exact .tail _ (ih ⟨k,Nat.lt_of_succ_lt_succ hk⟩)
theorem memHead (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) : a∈l.destutter' R a :=
  Eq.mp (congrArg (fun x=>x∈l.destutter' R a) (headAt c R l a (posLen c R l a))) (getMem _ ⟨0,posLen c R l a⟩)
theorem chainPrepend {α:Type u} {R:α→α→Prop} (a:α) (l:List α) (hl:0<l.length)
    (hab:R a (l.get ⟨0,hl⟩)) (h:l.IsChain R) : (a::l).IsChain R := by
  cases l with | nil=>exact False.elim (Nat.not_lt_zero _ hl) | cons b l=>exact .cons_cons hab h
theorem chainGreedy (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) :
    (l.destutter' R a).IsChain R := by
  induction l generalizing a with
  | nil=>exact .singleton _
  | cons x l ih=>
    rw [List.destutter']
    by_cases h:R a x
    · rw [if_pos h]
      have hp:=posLen c R l x
      exact chainPrepend a (l.destutter' R x) hp ((headAt c R l x hp).symm ▸ h) (ih x)
    · rw [if_neg h];exact ih a
theorem chainCons (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (a b:α) (hab:R a b) : (a::l.destutter' R b).IsChain R := by
  have hp:=posLen c R l b
  exact chainPrepend a _ hp ((headAt c R l b hp).symm ▸ hab) (chainGreedy c R l b)
theorem chain (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) : (l.destutter R).IsChain R := by
  cases l with | nil=>exact .nil | cons a l=>exact chainGreedy c R l a
theorem subRefl {α:Type u} (l:List α) : List.Sublist l l := by induction l with | nil=>exact .slnil | cons a l ih=>exact .cons_cons a ih
theorem subGreedy {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) : List.Sublist (l.destutter' R a) (a::l) := by
  induction l generalizing a with
  | nil=>exact .cons_cons a .slnil
  | cons x l ih=>
    rw [List.destutter']
    by_cases h:R a x
    · rw [if_pos h];exact .cons_cons a (ih x)
    · rw [if_neg h];exact (ih a).trans (.cons_cons a (.cons x (subRefl l)))
theorem subLen (c:RangeCert) {α:Type u} {l r:List α} (h:l.Sublist r) : l.length≤r.length := by
  induction h with | slnil=>exact Nat.le_refl _ | cons a h ih=>exact leStep c ih | cons_cons a h ih=>exact Nat.succ_le_succ ih
theorem subEq (c:RangeCert) {α:Type u} {l r:List α} (h:l.Sublist r) (e:l.length=r.length) : l=r := by
  induction h with
  | slnil=>rfl
  | cons a h ih=>exact False.elim (Nat.not_succ_le_self _ (e ▸ subLen c h))
  | cons_cons a h ih=>exact congrArg (List.cons a) (ih (Nat.succ.inj e))
theorem fullShape {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) (h:(a::l).IsChain R) :
    (l.destutter' R a).length=tally unit (l.length+1) := by
  induction l generalizing a with
  | nil=>rfl
  | cons b l ih=>
    cases h with
    | cons_cons h ht=>rw [List.destutter',if_pos h];change (l.destutter' R b).length+1=tally unit (l.length+1+1);rw [ih b ht];rfl
theorem greedyFull (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) (h:(a::l).IsChain R) : l.destutter' R a=a::l :=
  subEq c (subGreedy R l a) ((fullShape R l a h).trans (unitIdentity (sumCert c) _))
theorem greedyIff (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) : l.destutter' R a=a::l↔(a::l).IsChain R :=
  ⟨fun e=>e ▸ chainGreedy c R l a,greedyFull c R l a⟩
theorem full (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (h:l.IsChain R) : l.destutter R=l := by cases l with | nil=>rfl | cons a l=>exact greedyFull c R l a h
theorem selfIff (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) : l.destutter R=l↔l.IsChain R :=
  ⟨fun e=>e ▸ chain c R l,full c R l⟩
theorem idem (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) : (l.destutter R).destutter R=l.destutter R := full c R _ (chain c R l)
theorem nilIff (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) : l.destutter R=[]↔l=[] := by
  cases l with | nil=>exact Iff.rfl | cons a l=>exact ⟨fun h=>False.elim (nonempty c R l a h),fun h=>False.elim (nomatch h)⟩
end Peanlib.DestutterExact
#print axioms Peanlib.DestutterExact.leStep
#print axioms Peanlib.DestutterExact.cotrans
#print axioms Peanlib.DestutterExact.congrLength
#print axioms Peanlib.DestutterExact.consMono
#print axioms Peanlib.DestutterExact.mono
#print axioms Peanlib.DestutterExact.neEquiv
#print axioms Peanlib.DestutterExact.monoNe

#print axioms Peanlib.DestutterExact.boundAux
#print axioms Peanlib.DestutterExact.bound
#print axioms Peanlib.DestutterExact.boundNe

#print axioms Peanlib.DestutterExact.posLen
#print axioms Peanlib.DestutterExact.nonempty
#print axioms Peanlib.DestutterExact.headAt
#print axioms Peanlib.DestutterExact.memHead
#print axioms Peanlib.DestutterExact.chainGreedy
#print axioms Peanlib.DestutterExact.chainCons
#print axioms Peanlib.DestutterExact.chain
#print axioms Peanlib.DestutterExact.subLen
#print axioms Peanlib.DestutterExact.subEq
#print axioms Peanlib.DestutterExact.fullShape
#print axioms Peanlib.DestutterExact.greedyFull
#print axioms Peanlib.DestutterExact.greedyIff
#print axioms Peanlib.DestutterExact.full
#print axioms Peanlib.DestutterExact.selfIff
#print axioms Peanlib.DestutterExact.idem
#print axioms Peanlib.DestutterExact.nilIff