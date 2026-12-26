import ListUnionInterExact
import ListSubpermCount
import Mathlib.Data.List.Duplicate
namespace Peanlib.ListDedupExact
open Peanlib.ListCountErase Peanlib.ListNodupCount Peanlib.ListDedupCount Peanlib.ListBagInterExact Peanlib.ListUnionInterExact
abbrev Cert:=Peanlib.ListCountErase.Cert
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
theorem memPA (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) : a∈l.dedup↔a∈l := by
  letI := decMemCF a l
  have e:=countDedup (listCert c) l a
  constructor
  · intro h
    by_cases hm:a∈l
    · exact hm
    · rw [if_neg hm] at e
      exact False.elim ((countZero (listCert c) a l.dedup).mp e h)
  · intro h
    rw [if_pos h] at e
    exact countPositiveMem c a l.dedup (e.symm ▸ Nat.le_refl 1)
theorem upper (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) : l.dedup.count a≤1 := by
  letI := decMemCF a l
  have e:=countDedup (listCert c) l a
  by_cases hm:a∈l
  · rw [if_pos hm] at e;exact e.symm ▸ Nat.le_refl 1
  · rw [if_neg hm] at e;exact e.symm ▸ Nat.zero_le 1
theorem nodupPA (c:Cert) {α:Type u} [DecidableEq α] (l:List α) : l.dedup.Nodup :=
  boundNodup (listCert c) l.dedup (fun a=>upper c a l)
theorem consMemDedup (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l.dedup) :
    (a::l).dedup=l.dedup := by
  have hh:=lower (listCert c) a l.dedup h
  rw [dedupStep,if_pos (countPositiveMem c a l.dedup hh)]
theorem consNotDedup (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∉l.dedup) :
    (a::l).dedup=a::l.dedup := by
  have e:=(countZero (listCert c) a l.dedup).mpr h
  rw [dedupStep,if_neg ((countZero (listCert c) a l.dedup).mp e)]
theorem consMem (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) :
    (a::l).dedup=l.dedup := consMemDedup c a l ((memPA c a l).mpr h)
theorem consNot (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∉l) :
    (a::l).dedup=a::l.dedup := consNotDedup c a l (fun hm=>h ((memPA c a l).mp hm))
theorem consIfDedup (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) :
    (a::l).dedup=@ite (List α) (a∈l.dedup) (decMemCF a l.dedup) l.dedup (a::l.dedup) := by
  letI := decMemCF a l.dedup
  by_cases h:a∈l.dedup
  · rw [if_pos h];exact consMemDedup c a l h
  · rw [if_neg h];exact consNotDedup c a l h
theorem consIf (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) :
    (a::l).dedup=@ite (List α) (a∈l) (decMemCF a l) l.dedup (a::l.dedup) := by
  letI := decMemCF a l
  by_cases h:a∈l
  · rw [if_pos h];exact consMem c a l h
  · rw [if_neg h];exact consNot c a l h
theorem sublist (c:Cert) {α:Type u} [DecidableEq α] (l:List α) : l.dedup.Sublist l := by
  induction l with
  | nil=>exact .slnil
  | cons a l ih=>
    cases memOrNot a l with
    | inl h=>rw [consMem c a l h];exact .cons a ih
    | inr h=>rw [consNot c a l h];exact .cons_cons a ih
theorem nilIff (c:Cert) {α:Type u} [DecidableEq α] (l:List α) : l.dedup=[]↔l=[] := by
  constructor
  · intro h;exact noMemNil l (fun a ha=>by have hm:=(memPA c a l).mpr ha;rw [h] at hm;nomatch hm)
  · intro h;subst l;rfl
theorem dedupEmpty (c:Cert) {α:Type u} [DecidableEq α] : ([]:List α).dedup=[] := (nilIff c []).mpr rfl
theorem selfIff (c:Cert) {α:Type u} [DecidableEq α] (l:List α) : l.dedup=l↔l.Nodup := by
  constructor
  · intro h;exact Eq.mp (congrArg List.Nodup h) (nodupPA c l)
  · intro h
    induction l with
    | nil=>rfl
    | cons a l ih=>
      cases h with
      | cons hn hl=>
        have he:a∉l:=fun hm=>hn a hm rfl
        rw [consNot c a l he,ih hl]
theorem idem (c:Cert) {α:Type u} [DecidableEq α] (l:List α) : l.dedup.dedup=l.dedup :=
  (selfIff c l.dedup).mpr (nodupPA c l)
theorem headIFormula (c:Cert) {α:Type u} [DecidableEq α] [Inhabited α] (l:List α) :
    l.dedup.headI=@ite α (l.headI∈l.tail) (decMemCF l.headI l.tail) l.tail.dedup.headI l.headI := by
  letI := decMemCF l.headI l.tail
  cases l with
  | nil=>rfl
  | cons a l=>
    change (a::l).dedup.headI=@ite α (a∈l) (decMemCF a l) l.dedup.headI a
    letI := decMemCF a l
    by_cases h:a∈l
    · rw [consMem c a l h,if_pos h]
    · rw [consNot c a l h,if_neg h];rfl
theorem tailFormula (c:Cert) {α:Type u} [DecidableEq α] [Inhabited α] (l:List α) :
    l.dedup.tail=@ite (List α) (l.headI∈l.tail) (decMemCF l.headI l.tail) l.tail.dedup.tail l.tail.dedup := by
  letI := decMemCF l.headI l.tail
  cases l with
  | nil=>rfl
  | cons a l=>
    change (a::l).dedup.tail=@ite (List α) (a∈l) (decMemCF a l) l.dedup.tail l.dedup
    letI := decMemCF a l
    by_cases h:a∈l
    · rw [consMem c a l h,if_pos h]
    · rw [consNot c a l h,if_neg h];rfl
theorem eqConsIff (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (a:α) (r:List α) :
    l.dedup=a::r↔a∈l∧a∉r∧l.dedup.tail=r := by
  constructor
  · intro e
    have h:=Eq.mp (congrArg List.Nodup e) (nodupPA c l)
    have hm: a∈l.dedup:=Eq.mp (congrArg (fun s=>a∈s) e.symm) (.head _)
    exact ⟨(memPA c a l).mp hm,fun ha=>by cases h with | cons hn ht=>exact hn a ha rfl,congrArg List.tail e⟩
  · intro ⟨ha,hn,ht⟩
    have hm: a∈l.dedup:=(memPA c a l).mpr ha
    generalize e:l.dedup=s at hm ht ⊢
    cases s with
    | nil=>nomatch hm
    | cons b s=>
      change s=r at ht
      subst s
      cases hm with
      | head=>rfl
      | tail _ hm=>exact False.elim (hn hm)
theorem appendEq (c:Cert) {α:Type u} [DecidableEq α] (l r:List α) :
    (l++r).dedup=l.union r.dedup := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (a::(l++r)).dedup=(l.union r.dedup).insert a
    rw [←ih]
    cases memOrNot a (l++r).dedup with
    | inl h=>rw [consMemDedup c a (l++r) h,insertOfMem c a _ h]
    | inr h=>rw [consNotDedup c a (l++r) h,insertOfNotMem c a _ h]
theorem appendSubset (c:Cert) {α:Type u} [DecidableEq α] (l r:List α) (h:l⊆r) :
    (l++r).dedup=r.dedup := (appendEq c l r).trans (subsetUnion c l r.dedup (fun a ha=>(memPA c a r).mpr (h ha)))
theorem disjointUnion (c:Cert) {α:Type u} [DecidableEq α] (l r:List α) (h:l.Disjoint r) :
    l.union r=l.dedup++r := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have ha:a∉r:=fun hr=>h (.head _) hr
    have hl:l.Disjoint r:=fun x hx hr=>h (.tail _ hx) hr
    change (l.union r).insert a=(a::l).dedup++r
    cases memOrNot a l with
    | inl hm=>rw [insertOfMem c a _ (memUnionLeft c a l r hm),consMem c a l hm,ih hl]
    | inr hn=>
      have hall:a∉l.union r:=fun hu=>((unionMem c a l r).mp hu).elim hn ha
      rw [insertOfNotMem c a _ hall,consNot c a l hn,ih hl]
      rfl
theorem disjointAppend (c:Cert) {α:Type u} [DecidableEq α] (l r:List α) (h:l.Disjoint r) :
    (l++r).dedup=l.dedup++r.dedup :=
  (appendEq c l r).trans (disjointUnion c l r.dedup (fun x hx hr=>h hx ((memPA c x r).mp hr)))
theorem mapMem {α:Type u} {β:Type v} (f:α→β) (a:α) {l:List α} (h:a∈l) : f a∈l.map f := by
  induction h with | head=>exact .head _ | tail x h ih=>exact .tail _ ih
theorem memConsOrigin {α:Type u} {x y:α} {l:List α} (h:x∈y::l) : x=y∨x∈l := by
  cases h with | head=>exact .inl rfl | tail _ h=>exact .inr h
theorem mapMemBack {α:Type u} {β:Type v} (f:α→β) (hf:Function.Injective f) (a:α) (l:List α)
    (h:f a∈l.map f) : a∈l := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    change f a∈f b::l.map f at h
    have he:f a=f b∨f a∈l.map f:=memConsOrigin h
    cases he with
    | inl e=>exact Eq.mp (congrArg (fun x=>x∈b::l) (hf e).symm) (.head _)
    | inr e=>exact .tail _ (ih e)
theorem mapInjective (c:Cert) {α:Type u} {β:Type v} [DecidableEq α] [DecidableEq β]
    (f:α→β) (hf:Function.Injective f) (l:List α) : (l.map f).dedup=l.dedup.map f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (f a::l.map f).dedup=(a::l).dedup.map f
    cases memOrNot a l with
    | inl h=>rw [consMem c a l h,consMem c (f a) (l.map f) (mapMem f a h),ih]
    | inr h=>rw [consNot c a l h,consNot c (f a) (l.map f) (fun hh=>h (mapMemBack f hf a l hh)),ih];rfl
theorem replicateDedup (c:Cert) {α:Type u} [DecidableEq α] (a:α) (n:Nat) (h:n≠0) : (List.replicate n a).dedup=[a] := by
  induction n with
  | zero=>exact False.elim (h rfl)
  | succ n ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact (consMem c a (List.replicate (n+1) a) (.head _)).trans (ih (fun e=>Nat.noConfusion e))
theorem permDedup (c:Cert) {α:Type u} [DecidableEq α] {l r:List α} (h:l.Perm r) : l.dedup.Perm r.dedup := by
  apply Peanlib.ListSubpermCount.permConverse c
  intro a
  have e1:=countDedup (listCert c) l a
  have e2:=countDedup (listCert c) r a
  cases memOrNot a l with
  | inl hl=>
    have hr:=countPositiveMem c a r ((countPerm a h) ▸ lower (listCert c) a l hl)
    rw [if_pos hl] at e1
    rw [if_pos hr] at e2
    exact e1.trans e2.symm
  | inr hl=>
    have hr:a∉r:=fun hr=>hl (countPositiveMem c a l ((countPerm a h).symm ▸ lower (listCert c) a r hr))
    rw [if_neg hl] at e1
    rw [if_neg hr] at e2
    exact e1.trans e2.symm
theorem duplicateCount (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) :
    List.Duplicate a l ↔ 2≤l.count a := by
  induction l with
  | nil=>exact ⟨(fun h=>nomatch h),fun h=>False.elim (Nat.not_succ_le_zero _ h)⟩
  | cons b l ih=>
    by_cases e:b=a
    · subst b
      have eq : (a::l).count a=1+l.count a:=by rw [Peanlib.ListNodupCount.countStep,if_pos (beq_self_eq_true a)]
      constructor
      · intro h
        cases h with
        | cons_mem hm=>exact eq.symm ▸ Nat.add_le_add_left (lower (listCert c) a l hm) 1
        | cons_duplicate hd=>exact eq.symm ▸ Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 1) (ih.mp hd)) 1
      · intro h
        have hs:2≤l.count a+1 := (Nat.add_comm 1 (l.count a)) ▸ (eq ▸ h)
        have hp:1≤l.count a:=Nat.le_of_succ_le_succ hs
        exact List.Duplicate.cons_mem (countPositiveMem c a l hp)
    · have en: ¬(b==a)=true:=fun h=>e (eq_of_beq h)
      have eq:(b::l).count a=l.count a:=by rw [Peanlib.ListNodupCount.countStep,if_neg en,Nat.zero_add]
      constructor
      · intro h
        have hd:List.Duplicate a l:=by cases h with | cons_mem hm=>exact False.elim (e rfl) | cons_duplicate hd=>exact hd
        exact eq.symm ▸ ih.mp hd
      · intro h
        exact List.Duplicate.cons_duplicate (ih.mpr (eq ▸ h))

end Peanlib.ListDedupExact
#print axioms Peanlib.ListDedupExact.memPA
#print axioms Peanlib.ListDedupExact.nodupPA
#print axioms Peanlib.ListDedupExact.consMemDedup
#print axioms Peanlib.ListDedupExact.consNotDedup
#print axioms Peanlib.ListDedupExact.consMem
#print axioms Peanlib.ListDedupExact.consNot
#print axioms Peanlib.ListDedupExact.consIfDedup
#print axioms Peanlib.ListDedupExact.consIf
#print axioms Peanlib.ListDedupExact.sublist
#print axioms Peanlib.ListDedupExact.nilIff
#print axioms Peanlib.ListDedupExact.dedupEmpty
#print axioms Peanlib.ListDedupExact.selfIff
#print axioms Peanlib.ListDedupExact.idem
#print axioms Peanlib.ListDedupExact.headIFormula
#print axioms Peanlib.ListDedupExact.tailFormula
#print axioms Peanlib.ListDedupExact.eqConsIff
#print axioms Peanlib.ListDedupExact.appendEq
#print axioms Peanlib.ListDedupExact.appendSubset
#print axioms Peanlib.ListDedupExact.disjointUnion
#print axioms Peanlib.ListDedupExact.disjointAppend
#print axioms Peanlib.ListDedupExact.mapInjective
#print axioms Peanlib.ListDedupExact.replicateDedup
#print axioms Peanlib.ListDedupExact.permDedup

#print axioms Peanlib.ListDedupExact.duplicateCount
