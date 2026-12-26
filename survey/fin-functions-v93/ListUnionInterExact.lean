import ListBagInterExact
namespace Peanlib.ListUnionInterExact
open Peanlib.ListBagInterExact Peanlib.ListCountErase Peanlib.ListNodupCount Peanlib.ListDedupCount Peanlib.ListBagClean
abbrev Cert:=Peanlib.ListCountErase.Cert
set_option linter.style.haveILetI false

theorem insertOfMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (b:α) (l:List α) (h:b∈l) : l.insert b=l := by
  change (if l.elem b then l else b::l)=l
  rw [if_pos ((elemPositive c b l).mpr (lower (listCert c) b l h))]
theorem insertOfNotMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (b:α) (l:List α) (h:b∉l) : l.insert b=b::l := by
  change (if l.elem b then l else b::l)=b::l
  rw [if_neg (fun h'=>Bool.noConfusion ((elemZero c b l ((countZero (listCert c) b l).mpr h)).symm.trans h'))]
theorem insertMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a b:α) (l:List α) : a∈l.insert b↔a=b∨a∈l := by
  cases memOrNot b l with
  | inl h=>
    rw [insertOfMem c b l h]
    exact ⟨Or.inr,fun h'=>h'.elim (fun e=>e.symm ▸ h) id⟩
  | inr h=>
    rw [insertOfNotMem c b l h]
    constructor
    · intro h';cases h' with | head=>exact Or.inl rfl | tail _ h'=>exact Or.inr h'
    · intro h';cases h' with | inl e=>exact e.symm ▸ List.Mem.head _ | inr e=>exact .tail _ e
theorem unionMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) : a∈l.union r↔a∈l∨a∈r := by
  induction l with
  | nil=>exact ⟨Or.inr,fun h=>h.elim (fun e=>nomatch e) id⟩
  | cons b l ih=>
    change a∈(l.union r).insert b↔a∈b::l∨a∈r
    constructor
    · intro h;cases (insertMem c a b _).mp h with
      | inl e=>exact Or.inl (e.symm ▸ List.Mem.head _)
      | inr e=>cases ih.mp e with | inl e=>exact Or.inl (.tail _ e) | inr e=>exact Or.inr e
    · intro h;apply (insertMem c a b _).mpr;cases h with
      | inl h=>cases h with | head=>exact Or.inl rfl | tail _ h=>exact Or.inr (ih.mpr (Or.inl h))
      | inr h=>exact Or.inr (ih.mpr (Or.inr h))
theorem memUnionLeft (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∈l) : a∈l.union r:=(unionMem c a l r).mpr (Or.inl h)
theorem memUnionRight (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∈r) : a∈l.union r:=(unionMem c a l r).mpr (Or.inr h)
theorem forallUnion (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (p:α→Prop) (l r:List α) : (∀ a∈l.union r,p a)↔(∀ a∈l,p a)∧∀ a∈r,p a :=
  ⟨fun h=>⟨fun a ha=>h a (memUnionLeft c a l r ha),fun a ha=>h a (memUnionRight c a l r ha)⟩,fun h a ha=>((unionMem c a l r).mp ha).elim (h.1 a) (h.2 a)⟩
theorem subsetUnion (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (h:∀ a∈l,a∈r) : l.union r=r := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (l.union r).insert a=r
    rw [insertOfMem c a _ (memUnionRight c a l r (h a (.head _))),ih (fun a ha=>h a (.tail _ ha))]
theorem subRefl {α:Type u} (l:List α) : l.Sublist l := by induction l with | nil=>exact .slnil | cons a l ih=>exact .cons_cons a ih
theorem appendSublist {α:Type u} {l r:List α} (h:l.Sublist r) (s:List α) : (l++s).Sublist (r++s) := by
  induction h with | slnil=>exact subRefl s | cons a h ih=>exact .cons a ih | cons_cons a h ih=>exact .cons_cons a ih
theorem unionShape (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) : ∃ t,t.Sublist l∧t++r=l.union r := by
  induction l with
  | nil=>exact ⟨[],.slnil,rfl⟩
  | cons a l ih=>
    obtain ⟨t,ht,e⟩:=ih
    change ∃ t,t.Sublist (a::l)∧t++r=(l.union r).insert a
    cases memOrNot a (l.union r) with
    | inl h=>exact ⟨t,.cons a ht,e.trans (insertOfMem c a _ h).symm⟩
    | inr h=>exact ⟨a::t,.cons_cons a ht,(congrArg (List.cons a) e).trans (insertOfNotMem c a _ h).symm⟩
theorem unionSuffix (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) : r.IsSuffix (l.union r) := by obtain ⟨t,_,e⟩:=unionShape c l r;exact ⟨t,e⟩
theorem unionSublist (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) : (l.union r).Sublist (l++r) := by
  obtain ⟨t,ht,e⟩:=unionShape c l r
  exact e ▸ appendSublist ht r

theorem interConsMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∈r) : (a::l).inter r=a::l.inter r := by
  change (match r.elem a with | true=>a::l.filter (fun x=>r.elem x) | false=>l.filter (fun x=>r.elem x))=a::l.inter r
  rw [(elemPositive c a r).mpr (lower (listCert c) a r h)];rfl
theorem interConsNot (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∉r) : (a::l).inter r=l.inter r := by
  change (match r.elem a with | true=>a::l.filter (fun x=>r.elem x) | false=>l.filter (fun x=>r.elem x))=l.inter r
  rw [elemZero c a r ((countZero (listCert c) a r).mpr h)];rfl
theorem interConsIf (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l r:List α) :
    (a::l).inter r=@ite (List α) (a∈r) (decMemCF a r) (a::l.inter r) (l.inter r) := by
  letI := decMemCF a r
  by_cases h:a∈r
  · rw [if_pos h];exact interConsMem c a l r h
  · rw [if_neg h];exact interConsNot c a l r h
theorem filterCount {α:Type u} [BEq α] [LawfulBEq α] (p:α→Bool) (a:α) (l:List α) :
    (l.filter p).count a=if p a then l.count a else 0 := by
  induction l with
  | nil=>cases p a <;> rfl
  | cons b l ih=>
    by_cases e:b==a
    · have eq:=eq_of_beq e
      subst b
      cases z:p a with
      | false=>
        rw [List.filter,z]
        change (l.filter p).count a=0
        exact ih.trans (if_neg (fun h=>Bool.noConfusion (z.symm.trans h)))
      | true=>
        rw [List.filter,z]
        change (a::l.filter p).count a=(a::l).count a
        rw [countStep,countStep]
        exact congrArg (Nat.add (if a==a then 1 else 0)) (ih.trans (if_pos z))
    · cases h:p b with
      | false=>rw [List.filter,h,countStep,if_neg e,Nat.zero_add];exact ih
      | true=>
        rw [List.filter,h,countStep,countStep,if_neg e]
        simp only [Nat.zero_add]
        exact ih
theorem interMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) : a∈l.inter r↔a∈l ∧ a∈r := by
  have eq:(l.inter r).count a=(if r.elem a then l.count a else 0):=filterCount (fun x=>r.elem x) a l
  constructor
  · intro h
    have q:=lower (listCert c) a (l.inter r) h
    cases e:r.elem a with
    | false=>exact False.elim (Nat.not_succ_le_zero _ ((eq.trans (if_neg (fun he=>Bool.noConfusion (e.symm.trans he)))) ▸ q))
    | true=>exact ⟨countPositiveMem c a l ((eq.trans (if_pos e)) ▸ q),(elemIff a r).mp e⟩
  · intro ⟨hl,hr⟩
    apply countPositiveMem c
    exact (eq.trans (if_pos ((elemPositive c a r).mpr (lower (listCert c) a r hr)))).symm ▸ lower (listCert c) a l hl
theorem interNilRight (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) : l.inter []=[] :=
  noMemNil _ (fun a h=>nomatch ((interMem c a l []).mp h).2)
theorem interSubsetL (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∈l.inter r) : a∈l := ((interMem c a l r).mp h).1
theorem interSubsetR (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∈l.inter r) : a∈r := ((interMem c a l r).mp h).2
theorem interBoth (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (hl:a∈l) (hr:a∈r) : a∈l.inter r := (interMem c a l r).mpr ⟨hl,hr⟩
theorem interDisjoint (c:Cert) {α:Type u} [DecidableEq α] (l r:List α) : l.inter r=[]↔l.Disjoint r := by
  constructor
  · intro e a hl hr;exact (show a∉([]:List α) from fun h=>nomatch h) (e ▸ interBoth c a l r hl hr)
  · intro h;apply noMemNil;intro a hm;have e:=(interMem c a l r).mp hm;exact h e.1 e.2
theorem subsetInter (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (h:∀ a∈l,a∈r) : l.inter r=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>rw [interConsMem c a l r (h a (.head _)),ih (fun a ha=>h a (.tail _ ha))]
theorem sublistMem {α:Type u} {l r:List α} (h:l.Sublist r) {a:α} (hm:a∈l) : a∈r := by
  induction h with
  | slnil=>exact False.elim (nomatch hm)
  | cons a h ih=>exact .tail _ (ih hm)
  | cons_cons a h ih=>cases hm with | head=>exact .head _ | tail _ h=>exact .tail _ (ih h)
theorem sublistInterL (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) {r s:List α} (h:r.Sublist s) : (l.inter r).Sublist (l.inter s) := by
  induction l with
  | nil=>exact .slnil
  | cons a l ih=>
    cases memOrNot a r with
    | inl hr=>rw [interConsMem c a l r hr,interConsMem c a l s (sublistMem h hr)];exact .cons_cons _ ih
    | inr hr=>
      rw [interConsNot c a l r hr]
      cases memOrNot a s with
      | inl hs=>rw [interConsMem c a l s hs];exact .cons _ ih
      | inr hs=>rw [interConsNot c a l s hs];exact ih
theorem sublistInterR (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] {l r:List α} (s:List α) (h:l.Sublist r) : (l.inter s).Sublist (r.inter s) := by
  induction h with
  | slnil=>exact .slnil
  | cons a h ih=>cases memOrNot a s with
    | inl hs=>rw [interConsMem c a _ s hs];exact .cons _ ih
    | inr hs=>rw [interConsNot c a _ s hs];exact ih
  | cons_cons a h ih=>cases memOrNot a s with
    | inl hs=>rw [interConsMem c a _ s hs,interConsMem c a _ s hs];exact .cons_cons _ ih
    | inr hs=>rw [interConsNot c a _ s hs,interConsNot c a _ s hs];exact ih
theorem bagInterNilIff (c:Cert) {α:Type u} [DecidableEq α] (l r:List α) : bagCF l r=[]↔l.inter r=[] := (bagDisjoint c l r).trans (interDisjoint c l r).symm
end Peanlib.ListUnionInterExact
#print axioms Peanlib.ListUnionInterExact.memUnionLeft
#print axioms Peanlib.ListUnionInterExact.memUnionRight
#print axioms Peanlib.ListUnionInterExact.forallUnion
#print axioms Peanlib.ListUnionInterExact.subsetUnion
#print axioms Peanlib.ListUnionInterExact.unionShape
#print axioms Peanlib.ListUnionInterExact.unionSuffix
#print axioms Peanlib.ListUnionInterExact.unionSublist
#print axioms Peanlib.ListUnionInterExact.interConsMem
#print axioms Peanlib.ListUnionInterExact.interConsNot
#print axioms Peanlib.ListUnionInterExact.interConsIf
#print axioms Peanlib.ListUnionInterExact.interMem
#print axioms Peanlib.ListUnionInterExact.interNilRight
#print axioms Peanlib.ListUnionInterExact.interSubsetL
#print axioms Peanlib.ListUnionInterExact.interSubsetR
#print axioms Peanlib.ListUnionInterExact.interBoth
#print axioms Peanlib.ListUnionInterExact.interDisjoint
#print axioms Peanlib.ListUnionInterExact.subsetInter
#print axioms Peanlib.ListUnionInterExact.sublistInterL
#print axioms Peanlib.ListUnionInterExact.sublistInterR
#print axioms Peanlib.ListUnionInterExact.bagInterNilIff
