import AListExact
namespace Peanlib.AListUnionExact
open Peanlib.ListSigmaLookup Peanlib.ListSigmaKeyNodup Peanlib.ListCountErase Peanlib.ListNodupCount Peanlib.AListExact
abbrev Cert := Peanlib.ListCountErase.Cert
theorem unionMem (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l r:List (Sigma β))
    (hl:l.NodupKeys) (hr:r.NodupKeys) : a∈(List.kunion l r).keys↔a∈l.keys∨a∈r.keys := by
  constructor
  · exact unionKeySubset c a l r
  · induction l generalizing r with
    | nil=>intro h;exact h.elim (fun e=>nomatch e) id
    | cons p l ih=>
      change (p.1::l.keys).Nodup at hl
      cases hl with
      | cons hnot hn=>
        change (a∈p.1::l.keys∨a∈r.keys)→a∈p.1::(List.kunion l (List.kerase p.1 r)).keys
        intro h
        by_cases e:a=p.1
        · exact e.symm ▸ List.Mem.head _
        · apply List.Mem.tail
          apply ih _ hn (eraseKeyNodup c p.1 r hr)
          cases h with
          | inl h=>cases h with | head=>exact False.elim (e rfl) | tail _ h=>exact Or.inl h
          | inr h=>exact Or.inr ((eraseMem c p.1 a r hr).mpr ⟨e,h⟩)
theorem unionLeftMember {α:Type u} {β:α→Type v} [DecidableEq α] (x:Sigma β) (l r:List (Sigma β)) (h:x∈l) : x∈List.kunion l r := by
  induction l generalizing r with
  | nil=>exact False.elim (nomatch h)
  | cons p l ih=>cases h with | head=>exact .head _ | tail _ h=>exact .tail _ (ih _ h)
theorem unionRightMember {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l r:List (Sigma β)) (ha:a∉l.keys) (h:Sigma.mk a v∈r) :
    Sigma.mk a v∈List.kunion l r := by
  induction l generalizing r with
  | nil=>exact h
  | cons p l ih=>
    have hne:a≠p.1:=fun e=>ha (e.symm ▸ List.Mem.head _)
    have hn:a∉l.keys:=fun e=>ha (.tail _ e)
    have hm:v∈List.lookupAll a (List.kerase p.1 r) := Eq.mpr (congrArg (fun xs:List (β a)=>v∈xs) (lookupAllEraseNe a p.1 r hne)) ((lookupMem a v r).mpr h)
    exact .tail _ (ih _ hn ((lookupMem a v _).mp hm))
theorem unionLookupLeft (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l r:List (Sigma β))
    (hl:l.NodupKeys) (hr:r.NodupKeys) (h:a∈l.keys) : List.dlookup a (List.kunion l r)=List.dlookup a l := by
  cases e:List.dlookup a l with
  | none=>exact False.elim ((dlookupNone c a l).mp e h)
  | some v=>
    have hm:v∈List.dlookup a l:=e
    exact (dlookupMem c a v _ (unionKeyNodup c l r hl hr)).mpr (unionLeftMember _ l r ((dlookupMem c a v l hl).mp hm))
theorem unionLookupRight (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l r:List (Sigma β))
    (hl:l.NodupKeys) (hr:r.NodupKeys) (h:a∉l.keys) : List.dlookup a (List.kunion l r)=List.dlookup a r := by
  cases e:List.dlookup a r with
  | none=>
    have hn:a∉r.keys:=(dlookupNone c a r).mp e
    exact (dlookupNone c a _).mpr (fun hm=>((unionMem c a l r hl hr).mp hm).elim h hn)
  | some v=>
    have hm:v∈List.dlookup a r:=e
    exact (dlookupMem c a v _ (unionKeyNodup c l r hl hr)).mpr (unionRightMember a v l r h ((dlookupMem c a v r hr).mp hm))
theorem unionLookupMem (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l r:List (Sigma β))
    (hl:l.NodupKeys) (hr:r.NodupKeys) :
    v∈List.dlookup a (List.kunion l r)↔v∈List.dlookup a l∨a∉l.keys∧v∈List.dlookup a r := by
  cases memOrNot a l.keys with
  | inl h=>
    rw [unionLookupLeft c a l r hl hr h]
    exact ⟨Or.inl,fun e=>e.elim id (fun e=>False.elim (e.1 h))⟩
  | inr h=>
    rw [unionLookupRight c a l r hl hr h]
    exact ⟨fun hm=>Or.inr ⟨h,hm⟩,fun e=>e.elim (fun hm=>by have bad:=((dlookupNone c a l).mpr h).symm.trans hm;cases bad) And.right⟩
theorem unionLookupMiddle (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l m r:List (Sigma β))
    (hl:l.NodupKeys) (hm:m.NodupKeys) (hr:r.NodupKeys)
    (h:v∈List.dlookup a (List.kunion l r)) (hn:a∉m.keys) : v∈List.dlookup a (List.kunion (List.kunion l m) r) := by
  have hkl:=unionKeyNodup c l m hl hm
  cases (unionLookupMem c a v l r hl hr).mp h with
  | inl h=>exact (unionLookupMem c a v _ r hkl hr).mpr (Or.inl ((unionLookupMem c a v l m hl hm).mpr (Or.inl h)))
  | inr h=>exact (unionLookupMem c a v _ r hkl hr).mpr (Or.inr ⟨fun hmem=>((unionMem c a l m hl hm).mp hmem).elim h.1 hn,h.2⟩)
theorem dedupLookup (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) :
    List.dlookup a l.dedupKeys=List.dlookup a l := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    obtain ⟨k,v⟩:=p
    let s:AList β:=⟨l.dedupKeys,dedupKeyNodup c l⟩
    change List.dlookup a (List.kinsert k v s.entries)=(if h:k=a then some (Eq.recOn h v) else List.dlookup a l)
    by_cases h:k=a
    · subst k;rw [dif_pos rfl];exact insertLookup c a v s
    · rw [dif_neg h];exact (insertLookupOther c a k v s (fun e=>h e.symm)).trans ih
theorem eraseNoLookup {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) (h:List.dlookup a l=none) : List.kerase a l=l := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    obtain ⟨k,v⟩:=p
    change (bif decide (a=k) then l else Sigma.mk k v::List.kerase a l)=Sigma.mk k v::l
    change (if h:k=a then some (Eq.recOn h v) else List.dlookup a l)=none at h
    by_cases e:k=a
    · rw [dif_pos e] at h;cases h
    · rw [dif_neg e] at h
      rw [decide_eq_false (fun z=>e z.symm)]
      exact congrArg (List.cons (Sigma.mk k v)) (ih h)
theorem insertAbsent (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (s:AList β) (h:a∉s) :
    List.kinsert a v s.entries=Sigma.mk a v::s.entries := congrArg (List.cons (Sigma.mk a v)) (eraseNoLookup a s.entries ((lookupNone c a s).mpr h))
def insertCF (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (s:AList β) : AList β :=
  ⟨List.kinsert a v s.entries,keyInsertNodup c a v s.entries s.nodupKeys⟩
def consCF {α:Type u} {β:α→Type v} (a:α) (v:β a) (s:AList β) (h:a∉s.entries.keys) : AList β :=
  ⟨Sigma.mk a v::s.entries,List.Pairwise.cons (fun x hx e=>h (Eq.mpr (congrArg (fun y:α=>y∈s.entries.keys) (show a=x from e)) hx)) s.nodupKeys⟩
def tailCF {α:Type u} {β:α→Type v} (p:Sigma β) (l:List (Sigma β)) (h:(p::l).NodupKeys) : AList β :=
  ⟨l,by cases h with | cons _ ht=>exact ht⟩
theorem extCF {α:Type u} {β:α→Type v} {s t:AList β} (e:s.entries=t.entries) : s=t := by cases s;cases t;cases e;rfl
theorem insertAbsentRecord (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (s:AList β) (h:a∉s.entries.keys) :
    insertCF c a v s=consCF a v s h := extCF (insertAbsent c a v s h)
theorem mkConsInsert (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (p:Sigma β) (l:List (Sigma β)) (h:(p::l).NodupKeys) :
    (⟨p::l,h⟩:AList β)=insertCF c p.1 p.2 (tailCF p l h) := by
  have hn:p.1∉l.keys := by cases h with | cons hn _=>exact fun hm=>hn _ hm rfl
  exact extCF (insertAbsent c p.1 p.2 (tailCF p l h) hn).symm
end Peanlib.AListUnionExact
#print axioms Peanlib.AListUnionExact.unionMem
#print axioms Peanlib.AListUnionExact.unionLookupLeft
#print axioms Peanlib.AListUnionExact.unionLookupRight
#print axioms Peanlib.AListUnionExact.unionLookupMem
#print axioms Peanlib.AListUnionExact.unionLookupMiddle
#print axioms Peanlib.AListUnionExact.dedupLookup
#print axioms Peanlib.AListUnionExact.insertAbsent

#print axioms Peanlib.AListUnionExact.insertCF
#print axioms Peanlib.AListUnionExact.insertAbsentRecord
#print axioms Peanlib.AListUnionExact.mkConsInsert
