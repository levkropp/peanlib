import ListSigmaKeyNodup
import Mathlib.Data.List.AList
namespace Peanlib.AListExact
open Peanlib.ListSigmaLookup Peanlib.ListSigmaKeyNodup Peanlib.ListNodupCount Peanlib.ListCountErase
abbrev Cert := Peanlib.ListCountErase.Cert
theorem headNone {α:Type u} (l:List α) (h:l.head?=none) : l=[] := by cases l with | nil=>rfl | cons a l=>cases h
theorem optionListInj {α:Type u} {a b:Option α} (h:a.toList=b.toList) : a=b := by
  cases a with
  | none=>cases b with | none=>rfl | some b=>cases h
  | some a=>cases b with | none=>cases h | some b=>exact congrArg some (List.cons.inj h).1
theorem optionMem {α:Type u} (o:Option α) (a:α) : a∈o↔a∈o.toList := by
  cases o with
  | none=>exact ⟨fun h=>False.elim (nomatch h),fun h=>nomatch h⟩
  | some b=>
    constructor
    · intro h;cases h;exact .head _
    · intro h;cases h with | head=>rfl | tail _ h=>exact False.elim (nomatch h)
theorem dlookupNone (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) : List.dlookup a l=none↔a∉l.keys := by
  constructor
  · intro h hm;obtain ⟨v,hv⟩:=keyOrigin a l hm
    have e:List.lookupAll a l=[] := headNone _ ((headLookup a l).trans h)
    exact (lookupNil c a l).mp e v hv
  · intro h
    have e:List.lookupAll a l=[] := (lookupNil c a l).mpr (fun v hv=>h (keyBack a v l hv))
    exact (headLookup a l).symm.trans (congrArg List.head? e)
theorem lookupNone (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (s:AList β) : s.lookup a=none↔a∉s := dlookupNone c a s.entries
theorem dlookupSome (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) : (List.dlookup a l).isSome↔a∈l.keys := by
  cases e:List.dlookup a l with
  | none=>exact ⟨fun h=>False.elim (Bool.noConfusion h),fun h=>False.elim ((dlookupNone c a l).mp e h)⟩
  | some v=>
    constructor
    · intro _
      cases memOrNot a l.keys with
      | inl h=>exact h
      | inr h=>have bad:=e.symm.trans ((dlookupNone c a l).mpr h);cases bad
    · intro _;rfl
theorem lookupSome (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (s:AList β) : (s.lookup a).isSome↔a∈s := dlookupSome c a s.entries
theorem dlookupMem (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (b:β a) (l:List (Sigma β)) (h:l.NodupKeys) : b∈List.dlookup a l↔Sigma.mk a b∈l :=
  (optionMem _ _).trans (Eq.mp (congrArg (fun xs:List (β a)=>b∈xs↔Sigma.mk a b∈l) (lookupEqD c a l h)) (lookupMem a b l))
theorem lookupMember (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (b:β a) (s:AList β) : b∈s.lookup a↔Sigma.mk a b∈s.entries := dlookupMem c a b s.entries s.nodupKeys
theorem lookupPerm (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (s t:AList β) (hp:s.entries.Perm t.entries) : s.lookup a=t.lookup a :=
  optionListInj ((lookupEqD c a s.entries s.nodupKeys).symm.trans ((Peanlib.ListSigmaLookup.lookupPerm c a s.entries t.entries s.nodupKeys hp).trans (lookupEqD c a t.entries t.nodupKeys)))

theorem eraseCountOther (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (l:List (Sigma β)) (h:b≠a) :
    (List.kerase a l).keys.count b=l.keys.count b := by
  rw [keysErase,eraseSingle c,if_neg (fun he=>h (eq_of_beq he).symm),Nat.sub_zero]
theorem eraseMem (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (l:List (Sigma β)) (h:l.NodupKeys) :
    b∈(List.kerase a l).keys↔b≠a ∧ b∈l.keys := by
  constructor
  · intro hm
    exact ⟨fun e=>eraseKeyAbsent c a l h (e ▸ hm),eraseKeySubset c a b l hm⟩
  · intro ⟨hne,hm⟩
    cases memOrNot b (List.kerase a l).keys with
    | inl hm=>exact hm
    | inr hn=>
      have hz:= (countZero (listCert c) b _).mpr hn
      rw [eraseCountOther c a b l hne] at hz
      exact False.elim ((countZero (listCert c) b l.keys).mp hz hm)
theorem eraseLookup (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (s:AList β) : List.dlookup a (List.kerase a s.entries)=none := dlookupErase c a s.entries s.nodupKeys
theorem lookupAllEraseNe {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (l:List (Sigma β)) (h:a≠b) :
    List.lookupAll a (List.kerase b l)=List.lookupAll a l := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    obtain ⟨k,v⟩:=p
    change List.lookupAll a (bif decide (b=k) then l else Sigma.mk k v::List.kerase b l)=List.lookupAll a (Sigma.mk k v::l)
    by_cases e:b=k
    · rw [decide_eq_true e]
      change List.lookupAll a l=(if hk:k=a then Eq.recOn hk v::List.lookupAll a l else List.lookupAll a l)
      rw [dif_neg (fun z=>h ((e.trans z).symm))]
    · rw [decide_eq_false e]
      change (if hk:k=a then Eq.recOn hk v::List.lookupAll a (List.kerase b l) else List.lookupAll a (List.kerase b l))=_
      rw [ih];rfl
theorem eraseLookupOther (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (s:AList β) (h:a≠b) : List.dlookup a (List.kerase b s.entries)=s.lookup a :=
  optionListInj ((lookupEqD c a _ (eraseKeyNodup c b s.entries s.nodupKeys)).symm.trans ((lookupAllEraseNe a b s.entries h).trans (lookupEqD c a _ s.nodupKeys)))
theorem insertMem (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (v:β b) (s:AList β) :
    a∈(List.kinsert b v s.entries).keys↔a=b∨a∈s := by
  change a∈b::(List.kerase b s.entries).keys↔a=b∨a∈s.entries.keys
  constructor
  · intro h;cases h with | head=>exact Or.inl rfl | tail _ h=>exact Or.inr ((eraseMem c b a s.entries s.nodupKeys).mp h).2
  · intro h;cases h with
    | inl e=>exact e.symm ▸ List.Mem.head _
    | inr h=>
      by_cases e:a=b
      · exact e.symm ▸ List.Mem.head _
      · exact .tail _ ((eraseMem c b a s.entries s.nodupKeys).mpr ⟨e,h⟩)
theorem insertLookup (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (s:AList β) :
    List.dlookup a (List.kinsert a v s.entries)=some v := by
  have h: v∈List.dlookup a (List.kinsert a v s.entries) := (dlookupMem c a v _ (keyInsertNodup c a v s.entries s.nodupKeys)).mpr (.head _)
  exact h
theorem insertLookupOther (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (v:β b) (s:AList β) (h:a≠b) :
    List.dlookup a (List.kinsert b v s.entries)=s.lookup a := by
  change (if hk:b=a then some (Eq.recOn hk v) else List.dlookup a (List.kerase b s.entries))=_
  rw [dif_neg (fun e=>h e.symm)]
  exact eraseLookupOther c a b s h
theorem insertNone (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (v:β b) (s:AList β) :
    List.dlookup a (List.kinsert b v s.entries)=none↔a≠b∧s.lookup a=none := by
  constructor
  · intro h
    have hn:¬a∈(List.kinsert b v s.entries).keys:=(dlookupNone c a _).mp h
    exact ⟨fun e=>hn ((insertMem c a b v s).mpr (Or.inl e)),(lookupNone c a s).mpr (fun hm=>hn ((insertMem c a b v s).mpr (Or.inr hm)))⟩
  · intro ⟨hne,hn⟩
    exact (dlookupNone c a _).mpr (fun hm=>((insertMem c a b v s).mp hm).elim hne ((lookupNone c a s).mp hn))
end Peanlib.AListExact
#print axioms Peanlib.AListExact.lookupNone
#print axioms Peanlib.AListExact.lookupSome
#print axioms Peanlib.AListExact.lookupMember
#print axioms Peanlib.AListExact.lookupPerm
#print axioms Peanlib.AListExact.eraseMem
#print axioms Peanlib.AListExact.eraseLookup
#print axioms Peanlib.AListExact.eraseLookupOther
#print axioms Peanlib.AListExact.insertMem
#print axioms Peanlib.AListExact.insertLookup
#print axioms Peanlib.AListExact.insertLookupOther
#print axioms Peanlib.AListExact.insertNone
