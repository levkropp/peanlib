import ListSigmaMapExact
namespace Peanlib.AListRecordExact
open Peanlib.ListSigmaLookup Peanlib.ListSigmaKeyNodup Peanlib.ListCountErase Peanlib.ListNodupCount Peanlib.AListExact Peanlib.AListUnionExact Peanlib.AListPermExact Peanlib.ListSigmaAnyExact Peanlib.ListSigmaMapExact
abbrev Cert := Peanlib.ListCountErase.Cert
def eraseCF (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (s:AList β) : AList β :=
  ⟨List.kerase a s.entries,eraseKeyNodup c a s.entries s.nodupKeys⟩
def unionCF (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (s t:AList β) : AList β :=
  ⟨List.kunion s.entries t.entries,unionKeyNodup c s.entries t.entries s.nodupKeys t.nodupKeys⟩
def packExtract {α:Type u} {β:α→Type v} {a:α} (t:Option (β a)×List (Sigma β)) (h:t.2.NodupKeys) : Option (β a)×AList β :=
  match t,h with | (v,l),h=>(v,⟨l,h⟩)
theorem packCongr {α:Type u} {β:α→Type v} {a:α} {t u:Option (β a)×List (Sigma β)} (e:t=u) (h:t.2.NodupKeys) (k:u.2.NodupKeys) : packExtract t h=packExtract u k := by cases e;rfl
def extractCF (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (s:AList β) : Option (β a)×AList β :=
  let t:=List.kextract a s.entries
  let h:t.2.NodupKeys:=Eq.mpr (congrArg (fun e:Option (β a)×List (Sigma β)=>e.2.NodupKeys) (extractEq c a s.entries)) (eraseKeyNodup c a s.entries s.nodupKeys)
  packExtract t h
theorem eraseErase (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (s:AList β) :
    eraseCF c b (eraseCF c a s)=eraseCF c a (eraseCF c b s) := extCF (eraseComm b a s.entries)
theorem insertInsert (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v w:β a) (s:AList β) :
    insertCF c a w (insertCF c a v s)=insertCF c a w s := by
  apply extCF
  change (Sigma.mk a w::List.kerase a (Sigma.mk a v::List.kerase a s.entries))=Sigma.mk a w::List.kerase a s.entries
  rw [eraseConsEq a (Sigma.mk a v) (List.kerase a s.entries) rfl]
theorem insertInsertNe (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (v:β a) (w:β b) (s:AList β) (h:a≠b) :
    (insertCF c b w (insertCF c a v s)).entries.Perm (insertCF c a v (insertCF c b w s)).entries := by
  change (Sigma.mk b w::List.kerase b (Sigma.mk a v::List.kerase a s.entries)).Perm (Sigma.mk a v::List.kerase a (Sigma.mk b w::List.kerase b s.entries))
  rw [eraseConsNe _ _ _ (fun z=>h z.symm),eraseConsNe _ _ _ h,eraseComm b a s.entries]
  exact .swap _ _ _
theorem unionEraseRaw {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l r:List (Sigma β)) :
    List.kerase a (List.kunion l r)=List.kunion (List.kerase a l) (List.kerase a r) := by
  induction l generalizing r with
  | nil=>rfl
  | cons p l ih=>
    change List.kerase a (p::List.kunion l (List.kerase p.1 r))=_
    by_cases e:a=p.1
    · rw [eraseConsEq _ _ _ e,eraseConsEq _ _ _ e,e]
    · rw [eraseConsNe _ _ _ e,eraseConsNe _ _ _ e]
      change p::List.kerase a (List.kunion l (List.kerase p.1 r))=p::List.kunion (List.kerase a l) (List.kerase p.1 (List.kerase a r))
      rw [ih,eraseComm a p.1 r]
theorem unionErase (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (s t:AList β) :
    eraseCF c a (unionCF c s t)=unionCF c (eraseCF c a s) (eraseCF c a t) := extCF (unionEraseRaw a s.entries t.entries)
theorem insertUnion (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (s t:AList β) :
    insertCF c a v (unionCF c s t)=unionCF c (insertCF c a v s) t := by
  apply extCF
  change Sigma.mk a v::List.kerase a (List.kunion s.entries t.entries)=Sigma.mk a v::List.kunion (List.kerase a s.entries) (List.kerase a t.entries)
  rw [unionEraseRaw]
theorem extractRecord (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (s:AList β) :
    extractCF c a s=(s.lookup a,eraseCF c a s) := by
  exact packCongr (extractEq c a s.entries) _ (eraseKeyNodup c a s.entries s.nodupKeys)
theorem lookupUnionAssoc (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l m r:List (Sigma β)) :
    v∈List.dlookup a (List.kunion (List.kunion l m) r)↔v∈List.dlookup a (List.kunion l (List.kunion m r)) := by
  constructor
  · intro h
    apply (unionLookupAny c a v l (List.kunion m r)).mpr
    cases (unionLookupAny c a v (List.kunion l m) r).mp h with
    | inl h=>cases (unionLookupAny c a v l m).mp h with
      | inl h=>exact Or.inl h
      | inr h=>exact Or.inr ⟨h.1,(unionLookupAny c a v m r).mpr (Or.inl h.2)⟩
    | inr h=>
      have hl: a∉l.keys:=fun hm=>h.1 ((unionMemAny c a l m).mpr (Or.inl hm))
      have hm: a∉m.keys:=fun hm=>h.1 ((unionMemAny c a l m).mpr (Or.inr hm))
      exact Or.inr ⟨hl,(unionLookupAny c a v m r).mpr (Or.inr ⟨hm,h.2⟩)⟩
  · intro h
    apply (unionLookupAny c a v (List.kunion l m) r).mpr
    cases (unionLookupAny c a v l (List.kunion m r)).mp h with
    | inl h=>exact Or.inl ((unionLookupAny c a v l m).mpr (Or.inl h))
    | inr h=>cases (unionLookupAny c a v m r).mp h.2 with
      | inl hm=>exact Or.inl ((unionLookupAny c a v l m).mpr (Or.inr ⟨h.1,hm⟩))
      | inr hm=>exact Or.inr ⟨fun z=>((unionMemAny c a l m).mp z).elim h.1 hm.1,hm.2⟩
theorem unionAssoc (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (s t u:AList β) :
    (List.kunion (List.kunion s.entries t.entries) u.entries).Perm (List.kunion s.entries (List.kunion t.entries u.entries)) :=
  lookupExt c _ _ (unionKeyNodup c _ _ (unionKeyNodup c _ _ s.nodupKeys t.nodupKeys) u.nodupKeys) (unionKeyNodup c _ _ s.nodupKeys (unionKeyNodup c _ _ t.nodupKeys u.nodupKeys)) (fun a v=>lookupUnionAssoc c a v s.entries t.entries u.entries)
theorem lookupUnionDisj (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l r:List (Sigma β)) (h:∀ k∈l.keys,k∉r.keys) :
    v∈List.dlookup a (List.kunion l r)↔v∈List.dlookup a (List.kunion r l) := by
  constructor
  · intro e
    apply (unionLookupAny c a v r l).mpr
    cases (unionLookupAny c a v l r).mp e with
    | inr h=>exact Or.inl h.2
    | inl e=>exact Or.inr ⟨h a (keyBack a v l (ofLookupMem c a v l e)),e⟩
  · intro e
    apply (unionLookupAny c a v l r).mpr
    cases (unionLookupAny c a v r l).mp e with
    | inr h=>exact Or.inl h.2
    | inl e=>exact Or.inr ⟨fun hm=>h a hm (keyBack a v r (ofLookupMem c a v r e)),e⟩
theorem unionCommDisj (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (s t:AList β) (h:∀ k∈s.entries.keys,k∉t.entries.keys) :
    (List.kunion s.entries t.entries).Perm (List.kunion t.entries s.entries) :=
  lookupExt c _ _ (unionKeyNodup c _ _ s.nodupKeys t.nodupKeys) (unionKeyNodup c _ _ t.nodupKeys s.nodupKeys) (fun a v=>lookupUnionDisj c a v s.entries t.entries h)
end Peanlib.AListRecordExact
#print axioms Peanlib.AListRecordExact.eraseCF
#print axioms Peanlib.AListRecordExact.unionCF
#print axioms Peanlib.AListRecordExact.extractCF
#print axioms Peanlib.AListRecordExact.eraseErase
#print axioms Peanlib.AListRecordExact.insertInsert
#print axioms Peanlib.AListRecordExact.insertInsertNe
#print axioms Peanlib.AListRecordExact.unionErase
#print axioms Peanlib.AListRecordExact.insertUnion
#print axioms Peanlib.AListRecordExact.extractRecord
#print axioms Peanlib.AListRecordExact.unionAssoc
#print axioms Peanlib.AListRecordExact.unionCommDisj
