import AListPermExact
namespace Peanlib.ListSigmaAnyExact
open Peanlib.ListSigmaLookup Peanlib.ListSigmaKeyNodup Peanlib.ListCountErase Peanlib.ListNodupCount Peanlib.AListExact Peanlib.AListUnionExact Peanlib.AListPermExact
abbrev Cert := Peanlib.ListCountErase.Cert

theorem getMem {α:Type u} (l:List α) (i:Fin l.length) : l.get i∈l := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih=>obtain ⟨k,hk⟩:=i;cases k with | zero=>exact .head _ | succ k=>exact .tail _ (ih ⟨k,Nat.lt_of_succ_lt_succ hk⟩)
theorem headGet {α:Type u} (l:List α) (h:0<l.length) (a:α) (e:l.head?=some a) : l.get ⟨0,h⟩=a := by
  cases l with | nil=>exact False.elim (Nat.not_lt_zero _ h) | cons x l=>exact Option.some.inj e
theorem ofLookupMem (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l:List (Sigma β)) (h:v∈List.dlookup a l) : Sigma.mk a v∈l := by
  have hsome:(List.dlookup a l).isSome=true:=congrArg Option.isSome (show List.dlookup a l=some v from h)
  have hk: a∈l.keys := (dlookupSome c a l).mp hsome
  have hp:0<(List.lookupAll a l).length := Eq.mpr (congrArg (fun n=>0<n) (lookupLength a l)) (lower (listCert c) a l.keys hk)
  have hh:(List.lookupAll a l).head?=some v := (headLookup a l).trans h
  have e:=headGet _ hp v hh
  exact (lookupMem a v l).mp (Eq.mp (congrArg (fun x=>x∈List.lookupAll a l) e) (getMem _ ⟨0,hp⟩))
theorem lookupOfMem (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l:List (Sigma β)) (hl:l.NodupKeys) (h:Sigma.mk a v∈l) : v∈List.dlookup a l :=
  (dlookupMem c a v l hl).mpr h
theorem permLookup (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l r:List (Sigma β)) (hl:l.NodupKeys) (hp:l.Perm r) :
    List.dlookup a l=List.dlookup a r := optionListInj ((lookupEqD c a l hl).symm.trans ((Peanlib.ListSigmaLookup.lookupPerm c a l r hl hp).trans (lookupEqD c a r (permKeys c hp hl))))
theorem memberSplit {α:Type u} {a:α} {l:List α} (h:a∈l) : ∃ x y,l=x++a::y := by
  induction h with
  | head l=>exact ⟨[],l,rfl⟩
  | tail b h ih=>obtain ⟨x,y,e⟩:=ih;exact ⟨b::x,y,congrArg (List.cons b) e⟩
theorem moveHead {α:Type u} (a:α) (x y:List α) : (x++a::y).Perm (a::(x++y)) := by
  induction x with
  | nil=>exact List.Perm.refl _
  | cons b x ih=>exact (List.Perm.cons b ih).trans (.swap _ _ _)
theorem noKeyHead {α:Type u} {β:α→Type v} {p:Sigma β} {l:List (Sigma β)} (hl:(p::l).NodupKeys) : p.1∉l.keys := by
  cases hl with | cons hn h=>exact fun hm=>hn _ hm rfl
theorem noEntryHead {α:Type u} {β:α→Type v} {p:Sigma β} {l:List (Sigma β)} (hl:(p::l).NodupKeys) : p∉l :=
  fun h=>noKeyHead hl (by cases p with | mk a b=>exact keyBack a b l h)
theorem permOfMember (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (l r:List (Sigma β)) (hl:l.NodupKeys) (hr:r.NodupKeys)
    (h:∀ p,p∈l↔p∈r) : l.Perm r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>exact .nil | cons p r=>exact False.elim (nomatch ((h p).mpr (.head _)))
  | cons p l ih=>
    obtain ⟨pre,suf,e⟩:=memberSplit ((h p).mp (.head _))
    subst r
    have perm:=moveHead p pre suf
    have hn:(p::(pre++suf)).NodupKeys:=permKeys c perm hr
    have equiv:∀ x,x∈l↔x∈pre++suf:=by
      intro x
      have e: x∈p::l↔x∈p::(pre++suf):=(h x).trans (permMem perm x)
      constructor
      · intro hx
        have hh:=e.mp (.tail _ hx)
        cases hh with | head=>exact False.elim (noEntryHead hl hx) | tail _ hh=>exact hh
      · intro hx
        have hh:=e.mpr (.tail _ hx)
        cases hh with | head=>exact False.elim (noEntryHead hn hx) | tail _ hh=>exact hh
    exact (List.Perm.cons p (ih _ (tailKeys hl) (tailKeys hn) equiv)).trans perm.symm
theorem lookupExt (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (l r:List (Sigma β)) (hl:l.NodupKeys) (hr:r.NodupKeys)
    (h:∀ (a:α) (b:β a),b∈List.dlookup a l↔b∈List.dlookup a r) : l.Perm r := by
  apply permOfMember c l r hl hr
  intro p;obtain ⟨a,b⟩:=p
  exact (dlookupMem c a b l hl).symm.trans ((h a b).trans (dlookupMem c a b r hr))
theorem eraseMemOther (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (l:List (Sigma β)) (h:a≠b) :
    a∈(List.kerase b l).keys↔a∈l.keys := by
  constructor
  · exact eraseKeySubset c b a l
  · intro hm
    cases memOrNot a (List.kerase b l).keys with
    | inl h=>exact h
    | inr hn=>
      have hz: (List.kerase b l).keys.count a=0:=(countZero (listCert c) a _).mpr hn
      rw [eraseCountOther c b a l h] at hz
      exact False.elim ((countZero (listCert c) a l.keys).mp hz hm)
theorem eraseAbsent (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) (h:a∉l.keys) :
    List.kerase a l=l:=eraseNoLookup a l ((dlookupNone c a l).mpr h)
theorem insertMemAny (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (v:β b) (l:List (Sigma β)) :
    a∈(List.kinsert b v l).keys↔a=b∨a∈l.keys := by
  change a∈b::(List.kerase b l).keys↔a=b∨a∈l.keys
  constructor
  · intro h;cases h with | head=>exact Or.inl rfl | tail _ h=>exact Or.inr (eraseKeySubset c b a l h)
  · intro h;cases h with
    | inl h=>exact h.symm ▸ List.Mem.head _
    | inr h=>
      by_cases e:a=b
      · exact e.symm ▸ List.Mem.head _
      · exact .tail _ ((eraseMemOther c a b l e).mpr h)
theorem unionMemAny (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l r:List (Sigma β)) :
    a∈(List.kunion l r).keys↔a∈l.keys∨a∈r.keys := by
  constructor
  · exact unionKeySubset c a l r
  · induction l generalizing r with
    | nil=>intro h;exact h.elim (fun e=>nomatch e) id
    | cons p l ih=>
      change (a∈p.1::l.keys∨a∈r.keys)→a∈p.1::(List.kunion l (List.kerase p.1 r)).keys
      intro h
      by_cases e:a=p.1
      · exact e.symm ▸ List.Mem.head _
      · apply List.Mem.tail;apply ih
        cases h with
        | inl h=>cases h with | head=>exact False.elim (e rfl) | tail _ h=>exact Or.inl h
        | inr h=>exact Or.inr ((eraseMemOther c a p.1 r e).mpr h)
theorem eraseLookupAny (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (l:List (Sigma β)) (hab:a≠b) : List.dlookup a (List.kerase b l)=List.dlookup a l := by
  cases e:List.dlookup a l with
  | none=>
    have hn: a∉l.keys:=(dlookupNone c a l).mp e
    exact (dlookupNone c a _).mpr (fun hm=>hn (eraseKeySubset c b a l hm))
  | some v=>
    exact (headLookup a _).symm.trans ((congrArg List.head? (lookupAllEraseNe a b l hab)).trans ((headLookup a l).trans e))
theorem insertLookupAny (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (v:β b) (l:List (Sigma β)) (hab:a≠b) :
    List.dlookup a (List.kinsert b v l)=List.dlookup a l := by
  change (if h:b=a then some (Eq.recOn h v) else List.dlookup a (List.kerase b l))=_
  rw [dif_neg (fun e=>hab e.symm)]
  exact eraseLookupAny c a b l hab
theorem unionSomeAny {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l r:List (Sigma β)) (h:List.dlookup a l=some v) :
    List.dlookup a (List.kunion l r)=some v := by
  induction l generalizing r with
  | nil=>cases h
  | cons p l ih=>
    obtain ⟨k,b⟩:=p
    change (if e:k=a then some (Eq.recOn e b) else List.dlookup a l)=some v at h
    change (if e:k=a then some (Eq.recOn e b) else List.dlookup a (List.kunion l (List.kerase k r)))=some v
    by_cases e:k=a
    · rw [dif_pos e] at h ⊢;exact h
    · rw [dif_neg e] at h ⊢;exact ih _ h
theorem unionLeftAny (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l r:List (Sigma β)) (h:a∈l.keys) : List.dlookup a (List.kunion l r)=List.dlookup a l := by
  have hp: (List.dlookup a l).isSome=true:=(dlookupSome c a l).mpr h
  cases e:List.dlookup a l with
  | none=>rw [e] at hp;cases hp
  | some v=>exact unionSomeAny a v l r e
theorem unionNoneAny (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l r:List (Sigma β)) (h:List.dlookup a l=none) : List.dlookup a (List.kunion l r)=List.dlookup a r := by
  induction l generalizing r with
  | nil=>rfl
  | cons p l ih=>
    obtain ⟨k,b⟩:=p
    change (if e:k=a then some (Eq.recOn e b) else List.dlookup a l)=none at h
    change (if e:k=a then some (Eq.recOn e b) else List.dlookup a (List.kunion l (List.kerase k r)))=List.dlookup a r
    by_cases e:k=a
    · rw [dif_pos e] at h;cases h
    · rw [dif_neg e] at h ⊢;exact (ih _ h).trans (eraseLookupAny c a k r (fun z=>e z.symm))
theorem unionRightAny (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l r:List (Sigma β)) (h:a∉l.keys) :
    List.dlookup a (List.kunion l r)=List.dlookup a r:=unionNoneAny c a l r ((dlookupNone c a l).mpr h)
theorem unionLookupAny (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l r:List (Sigma β)) :
    v∈List.dlookup a (List.kunion l r)↔v∈List.dlookup a l∨a∉l.keys∧v∈List.dlookup a r := by
  cases memOrNot a l.keys with
  | inl h=>
    rw [unionLeftAny c a l r h]
    exact ⟨Or.inl,fun e=>e.elim id (fun e=>False.elim (e.1 h))⟩
  | inr h=>
    rw [unionRightAny c a l r h]
    exact ⟨fun hm=>Or.inr ⟨h,hm⟩,fun e=>e.elim (fun hm=>by have bad:=((dlookupNone c a l).mpr h).symm.trans hm;cases bad) And.right⟩
theorem unionMiddleAny (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l m r:List (Sigma β))
    (h:v∈List.dlookup a (List.kunion l r)) (hn:a∉m.keys) : v∈List.dlookup a (List.kunion (List.kunion l m) r) := by
  cases (unionLookupAny c a v l r).mp h with
  | inl h=>exact (unionLookupAny c a v _ r).mpr (Or.inl ((unionLookupAny c a v l m).mpr (Or.inl h)))
  | inr h=>exact (unionLookupAny c a v _ r).mpr (Or.inr ⟨fun hmem=>((unionMemAny c a l m).mp hmem).elim h.1 hn,h.2⟩)
theorem sublistMem {α:Type u} {l r:List α} (h:l.Sublist r) {a:α} (hm:a∈l) : a∈r := by
  induction h with
  | slnil=>exact False.elim (nomatch hm)
  | cons b h ih=>exact .tail _ (ih hm)
  | cons_cons b h ih=>cases hm with | head=>exact .head _ | tail _ h=>exact .tail _ (ih h)
theorem sublistLookup (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l r:List (Sigma β))
    (hr:r.NodupKeys) (h:l.Sublist r) (hm:v∈List.dlookup a l) : v∈List.dlookup a r :=
  lookupOfMem c a v r hr (sublistMem h (ofLookupMem c a v l hm))
theorem eraseKeySubsetAny (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) {b:α}
    (h:b∈(List.kerase a l).keys) : b∈l.keys := eraseKeySubset c a b l h
end Peanlib.ListSigmaAnyExact
#print axioms Peanlib.ListSigmaAnyExact.ofLookupMem
#print axioms Peanlib.ListSigmaAnyExact.lookupOfMem
#print axioms Peanlib.ListSigmaAnyExact.permLookup
#print axioms Peanlib.ListSigmaAnyExact.lookupExt
#print axioms Peanlib.ListSigmaAnyExact.eraseMemOther
#print axioms Peanlib.ListSigmaAnyExact.eraseAbsent
#print axioms Peanlib.ListSigmaAnyExact.insertMemAny
#print axioms Peanlib.ListSigmaAnyExact.unionMemAny
#print axioms Peanlib.ListSigmaAnyExact.eraseLookupAny
#print axioms Peanlib.ListSigmaAnyExact.insertLookupAny
#print axioms Peanlib.ListSigmaAnyExact.unionLeftAny
#print axioms Peanlib.ListSigmaAnyExact.unionRightAny
#print axioms Peanlib.ListSigmaAnyExact.unionLookupAny
#print axioms Peanlib.ListSigmaAnyExact.unionMiddleAny

#print axioms Peanlib.ListSigmaAnyExact.sublistLookup
#print axioms Peanlib.ListSigmaAnyExact.eraseKeySubsetAny
