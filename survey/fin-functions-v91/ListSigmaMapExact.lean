import ListSigmaAnyExact
namespace Peanlib.ListSigmaMapExact
open Peanlib.ListSigmaLookup Peanlib.ListSigmaKeyNodup Peanlib.ListCountErase Peanlib.ListNodupCount Peanlib.AListExact Peanlib.AListUnionExact Peanlib.AListPermExact Peanlib.ListSigmaAnyExact
abbrev Cert := Peanlib.ListCountErase.Cert
theorem findNone {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) (h:a∉l.keys) :
    l.find? (fun s=>a=s.1)=none := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    have hn:a≠p.1:=fun e=>h (e.symm ▸ List.Mem.head _)
    change (match decide (a=p.1) with | true=>some p | false=>l.find? (fun s=>a=s.1))=none
    rw [decide_eq_false hn]
    exact ih (fun e=>h (.tail _ e))
theorem findSome {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l:List (Sigma β)) (h:List.dlookup a l=some v) :
    l.find? (fun s=>a=s.1)=some (Sigma.mk a v) := by
  induction l with
  | nil=>cases h
  | cons p l ih=>
    obtain ⟨k,b⟩:=p
    change (if e:k=a then some (Eq.recOn e b) else List.dlookup a l)=some v at h
    change (match decide (a=k) with | true=>some (Sigma.mk k b) | false=>l.find? (fun s=>a=s.1))=_
    by_cases e:k=a
    · subst k;rw [dif_pos rfl] at h;cases h;rw [decide_eq_true rfl]
    · rw [dif_neg e] at h
      rw [decide_eq_false (fun z=>e z.symm)]
      exact ih h
theorem mapFind (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) :
    (List.dlookup a l).map (Sigma.mk a)=l.find? (fun s=>a=s.1) := by
  cases e:List.dlookup a l with
  | none=>exact (findNone a l ((dlookupNone c a l).mp e)).symm
  | some v=>exact (findSome a v l e).symm

theorem memConsSplit {α:Type u} {a b:α} {l:List α} (h:a∈b::l) : a=b∨a∈l := by
  cases h with | head=>exact Or.inl rfl | tail _ h=>exact Or.inr h
theorem mappedKey {α:Type u} {γ:Type w} {β:α→Type v} {δ:γ→Type z} (f:α→γ) (g:∀ a,β a→δ (f a))
    (hf:Function.Injective f) (a:α) (l:List (Sigma β)) :
    f a∈(l.map (Sigma.map f g)).keys↔a∈l.keys := by
  induction l with
  | nil=>exact ⟨(fun h=>nomatch h),(fun h=>nomatch h)⟩
  | cons p l ih=>
    change f a∈f p.1::(l.map (Sigma.map f g)).keys↔a∈p.1::l.keys
    constructor
    · intro h;cases memConsSplit h with | inl e=>exact Eq.mpr (congrArg (fun y=>y∈p.1::l.keys) (hf e)) (List.Mem.head _) | inr h=>exact .tail _ (ih.mp h)
    · intro h;cases memConsSplit h with | inl e=>exact Eq.mpr (congrArg (fun y=>y∈f p.1::(l.map (Sigma.map f g)).keys) (congrArg f e)) (List.Mem.head _) | inr h=>exact .tail _ (ih.mpr h)
theorem mappedSome {α:Type u} {γ:Type w} {β:α→Type v} {δ:γ→Type z} [DecidableEq α] [DecidableEq γ] (f:α→γ) (g:∀ a,β a→δ (f a))
    (hf:Function.Injective f) (a:α) (v:β a) (l:List (Sigma β)) (h:List.dlookup a l=some v) :
    List.dlookup (f a) (l.map (Sigma.map f g))=some (g a v) := by
  induction l with
  | nil=>cases h
  | cons p l ih=>
    obtain ⟨k,b⟩:=p
    change (if e:k=a then some (Eq.recOn e b) else List.dlookup a l)=some v at h
    change (if e:f k=f a then some (Eq.recOn e (g k b)) else List.dlookup (f a) (l.map (Sigma.map f g)))=some (g a v)
    by_cases e:k=a
    · subst k;rw [dif_pos rfl] at h;cases h;rw [dif_pos rfl]
    · rw [dif_neg e] at h
      rw [dif_neg (fun z=>e (hf z))]
      exact ih h
theorem dlookupMap (c:Cert) {α:Type u} {γ:Type w} {β:α→Type v} {δ:γ→Type z} [DecidableEq α] [DecidableEq γ] (f:α→γ) (g:∀ a,β a→δ (f a))
    (hf:Function.Injective f) (a:α) (l:List (Sigma β)) :
    List.dlookup (f a) (l.map (Sigma.map f g))=(List.dlookup a l).map (g a) := by
  cases e:List.dlookup a l with
  | none=>exact (dlookupNone c (f a) _).mpr (fun hm=>(dlookupNone c a l).mp e ((mappedKey f g hf a l).mp hm))
  | some v=>exact mappedSome f g hf a v l e
theorem dlookupMap1 (c:Cert) {α:Type u} {γ:Type w} {β:Type v} [DecidableEq α] [DecidableEq γ] (f:α→γ) (hf:Function.Injective f) (a:α) (l:List (Σ _:α,β)) :
    List.dlookup (f a) (l.map (Sigma.map f (fun _=>id)) : List (Σ _:γ,β))=List.dlookup a l :=
  (dlookupMap c (δ:=fun _=>β) f (fun _=>id) hf a l).trans (by cases List.dlookup a l <;> rfl)
theorem dlookupMap2 (c:Cert) {α:Type u} {β:α→Type v} {δ:α→Type z} [DecidableEq α] (g:∀ a,β a→δ a) (a:α) (l:List (Sigma β)) :
    List.dlookup a (l.map (Sigma.map id g))=(List.dlookup a l).map (g a) := dlookupMap c id g (fun _ _ h=>h) a l
theorem appendSome {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l r:List (Sigma β)) (h:List.dlookup a l=some v) :
    List.dlookup a (l++r)=some v := by
  induction l with
  | nil=>cases h
  | cons p l ih=>
    obtain ⟨k,b⟩:=p
    change (if e:k=a then some (Eq.recOn e b) else List.dlookup a l)=some v at h
    change (if e:k=a then some (Eq.recOn e b) else List.dlookup a (l++r))=some v
    by_cases e:k=a
    · rw [dif_pos e] at h ⊢;exact h
    · rw [dif_neg e] at h ⊢;exact ih h
theorem appendNone {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l r:List (Sigma β)) (h:a∉l.keys) : List.dlookup a (l++r)=List.dlookup a r := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    obtain ⟨k,b⟩:=p
    change (if e:k=a then some (Eq.recOn e b) else List.dlookup a (l++r))=_
    rw [dif_neg (fun e=>h (Eq.mp (congrArg (fun x=>x∈k::l.keys) e) (List.Mem.head _)))]
    exact ih (fun e=>h (.tail _ e))
theorem appendLookup (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (l r:List (Sigma β)) (a:α) :
    List.dlookup a (l++r)=(List.dlookup a l).or (List.dlookup a r) := by
  cases e:List.dlookup a l with
  | none=>exact appendNone a l r ((dlookupNone c a l).mp e)
  | some v=>exact appendSome a v l r e
theorem extractNone {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) (h:a∉l.keys) : List.kextract a l=(none,l) := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    rw [List.kextract,dif_neg (fun e:p.1=a=>h (Eq.mp (congrArg (fun x=>x∈p.1::l.keys) e) (List.Mem.head _))),ih (fun e=>h (.tail _ e))]
theorem extractSome {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l:List (Sigma β)) (h:List.dlookup a l=some v) :
    List.kextract a l=(some v,List.kerase a l) := by
  induction l with
  | nil=>cases h
  | cons p l ih=>
    obtain ⟨k,b⟩:=p
    change (if e:k=a then some (Eq.recOn e b) else List.dlookup a l)=some v at h
    by_cases e:k=a
    · rw [dif_pos e] at h
      rw [List.kextract,dif_pos e,eraseConsEq _ _ _ e.symm,h]
    · rw [dif_neg e] at h
      rw [List.kextract,dif_neg e,ih h,eraseConsNe _ _ _ (fun z=>e z.symm)]
theorem extractEq (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) :
    List.kextract a l=(List.dlookup a l,List.kerase a l) := by
  cases e:List.dlookup a l with
  | none=>
    have h: a∉l.keys:=(dlookupNone c a l).mp e
    rw [eraseAbsent c a l h]
    exact extractNone a l h
  | some v=>exact extractSome a v l e
end Peanlib.ListSigmaMapExact
#print axioms Peanlib.ListSigmaMapExact.mapFind
#print axioms Peanlib.ListSigmaMapExact.dlookupMap
#print axioms Peanlib.ListSigmaMapExact.dlookupMap1
#print axioms Peanlib.ListSigmaMapExact.dlookupMap2
#print axioms Peanlib.ListSigmaMapExact.appendLookup
#print axioms Peanlib.ListSigmaMapExact.extractEq
