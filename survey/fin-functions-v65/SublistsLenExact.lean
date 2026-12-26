import ListLengthExact
import InitsTailsRelations
import Mathlib.Data.List.Sublists
namespace Peanlib.SublistsLenExact
open Peanlib.NatRangeExact Peanlib.FinCountClean Peanlib.ListUnitShape Peanlib.NatRangeSubperm

theorem nilSublist {α:Type u} (l:List α) : List.Sublist [] l := by
  induction l with | nil=>exact .slnil | cons a l ih=>exact .cons a ih
theorem auxOrigin {α:Type u} {β:Type v} (l:List α) (k:Nat) (f:List α→β) (r:List β) (x:β) (h:x∈List.sublistsLenAux k l f r) :
    (∃ s:List α,List.Sublist s l∧s.length=tally unit k∧x=f s)∨x∈r := by
  induction l generalizing k f r with
  | nil=>
    cases k with
    | zero=>
      change x∈f []::r at h
      cases h with | head=>exact Or.inl ⟨[],List.Sublist.slnil,rfl,rfl⟩ | tail _ h=>exact Or.inr h
    | succ k=>exact Or.inr h
  | cons a l ih=>
    cases k with
    | zero=>
      change x∈f []::r at h
      cases h with | head=>exact Or.inl ⟨[],nilSublist (a::l),rfl,rfl⟩ | tail _ h=>exact Or.inr h
    | succ k=>
      change x∈List.sublistsLenAux (k+1) l f (List.sublistsLenAux k l (fun s=>f (a::s)) r) at h
      cases ih (k+1) f _ h with
      | inl h=>
        obtain ⟨s,hs,hlen,he⟩:=h
        exact Or.inl ⟨s,.cons a hs,hlen,he⟩
      | inr h=>
        cases ih k (fun s=>f (a::s)) r h with
        | inr h=>exact Or.inr h
        | inl h=>
          obtain ⟨s,hs,hlen,he⟩:=h
          exact Or.inl ⟨a::s,.cons_cons a hs,congrArg Nat.succ hlen,he⟩

theorem auxAccMem {α:Type u} {β:Type v} (l:List α) (k:Nat) (f:List α→β) (r:List β) (x:β) (h:x∈r) : x∈List.sublistsLenAux k l f r := by
  induction l generalizing k f r with
  | nil=>cases k with | zero=>exact .tail _ h | succ k=>exact h
  | cons a l ih=>
    cases k with
    | zero=>exact .tail _ h
    | succ k=>exact ih (k+1) f _ (ih k (fun s=>f (a::s)) r h)

theorem auxEmit {α:Type u} {β:Type v} (l s:List α) (k:Nat) (f:List α→β) (r:List β) (hs:List.Sublist s l) (hlen:s.length=tally unit k) : f s∈List.sublistsLenAux k l f r := by
  induction l generalizing s k f r with
  | nil=>
    cases hs
    cases k with
    | zero=>exact .head _
    | succ k=>exact False.elim (Nat.noConfusion hlen)
  | cons a l ih=>
    cases k with
    | zero=>
      have e:=Peanlib.ListLengthExact.lenNil s hlen
      subst s;exact .head _
    | succ k=>
      cases hs with
      | cons a hs=>exact ih _ (k+1) f _ hs hlen
      | cons_cons a hs=>
        apply auxAccMem l (k+1) f _
        exact ih _ k (fun s=>f (a::s)) r hs (Nat.succ.inj hlen)

theorem memLen (c:RangeCert) {α:Type u} (l s:List α) (k:Nat) : s∈List.sublistsLen k l↔List.Sublist s l∧s.length=k := by
  constructor
  · intro h
    cases auxOrigin l k id [] s h with
    | inr h=>exact False.elim (nomatch h)
    | inl h=>
      obtain ⟨t,hs,hlen,e⟩:=h
      change s=t at e
      subst s;exact ⟨hs,hlen.trans (unitIdentity (sumCert c) k)⟩
  · intro h;obtain ⟨hs,hlen⟩:=h
    exact auxEmit l s k id [] hs (hlen.trans (unitIdentity (sumCert c) k).symm)

theorem memSelf (c:RangeCert) {α:Type u} (l s:List α) (h:List.Sublist s l) : s∈List.sublistsLen s.length l := (memLen c l s s.length).mpr ⟨h,rfl⟩

theorem noLong (c:RangeCert) {α:Type u} (l:List α) (k:Nat) (h:l.length<k) : List.sublistsLen k l=[] := by
  cases e:List.sublistsLen k l with
  | nil=>rfl
  | cons a r=>
    have hm:a∈List.sublistsLen k l:=Eq.mpr (congrArg (fun t=>a∈t) e) (.head _)
    obtain ⟨hs,hlen⟩:=(memLen c l a k).mp hm
    exact False.elim (Nat.not_le_of_gt h (Eq.mp (congrArg (fun t=>t≤l.length) hlen) (sublistLen hs)))

theorem auxImpossible {α:Type u} {β:Type v} (l:List α) (k:Nat) (f:List α→β) (r:List β) (h:l.length<k) : List.sublistsLenAux k l f r=r := by
  induction l generalizing k f r with
  | nil=>cases k with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ k=>rfl
  | cons a l ih=>
    cases k with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ k=>
      have h':l.length<k:=Nat.lt_of_succ_lt_succ h
      change List.sublistsLenAux (k+1) l f (List.sublistsLenAux k l (fun s=>f (a::s)) r)=r
      rw [ih k (fun s=>f (a::s)) r h',ih (k+1) f r (Nat.lt_trans h' (Nat.lt_succ_self _))]

theorem auxFull {α:Type u} {β:Type v} (l:List α) (f:List α→β) (r:List β) : List.sublistsLenAux l.length l f r=f l::r := by
  induction l generalizing f r with
  | nil=>rfl
  | cons a l ih=>
    change List.sublistsLenAux (l.length+1) l f (List.sublistsLenAux l.length l (fun s=>f (a::s)) r)=f (a::l)::r
    rw [auxImpossible l _ f _ (Nat.lt_succ_self _),ih]

theorem appNil {α:Type u} (l:List α) : l++[]=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem auxAppend {α:Type u} {β:Type v} {γ:Type w} (l:List α) (k:Nat) (f:List α→β) (g:β→γ) (r:List β) (s:List γ) :
    List.sublistsLenAux k l (g∘f) (r.map g++s)=(List.sublistsLenAux k l f r).map g++s := by
  induction l generalizing k f r s with
  | nil=>cases k <;> rfl
  | cons a l ih=>
    cases k with
    | zero=>rfl
    | succ k=>
      change List.sublistsLenAux (k+1) l (g∘f) (List.sublistsLenAux k l (g∘(f∘List.cons a)) (r.map g++s))=(List.sublistsLenAux (k+1) l f (List.sublistsLenAux k l (f∘List.cons a) r)).map g++s
      rw [ih k (f∘List.cons a) r s,ih (k+1) f (List.sublistsLenAux k l (f∘List.cons a) r) s]

theorem auxEq {α:Type u} {β:Type v} (l:List α) (k:Nat) (f:List α→β) (r:List β) : List.sublistsLenAux k l f r=(List.sublistsLen k l).map f++r := auxAppend l k id f [] r

theorem mapId {α:Type u} (l:List α) : l.map id=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem lenCons {α:Type u} (n:Nat) (a:α) (l:List α) : List.sublistsLen (n+1) (a::l)=List.sublistsLen (n+1) l++(List.sublistsLen n l).map (List.cons a) := by
  change List.sublistsLenAux (n+1) l id (List.sublistsLenAux n l (List.cons a) [])=_
  rw [auxEq l (n+1) id _,auxEq l n (List.cons a) [],mapId,appNil]

theorem lenFull (c:RangeCert) {α:Type u} (l:List α) : List.sublistsLen l.length l=[l] := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change List.sublistsLen (l.length+1) (a::l)=[a::l]
    rw [lenCons,noLong c l (l.length+1) (Nat.lt_succ_self _),ih]
    rfl

theorem succNil (c:RangeCert) {α:Type u} (n:Nat) : List.sublistsLen (n+1) ([]:List α)=[] := noLong c [] (n+1) (Nat.succ_pos n)
theorem sublistAppend {α:Type u} {l r s t:List α} (h:List.Sublist l r) (g:List.Sublist s t) : List.Sublist (l++s) (r++t) := by
  induction h with
  | slnil=>exact g
  | cons a h ih=>exact .cons a ih
  | cons_cons a h ih=>exact .cons_cons a ih

theorem sublistMap {α:Type u} {β:Type v} {l r:List α} (f:α→β) (h:List.Sublist l r) : List.Sublist (l.map f) (r.map f) := by
  induction h with
  | slnil=>exact .slnil
  | cons a h ih=>exact .cons (f a) ih
  | cons_cons a h ih=>exact .cons_cons (f a) ih

theorem ownPrefix {α:Type u} (l r:List α) : List.Sublist l (l++r) := by
  induction l with | nil=>exact nilSublist r | cons a l ih=>exact .cons_cons a ih

theorem lenSublistCore {α:Type u} (n:Nat) {l r:List α} (h:List.Sublist l r) : List.Sublist (List.sublistsLen n l) (List.sublistsLen n r) := by
  induction n generalizing l r with
  | zero=>cases l <;> cases r <;> exact List.Sublist.refl _
  | succ n ihN=>
    induction h with
    | slnil=>exact List.Sublist.refl _
    | @cons l r a h ih=>exact ih.trans (by rw [lenCons];exact ownPrefix _ _)
    | @cons_cons l r a h ih=>
      rw [lenCons,lenCons]
      exact sublistAppend ih (sublistMap (List.cons a) (ihN h))

theorem lenSublist (c:RangeCert) {α:Type u} (n:Nat) {l r:List α} (h:List.Sublist l r) : List.Sublist (List.sublistsLen n l) (List.sublistsLen n r) := by
  by_cases he:l.length<n
  · rw [noLong c l n he];exact nilSublist _
  · exact lenSublistCore n h

theorem lenOne (c:RangeCert) {α:Type u} (l:List α) : List.sublistsLen 1 l=l.reverse.map (fun a=>[a]) := by
  induction l with
  | nil=>exact noLong c [] 1 (Nat.succ_pos 0)
  | cons a l ih=>
    rw [lenCons 0 a l,ih,Peanlib.RevzipExact.reverseCons,Peanlib.InitsTailsRelations.mapAppend]
    have e:List.sublistsLen 0 l=[[]] := by cases l <;> rfl
    rw [e];rfl
end Peanlib.SublistsLenExact
#print axioms Peanlib.SublistsLenExact.nilSublist
#print axioms Peanlib.SublistsLenExact.auxOrigin
#print axioms Peanlib.SublistsLenExact.auxAccMem
#print axioms Peanlib.SublistsLenExact.auxEmit
#print axioms Peanlib.SublistsLenExact.memLen
#print axioms Peanlib.SublistsLenExact.memSelf
#print axioms Peanlib.SublistsLenExact.noLong
#print axioms Peanlib.SublistsLenExact.auxImpossible
#print axioms Peanlib.SublistsLenExact.auxFull
#print axioms Peanlib.SublistsLenExact.appNil
#print axioms Peanlib.SublistsLenExact.auxAppend
#print axioms Peanlib.SublistsLenExact.auxEq
#print axioms Peanlib.SublistsLenExact.mapId
#print axioms Peanlib.SublistsLenExact.lenCons
#print axioms Peanlib.SublistsLenExact.lenFull
#print axioms Peanlib.SublistsLenExact.succNil
#print axioms Peanlib.SublistsLenExact.sublistAppend
#print axioms Peanlib.SublistsLenExact.sublistMap
#print axioms Peanlib.SublistsLenExact.ownPrefix
#print axioms Peanlib.SublistsLenExact.lenSublistCore
#print axioms Peanlib.SublistsLenExact.lenSublist
#print axioms Peanlib.SublistsLenExact.lenOne