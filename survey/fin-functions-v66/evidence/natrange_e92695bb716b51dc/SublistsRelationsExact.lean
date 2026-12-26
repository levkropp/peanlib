import SublistsMembershipExact
namespace Peanlib.SublistsRelationsExact
open Peanlib.NatRangeExact Peanlib.SublistsLenExact Peanlib.SublistsMembershipExact Peanlib.NatRangeSubperm Peanlib.ReplicateExact Peanlib.PrefixExact

theorem permSymm {α:Type u} {l r:List α} (h:l.Perm r) : r.Perm l := by
  induction h with
  | nil=>exact .nil
  | cons a h ih=>exact .cons a ih
  | swap a b l=>exact .swap b a l
  | trans h g ih ig=>exact ig.trans ih

theorem permMap {α:Type u} {β:Type v} {l r:List α} (f:α→β) (h:l.Perm r) : (l.map f).Perm (r.map f) := by
  induction h with
  | nil=>exact .nil
  | cons a h ih=>exact .cons (f a) ih
  | swap a b l=>exact .swap (f a) (f b) (l.map f)
  | trans h g ih ig=>exact ih.trans ig

theorem permAppendRight {α:Type u} {l r:List α} (h:l.Perm r) (s:List α) : (l++s).Perm (r++s) := by
  induction h with
  | nil=>exact permRefl s
  | cons a h ih=>exact .cons a ih
  | swap a b l=>exact .swap a b (l++s)
  | trans h g ih ig=>exact ih.trans ig

theorem permAppendLeft {α:Type u} (s:List α) {l r:List α} (h:l.Perm r) : (s++l).Perm (s++r) := by
  induction s with | nil=>exact h | cons a s ih=>exact .cons a ih

theorem permAppend {α:Type u} {l r s t:List α} (h:l.Perm r) (g:s.Perm t) : (l++s).Perm (r++t) := (permAppendRight h s).trans (permAppendLeft r g)

theorem permMove {α:Type u} (x:α) (l r:List α) : (x::l++r).Perm (l++x::r) := by
  induction l with
  | nil=>exact permRefl _
  | cons a l ih=>exact (List.Perm.swap a x (l++r)).trans (List.Perm.cons a ih)

theorem doublePerm {α:Type u} (a:α) (l:List (List α)) : (l.flatMap (fun x=>[x,a::x])).Perm (l++l.map (List.cons a)) := by
  induction l with
  | nil=>exact .nil
  | cons x l ih=>exact (List.Perm.cons x (List.Perm.cons (a::x) ih)).trans (List.Perm.cons x (permMove (a::x) l (l.map (List.cons a))))

theorem sublistsPerm (c:RangeCert) {α:Type u} (l:List α) : l.sublists.Perm l.sublists' := by
  induction l with
  | nil=>exact permRefl _
  | cons a l ih=>
    rw [primeCons c]
    exact (doublePerm a l.sublists).trans (permAppend ih (permMap (List.cons a) ih))

theorem consPerm (c:RangeCert) {α:Type u} (a:α) (l:List α) : ((a::l).sublists).Perm (l.sublists++l.sublists.map (List.cons a)) := by
  have e:=sublistsPerm c (a::l)
  rw [primeCons c] at e
  exact e.trans (permAppend (permSymm (sublistsPerm c l)) (permMap (List.cons a) (permSymm (sublistsPerm c l))))

theorem sublistMemLocal {α:Type u} {l r:List α} (h:List.Sublist l r) {a:α} (ha:a∈l) : a∈r := by
  induction h with
  | slnil=>exact False.elim (nomatch ha)
  | cons b h ih=>exact .tail _ (ih ha)
  | cons_cons b h ih=>cases ha with | head=>exact .head _ | tail _ ha=>exact .tail _ (ih ha)

theorem nodupSublist {α:Type u} {l r:List α} (h:List.Sublist l r) (hn:r.Nodup) : l.Nodup := by
  induction h with
  | slnil=>exact List.Pairwise.nil
  | cons a h ih=>cases hn with | cons ha ht=>exact ih ht
  | cons_cons a h ih=>
    cases hn with
    | cons ha ht=>
      exact List.Pairwise.cons (fun x hx=>ha x (sublistMemLocal h hx)) (ih ht)

theorem nodupAppend {α:Type u} (l r:List α) (hl:l.Nodup) (hr:r.Nodup) (h:∀ x∈l,x∉r) : (l++r).Nodup := by
  induction l with
  | nil=>exact hr
  | cons a l ih=>
    cases hl with
    | cons ha ht=>
      apply List.Pairwise.cons
      · intro x hx
        cases appendMem _ _ x hx with
        | inl hx=>exact ha x hx
        | inr hx=>exact fun e=>h a (.head _) (e.symm ▸ hx)
      · exact ih ht (fun x hx=>h x (.tail _ hx))

theorem mapNodup {α:Type u} {β:Type v} (l:List α) (f:α→β) (hf:Function.Injective f) (h:l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>
    cases h with
    | cons ha ht=>
      apply List.Pairwise.cons
      · intro b hb
        obtain ⟨i,e⟩:=Peanlib.InitsTailsExact.memGet hb
        have he:i.val<l.length:=Eq.mp (congrArg (Nat.lt i.val) (Peanlib.InitsTailsExact.mapLen l f)) i.isLt
        have ef:f (l.get ⟨i.val,he⟩)=b:=(Peanlib.InitsTailsExact.mapGet l f i.val he i.isLt).symm.trans e
        exact fun h=>ha _ (Peanlib.InitsTailsExact.getMem l ⟨i.val,he⟩) (hf (h.trans ef.symm))
      · exact ih ht

theorem nodupAppendDisjoint {α:Type u} (l r:List α) (h:(l++r).Nodup) : ∀ x∈l,x∉r := by
  induction l with
  | nil=>intro x hx;exact False.elim (nomatch hx)
  | cons a l ih=>
    cases h with
    | cons ha ht=>
      intro x hx hr
      cases hx with
      | head=>exact ha _ (memAppendRight l hr) rfl
      | tail _ hx=>exact ih ht x hx hr

theorem primeNodup (c:RangeCert) {α:Type u} (l:List α) : l.sublists'.Nodup↔l.Nodup := by
  induction l with
  | nil=>exact ⟨fun _=>.nil,fun _=>List.Pairwise.cons (fun x hx=>nomatch hx) .nil⟩
  | cons a l ih=>
    rw [primeCons c]
    constructor
    · intro h
      have hn:=ih.mp (nodupSublist (ownPrefix l.sublists' (l.sublists'.map (List.cons a))) h)
      apply List.Pairwise.cons
      · intro x hx he
        subst x
        have hleft:([a]:List α)∈l.sublists':=(memPrime c l [a]).mpr (singletonSublist hx)
        have hright:([a]:List α)∈l.sublists'.map (List.cons a):=(memMapCons a l.sublists' [a]).mpr ⟨[],(memPrime c l []).mpr (nilSublist _),rfl⟩
        exact nodupAppendDisjoint _ _ h _ hleft hright
      · exact hn
    · intro h
      cases h with
      | cons ha ht=>
        have h1:=ih.mpr ht
        apply nodupAppend _ _ h1 (mapNodup _ (List.cons a) (fun {_ _} h=>(List.cons.inj h).2) h1)
        intro x hx hy
        obtain ⟨s,hs,e⟩:=(memMapCons a l.sublists' x).mp hy
        subst x
        exact ha a (sublistMemLocal ((memPrime c l (a::s)).mp hx) (.head _)) rfl

theorem permNodup {α:Type u} {l r:List α} (h:l.Perm r) (hn:l.Nodup) : r.Nodup := by
  induction h with
  | nil=>exact List.Pairwise.nil
  | cons a h ih=>
    cases hn with
    | cons ha ht=>exact List.Pairwise.cons (fun x hx=>ha x (permMem (permSymm h) hx)) (ih ht)
  | swap a b l=>
    cases hn with
    | cons ha ht=>
      cases ht with
      | cons hb hl=>
        apply List.Pairwise.cons
        · intro x hx
          cases hx with | head=>exact fun e=>ha _ (.head _) e.symm | tail _ hx=>exact hb x hx
        · exact List.Pairwise.cons (fun x hx=>ha x (.tail _ hx)) hl
  | trans h g ih ig=>exact ig (ih hn)

theorem allNodup (c:RangeCert) {α:Type u} (l:List α) : l.sublists.Nodup↔l.Nodup :=
  ⟨fun h=>(primeNodup c l).mp (permNodup (sublistsPerm c l) h),fun h=>permNodup (permSymm (sublistsPerm c l)) ((primeNodup c l).mpr h)⟩
theorem lenNodup (c:RangeCert) {α:Type u} (n:Nat) (l:List α) (h:l.Nodup) : (List.sublistsLen n l).Nodup := nodupSublist (lenSubPrime c n l) ((primeNodup c l).mpr h)

theorem primeSublist (c:RangeCert) {α:Type u} (l r:List α) (h:List.Sublist l r) : List.Sublist l.sublists' r.sublists' := by
  induction h with
  | slnil=>exact List.Sublist.refl _
  | @cons l r a h ih=>exact ih.trans (by rw [primeCons c];exact ownPrefix _ _)
  | @cons_cons l r a h ih=>rw [primeCons c,primeCons c];exact sublistAppend ih (sublistMap (List.cons a) ih)

theorem primeSublistIff (c:RangeCert) {α:Type u} (l r:List α) : List.Sublist l.sublists' r.sublists'↔List.Sublist l r :=
  ⟨fun h=>(memPrime c r l).mp (sublistMemLocal h ((memPrime c l l).mpr (List.Sublist.refl _))),primeSublist c l r⟩

theorem subpermMem {α:Type u} {l r:List α} (h:List.Subperm l r) {a:α} (ha:a∈l) : a∈r := by
  obtain ⟨s,p,t⟩:=h
  exact sublistMemLocal t (permMem (permSymm p) ha)

theorem subpermOfPrime (c:RangeCert) {α:Type u} (l r:List α) (h:List.Subperm l.sublists' r.sublists') : List.Subperm l r :=
  ⟨l,permRefl l,(memPrime c r l).mp (subpermMem h ((memPrime c l l).mpr (List.Sublist.refl _)))⟩
theorem primeMap (c:RangeCert) {α:Type u} {β:Type v} (f:α→β) (l:List α) : (l.map f).sublists'=l.sublists'.map (List.map f) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (f a::l.map f).sublists'=(a::l).sublists'.map (List.map f)
    rw [primeCons c,primeCons c,ih,Peanlib.InitsTailsRelations.mapAppend,Peanlib.InitsTailsRelations.mapMap,Peanlib.InitsTailsRelations.mapMap]
    rfl
end Peanlib.SublistsRelationsExact
#print axioms Peanlib.SublistsRelationsExact.permSymm
#print axioms Peanlib.SublistsRelationsExact.permMap
#print axioms Peanlib.SublistsRelationsExact.permAppendRight
#print axioms Peanlib.SublistsRelationsExact.permAppendLeft
#print axioms Peanlib.SublistsRelationsExact.permAppend
#print axioms Peanlib.SublistsRelationsExact.permMove
#print axioms Peanlib.SublistsRelationsExact.doublePerm
#print axioms Peanlib.SublistsRelationsExact.sublistsPerm
#print axioms Peanlib.SublistsRelationsExact.consPerm
#print axioms Peanlib.SublistsRelationsExact.sublistMemLocal
#print axioms Peanlib.SublistsRelationsExact.nodupSublist
#print axioms Peanlib.SublistsRelationsExact.nodupAppend
#print axioms Peanlib.SublistsRelationsExact.mapNodup
#print axioms Peanlib.SublistsRelationsExact.nodupAppendDisjoint
#print axioms Peanlib.SublistsRelationsExact.primeNodup
#print axioms Peanlib.SublistsRelationsExact.permNodup
#print axioms Peanlib.SublistsRelationsExact.allNodup
#print axioms Peanlib.SublistsRelationsExact.lenNodup
#print axioms Peanlib.SublistsRelationsExact.primeSublist
#print axioms Peanlib.SublistsRelationsExact.primeSublistIff
#print axioms Peanlib.SublistsRelationsExact.subpermMem
#print axioms Peanlib.SublistsRelationsExact.subpermOfPrime
#print axioms Peanlib.SublistsRelationsExact.primeMap
