namespace Peanlib.WalkRotateFinite
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkFindLists Peanlib.WalkSubwalkInfix Peanlib.WalkSupportRelations Peanlib.WalkNilIndex Peanlib.FunctionIterate Peanlib.ScopeListSum
universe u
abbrev Cert := type_of% Replay.exportedNegative
theorem findC (c:Cert) : Peanlib.WalkFind.Cert := fun h=>c (fun p _=>p h)
theorem rotC (c:Cert) : RotateCert := fun h=>c (fun _ p=>p h)
abbrev NPair' (P Q:Prop) := (P→Q→False)→False
abbrev RGraph' (n m r:Nat) := NPair' (m=0→r=n) (NLt 0 m→NPair' (NLt r m) (NEx fun q=>m*q+r=n))
theorem remGraphCF (n m:Nat) : RGraph' n m (n%m) := by
  intro no
  apply no
  · intro e;cases e;exact Peanlib.Compare.modZero n
  · intro h reject
    have hp:0<m:=(nLtIff _ _).mp h
    apply reject ((nLtIff _ _).mpr (Nat.mod_lt n hp))
    intro none
    exact none (n/m) (Peanlib.Compare.splitNat hp n)
theorem rotRemSmallPA (c:Cert) (n m:Nat) (h:n<m) : n%m=n := by
  apply Decidable.byContradiction
  intro bad
  exact rotC c (fun small _=>bad (small n m (n%m) (remGraphCF n m) ((nLtIff _ _).mpr h)))
theorem rotRemMultiplePA (c:Cert) (m k:Nat) : (m*k)%m=0 := by
  apply Decidable.byContradiction
  intro bad
  apply rotC c
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro multiple _
  exact bad (multiple m k ((m*k)%m) (remGraphCF (m*k) m))
theorem listRotateAppendPA (c:Cert) {α:Type u} (l r:List α) : (l++r).rotate l.length=r++l := by
  cases r with
  | nil=>
    rw [rotAppendNil l,rotForm]
    have e:l.length%l.length=0:=by
      have r:=rotRemMultiplePA c l.length 1
      rw [Nat.mul_one] at r
      exact r
    rw [e]
    exact rotAppendNil l
  | cons a r=>
    have h:l.length<(l++(a::r)).length:=by
      rw [listAppendLengthPA (walkC (findC c)) l (a::r)]
      have e:l.length+0<l.length+(a::r).length:=Nat.add_lt_add_left (Nat.zero_lt_succ _) _
      exact Eq.mp (congrArg (fun n=>n<l.length+(a::r).length) (addZero (arithC (walkC (findC c))) l.length)) e
    rw [rotForm,rotRemSmallPA c _ _ h,takeAppendBoundaryCF,dropAppendBoundaryCF]
def rotateCF {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) (x:V) (h:x∈p.support) : G.Walk x x :=
  (dropUntilCF p x h).append (takeUntilCF p x h)
theorem supportRotatePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) (x:V) (h:x∈p.support) :
    (rotateCF p x h).support.tail.IsRotated p.support.tail := by
  let l:=(dropUntilCF p x h).support.tail
  let r:=(takeUntilCF p x h).support.tail
  have e1:(rotateCF p x h).support.tail=l++r:=tailSupportAppendPA (walkC (findC c)) _ _
  have e2:r++l=p.support.tail:=(tailSupportAppendPA (walkC (findC c)) _ _).symm.trans (congrArg (fun p=>p.support.tail) (takeUntilSplitPA (findC c) p x h))
  exact ⟨l.length,(congrArg (fun s=>s.rotate l.length) e1).trans ((listRotateAppendPA c l r).trans e2)⟩
theorem dartsRotatePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) (x:V) (h:x∈p.support) :
    (rotateCF p x h).darts.IsRotated p.darts := by
  let l:=(dropUntilCF p x h).darts
  let r:=(takeUntilCF p x h).darts
  have e1:(rotateCF p x h).darts=l++r:=dartsAppendPA (walkC (findC c)) _ _
  have e2:r++l=p.darts:=splitDartsPA (findC c) p x h
  exact ⟨l.length,(congrArg (fun s=>s.rotate l.length) e1).trans ((listRotateAppendPA c l r).trans e2)⟩
theorem edgesRotatePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) (x:V) (h:x∈p.support) :
    (rotateCF p x h).edges.IsRotated p.edges := by
  let l:=(dropUntilCF p x h).edges
  let r:=(takeUntilCF p x h).edges
  have e1:(rotateCF p x h).edges=l++r:=edgesAppendPA (walkC (findC c)) _ _
  have e2:r++l=p.edges:=splitEdgesPA (findC c) p x h
  exact ⟨l.length,(congrArg (fun s=>s.rotate l.length) e1).trans ((listRotateAppendPA c l r).trans e2)⟩
theorem lengthRotatePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) (x:V) (h:x∈p.support) :
    (rotateCF p x h).length=p.length := by
  calc
    _ = (dropUntilCF p x h).length+(takeUntilCF p x h).length := walkAppendLengthPA (arithC (walkC (findC c))) _ _
    _ = (takeUntilCF p x h).length+(dropUntilCF p x h).length := addComm (arithC (walkC (findC c))) _ _
    _ = ((takeUntilCF p x h).append (dropUntilCF p x h)).length := (walkAppendLengthPA (arithC (walkC (findC c))) _ _).symm
    _ = p.length := congrArg Walk.length (takeUntilSplitPA (findC c) p x h)
theorem nilRotatePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) (x:V) (h:x∈p.support) :
    (rotateCF p x h).Nil↔p.Nil := by
  have eq:=lengthRotatePA c p x h
  have he:(rotateCF p x h).length=0↔p.length=0:=⟨fun h=>eq.symm.trans h,fun h=>eq.trans h⟩
  exact (lenNilCF _).symm.trans (he.trans (lenNilCF p))
theorem memRotatePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) (x y:V) (h:x∈p.support) :
    y∈(rotateCF p x h).support↔y∈p.support := by
  have e1:y∈(rotateCF p x h).support↔y∈(dropUntilCF p x h).support∨y∈(takeUntilCF p x h).support:=memSupportAppendPA (walkC (findC c)) _ _ y
  have e0: (takeUntilCF p x h).append (dropUntilCF p x h) = p := takeUntilSplitPA (findC c) p x h
  have e2:y∈p.support↔y∈(takeUntilCF p x h).support∨y∈(dropUntilCF p x h).support:=by
    have he := congrArg (fun q=>y∈q.support) e0
    exact (⟨Eq.mpr he,Eq.mp he⟩ : _ ↔ _).trans (memSupportAppendPA (walkC (findC c)) _ _ y)
  constructor
  · intro h; cases e1.mp h with
    | inl h=>exact e2.mpr (Or.inr h)
    | inr h=>exact e2.mpr (Or.inl h)
  · intro h; cases e2.mp h with
    | inl h=>exact e1.mpr (Or.inr h)
    | inr h=>exact e1.mpr (Or.inl h)
end Peanlib.WalkRotateFinite
