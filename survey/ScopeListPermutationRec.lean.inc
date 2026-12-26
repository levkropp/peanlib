-- Reused independently verified Peanlib.ListPermRecClean from finite-structural permutation-factorial cohort.
namespace Peanlib.ListPermRecClean
@[elab_as_elim]
def recCF {α:Type u} {C:List α→List α→Sort v} (H0:∀ is,C [] is)
    (H1:∀ t ts is,C ts (t::is)→C is []→C (t::ts) is) : ∀ l₁ l₂,C l₁ l₂
  | [],is => H0 is
  | t::ts,is => H1 t ts is (recCF H0 H1 ts (t::is)) (recCF H0 H1 is [])
  termination_by ts is => (ts.length+is.length,ts.length)
  decreasing_by
  · change Prod.Lex (fun a b:Nat=>a<b) (fun a b:Nat=>a<b) (ts.length+(is.length+1),ts.length) ((ts.length+1)+is.length,ts.length+1)
    rw [Nat.succ_add]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · change Prod.Lex (fun a b:Nat=>a<b) (fun a b:Nat=>a<b) (is.length+0,is.length) ((ts.length+1)+is.length,ts.length+1)
    apply Prod.Lex.left
    exact Eq.mp (congrArg (fun z=>z<(ts.length+1)+is.length) (Nat.zero_add is.length)) (Nat.add_lt_add_right (Nat.succ_pos ts.length) is.length)
theorem recNil {α:Type u} {C:List α→List α→Sort v} (H0:∀ is,C [] is)
    (H1:∀ t ts is,C ts (t::is)→C is []→C (t::ts) is) (l:List α) : recCF H0 H1 [] l=H0 l := by
  delta recCF
  delta recCF._unary
  rw [WellFounded.fix_eq]
theorem recCons {α:Type u} {C:List α→List α→Sort v} (H0:∀ is,C [] is)
    (H1:∀ t ts is,C ts (t::is)→C is []→C (t::ts) is) (t:α) (ts is:List α) :
    recCF H0 H1 (t::ts) is=H1 t ts is (recCF H0 H1 ts (t::is)) (recCF H0 H1 is []) := by
  delta recCF
  delta recCF._unary
  rw [WellFounded.fix_eq]
def permAuxCF {α:Type u} (ts is:List α) : List (List α) :=
  recCF (fun _ => []) (fun t ts is ih1 ih2=>(is::ih2).foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) ih1) ts is
def permCF {α:Type u} (l:List α) : List (List α) := l::permAuxCF l []
theorem auxNil {α:Type u} (l:List α) : permAuxCF [] l=[] := by
  delta permAuxCF
  exact recNil _ _ _
theorem auxCons {α:Type u} (t:α) (ts is:List α) :
    permAuxCF (t::ts) is=(permCF is).foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) (permAuxCF ts (t::is)) := by
  delta permCF
  delta permAuxCF
  exact recCons _ _ _ _ _
end Peanlib.ListPermRecClean

namespace Peanlib.ScopeListSum
open Peanlib.ListPermRecClean
universe u v
theorem permAppendCommCF {α:Type u} (l r:List α) : (l++r).Perm (r++l) := by
  induction l with
  | nil=>rw [rotAppendNil r];exact List.Perm.refl r
  | cons a l ih=>exact (ih.cons a).trans List.perm_middle.symm
theorem permMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l r:List α} (p:l.Perm r) (x:α) (h:x∈l) : x∈r := by
  induction p with
  | nil=>nomatch h
  | cons a p ih=>
    cases (basicConsMemPA shift unshift zero x a _).mp h with
    | inl e=>exact (basicConsMemPA shift unshift zero x a _).mpr (Or.inl e)
    | inr h=>exact (basicConsMemPA shift unshift zero x a _).mpr (Or.inr (ih h))
  | swap a b l=>
    cases (basicConsMemPA shift unshift zero x b _).mp h with
    | inl e=>exact (basicConsMemPA shift unshift zero x a _).mpr (Or.inr ((basicConsMemPA shift unshift zero x b _).mpr (Or.inl e)))
    | inr h=>
      cases (basicConsMemPA shift unshift zero x a _).mp h with
      | inl e=>exact (basicConsMemPA shift unshift zero x a _).mpr (Or.inl e)
      | inr h=>exact (basicConsMemPA shift unshift zero x a _).mpr (Or.inr ((basicConsMemPA shift unshift zero x b _).mpr (Or.inr h)))
  | trans p1 p2 ih1 ih2=>exact ih2 (ih1 h)
theorem permAuxSoundPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (ts is:List α) :
    ∀ q,q∈permAuxCF ts is→q.Perm (ts++is) := by
  apply recCF (C:=fun ts is=>∀ q,q∈permAuxCF ts is→q.Perm (ts++is))
  · intro is q h;rw [auxNil] at h;nomatch h
  · intro t ts is ih1 ih2 q h
    rw [auxCons] at h
    cases (permAuxFoldMemPA shift unshift zero outside t ts _ _ q).mp h with
    | inl h=>exact (ih1 q h).trans List.perm_middle
    | inr h=>
      obtain ⟨l1,l2,h,hn,eq⟩:=h
      have hp:(l1++l2).Perm is := by
        cases (basicConsMemPA shift unshift zero (l1++l2) is _).mp h with
        | inl e=>exact e.symm ▸ List.Perm.refl _
        | inr h=>have p:=ih2 (l1++l2) h;rw [rotAppendNil is] at p;exact p
      subst q
      exact ((List.perm_middle.append_right ts).trans ((hp.cons t).append_right ts)).trans ((permAppendCommCF is ts).cons t)
theorem permSoundPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (l q:List α) (h:q∈permCF l) : q.Perm l := by
  cases (basicConsMemPA shift unshift zero q l _).mp h with
  | inl e=>exact e.symm ▸ List.Perm.refl _
  | inr h=>have p:=permAuxSoundPA shift unshift zero outside l [] q h;rw [rotAppendNil l] at p;exact p
theorem permMapFlatMapCF {α:Type u} {β:Type v} {γ:Type w} (g:β→γ) (f:α→List β) (l:List α) :
    (l.flatMap f).map g=l.flatMap (fun x=>(f x).map g) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (f a++l.flatMap f).map g=(f a).map g++l.flatMap (fun x=>(f x).map g)
    rw [permAuxMapAppendCF,ih]
theorem permFlatMapMapCF {α:Type u} {β:Type v} {γ:Type w} (g:α→β) (f:β→List γ) (l:List α) :
    (l.map g).flatMap f=l.flatMap (fun x=>f (g x)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (fun r=>f (g a)++r) ih
theorem permFlatMapCongrCF {α:Type u} {β:Type v} (f g:α→List β) (l:List α) (h:∀ x,f x=g x) :
    l.flatMap f=l.flatMap g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change f a++l.flatMap f=g a++l.flatMap g;rw [h a,ih]
theorem permPrimeMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (ts:List α) :
    ts.permutations'.map (List.map f)=(ts.map f).permutations' := by
  induction ts with
  | nil=>rfl
  | cons a ts ih=>
    change (ts.permutations'.flatMap (List.permutations'Aux a)).map (List.map f)=((ts.map f).permutations').flatMap (List.permutations'Aux (f a))
    rw [permMapFlatMapCF,←ih,permFlatMapMapCF]
    exact permFlatMapCongrCF _ _ _ (fun x=>permAuxPrimeMapPA shift unshift zero f a x)
end Peanlib.ScopeListSum
