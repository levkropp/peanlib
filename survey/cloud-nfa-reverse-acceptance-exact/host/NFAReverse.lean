import NFAPathDraft
namespace Peanlib.FiniteNFAReverse
open Peanlib.FiniteNFAPathDraft
universe u v
open Peanlib.ScopeListSum
theorem revAuxAppend {α:Type u} (l r t:List α) :
    (l++r).reverseAux t=r.reverseAux (l.reverseAux t) := by
  induction l generalizing t with
  | nil=>rfl
  | cons a l ih=>exact ih (a::t)
theorem doubleReverse {α:Type u} (l:List α) : l.reverse.reverse=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [rotReverseCons]
    change (l.reverse++[a]).reverseAux []=a::l
    rw [revAuxAppend];exact congrArg (List.cons a) ih
noncomputable def appendPath {α:Type u} {σ:Type v} {M:NFA α σ} {s t q:σ} {x y:List α}
    (p:M.Path s t x) (r:M.Path t q y) : M.Path s q (x++y) := by
  induction p with
  | nil => exact r
  | cons mid s t a x h p ih => exact .cons mid s q a (x++y) h (ih r)
noncomputable def reversePath {α:Type u} {σ:Type v} {M:NFA α σ} {s t:σ} {x:List α}
    (p:M.Path s t x) : M.reverse.Path t s x.reverse := by
  induction p with
  | nil=>exact .nil _
  | cons mid s t a x h p ih =>
    have tail:M.reverse.Path mid s [a]:=.cons s mid s a [] h (.nil s)
    have q:=appendPath ih tail
    exact (rotReverseCons a x).symm ▸ q
theorem revPathIff {α:Type u} {σ:Type v} {M:NFA α σ} {s t:σ} {x:List α} :
    Nonempty (M.reverse.Path t s x) ↔ Nonempty (M.Path s t x.reverse) := by
  constructor
  · rintro ⟨p⟩;exact ⟨reversePath p⟩
  · rintro ⟨p⟩;exact ⟨doubleReverse x ▸ reversePath p⟩
theorem reverseAccept {α:Type u} {σ:Type v} {M:NFA α σ} {x:List α} :
    x∈M.reverse.accepts ↔ x.reverse∈M.accepts := by
  constructor
  · intro h
    obtain ⟨t,ht,s,hs,p⟩:=acceptedPath.mp h
    exact acceptedPath.mpr ⟨s,hs,t,ht,revPathIff.mp p⟩
  · intro h
    obtain ⟨s,hs,t,ht,p⟩:=acceptedPath.mp h
    exact acceptedPath.mpr ⟨t,ht,s,hs,revPathIff.mpr p⟩
end Peanlib.FiniteNFAReverse
