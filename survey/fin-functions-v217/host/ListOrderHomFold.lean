import ListOrderSublistExtrema
open Peanlib.ListAntiFold Peanlib.ListFinitePredPower Peanlib.ListRelFold Peanlib.ListOrderFold Peanlib.ListOrderSublistExtrema Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListOrderHomFold
universe u v
set_option maxHeartbeats 0

section Submultiplicative
variable {A:Type u}{B:Type v}[Monoid A][CommMonoid B][Preorder B][IsOrderedMonoid B]
-- Indexed tail predicate closure is essential for the original restricted
-- submultiplicative hypothesis. It is supplied by the certified PA index fold.
theorem submultIndexedPA (f:A→B)(p:A→Prop)(h_one:f 1≤1)(hp_one:p 1)(h_mul:∀ a b,p a→p b→ f (a*b)≤f a*f b)(hp_mul:∀ a b,p a→p b→ p (a*b))(l:List A)(all:∀ i:Fin l.length,p (l.get i)):f l.prod≤(l.map f).prod := by
  induction l with
  | nil=>exact h_one
  | cons a l ih=>
    have ha:=all ⟨0,(nLtIff _ _).mp (zeroC C l.length)⟩
    have ht:∀ i:Fin l.length,p (l.get i):=fun i=>all ⟨i.val+1,(nLtIff _ _).mp (shiftC C l.length i.val ((nLtIff _ _).mpr i.isLt))⟩
    have hp:=foldPredIndexedPA (·*·) 1 p hp_mul hp_one l ht
    exact le_trans (h_mul a l.prod ha hp) (IsOrderedMonoid.mul_le_mul_right _ _ (ih ht) (f a))

theorem exact_le_prod_of_submultiplicative_on_pred (f:A→B)(p:A→Prop)(h_one:f 1≤1)(hp_one:p 1)(h_mul:∀ a b,p a→p b→ f (a*b)≤f a*f b)(hp_mul:∀ a b,p a→p b→ p (a*b))(l:List A)(hpl:∀ a,a∈l→p a):f l.prod≤(l.map f).prod :=
  submultIndexedPA f p h_one hp_one h_mul hp_mul l (fun i=>hpl _ (basicGetMemPA (unshiftC C) l i))

theorem exact_le_prod_of_submultiplicative (f:A→B)(h_one:f 1≤1)(h_mul:∀ a b,f (a*b)≤f a*f b)(l:List A):f l.prod≤(l.map f).prod :=
  submultIndexedPA f (fun _=>True) h_one True.intro (fun a b _ _=>h_mul a b) (fun _ _ _ _=>True.intro) l (fun _=>True.intro)

theorem submultNonemptyIndexedPA (f:A→B)(p:A→Prop)(h_mul:∀ a b,p a→p b→ f (a*b)≤f a*f b)(hp_mul:∀ a b,p a→p b→ p (a*b))(l:List A)(hne:l≠[])(all:∀ i:Fin l.length,p (l.get i)):f l.prod≤(l.map f).prod := by
  induction l with
  | nil=>exact False.elim (hne rfl)
  | cons a l ih=>
    have ha:=all ⟨0,(nLtIff _ _).mp (zeroC C l.length)⟩
    have ht:∀ i:Fin l.length,p (l.get i):=fun i=>all ⟨i.val+1,(nLtIff _ _).mp (shiftC C l.length i.val ((nLtIff _ _).mpr i.isLt))⟩
    cases l with
    | nil=>change f (a*1)≤f a*1;rw [mul_one,mul_one]
    | cons b l=>
      have hn:b::l≠[]:=fun h=>nomatch h
      have hp:=foldPredNonemptyIndexedPA (·*·) 1 mul_one p hp_mul (b::l) hn ht
      exact le_trans (h_mul a (b::l).prod ha hp) (IsOrderedMonoid.mul_le_mul_right _ _ (ih hn ht) (f a))

theorem exact_le_prod_nonempty_of_submultiplicative_on_pred (f:A→B)(p:A→Prop)(h_mul:∀ a b,p a→p b→ f (a*b)≤f a*f b)(hp_mul:∀ a b,p a→p b→ p (a*b))(l:List A)(hl_nonempty:l≠[])(hl:∀ a,a∈l→p a):f l.prod≤(l.map f).prod :=
  submultNonemptyIndexedPA f p h_mul hp_mul l hl_nonempty (fun i=>hl _ (basicGetMemPA (unshiftC C) l i))

theorem exact_le_prod_nonempty_of_submultiplicative (f:A→B)(h_mul:∀ a b,f (a*b)≤f a*f b)(l:List A)(hs_nonempty:l≠[]):f l.prod≤(l.map f).prod :=
  submultNonemptyIndexedPA f (fun _=>True) (fun a b _ _=>h_mul a b) (fun _ _ _ _=>True.intro) l hs_nonempty (fun _=>True.intro)
end Submultiplicative

section ProdSum
variable {A:Type u}{B:Type v}[Monoid A][AddMonoid B][Preorder B][AddLeftMono B]
-- General finite product mapped to ordered sum, with actual PA whole indexed
-- head decomposition; arbitrary supplied monoid and ordered additive carrier.
theorem prodSumOfFnPA (f:A→B)(h_one:f 1≤0)(h_mul:∀ a b,f (a*b)≤f a+f b)(n:Nat)(l:Fin n→A):f (List.ofFn l).prod≤((List.ofFn l).map f).sum := by
  induction n with
  | zero=>exact h_one
  | succ n ih=>
    rw [Peanlib.ListAlternatingFold.ofFnHeadPA n l]
    exact le_trans (h_mul (l (zeroAt n)) (List.ofFn (fun i:Fin n=>l i.succ)).prod) (add_le_add_right (ih (fun i:Fin n=>l i.succ)) _)

theorem exact_apply_prod_le_sum_map (l:List A)(f:A→B)(h_one:f 1≤0)(h_mul:∀ a b,f (a*b)≤f a+f b):f l.prod≤(l.map f).sum :=
  (ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l) ▸ prodSumOfFnPA f h_one h_mul l.length l.get

theorem sumProdOfFnPA (f:A→B)(h_one:0≤f 1)(h_mul:∀ a b,f a+f b≤f (a*b))(n:Nat)(l:Fin n→A):((List.ofFn l).map f).sum≤f (List.ofFn l).prod := by
  induction n with
  | zero=>exact h_one
  | succ n ih=>
    rw [Peanlib.ListAlternatingFold.ofFnHeadPA n l]
    exact le_trans (add_le_add_right (ih (fun i:Fin n=>l i.succ)) _) (h_mul (l (zeroAt n)) (List.ofFn (fun i:Fin n=>l i.succ)).prod)

theorem exact_sum_map_le_apply_prod (l:List A)(f:A→B)(h_one:0≤f 1)(h_mul:∀ a b,f a+f b≤f (a*b)):(l.map f).sum≤f l.prod :=
  (ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l) ▸ sumProdOfFnPA f h_one h_mul l.length l.get
end ProdSum
#print axioms exact_le_prod_of_submultiplicative_on_pred
#print axioms exact_le_prod_of_submultiplicative
#print axioms exact_le_prod_nonempty_of_submultiplicative_on_pred
#print axioms exact_le_prod_nonempty_of_submultiplicative
#print axioms exact_apply_prod_le_sum_map
#print axioms exact_sum_map_le_apply_prod
end Peanlib.ListOrderHomFold
