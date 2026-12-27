import ListAlternatingFold
open Peanlib.ListAlternatingFold
open Peanlib.ListAntiFold Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListFinitePredPower
universe u v w
set_option maxHeartbeats 0

-- Arbitrary supplied predicate closed under a binary operation. All base inputs
-- are indexed using the actual checked PA graph (zero, shift and unshift).
theorem foldPredIndexedPA {A:Type u}(op:A→A→A)(e:A)(p:A→Prop)(hom:∀ a b,p a→p b→p (op a b))(unit:p e)(l:List A)(all:∀ i:Fin l.length,p (l.get i)):p (l.foldr op e) := by
  induction l with
  | nil=>exact unit
  | cons a l ih=>
    exact hom _ _ (all ⟨0,(nLtIff _ _).mp (zeroC C l.length)⟩) (ih (fun i=>all ⟨i.val+1,(nLtIff _ _).mp (shiftC C l.length i.val ((nLtIff _ _).mpr i.isLt))⟩))

theorem foldPredNonemptyIndexedPA {A:Type u}(op:A→A→A)(e:A)(right:∀ a,op a e=a)(p:A→Prop)(hom:∀ a b,p a→p b→p (op a b))(l:List A)(hl:l≠[])(all:∀ i:Fin l.length,p (l.get i)):p (l.foldr op e) := by
  induction l with
  | nil=>exact False.elim (hl rfl)
  | cons a l ih=>
    have ha:=all ⟨0,(nLtIff _ _).mp (zeroC C l.length)⟩
    cases l with
    | nil=>change p (op a e);exact (right a).symm ▸ ha
    | cons b r=>
      exact hom _ _ ha (ih (fun h=>nomatch h) (fun i=>all ⟨i.val+1,(nLtIff _ _).mp (shiftC C (b::r).length i.val ((nLtIff _ _).mpr i.isLt))⟩))

theorem exact_prod_induction {M:Type u}[Mul M][One M]{l:List M}(p:M→Prop)(hom:∀ a b,p a→p b→ p (a*b))(unit:p 1)(base:∀ x∈l,p x):p l.prod :=
  foldPredIndexedPA (·*·) 1 p hom unit l (fun i=>base _ (basicGetMemPA (unshiftC C) l i))

theorem exact_sum_induction {M:Type u}[Add M][Zero M]{l:List M}(p:M→Prop)(hom:∀ a b,p a→p b→ p (a+b))(unit:p 0)(base:∀ x∈l,p x):p l.sum :=
  foldPredIndexedPA (·+·) 0 p hom unit l (fun i=>base _ (basicGetMemPA (unshiftC C) l i))

theorem exact_prod_induction_nonempty {M:Type u}[MulOneClass M]{l:List M}(p:M→Prop)(hom:∀ a b,p a→p b→ p (a*b))(hl:l≠[])(base:∀ x∈l,p x):p l.prod :=
  foldPredNonemptyIndexedPA (·*·) 1 mul_one p hom l hl (fun i=>base _ (basicGetMemPA (unshiftC C) l i))

theorem exact_sum_induction_nonempty {M:Type u}[AddZeroClass M]{l:List M}(p:M→Prop)(hom:∀ a b,p a→p b→ p (a+b))(hl:l≠[])(base:∀ x∈l,p x):p l.sum :=
  foldPredNonemptyIndexedPA (·+·) 0 add_zero p hom l hl (fun i=>base _ (basicGetMemPA (unshiftC C) l i))

-- Actual PA snoc coordinate representation interprets natural exponentiation
-- and repeated addition on an arbitrary supplied monoid; no finite-carrier assumption.
theorem constantFoldPowerPA {M:Type u}[Monoid M](a:M)(n:Nat):(List.ofFn (fun _:Fin n=>a)).prod=a^n := by
  induction n with
  | zero=>exact (pow_zero a).symm
  | succ n ih=>
    rw [ofFnSnocPA C n (fun _=>a)]
    change ((List.ofFn (fun _:Fin n=>a))++[a]).foldr (·*·) 1=a^(n+1)
    rw [foldSnocCF (·*·) 1 one_mul mul_one mul_assoc]
    exact (congrArg (·*a) ih).trans (pow_succ a n).symm

theorem exact_prod_replicate {M:Type u}[Monoid M](n:Nat)(a:M):(List.replicate n a).prod=a^n :=
  ((congrArg List.prod (ofFnConstPA (shiftC C) (unshiftC C) (zeroC C) n a)).symm).trans (constantFoldPowerPA a n)

theorem constantFoldNsmulPA {M:Type u}[AddMonoid M](a:M)(n:Nat):(List.ofFn (fun _:Fin n=>a)).sum=n•a := by
  induction n with
  | zero=>exact (zero_nsmul a).symm
  | succ n ih=>
    rw [ofFnSnocPA C n (fun _=>a)]
    change ((List.ofFn (fun _:Fin n=>a))++[a]).foldr (·+·) 0=(n+1)•a
    rw [foldSnocCF (·+·) 0 zero_add add_zero add_assoc]
    exact (congrArg (·+a) ih).trans (succ_nsmul a n).symm

theorem exact_sum_replicate {M:Type u}[AddMonoid M](n:Nat)(a:M):(List.replicate n a).sum=n•a :=
  ((congrArg List.sum (ofFnConstPA (shiftC C) (unshiftC C) (zeroC C) n a)).symm).trans (constantFoldNsmulPA a n)

theorem exact_prod_eq_pow_card {M:Type u}[Monoid M](l:List M)(m:M)(h:∀ x∈l,x=m):l.prod=m^l.length := by
  have e:(List.ofFn l.get)=List.ofFn (fun _:Fin l.length=>m):=ofFnPointwisePA (shiftC C) (unshiftC C) (zeroC C) l.length l.get _ (fun i=>h _ (basicGetMemPA (unshiftC C) l i))
  exact (congrArg List.prod ((ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l).symm.trans e)).trans (constantFoldPowerPA m l.length)

theorem indexedRelMapFoldPA {I:Type u}{A:Type v}{B:Type w}(op:A→A→A)(oq:B→B→B)(a:A)(b:B)(r:A→B→Prop)(f:I→A)(g:I→B)(unit:r a b)(step:∀ ⦃i x y⦄,r x y→ r (op (f i) x) (oq (g i) y))(n:Nat)(l:Fin n→I):r (((List.ofFn l).map f).foldr op a) (((List.ofFn l).map g).foldr oq b) := by
  induction n with
  | zero=>exact unit
  | succ n ih=>
    rw [ofFnHeadPA n l]
    exact step (ih (fun i:Fin n=>l i.succ))

theorem exact_prod_hom_rel {I:Type u}{M:Type v}{N:Type w}[Monoid M][Monoid N](l:List I){r:M→N→Prop}{f:I→M}{g:I→N}(h₁:r 1 1)(h₂:∀ ⦃i a b⦄,r a b→ r (f i*a) (g i*b)):r (l.map f).prod (l.map g).prod :=
  (ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l) ▸ indexedRelMapFoldPA (·*·) (·*·) 1 1 r f g h₁ h₂ l.length l.get

theorem exact_sum_hom_rel {I:Type u}{M:Type v}{N:Type w}[AddMonoid M][AddMonoid N](l:List I){r:M→N→Prop}{f:I→M}{g:I→N}(h₁:r 0 0)(h₂:∀ ⦃i a b⦄,r a b→ r (f i+a) (g i+b)):r (l.map f).sum (l.map g).sum :=
  (ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l) ▸ indexedRelMapFoldPA (·+·) (·+·) 0 0 r f g h₁ h₂ l.length l.get
#print axioms exact_prod_induction
#print axioms exact_sum_induction
#print axioms exact_prod_induction_nonempty
#print axioms exact_sum_induction_nonempty
#print axioms exact_prod_replicate
#print axioms exact_sum_replicate
#print axioms exact_prod_eq_pow_card
#print axioms exact_prod_hom_rel
#print axioms exact_sum_hom_rel
end Peanlib.ListFinitePredPower
