import ListFinitePredPower
import ListRelFold
import Mathlib.Algebra.Order.BigOperators.Group.List
open Peanlib.ListAntiFold Peanlib.ListFinitePredPower Peanlib.ListRelFold Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListOrderFold
universe u v
set_option maxHeartbeats 0

-- Monotone mapped finite folds using the checked paired read representation.
theorem mapMonoPA {I:Type u}{A:Type v}[Preorder A](op:A→A→A)(e:A)(mono:∀ a b c d,a≤b→c≤d→ op a c≤op b d)(l:List I)(f g:I→A)(h:∀ x∈l,f x≤g x):((l.map f).foldr op e)≤((l.map g).foldr op e) := by
  apply foldRelIndexedPA op op e e (·≤·) (le_refl _) (fun a b h c d k=>mono a b c d h k) _ _ ((basicMapLengthCF f l).trans (basicMapLengthCF g l).symm)
  intro i hi hj
  have hl:i<l.length:=(basicMapLengthCF f l) ▸ hi
  have h0:=h (l.get ⟨i,hl⟩) (basicGetMemPA (unshiftC C) l ⟨i,hl⟩)
  exact (basicMapReadPA (unshiftC C) f l i hl hi) ▸ (basicMapReadPA (unshiftC C) g l i hl hj) ▸ h0

-- The witness for a strict factor is a bounded PA index. Tail recursion uses
-- actual PA successor unshift and preserves all pointwise weak comparisons.
theorem mapStrictIndexedPA {I:Type u}{A:Type v}[Preorder A](op:A→A→A)(e:A)(mono:∀ a b c d,a≤b→c≤d→ op a c≤op b d)
    (strictLeft:∀ a b c d,a<b→c≤d→ op a c<op b d)(strictRight:∀ a b c d,a≤b→c<d→ op a c<op b d)(l:List I)(f g:I→A)(h:∀ x∈l,f x≤g x)(i:Nat)(hi:i<l.length)(hs:f (l.get ⟨i,hi⟩)<g (l.get ⟨i,hi⟩)):((l.map f).foldr op e)<((l.map g).foldr op e) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    have ht:∀ x∈l,f x≤g x:=fun x hx=>h x (.tail _ hx)
    cases i with
    | zero=>exact strictLeft _ _ _ _ hs (mapMonoPA op e mono l f g ht)
    | succ i=>
      have hidx:i<l.length:=(nLtIff _ _).mp (unshiftC C l.length i ((nLtIff _ _).mpr hi))
      exact strictRight _ _ _ _ (h a (.head _)) (ih ht i hidx hs)

theorem mapStrictPA {I:Type u}{A:Type v}[Preorder A](op:A→A→A)(e:A)(mono:∀ a b c d,a≤b→c≤d→ op a c≤op b d)
    (strictLeft:∀ a b c d,a<b→c≤d→ op a c<op b d)(strictRight:∀ a b c d,a≤b→c<d→ op a c<op b d)(l:List I)(f g:I→A)(h:∀ x∈l,f x≤g x)(hs:∃ x∈l,f x<g x):((l.map f).foldr op e)<((l.map g).foldr op e) := by
  obtain ⟨x,hx,hlt⟩:=hs
  obtain ⟨i,eq⟩:=basicMemGetPA (shiftC C) (zeroC C) hx
  exact mapStrictIndexedPA op e mono strictLeft strictRight l f g h i.val i.isLt (eq.symm ▸ hlt)

theorem nonemptyIndexPA {A:Type u}(l:List A)(h:l≠[]):∃ i:Fin l.length,True := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons x l=>exact ⟨⟨0,(nLtIff _ _).mp (zeroC C l.length)⟩,True.intro⟩

theorem mapIdCF {A:Type u}(l:List A):l.map id=l := by
  induction l with | nil=>rfl | cons x l ih=>exact congrArg (x::·) ih

section Mul
variable {I:Type u}{M:Type v}[Monoid M][Preorder M][MulRightMono M][MulLeftMono M]
theorem monoMulCF (a b c d:M)(h:a≤b)(k:c≤d):a*c≤b*d := mul_le_mul' h k

theorem exact_Forall₂_prod_le_prod' {l₁ l₂:List M}(h:List.Forall₂ (·≤·) l₁ l₂):l₁.prod≤l₂.prod :=
  exact_rel_prod (le_refl (1:M)) (fun x y h z w h' =>monoMulCF x y z w h h') l₁ l₂ h

theorem exact_prod_le_prod' {l:List I}{f g:I→M}(h:∀ i∈l,f i≤g i):(l.map f).prod≤(l.map g).prod :=
  mapMonoPA (·*·) 1 monoMulCF l f g h

theorem exact_prod_le_pow_card (l:List M)(n:M)(h:∀ x∈l,x≤n):l.prod≤n^l.length := by
  have e:(l.map (fun _:M=>n))=List.replicate l.length n:=by
    rw [←ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l,←ofFnMapPA (shiftC C) (unshiftC C) (zeroC C),ofFnConstPA (shiftC C) (unshiftC C) (zeroC C),ofFnLenCF]
  have idEq:l.map id=l:=mapIdCF l
  have h0:=exact_prod_le_prod' (f:=id) (g:=fun _=>n) h
  rw [idEq,e,exact_prod_replicate] at h0
  exact h0

theorem exact_pow_card_le_prod (l:List M)(n:M)(h:∀ x∈l,n≤x):n^l.length≤l.prod := by
  have e:(l.map (fun _:M=>n))=List.replicate l.length n:=by
    rw [←ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l,←ofFnMapPA (shiftC C) (unshiftC C) (zeroC C),ofFnConstPA (shiftC C) (unshiftC C) (zeroC C),ofFnLenCF]
  have idEq:l.map id=l:=mapIdCF l
  have h0:=exact_prod_le_prod' (f:=fun _=>n) (g:=id) h
  rw [idEq,e,exact_prod_replicate] at h0
  exact h0
end Mul

section MulStrict
variable {I:Type u}{M:Type v}[Monoid M][Preorder M][MulLeftStrictMono M][MulLeftMono M][MulRightStrictMono M][MulRightMono M]
theorem exact_prod_lt_prod' {l:List I}(f g:I→M)(h₁:∀ i∈l,f i≤g i)(h₂:∃ i∈l,f i<g i):(l.map f).prod<(l.map g).prod :=
  mapStrictPA (·*·) 1 monoMulCF (fun _ _ _ _ h k=>mul_lt_mul_of_lt_of_le h k) (fun _ _ _ _ h k=>mul_lt_mul_of_le_of_lt h k) l f g h₁ h₂

theorem exact_prod_lt_prod_of_ne_nil {l:List I}(hl:l≠[])(f g:I→M)(hlt:∀ i∈l,f i<g i):(l.map f).prod<(l.map g).prod := by
  obtain ⟨i,_⟩:=nonemptyIndexPA l hl
  exact exact_prod_lt_prod' f g (fun x hx=>(hlt x hx).le) ⟨l.get i,basicGetMemPA (unshiftC C) l i,hlt _ (basicGetMemPA (unshiftC C) l i)⟩
end MulStrict

section AddStrict
variable {I:Type u}{M:Type v}[AddMonoid M][Preorder M][AddLeftStrictMono M][AddLeftMono M][AddRightStrictMono M][AddRightMono M]
theorem exact_sum_lt_sum_of_ne_nil {l:List I}(hl:l≠[])(f g:I→M)(hlt:∀ i∈l,f i<g i):(l.map f).sum<(l.map g).sum := by
  obtain ⟨i,_⟩:=nonemptyIndexPA l hl
  exact mapStrictPA (·+·) 0 (fun _ _ _ _ h k=>add_le_add h k) (fun _ _ _ _ h k=>add_lt_add_of_lt_of_le h k) (fun _ _ _ _ h k=>add_lt_add_of_le_of_lt h k) l f g (fun x hx=>(hlt x hx).le) ⟨l.get i,basicGetMemPA (unshiftC C) l i,hlt _ (basicGetMemPA (unshiftC C) l i)⟩
end AddStrict
#print axioms exact_Forall₂_prod_le_prod'
#print axioms exact_prod_le_prod'
#print axioms exact_prod_le_pow_card
#print axioms exact_pow_card_le_prod
#print axioms exact_prod_lt_prod'
#print axioms exact_prod_lt_prod_of_ne_nil
#print axioms exact_sum_lt_sum_of_ne_nil
end Peanlib.ListOrderFold
