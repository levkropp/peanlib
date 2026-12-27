import ListOrderFold
open Peanlib.ListAntiFold Peanlib.ListFinitePredPower Peanlib.ListRelFold Peanlib.ListOrderFold Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListOrderSublistExtrema
universe u v
set_option maxHeartbeats 0

section Sub
variable {M:Type u}[Monoid M][Preorder M][MulRightMono M][MulLeftMono M]
theorem embeddingProdLePA (l r:List M)(h:basicEmbeddingCF l r)(all:∀ a∈r,(1:M)≤a):l.prod≤r.prod := by
  induction r generalizing l with
  | nil=>
    cases l with
    | nil=>exact le_refl _
    | cons a l=>obtain ⟨f,_,_⟩:=h;exact False.elim (Nat.not_lt_zero _ (f (basicZeroFinPA (zeroC C) l.length)).isLt)
  | cons b r ih=>
    have ht:∀ a∈r,(1:M)≤a:=fun a ha=>all a (.tail _ ha)
    have hb:1≤b:=all b (.head _)
    cases l with
    | nil=>
      exact le_trans (ih [] ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩ ht) (le_mul_of_one_le_left' hb)
    | cons a l=>
      cases basicEmbedTailDecompPA (shiftC C) (unshiftC C) (zeroC C) a b l r h with
      | inl hh=>exact le_trans (ih (a::l) hh ht) (le_mul_of_one_le_left' hb)
      | inr hh=>
        obtain ⟨e,he⟩:=hh
        exact monoMulCF a b l.prod r.prod (e.symm ▸ le_refl b) (ih l he ht)

theorem exact_Sublist_prod_le_prod' {l₁ l₂:List M}(h:l₁.Sublist l₂)(h₁:∀ a∈l₂,(1:M)≤a):l₁.prod≤l₂.prod :=
  embeddingProdLePA l₁ l₂ (basicSubToEmbedPA (shiftC C) (unshiftC C) (zeroC C) h) h₁

theorem relatedSubSplitCF {A:Type u}{B:Type v}{R:A→B→Prop}{l:List A}{r:List B}(h:List.SublistForall₂ R l r):∃ t:List B,List.Forall₂ R l t∧t.Sublist r := by
  induction h with
  | nil=>exact ⟨[],.nil,basicNilSubCF _⟩
  | @cons a b l r hab h ih=>obtain ⟨t,hr,hs⟩:=ih;exact ⟨b::t,.cons hab hr,.cons_cons b hs⟩
  | @cons_right a l r h ih=>obtain ⟨t,hr,hs⟩:=ih;exact ⟨t,hr,.cons a hs⟩

theorem exact_SublistForall₂_prod_le_prod' {l₁ l₂:List M}(h:List.SublistForall₂ (·≤·) l₁ l₂)(h₁:∀ a∈l₂,(1:M)≤a):l₁.prod≤l₂.prod := by
  obtain ⟨t,hr,hs⟩:=relatedSubSplitCF h
  exact le_trans (exact_Forall₂_prod_le_prod' hr) (exact_Sublist_prod_le_prod' hs h₁)
end Sub

-- A constructive finite alternative: a witness of P, or all satisfy Q.
theorem listEitherCF {A:Type u}(P Q:A→Prop)(either:∀ x,P x∨Q x)(l:List A):(∃ x∈l,P x)∨(∀ x∈l,Q x) := by
  induction l with
  | nil=>exact Or.inr (fun _ h=>nomatch h)
  | cons a l ih=>
    cases either a with
    | inl ha=>exact Or.inl ⟨a,.head _,ha⟩
    | inr ha=>
      cases ih with
      | inl h=>obtain ⟨x,hx,hp⟩:=h;exact Or.inl ⟨x,.tail _ hx,hp⟩
      | inr h=>
        right
        intro x hx
        cases hx with | head=>exact ha | tail _ hx=>exact h _ hx

-- Select only the primitive linear-order projections, not synthesized lattice instances.
local instance (priority:=10000) plainPre {A:Type u}[LinearOrder A] : Preorder A := (inferInstance:LinearOrder A).toPartialOrder.toPreorder
local instance (priority:=10000) plainLE {A:Type u}[LinearOrder A] : LE A := (plainPre (A:=A)).toLE
local instance (priority:=10000) plainLT {A:Type u}[LinearOrder A] : LT A := (plainPre (A:=A)).toLT
local instance (priority:=10000) plainMax {A:Type u}[LinearOrder A] : Max A := (inferInstance:LinearOrder A).toMax
local instance (priority:=10000) plainMin {A:Type u}[LinearOrder A] : Min A := (inferInstance:LinearOrder A).toMin

theorem maxUpperCF {A:Type u}[LinearOrder A](a b c:A)(ha:a≤c)(hb:b≤c):max a b≤c := by
  by_cases h:a≤b
  · rw [LinearOrder.max_def,if_pos h];exact hb
  · rw [LinearOrder.max_def,if_neg h];exact ha

theorem leMaxLeftCF {A:Type u}[LinearOrder A](a b:A):a≤max a b := by
  by_cases h:a≤b
  · rw [LinearOrder.max_def,if_pos h];exact h
  · rw [LinearOrder.max_def,if_neg h]

theorem leMaxRightCF {A:Type u}[LinearOrder A](a b:A):b≤max a b := by
  by_cases h:a≤b
  · rw [LinearOrder.max_def,if_pos h]
  · rw [LinearOrder.max_def,if_neg h];exact (LinearOrder.le_total a b).resolve_left h

theorem lowerMinCF {A:Type u}[LinearOrder A](a b c:A)(ha:c≤a)(hb:c≤b):c≤min a b := by
  by_cases h:a≤b
  · rw [LinearOrder.min_def,if_pos h];exact ha
  · rw [LinearOrder.min_def,if_neg h];exact hb

theorem minLeLeftCF {A:Type u}[LinearOrder A](a b:A):min a b≤a := by
  by_cases h:a≤b
  · rw [LinearOrder.min_def,if_pos h]
  · rw [LinearOrder.min_def,if_neg h];exact (LinearOrder.le_total a b).resolve_left h

theorem minLeRightCF {A:Type u}[LinearOrder A](a b:A):min a b≤b := by
  by_cases h:a≤b
  · rw [LinearOrder.min_def,if_pos h];exact h
  · rw [LinearOrder.min_def,if_neg h]

section ExistsLt
variable {I:Type u}{M:Type v}[Monoid M][LinearOrder M][MulRightMono M][MulLeftMono M]
theorem exact_exists_lt_of_prod_lt' {l:List I}(f g:I→M)(h:(l.map f).prod<(l.map g).prod):∃ i∈l,f i<g i := by
  cases listEitherCF (fun i=>f i<g i) (fun i=>g i≤f i) (fun i=>lt_or_ge (f i) (g i)) l with
  | inl hm=>exact hm
  | inr ha=>exact False.elim (not_lt_of_ge (exact_prod_le_prod' ha) h)
end ExistsLt
section ExistsLe
variable {I:Type u}{M:Type v}[Monoid M][LinearOrder M][MulLeftStrictMono M][MulLeftMono M][MulRightStrictMono M][MulRightMono M]
theorem exact_exists_le_of_prod_le' {l:List I}(hl:l≠[])(f g:I→M)(h:(l.map f).prod≤(l.map g).prod):∃ x∈l,f x≤g x := by
  cases listEitherCF (fun i=>f i≤g i) (fun i=>g i<f i) (fun i=>le_or_gt (f i) (g i)) l with
  | inl hm=>exact hm
  | inr ha=>exact False.elim (not_lt_of_ge h (exact_prod_lt_prod_of_ne_nil hl g f ha))
end ExistsLe

section Unit
variable {M:Type u}[Monoid M][Preorder M][MulLeftMono M]
theorem exact_one_le_prod_of_one_le {l:List M}(hl₁:∀ x∈l,(1:M)≤x):1≤l.prod :=
  foldPredIndexedPA (·*·) 1 (fun x=>(1:M)≤x) (fun a b ha hb=>Left.one_le_mul ha hb) (le_refl _) l (fun i=>hl₁ _ (basicGetMemPA (unshiftC C) l i))
end Unit

-- The inequalities distribute elementwise monotonicity over maximal/minimal
-- finite-table reads. Arbitrary supplied order and algebra; no specializing.
theorem exact_max_prod_le {A:Type u}{M:Type v}[Monoid M](l:List A)(f g:A→M)[LinearOrder M][MulLeftMono M][MulRightMono M]:max (l.map f).prod (l.map g).prod≤(l.map (fun i=>max (f i) (g i))).prod :=
  maxUpperCF _ _ _ (mapMonoPA (·*·) 1 monoMulCF l f _ (fun _ _=>leMaxLeftCF _ _)) (mapMonoPA (·*·) 1 monoMulCF l g _ (fun _ _=>leMaxRightCF _ _))

theorem exact_prod_min_le {A:Type u}{M:Type v}[Monoid M][LinearOrder M][MulLeftMono M][MulRightMono M](l:List A)(f g:A→M):(l.map (fun i=>min (f i) (g i))).prod≤min (l.map f).prod (l.map g).prod :=
  lowerMinCF _ _ _ (mapMonoPA (·*·) 1 monoMulCF l _ f (fun _ _=>minLeLeftCF _ _)) (mapMonoPA (·*·) 1 monoMulCF l _ g (fun _ _=>minLeRightCF _ _))

theorem exact_max_sum_le {A:Type u}{M:Type v}[AddMonoid M](l:List A)(f g:A→M)[LinearOrder M][AddLeftMono M][AddRightMono M]:max (l.map f).sum (l.map g).sum≤(l.map (fun i=>max (f i) (g i))).sum :=
  maxUpperCF _ _ _ (mapMonoPA (·+·) 0 (fun _ _ _ _ h k=>add_le_add h k) l f _ (fun _ _=>leMaxLeftCF _ _)) (mapMonoPA (·+·) 0 (fun _ _ _ _ h k=>add_le_add h k) l g _ (fun _ _=>leMaxRightCF _ _))

theorem exact_sum_min_le {A:Type u}{M:Type v}[AddMonoid M][LinearOrder M][AddLeftMono M][AddRightMono M](l:List A)(f g:A→M):(l.map (fun i=>min (f i) (g i))).sum≤min (l.map f).sum (l.map g).sum :=
  lowerMinCF _ _ _ (mapMonoPA (·+·) 0 (fun _ _ _ _ h k=>add_le_add h k) l _ f (fun _ _=>minLeLeftCF _ _)) (mapMonoPA (·+·) 0 (fun _ _ _ _ h k=>add_le_add h k) l _ g (fun _ _=>minLeRightCF _ _))
#print axioms exact_Sublist_prod_le_prod'
#print axioms exact_SublistForall₂_prod_le_prod'
#print axioms exact_exists_lt_of_prod_lt'
#print axioms exact_exists_le_of_prod_le'
#print axioms exact_one_le_prod_of_one_le
#print axioms exact_max_prod_le
#print axioms exact_prod_min_le
#print axioms exact_max_sum_le
#print axioms exact_sum_min_le
end Peanlib.ListOrderSublistExtrema
