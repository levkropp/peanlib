-- Source-only repair draft after the verified finite weight composition.
-- The original full arbitrary ordered-semiring assumptions remain unchanged.
-- Explicit direct class projections remove the unintended lattice and CharZero
-- instances found by the previous actual stock axiom audit.
import QuiverWeightFinite
open Peanlib.QuiverWeightFinite Peanlib.QuiverFoldSupport
namespace Peanlib.QuiverWeightOrdered
universe u w v
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {V:Type u}[Quiver.{v} V]{R:Type w}

-- The full actual LinearOrder supplies its PartialOrder directly.
-- Do not route the native LT/LE through synthesized DistribLattice.
def leCF (L:LinearOrder R)(a b:R):Prop :=
  @LE.le R L.toPartialOrder.toPreorder.toLE a b
def ltCF (L:LinearOrder R)(a b:R):Prop :=
  @LT.lt R L.toPartialOrder.toPreorder.toLT a b

theorem ltViewCF (L:LinearOrder R)(a b:R):
    ltCF L a b↔leCF L a b∧¬leCF L b a :=
  @Preorder.lt_iff_le_not_ge R L.toPartialOrder.toPreorder a b

theorem lowNeStrictCF (L:LinearOrder R){a b:R}(h:leCF L a b)(ne:a≠b):ltCF L a b :=
  (ltViewCF L a b).mpr ⟨h,fun hr=>ne (@PartialOrder.le_antisymm R L.toPartialOrder a b h hr)⟩

section Ordered
variable [S:Semiring R][L:LinearOrder R][O:@IsStrictOrderedRing R S L.toPartialOrder]

-- Avoid the inferred NeZero.one through IsStrictOrderedRing.toCharZero.
-- Nontriviality comes from the original supplied strict order class and
-- 0=1 would force every element to be zero by supplied semiring laws.
theorem zeroNeOneCF : (0:R)≠1 := by
  intro e
  obtain ⟨a,b,ne⟩:=O.toNontrivial.exists_pair_ne
  have hzero (x:R):x=0 :=
    (mul_one x).symm.trans ((congrArg (fun z:R=>x*z) e.symm).trans (mul_zero x))
  exact ne ((hzero a).trans (hzero b).symm)

theorem zeroLeOneCF : leCF L (0:R) 1 :=
  O.toZeroLEOneClass.zero_le_one

theorem zeroLtOneCF : ltCF L (0:R) 1 :=
  lowNeStrictCF L zeroLeOneCF zeroNeOneCF

-- Use precisely the supplied positive-left multiplier law. No generated
-- inference via a total lattice or the ordered-ring hierarchy is needed.
theorem mulPosCF {a b:R}(ha:ltCF L 0 a)(hb:ltCF L 0 b):ltCF L 0 (a*b) := by
  have e:ltCF L (a*0) (a*b):=O.toPosMulStrictMono.mul_lt_mul_of_pos_left ha hb
  exact Eq.mp (congrArg (fun x=>ltCF L x (a*b)) (mul_zero a)) e

theorem mulNonnegCF {a b:R}(ha:leCF L 0 a)(hb:leCF L 0 b):leCF L 0 (a*b) := by
  cases L.toDecidableEq (0:R) a with
  | isTrue ea =>
    have e: a*b=0 := (congrArg (fun x:R=>x*b) ea.symm).trans (zero_mul b)
    exact Eq.mp (congrArg (leCF L 0) e.symm) (@Preorder.le_refl R L.toPartialOrder.toPreorder 0)
  | isFalse nea =>
    cases L.toDecidableEq (0:R) b with
    | isTrue eb =>
      have e:a*b=0 := (congrArg (fun x:R=>a*x) eb.symm).trans (mul_zero a)
      exact Eq.mp (congrArg (leCF L 0) e.symm) (@Preorder.le_refl R L.toPartialOrder.toPreorder 0)
    | isFalse neb =>
      exact ((ltViewCF L 0 (a*b)).mp (mulPosCF (lowNeStrictCF L ha nea) (lowNeStrictCF L hb neb))).1

-- Both ordered assertions are carried by the genuine PA finite indexed fold
-- predicate proof (not by a raw ordered-ring theorem about arbitrary paths).
theorem exact_weight_pos {f:∀ {i j:V},(i⟶j)→R}(hw:∀ {i j:V}(e:i⟶j),ltCF L 0 (f e))
    {i j:V}(p:Quiver.Path i j):ltCF L 0 (weightCF f p) := by
  have h:=foldPredIndexedPA (fun x y:R=>y*x) 1 (ltCF L 0) (fun _ _ ha hb=>mulPosCF hb ha) zeroLtOneCF _
    (allLabelsIndexedPA f (ltCF L 0) hw p)
  exact Eq.mp (congrArg (ltCF L 0) (weightLabelsCF f p).symm) h

theorem exact_weight_nonneg {f:∀ {i j:V},(i⟶j)→R}(hw:∀ {i j:V}(e:i⟶j),leCF L 0 (f e))
    {i j:V}(p:Quiver.Path i j):leCF L 0 (weightCF f p) := by
  have h:=foldPredIndexedPA (fun x y:R=>y*x) 1 (leCF L 0) (fun _ _ ha hb=>mulNonnegCF hb ha) zeroLeOneCF _
    (allLabelsIndexedPA f (leCF L 0) hw p)
  exact Eq.mp (congrArg (leCF L 0) (weightLabelsCF f p).symm) h

theorem exact_weightOfEPs_pos {f:V→V→R}(hw:∀ i j:V,ltCF L 0 (f i j)){i j:V}(p:Quiver.Path i j):
    ltCF L 0 (weightOfEPsCF f p) :=
  exact_weight_pos (fun {_ _} _=>hw _ _) p

theorem exact_weightOfEPs_nonneg {f:V→V→R}(hw:∀ i j:V,leCF L 0 (f i j)){i j:V}(p:Quiver.Path i j):
    leCF L 0 (weightOfEPsCF f p) :=
  exact_weight_nonneg (fun {_ _} _=>hw _ _) p

end Ordered
end Peanlib.QuiverWeightOrdered
