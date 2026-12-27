import ListFinitePredPower
import ListRelFold
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Ring.List
open Peanlib.ListAntiFold Peanlib.ListFinitePredPower Peanlib.ListRelFold Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListRingMore
universe u v w
set_option maxHeartbeats 0

theorem zipMapCF {I:Type u}{J:Type v}{R:Type w} (f:I→J→R)(g:R→R)(l:List I)(r:List J) :
    (List.zipWith f l r).map g=List.zipWith (fun i j=>g (f i j)) l r := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>
    cases r with
    | nil=>rfl
    | cons b r=>exact congrArg (g (f a b)::·) (ih r)

theorem exact_sum_zipWith_distrib_left {I:Type u}{J:Type v}{R:Type w}[NonUnitalNonAssocSemiring R](f:I→J→R)(a:R):
    ∀ (l:List I)(r:List J),(List.zipWith (fun i j=>a*f i j) l r).sum=a*(List.zipWith f l r).sum := by
  intro l r
  exact (congrArg List.sum (zipMapCF f (a*·) l r)).symm.trans
    ((mapFoldPA (·+·) (·+·) 0 0 (a*·) zero_add add_zero add_assoc zero_add add_zero add_assoc (mul_zero a) (mul_add a) (List.zipWith f l r)).symm)

local instance (priority:=10000) plainPre {A:Type u}[LinearOrder A] : Preorder A := (inferInstance:LinearOrder A).toPartialOrder.toPreorder
local instance (priority:=10000) plainLE {A:Type u}[LinearOrder A] : LE A := (plainPre (A:=A)).toLE
local instance (priority:=10000) plainMax {A:Type u}[LinearOrder A] : Max A := (inferInstance:LinearOrder A).toMax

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

theorem exact_sum_le_foldr_max {M:Type u}{N:Type v}[AddZeroClass M][Zero N][LinearOrder N]
    (f:M→N)(h0:f 0≤0)(hadd:∀ x y,f (x+y)≤max (f x) (f y))(l:List M):
    f l.sum≤(l.map f).foldr max 0 := by
  apply foldRelIndexedPA (·+·) max 0 0 (fun a b=>f a≤b) h0
  · intro a b ha c d hc
    exact le_trans (hadd a c) (maxUpperCF _ _ _ (le_trans ha (leMaxLeftCF b d)) (le_trans hc (leMaxRightCF b d)))
  · exact (basicMapLengthCF f l).symm
  · intro i hi hj
    exact (basicMapReadPA (unshiftC C) f l i hi hj) ▸ le_refl (f (l.get ⟨i,hi⟩))
end Peanlib.ListRingMore
#print axioms Peanlib.ListRingMore.exact_sum_zipWith_distrib_left
#print axioms Peanlib.ListRingMore.exact_sum_le_foldr_max
