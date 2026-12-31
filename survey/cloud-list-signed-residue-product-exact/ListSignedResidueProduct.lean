import ModeqPort_cf5130c66e05c95b
import Mathlib.Algebra.BigOperators.Group.List.Basic
namespace Peanlib.ListSignedResidueProduct
open Peanlib.SignedCongr Peanlib.SignedEncoding
set_option maxHeartbeats 0
theorem residueCongrCF (n x:Int):Int.ModEq n x (Int.emod x n) := by
  by_cases h:n.natAbs=0
  · rw [show Int.emod x n=x from remZero x n h]
  · obtain ⟨r,er,hr,ar⟩:=remRep x n (Nat.pos_of_ne_zero h)
    rw [show Int.emod x n=Int.ofNat r from er]
    exact (modEqOrdinary n x (Int.ofNat r)).mp ar
theorem prodResiduesPA (n:Int)(l:List Int):Int.ModEq n (l.foldr Int.mul (Int.ofNat 1)) ((l.map (fun x=>Int.emod x n)).foldr Int.mul (Int.ofNat 1)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    exact modeq_auto_int_modeq_mul n a (Int.emod a n) (l.foldr Int.mul (Int.ofNat 1)) ((l.map (fun x=>Int.emod x n)).foldr Int.mul (Int.ofNat 1)) (residueCongrCF n a) ih
theorem exact_prod_int_mod (l:List Int)(n:Int):Int.emod (l.foldr Int.mul (Int.ofNat 1)) n=Int.emod ((l.map (fun x=>Int.emod x n)).foldr Int.mul (Int.ofNat 1)) n:=prodResiduesPA n l
end Peanlib.ListSignedResidueProduct
#print axioms Peanlib.ListSignedResidueProduct.exact_prod_int_mod
