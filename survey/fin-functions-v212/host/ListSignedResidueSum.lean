import ModeqPort_89db5769f79d04b3
import Mathlib.Algebra.BigOperators.Group.List.Basic
namespace Peanlib.ListSignedResidueSum
open Peanlib.SignedCongr Peanlib.SignedEncoding
set_option maxHeartbeats 0

theorem residueCongrCF (n x:Int):Int.ModEq n x (Int.emod x n) := by
  by_cases h:n.natAbs=0
  · rw [show Int.emod x n=x from remZero x n h]
  · obtain ⟨r,er,hr,ar⟩:=remRep x n (Nat.pos_of_ne_zero h)
    rw [show Int.emod x n=Int.ofNat r from er]
    exact (modEqOrdinary n x (Int.ofNat r)).mp ar

theorem sumResiduesPA (n:Int)(l:List Int):Int.ModEq n (l.foldr Int.add (Int.ofNat 0)) ((l.map (fun x=>Int.emod x n)).foldr Int.add (Int.ofNat 0)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    exact modeq_auto_int_modeq_add n a (Int.emod a n) (l.foldr Int.add (Int.ofNat 0)) ((l.map (fun x=>Int.emod x n)).foldr Int.add (Int.ofNat 0)) (residueCongrCF n a) ih

theorem exact_sum_int_mod (l:List Int)(n:Int):Int.emod (l.foldr Int.add (Int.ofNat 0)) n=Int.emod ((l.map (fun x=>Int.emod x n)).foldr Int.add (Int.ofNat 0)) n:=sumResiduesPA n l

#print axioms residueCongrCF
#print axioms exact_sum_int_mod
end Peanlib.ListSignedResidueSum
