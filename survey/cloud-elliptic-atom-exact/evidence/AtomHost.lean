import HalfNative
import AtomIndexPA
import QuadAddPA
namespace Peanlib.EDSAtomIndex
open Peanlib.QuadClassRing
set_option maxHeartbeats 0
variable {R:Type u} [CommRing R]
abbrev atomCF (W:Int→R)(a b:Int):R:=W (Int.tdiv (Int.add a b) 2) * W (Int.tdiv (Int.add a (Int.neg b)) 2)
abbrev oddCF (W:Int→R):Prop:=∀ a:Int,W (Int.neg a) = -W a
abbrev absCF (a:Int):Int := @Max.max Int Int.instMax a (Int.neg a)
theorem exactSame (W:Int→R)(a:Int):atomCF W a a = W a * W 0 := by
 unfold atomCF
 exact congrArg₂ (·*·) (congrArg W ((congrArg (fun x:Int=>Int.tdiv x 2) (eds_double_add a)).trans (halfDouble a))) (congrArg W ((congrArg (fun x:Int=>Int.tdiv x 2) (q_int_sub_self a)).trans rfl))
theorem exactNegRight (W:Int→R)(a b:Int):atomCF W a (Int.neg b)=atomCF W a b := by
 unfold atomCF
 exact (congrArg₂ (·*·) rfl (congrArg W (congrArg (fun z:Int=>Int.tdiv z 2) (eds_sub_neg_index a b)))).trans (mul_comm _ _)
theorem exactEven (W:Int→R)(a b:Int):atomCF W (Int.mul 2 a) (Int.mul 2 b)=W (Int.add a b)*W (Int.add a (Int.neg b)) := by
 unfold atomCF
 exact congrArg₂ (·*·) (congrArg W ((congrArg (fun z:Int=>Int.tdiv z 2) (eds_even_sum_index a b)).trans (halfDouble _))) (congrArg W ((congrArg (fun z:Int=>Int.tdiv z 2) (eds_even_sub_index a b)).trans (halfDouble _)))
theorem exactOdd (W:Int→R)(a b:Int):atomCF W (Int.add (Int.mul 2 a) 1) (Int.add (Int.mul 2 b) 1)=W (Int.add (Int.add a b) 1)*W (Int.add a (Int.neg b)) := by
 unfold atomCF
 exact congrArg₂ (·*·) (congrArg W ((congrArg (fun z:Int=>Int.tdiv z 2) (eds_odd_sum_index a b)).trans (halfDouble _))) (congrArg W ((congrArg (fun z:Int=>Int.tdiv z 2) (eds_odd_sub_index a b)).trans (halfDouble _)))
-- Full original absolute-value hypotheses retain the actual Int max operation.
theorem absCases (a:Int):absCF a=a ∨ absCF a=Int.neg a := by
 cases a with
 | ofNat n => cases n <;> exact Or.inl rfl
 | negSucc n => exact Or.inr rfl
theorem exactAbsRight (W:Int→R)(a b:Int):atomCF W a (absCF b)=atomCF W a b :=
 (absCases b).elim (fun h=>congrArg (atomCF W a) h) (fun h=>(congrArg (atomCF W a) h).trans (exactNegRight W a b))
#print axioms exactSame
#print axioms exactNegRight
#print axioms exactEven
#print axioms exactOdd
#print axioms exactAbsRight
end Peanlib.EDSAtomIndex
