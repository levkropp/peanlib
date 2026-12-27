import AtomHost
namespace Peanlib.EDSAtomIndex
open Peanlib.QuadClassRing
set_option maxHeartbeats 0
variable {R:Type u} [inst:CommRing R]
abbrev rneg (a:R):R := @Neg.neg R ((Ring.toAddGroupWithOne (self:=CommRing.toRing (self:=inst))).toNeg) a
abbrev oddClean (W:Int→R):Prop := ∀ a:Int,W (Int.neg a) = rneg (W a)
theorem rnegAdd (a:R): rneg a+a=0 := @AddGroup.neg_add_cancel R (AddGroupWithOne.toAddGroup (self:=Ring.toAddGroupWithOne (self:=CommRing.toRing (self:=inst)))) a
#print axioms rneg
#print axioms oddClean
#print axioms rnegAdd
-- Only finite supplied group/ring operations, with explicit equalities.
theorem atomCleanNegEq {x y:R} (h:x+y=0) : x = rneg y :=
 calc
  x = x + 0 := (add_zero x).symm
  _ = x + (y + rneg y) := congrArg (fun z:R=>x+z) ((add_comm y (rneg y)).trans (rnegAdd y)).symm
  _ = (x+y)+ rneg y := (add_assoc x y (rneg y)).symm
  _ = 0 + rneg y := congrArg (fun z:R=>z + rneg y) h
  _ = rneg y := zero_add _
theorem atomCleanNegNeg (x:R) : rneg (rneg x)=x :=
 (atomCleanNegEq ((add_comm x (rneg x)).trans (rnegAdd x))).symm
theorem atomCleanMulNeg (x y:R) : x * rneg y = rneg (x*y) :=
 atomCleanNegEq (((mul_add x (rneg y) y).symm.trans (congrArg (fun t:R=>x*t) (rnegAdd y))).trans (mul_zero x))
theorem atomCleanNegMul (x y:R) : rneg x * y = rneg (x*y) :=
 (mul_comm _ _).trans ((atomCleanMulNeg y x).trans (congrArg rneg (mul_comm _ _)))
theorem atomCleanNegMulNeg (x y:R) : rneg x * rneg y = x*y :=
 (atomCleanMulNeg (rneg x) y).trans ((congrArg rneg (atomCleanNegMul x y)).trans (atomCleanNegNeg _))
#print axioms atomCleanNegEq
#print axioms atomCleanNegNeg
#print axioms atomCleanMulNeg
#print axioms atomCleanNegMul
#print axioms atomCleanNegMulNeg
theorem exactNegAtom {W:Int→R}(odd:oddClean W)(a b:Int): rneg (atomCF W a b)=atomCF W b a := by
 unfold atomCF
 let x:=Int.tdiv (Int.add a b) 2
 let y:=Int.tdiv (Int.add a (Int.neg b)) 2
 have h1:Int.tdiv (Int.add b a) 2=x := congrArg (fun z:Int=>Int.tdiv z 2) (q_int_add_comm b a)
 have h2:Int.tdiv (Int.add b (Int.neg a)) 2=Int.neg y := (congrArg (fun z:Int=>Int.tdiv z 2) (eds_sub_swap_index a b)).trans (halfNeg _)
 calc
  rneg (W x * W y) = W x * (rneg (W y)) := (atomCleanMulNeg _ _).symm
  _ = W (Int.tdiv (Int.add b a) 2) * W (Int.tdiv (Int.add b (Int.neg a)) 2) := congrArg₂ (·*·) (congrArg W h1.symm) ((odd y).symm.trans (congrArg W h2.symm))
#print axioms exactNegAtom
theorem exactMulAtom {W:Int→R}(odd:oddClean W)(a b c d:Int):atomCF W a b*atomCF W c d=atomCF W b a*atomCF W d c :=
 (atomCleanNegMulNeg (atomCF W a b) (atomCF W c d)).symm.trans (congrArg₂ (·*·) (exactNegAtom odd a b) (exactNegAtom odd c d))
#print axioms exactMulAtom
theorem exactNegLeft {W:Int→R}(odd:oddClean W)(a b:Int):atomCF W (Int.neg a) b=atomCF W a b := by
 unfold atomCF
 let x:=Int.tdiv (Int.add a b) 2
 let y:=Int.tdiv (Int.add a (Int.neg b)) 2
 have h1:Int.tdiv (Int.add (Int.neg a) b) 2=Int.neg y := (congrArg (fun z:Int=>Int.tdiv z 2) (eds_neg_add_index a b)).trans (halfNeg _)
 have h2:Int.tdiv (Int.add (Int.neg a) (Int.neg b)) 2=Int.neg x := (congrArg (fun z:Int=>Int.tdiv z 2) (eds_neg_sub_index a b)).trans (halfNeg _)
 calc
  _ = (rneg (W y))*(rneg (W x)) := congrArg₂ (·*·) ((congrArg W h1).trans (odd y)) ((congrArg W h2).trans (odd x))
  _ = W y*W x := atomCleanNegMulNeg _ _
  _ = W x*W y := mul_comm _ _
#print axioms exactNegLeft
theorem exactAbsLeft {W:Int→R}(odd:oddClean W)(a b:Int):atomCF W (absCF a) b=atomCF W a b :=
 (absCases a).elim (fun h=>congrArg (fun x:Int=>atomCF W x b) h) (fun h=>(congrArg (fun x:Int=>atomCF W x b) h).trans (exactNegLeft odd a b))
#print axioms exactAbsLeft

-- Original atomRel expression, finite use of supplied ring operations.
abbrev atomRelCF (W:Int→R)(a b c d:Int):R :=
 atomCF W a b * atomCF W c d - atomCF W a c * atomCF W b d + atomCF W a d * atomCF W b c
private theorem atomRelTransport {x y z x' y' z':R}(hx:x=x')(hy:y=y')(hz:z=z') : x-y+z = x'-y'+z' :=
 congrArg₂ (·+·) (congrArg₂ (·-·) hx hy) hz
theorem exactRelNeg1 {W:Int→R}(odd:oddClean W)(a b c d:Int):atomRelCF W (Int.neg a) b c d=atomRelCF W a b c d :=
 atomRelTransport
  (congrArg₂ (·*·) (exactNegLeft odd a b) rfl)
  (congrArg₂ (·*·) (exactNegLeft odd a c) rfl)
  (congrArg₂ (·*·) (exactNegLeft odd a d) rfl)
#print axioms exactRelNeg1
theorem exactRelNeg2 {W:Int→R}(odd:oddClean W)(a b c d:Int):atomRelCF W a (Int.neg b) c d=atomRelCF W a b c d :=
 atomRelTransport
  (congrArg₂ (·*·) (exactNegRight W a b) rfl)
  (congrArg₂ (·*·) rfl (exactNegLeft odd b d))
  (congrArg₂ (·*·) rfl (exactNegLeft odd b c))
#print axioms exactRelNeg2
theorem exactRelNeg3 {W:Int→R}(odd:oddClean W)(a b c d:Int):atomRelCF W a b (Int.neg c) d=atomRelCF W a b c d :=
 atomRelTransport
  (congrArg₂ (·*·) rfl (exactNegLeft odd c d))
  (congrArg₂ (·*·) (exactNegRight W a c) rfl)
  (congrArg₂ (·*·) rfl (exactNegRight W b c))
#print axioms exactRelNeg3
theorem exactRelNeg4 (W:Int→R)(a b c d:Int):atomRelCF W a b c (Int.neg d)=atomRelCF W a b c d :=
 atomRelTransport
  (congrArg₂ (·*·) rfl (exactNegRight W c d))
  (congrArg₂ (·*·) rfl (exactNegRight W b d))
  (congrArg₂ (·*·) (exactNegRight W a d) rfl)
#print axioms exactRelNeg4
theorem exactRelAbs1 {W:Int→R}(odd:oddClean W)(a b c d:Int):atomRelCF W (absCF a) b c d=atomRelCF W a b c d :=
 atomRelTransport
  (congrArg₂ (·*·) (exactAbsLeft odd a b) rfl)
  (congrArg₂ (·*·) (exactAbsLeft odd a c) rfl)
  (congrArg₂ (·*·) (exactAbsLeft odd a d) rfl)
#print axioms exactRelAbs1
theorem exactRelAbs2 {W:Int→R}(odd:oddClean W)(a b c d:Int):atomRelCF W a (absCF b) c d=atomRelCF W a b c d :=
 atomRelTransport
  (congrArg₂ (·*·) (exactAbsRight W a b) rfl)
  (congrArg₂ (·*·) rfl (exactAbsLeft odd b d))
  (congrArg₂ (·*·) rfl (exactAbsLeft odd b c))
#print axioms exactRelAbs2
theorem exactRelAbs3 {W:Int→R}(odd:oddClean W)(a b c d:Int):atomRelCF W a b (absCF c) d=atomRelCF W a b c d :=
 atomRelTransport
  (congrArg₂ (·*·) rfl (exactAbsLeft odd c d))
  (congrArg₂ (·*·) (exactAbsRight W a c) rfl)
  (congrArg₂ (·*·) rfl (exactAbsRight W b c))
#print axioms exactRelAbs3
theorem exactRelAbs4 (W:Int→R)(a b c d:Int):atomRelCF W a b c (absCF d)=atomRelCF W a b c d :=
 atomRelTransport
  (congrArg₂ (·*·) rfl (exactAbsRight W c d))
  (congrArg₂ (·*·) rfl (exactAbsRight W b d))
  (congrArg₂ (·*·) (exactAbsRight W a d) rfl)
#print axioms exactRelAbs4
end Peanlib.EDSAtomIndex
