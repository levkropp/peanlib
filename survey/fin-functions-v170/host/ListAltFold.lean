import Mathlib.Algebra.BigOperators.Fin
import MatrixSupport
import ReflectionSupport
import FinBigOps
import FinAltFold
import FinAltTelescope
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinBigOps Peanlib.FinAltFold Peanlib.FinAltTelescope
namespace Peanlib.ListAltFold
universe u

section Add
variable {A:Type u}[SubtractionCommMonoid A]
abbrev subNegCFS {A:Type u}[SubtractionCommMonoid A] : SubNegMonoid A := (inferInstance:SubtractionCommMonoid A).toSubtractionMonoid.toSubNegMonoid
local instance (priority:=10000) groupNeg (A:Type u)[SubtractionCommMonoid A] : Neg A := (subNegCFS (A:=A)).toNeg
local instance (priority:=10000) groupZero (A:Type u)[SubtractionCommMonoid A] : Zero A := (subNegCFS (A:=A)).toAddMonoid.toAddZeroClass.toZero
def gNegS (x:A) : A := @Neg.neg A (subNegCFS (A:=A)).toNeg x
def actCFS (i:Int)(x:A) : A := @ZSMul.zsmul A (subNegCFS (A:=A)).toZSMul i x
def altActS (i:Nat)(x:A) : A := actCFS (Int.pow (Int.negSucc 0) i) x
theorem actOneCFS (x:A) : actCFS (Int.ofNat 1) x=x := @one_zsmul A subNegCFS x
theorem actNegOneCFS (x:A) : actCFS (Int.negSucc 0) x=gNegS x := @neg_one_zsmul A subNegCFS x
theorem altActParityS (i:Nat)(x:A) : altActS i x=if i%2=0 then x else gNegS x := by
  unfold altActS;rw [signPowCF];by_cases h:i%2=0
  · rw [if_pos h,if_pos h];exact actOneCFS x
  · rw [if_neg h,if_neg h];exact actNegOneCFS x
theorem altActZeroS (x:A) : altActS 0 x=x := (altActParityS 0 x).trans (if_pos rfl)
theorem altActStepS (i:Nat)(x:A) : altActS (i+1) x=gNegS (altActS i x) := by
  rw [altActParityS,altActParityS];by_cases h:i%2=0
  · rw [if_pos h,if_neg (fun e=>Nat.noConfusion ((modSuccEven i h).symm.trans e))]
  · rw [if_neg h,if_pos (modSuccOdd i h)]
    exact (@neg_neg A (inferInstance:SubtractionCommMonoid A).toSubtractionMonoid.toInvolutiveNeg x).symm
def listAltSumCF (l:List A) : A := @List.alternatingSum A (subNegCFS (A:=A)).toAddMonoid.toAddZeroClass.toZero (subNegCFS (A:=A)).toAddMonoid.toAddZeroClass.toAdd (subNegCFS (A:=A)).toNeg l
def sumAltReads (l:List A) : A := finiteSumCF (fun i:Fin l.length=>altActS i.val (l.get i))
theorem altActStep2 (i:Nat)(x:A) : altActS (i+2) x=altActS i x := (altActStepS (i+1) x).trans ((congrArg gNegS (altActStepS i x)).trans (@neg_neg A (inferInstance:SubtractionCommMonoid A).toSubtractionMonoid.toInvolutiveNeg _))
theorem altActOne (x:A) : altActS 1 x=gNegS x := (altActStepS 0 x).trans (congrArg gNegS (altActZeroS x))
theorem sumDouble (a b:A)(l:List A) : sumAltReads (a::b::l)=(a+gNegS b)+sumAltReads l := by
  have h1:sumAltReads (a::b::l)=altActS 0 a+finiteSumCF (fun i:Fin (l.length+1)=>altActS (i.val+1) ((b::l).get i)):=sumSucc _
  have h2:finiteSumCF (fun i:Fin (l.length+1)=>altActS (i.val+1) ((b::l).get i))=altActS 1 b+finiteSumCF (fun i:Fin l.length=>altActS (i.val+2) (l.get i)):=sumSucc _
  exact h1.trans ((congr2 (·+·) (altActZeroS a) (h2.trans (congr2 (·+·) (altActOne b) (sumCongr _ _ (fun i=>altActStep2 i.val (l.get i)))))).trans (add_assoc _ _ _).symm)
theorem exact_List_alternatingSum_eq_finsetSum : ∀ (L:List A), listAltSumCF L=sumAltReads L
  | []=> (exact_sum_univ_zero _).symm
  | [a]=> (altActZeroS a).symm.trans ((exact_sum_univ_one (fun i:Fin 1=>altActS i.val ([a].get i))).symm)
  | a::b::l=> (congrArg ((a+gNegS b)+·) (exact_List_alternatingSum_eq_finsetSum l)).trans (sumDouble a b l).symm
theorem exact_List_alternatingSum_eq_finset_sum : ∀ (L:List A), listAltSumCF L=sumAltReads L := exact_List_alternatingSum_eq_finsetSum
end Add
section Mul
variable {G:Type u}[DivisionCommMonoid G]
abbrev divInvCF {G:Type u}[DivisionCommMonoid G] : DivInvMonoid G := (inferInstance:DivisionCommMonoid G).toDivisionMonoid.toDivInvMonoid
local instance (priority:=10000) groupInv (G:Type u)[DivisionCommMonoid G] : Inv G := (divInvCF (G:=G)).toInv
def invCF (x:G) : G := @Inv.inv G (divInvCF (G:=G)).toInv x
def zpowCF (x:G)(i:Int) : G := @ZPow.zpow G (divInvCF (G:=G)).toZPow i x
def altActMul (i:Nat)(x:G) : G := zpowCF x (Int.pow (Int.negSucc 0) i)
theorem zpowOneCF (x:G) : zpowCF x (Int.ofNat 1)=x := @zpow_one G divInvCF x
theorem zpowNegOneCF (x:G) : zpowCF x (Int.negSucc 0)=invCF x := @zpow_neg_one G divInvCF x
theorem altActMulParity (i:Nat)(x:G) : altActMul i x=if i%2=0 then x else invCF x := by
  unfold altActMul;rw [signPowCF];by_cases h:i%2=0
  · rw [if_pos h,if_pos h];exact zpowOneCF x
  · rw [if_neg h,if_neg h];exact zpowNegOneCF x
theorem altActMulZero (x:G) : altActMul 0 x=x := (altActMulParity 0 x).trans (if_pos rfl)
theorem altActMulStep (i:Nat)(x:G) : altActMul (i+1) x=invCF (altActMul i x) := by
  rw [altActMulParity,altActMulParity];by_cases h:i%2=0
  · rw [if_pos h,if_neg (fun e=>Nat.noConfusion ((modSuccEven i h).symm.trans e))]
  · rw [if_neg h,if_pos (modSuccOdd i h)]
    exact (@inv_inv G (inferInstance:DivisionCommMonoid G).toDivisionMonoid.toInvolutiveInv x).symm
theorem altActMulStep2 (i:Nat)(x:G) : altActMul (i+2) x=altActMul i x := (altActMulStep (i+1) x).trans ((congrArg invCF (altActMulStep i x)).trans (@inv_inv G (inferInstance:DivisionCommMonoid G).toDivisionMonoid.toInvolutiveInv _))
theorem altActMulOne (x:G) : altActMul 1 x=invCF x := (altActMulStep 0 x).trans (congrArg invCF (altActMulZero x))
def listAltProdCF (l:List G) : G := @List.alternatingProd G (divInvCF (G:=G)).toMonoid.toMulOneClass.toOne (divInvCF (G:=G)).toMonoid.toMulOneClass.toMul (divInvCF (G:=G)).toInv l
def prodAltReads (l:List G) : G := finiteProdCF (fun i:Fin l.length=>altActMul i.val (l.get i))
theorem prodDouble (a b:G)(l:List G) : prodAltReads (a::b::l)=(a*invCF b)*prodAltReads l := by
  have h1:prodAltReads (a::b::l)=altActMul 0 a*finiteProdCF (fun i:Fin (l.length+1)=>altActMul (i.val+1) ((b::l).get i)):=prodSucc _
  have h2:finiteProdCF (fun i:Fin (l.length+1)=>altActMul (i.val+1) ((b::l).get i))=altActMul 1 b*finiteProdCF (fun i:Fin l.length=>altActMul (i.val+2) (l.get i)):=prodSucc _
  exact h1.trans ((congr2 (·*·) (altActMulZero a) (h2.trans (congr2 (·*·) (altActMulOne b) (prodCongr _ _ (fun i=>altActMulStep2 i.val (l.get i)))))).trans (mul_assoc _ _ _).symm)
theorem exact_List_alternatingProd_eq_finsetProd : ∀ (L:List G), listAltProdCF L=prodAltReads L
  | []=> (exact_prod_univ_zero _).symm
  | [a]=> (altActMulZero a).symm.trans (exact_prod_univ_one (fun i:Fin 1=>altActMul i.val ([a].get i))).symm
  | a::b::l=> (congrArg ((a*invCF b)*·) (exact_List_alternatingProd_eq_finsetProd l)).trans (prodDouble a b l).symm
theorem exact_List_alternatingProd_eq_finset_prod : ∀ (L:List G), listAltProdCF L=prodAltReads L := exact_List_alternatingProd_eq_finsetProd
end Mul
end Peanlib.ListAltFold