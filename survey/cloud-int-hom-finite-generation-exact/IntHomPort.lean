import IntCastArithmeticPort
import Mathlib.Data.Int.Cast.Lemmas
namespace Peanlib.CloudIntHomFinite
open Peanlib.CloudNatCastMapPrime Peanlib.CloudIntCastArithmetic
universe u v
set_option linter.unusedSectionVars false
local instance (priority:=4000) intAZ : AddZero Int :=
  @AddZero.mk Int ⟨Int.ofNat 0⟩ ⟨Int.add⟩
private theorem negSuccAdd (n:Nat) : Int.add (Int.negSucc n) (Int.ofNat n.succ)=Int.ofNat 0 :=
  (Int.negSucc_add_ofNat n n.succ).trans (Int.subNatNat_self _)
section Additive
variable {F:Type u} {B:Type v} [g:AddGroup B]
local instance (priority:=4000) cleanZero : Zero B := g.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero
local instance (priority:=4000) cleanNeg : Neg B := g.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanZSMul : ZSMul B := g.toSubNegMonoid.toZSMul
local instance (priority:=4000) cleanSMul : SMul Int B := ZSMul.toSMul
local instance (priority:=4000) cleanAZ : AddZero B :=
  @AddZero.mk B cleanZero g.toSubNegMonoid.toAddMonoid.toAddZeroClass.toAdd
private theorem znat (a:B) (n:Nat) : (n:Int)•a=n•a := by
  refine propagate (fun k=>(k:Int)•a=k•a) ?_ ?_ n
  · exact (g.toSubNegMonoid.zsmul_zero' a).trans (zero_nsmul a).symm
  · intro k ih;exact (g.toSubNegMonoid.zsmul_succ' k a).trans ((congrArg (fun t=>t+a) ih).trans (succ_nsmul a k).symm)
private theorem zneg (a:B) (n:Nat) : Int.negSucc n•a=-(n.succ•a) :=
  (g.toSubNegMonoid.zsmul_neg' n a).trans (congrArg Neg.neg (znat a n.succ))
private theorem addNegCF (a:B) : a+(-a)=0 := by
  have h:=g.neg_add_cancel (-a)
  rw [g.toSubtractionMonoid.toInvolutiveNeg.neg_neg] at h
  exact h
private theorem negFromSum (a b:B) (h:a+b=0):a= -b := by
  calc
    a = a+0 := (add_zero _).symm
    _ = a+(b+ -b) := congrArg (fun y=>a+y) (addNegCF b).symm
    _ = (a+b)+ -b := (add_assoc _ _ _).symm
    _ = -b := by rw [h,zero_add]
variable [FunLike F Int B] [AddMonoidHomClass F Int B]
private theorem mapNat (f:F) (n:Nat) : f (Int.ofNat n)=n•f 1 := by
  refine propagate (fun k=>f (Int.ofNat k)=k•f 1) ?_ ?_ n
  · exact (map_zero f).trans (zero_nsmul _).symm
  · intro k ih
    calc
      f (Int.ofNat k.succ)=f (Int.ofNat k+1) := rfl
      _ = f (Int.ofNat k)+f 1 := map_add f _ _
      _ = k.succ•f 1 := by rw [ih,succ_nsmul]
private theorem mapZ (f:F) (n:Int) : f n=n•f 1 := by
  cases n with
  | ofNat k=>exact (mapNat f k).trans (znat (f 1) k).symm
  | negSucc k=>
    rw [zneg]
    have e:f (Int.negSucc k)+f (Int.ofNat k.succ)=0 :=
      (map_add f _ _).symm.trans ((congrArg f (negSuccAdd k)).trans (map_zero f))
    exact (negFromSum _ _ e).trans (congrArg Neg.neg (mapNat f k.succ))
end Additive
section AddWithOne
variable {F:Type u} {R:Type v} [g:AddGroupWithOne R]
local instance (priority:=4000) cleanZeroOne : Zero R := g.toAddMonoidWithOne.toAddMonoid.toAddZeroClass.toZero
local instance (priority:=4000) cleanNegOne : Neg R := g.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanZSMulOne : ZSMul R := g.toAddGroup.toSubNegMonoid.toZSMul
local instance (priority:=4000) cleanSMulOne : SMul Int R := ZSMul.toSMul
private theorem natScalarOne (n:Nat) : n•(1:R)=(n:R) := by
  refine propagate (fun k=>k•(1:R)=(k:R)) ?_ ?_ n
  · rw [zero_nsmul,Nat.cast_zero]
  · intro k ih;rw [succ_nsmul,ih,Nat.cast_succ]
theorem exactZsmulOne (n:Int) : n•(1:R)=(n:R) := by
  cases n with
  | ofNat k=>exact (znat (1:R) k).trans ((natScalarOne k).trans (ofNatCF k).symm)
  | negSucc k=>rw [zneg,natScalarOne,negSuccCF]
variable [FunLike F Int R] [AddMonoidHomClass F Int R]
theorem exactEqIntCast (f:F) (h:f 1=1) (n:Int) : f n=(n:R) :=
  (mapZ f n).trans ((congrArg (fun z:R=>n•z) h).trans (exactZsmulOne n))
end AddWithOne
section Hom
variable (B:Type v) [g:AddGroup B]
local instance (priority:=4000) homZero : Zero B := g.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero
local instance (priority:=4000) homZSMul : ZSMul B := g.toSubNegMonoid.toZSMul
local instance (priority:=4000) homSMul : SMul Int B := ZSMul.toSMul
local instance (priority:=4000) homAZ : AddZero B := @AddZero.mk B (homZero B) g.toSubNegMonoid.toAddMonoid.toAddZeroClass.toAdd
theorem exactApplyInt (f:Int→+B) (n:Int) : f n=n•f 1 := mapZ f n
end Hom
#print axioms exactZsmulOne
#print axioms exactEqIntCast
#print axioms exactApplyInt

section MultiplicativeHom
private def mintOf (z:Int):Multiplicative Int:=z
private def mintTo (z:Multiplicative Int):Int:=z
local instance (priority:=4000) mintOne : One (Multiplicative Int) := ⟨mintOf (Int.ofNat 0)⟩
local instance (priority:=4000) mintMul : Mul (Multiplicative Int) := ⟨fun a b=>mintOf (Int.add (mintTo a) (mintTo b))⟩
local instance (priority:=4000) mintMO : MulOne (Multiplicative Int) :=
  @MulOne.mk (Multiplicative Int) mintOne mintMul
variable (G:Type v) [g:Group G]
local instance (priority:=4000) cleanDiv : DivInvMonoid G := g.toDivisionMonoid.toDivInvMonoid
local instance (priority:=4000) cleanInv : Inv G := (cleanDiv G).toInv
local instance (priority:=4000) cleanMon : Monoid G := (cleanDiv G).toMonoid
local instance (priority:=4000) cleanOne : One G := (cleanMon G).toMulOneClass.toOne
local instance (priority:=4000) cleanMul : Mul G := (cleanMon G).toSemigroup.toMul
local instance (priority:=4000) cleanMO : MulOne G := @MulOne.mk G (cleanOne G) (cleanMul G)
local instance (priority:=4000) cleanNPow : Pow G Nat := ⟨fun a n=>(cleanMon G).toNPow.npow n a⟩
local instance (priority:=4000) cleanZPow : Pow G Int := ⟨fun a n=>(cleanDiv G).toZPow.zpow n a⟩
private theorem natZPower (a:G) (n:Nat) : a^(n:Int)=a^n := by
  refine propagate (fun k=>a^(k:Int)=a^k) ?_ ?_ n
  · exact ((cleanDiv G).zpow_zero' a).trans (pow_zero a).symm
  · intro k h;exact ((cleanDiv G).zpow_succ' k a).trans ((congrArg (fun x=>x*a) h).trans (pow_succ a k).symm)
private theorem negZPower (a:G) (n:Nat) : a^(Int.negSucc n)=(a^(n+1))⁻¹ :=
  ((cleanDiv G).zpow_neg' n a).trans (congrArg Inv.inv (natZPower G a n.succ))
private theorem mapMintNat (f:Multiplicative Int→*G) (n:Nat) : f.toFun (mintOf (Int.ofNat n))=(f.toFun (mintOf (Int.ofNat 1)))^n := by
  refine propagate (fun k=>f.toFun (mintOf (Int.ofNat k))=(f.toFun (mintOf (Int.ofNat 1)))^k) ?_ ?_ n
  · exact (f.map_one').trans (pow_zero _).symm
  · intro k h
    calc
      f.toFun (mintOf (Int.ofNat k.succ))=f.toFun ((mintOf (Int.ofNat k))*(mintOf (Int.ofNat 1))) := rfl
      _=f.toFun (mintOf (Int.ofNat k))*f.toFun (mintOf (Int.ofNat 1)) := f.map_mul' _ _
      _=(f.toFun (mintOf (Int.ofNat 1)))^k.succ := by rw [h,pow_succ]
theorem exactApplyMint (f:Multiplicative Int→*G) (n:Multiplicative Int) :
    f.toFun n=f.toFun (mintOf 1)^(mintTo n) := by
  change f.toFun (mintOf (mintTo n))=f.toFun (mintOf (Int.ofNat 1))^(mintTo n)
  cases hn:(mintTo n) with
  | ofNat k=>exact (mapMintNat G f k).trans (natZPower G _ k).symm
  | negSucc k=>
    let a:=f.toFun (mintOf (Int.negSucc k))
    let b:=f.toFun (mintOf (Int.ofNat k.succ))
    have e:a*b=1 :=(f.map_mul' _ _).symm.trans ((congrArg (fun z:Int=>f.toFun (mintOf z)) (negSuccAdd k)).trans (f.map_one'))
    have h:a=b⁻¹ := by
      calc
        a=a*1 := (mul_one _).symm
        _=a*(b*b⁻¹) := congrArg (fun z=>a*z) (mul_inv_cancel b).symm
        _=(a*b)*b⁻¹ := (mul_assoc _ _ _).symm
        _=b⁻¹ :=by rw [e,one_mul]
    rw [negZPower]
    exact h.trans (congrArg Inv.inv (mapMintNat G f k.succ))
end MultiplicativeHom
#print axioms exactApplyMint
end Peanlib.CloudIntHomFinite
