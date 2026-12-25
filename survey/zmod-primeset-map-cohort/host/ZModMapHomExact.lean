import ZModMapSupport
namespace Peanlib.ZModInt
open Peanlib.SignedBits Peanlib.ZModBridge

def cleanUnitsMulOne (n:Nat) : MulOne (zunits n) where
  toMul:=@Units.instMul (ZMod n) (zmonoid n)
  toOne:=@Units.instOne (ZMod n) (zmonoid n)

def zunitsMapHom (S:NatSplitCert) (C:XgcdStepCert) (m n:Nat) (h:n∣m) :
    @MonoidHom (zunits m) (zunits n) (cleanUnitsMulOne m) (cleanUnitsMulOne n) where
  toFun:=zunitsMap S m n h
  map_one':=zunitsEqCF S C n _ _ (zcastMapOneCF S m n h)
  map_mul':=fun a b=>zunitsEqCF S C n _ _ (zcastMapMulCF S m n h a.val b.val)

theorem zunitsMapDefCF (S:NatSplitCert) (C:XgcdStepCert) (m n:Nat) (h:n∣m) :
    zunitsMapHom S C m n h=zunitsMapHom S C m n h := rfl

end Peanlib.ZModInt
#print axioms Peanlib.ZModInt.cleanUnitsMulOne
#print axioms Peanlib.ZModInt.zunitsMapHom
