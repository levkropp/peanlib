import RawFrac
import CloudAddArithmetic
import CloudProductArithmetic
import CloudCrossArithmetic
namespace Peanlib.CleanRatAdd
open Peanlib.CloudRawFrac Peanlib.RatCoreBridge Peanlib.RatProductBridge Peanlib.RatAdditionBridge Peanlib.RatSignedNormalizeBridge
set_option warn.classDefReducibility false
set_option linter.unusedSimpArgs false
abbrev ac : AddCert := CloudAddReplay.arithmetic.1
abbrev pc : ProductCert := CloudProductReplay.arithmetic
abbrev CrossEqCert := ∀ n d m e g h a b c f : Nat,
  0<g → 0<h → g*a=n → g*b=d → h*c=m → h*f=e →
  coprimeR a b → coprimeR c f → 0<b → 0<f → (n*e=m*d ↔ a=c ∧ b=f)
abbrev cc : CrossEqCert := CloudCrossReplay.arithmetic
theorem ratEqCross (a b:Rat) (h:EqF (ofRat a) (ofRat b)) : a=b := by
 have h0 : a.num.natAbs*b.den=b.num.natAbs*a.den :=
  (absMul a.num (Int.ofNat b.den)).symm.trans ((congrArg Int.natAbs h).trans (absMul b.num (Int.ofNat a.den)))
 have e := (cc a.num.natAbs a.den b.num.natAbs b.den 1 1 a.num.natAbs a.den b.num.natAbs b.den
    (Nat.succ_pos 0) (Nat.succ_pos 0) (Nat.one_mul _) (Nat.one_mul _) (Nat.one_mul _) (Nat.one_mul _)
    (reducedRealize _ _ a.reduced) (reducedRealize _ _ b.reduced) (denPos a) (denPos b)).mp h0
 have he : Int.mul a.num (Int.ofNat a.den)=Int.mul b.num (Int.ofNat a.den) :=
  (congrArg (fun n : Nat => Int.mul a.num (Int.ofNat n)) e.2).trans h
 exact ratFields (intCancelPos _ _ _ (denPos a) he) e.2
theorem ofRatInt (z:Int) : ofRat (rint z)=ofInt z := rfl
theorem ofRatNat (n:Nat) : ofRat (rnat n)=ofInt (Int.ofNat n) := rfl
theorem addComm (a b:Rat) : radd ac a b=radd ac b a := by
 apply ratEqCross
 have h := addRatRaw ac a b
 rw [addFComm] at h
 exact FTrans h (FSymm (addRatRaw ac b a))
theorem addAssoc (a b c:Rat) : radd ac (radd ac a b) c=radd ac a (radd ac b c) := by
 apply ratEqCross
 have h1 := FTrans (addRatRaw ac (radd ac a b) c) (addFCongLeft (ofRat c) (addRatRaw ac a b))
 rw [addFAssoc] at h1
 exact FTrans h1 (FSymm (FTrans (addRatRaw ac a (radd ac b c)) (addFCongRight (ofRat a) (addRatRaw ac b c))))
theorem zeroAdd (a:Rat) : radd ac rzero a=a := by
 apply ratEqCross
 have h:=addRatRaw ac rzero a
 change EqF (ofRat (radd ac rzero a)) (addF (ofInt 0) (ofRat a)) at h
 rw [addFZero] at h
 exact h
theorem addZero (a:Rat) : radd ac a rzero=a := (addComm _ _).trans (zeroAdd a)
theorem mulZero (a:Rat) : rmul pc rzero a=rzero := by
 apply ratEqCross
 exact FTrans (mulRatRaw pc rzero a) (mulFZero (ofRat a))
theorem mulOne (a:Rat) : rmul pc rone a=a := by
 apply ratEqCross
 have h:=mulRatRaw pc rone a
 change EqF (ofRat (rmul pc rone a)) (mulF (ofInt 1) (ofRat a)) at h
 rw [mulFOne] at h
 exact h
theorem rawMulSucc (n:Nat) (a:Frac) : EqF (mulF (ofInt (Int.ofNat (n+1))) a) (addF (mulF (ofInt (Int.ofNat n)) a) a) := by
 change Int.mul (Int.mul (Int.ofNat (n+1)) a.num) (Int.mul (Int.ofNat (1*a.den)) (Int.ofNat a.den)) =
     Int.mul (Int.add (Int.mul (Int.mul (Int.ofNat n) a.num) (Int.ofNat a.den)) (Int.mul a.num (Int.ofNat (1*a.den)))) (Int.ofNat (1*a.den))
 rw [Nat.one_mul]
 change Int.mul (Int.mul (Int.add (Int.ofNat n) 1) a.num) (Int.mul (Int.ofNat a.den) (Int.ofNat a.den)) =
   Int.mul (Int.add (Int.mul (Int.mul (Int.ofNat n) a.num) (Int.ofNat a.den)) (Int.mul a.num (Int.ofNat a.den))) (Int.ofNat a.den)
 conv_lhs=>simp only [rAddMul,rMulAdd,intMulAssoc,intMulComm,rMulLeftComm,Int.one_mul,intMulOne,rAddAssoc,rAddComm,rAddLeftComm]
 conv_rhs=>simp only [rAddMul,rMulAdd,intMulAssoc,intMulComm,rMulLeftComm,Int.one_mul,intMulOne,rAddAssoc,rAddComm,rAddLeftComm]
theorem nsmulSucc (n:Nat) (a:Rat) : rmul pc (rnat (n+1)) a=radd ac (rmul pc (rnat n) a) a := by
 apply ratEqCross
 have h1:=FTrans (mulRatRaw pc (rnat (n+1)) a) (rawMulSucc n (ofRat a))
 have h2:=FTrans (addRatRaw ac (rmul pc (rnat n) a) a) (addFCongLeft (ofRat a) (mulRatRaw pc (rnat n) a))
 exact FTrans h1 (FSymm h2)
def addCommMonoid : AddCommMonoid Rat where
 add := radd ac
 zero := rzero
 add_comm := addComm
 add_assoc := addAssoc
 zero_add := zeroAdd
 add_zero := addZero
 nsmul n a := rmul pc (rnat n) a
 nsmul_zero := mulZero
 nsmul_succ := nsmulSucc
theorem rnatSucc (n:Nat) : rnat (n+1)=radd ac (rnat n) rone := by
 apply ratEqCross
 have h:=addRatRaw ac (rnat n) rone
 have he:addF (ofInt (Int.ofNat n)) (ofInt 1)=ofInt (Int.ofNat (n+1)) := by
  apply fields
  · change Int.add (Int.mul (Int.ofNat n) 1) (Int.mul 1 1)=Int.ofNat (n+1)
    rw [intMulOne,intMulOne]
    rfl
  · rfl
 change EqF (ofRat (radd ac (rnat n) rone)) (addF (ofInt (Int.ofNat n)) (ofInt 1)) at h
 rw [he] at h
 exact FSymm h
def addWithOne : AddMonoidWithOne Rat where
 __ := addCommMonoid.toAddMonoid
 one := rone
 natCast := rnat
 natCast_zero := rfl
 natCast_succ := rnatSucc
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 let .ok true:=Kernel.isDefEq env {} (mkConst `Peanlib.CleanRatAdd.addCommMonoid) (mkConst `Rat.addCommMonoid) | throwError "actual Rat additive commutative monoid mismatch"
 IO.println "actual Rat additive commutative monoid kernel defeq"
#print axioms ratEqCross
#print axioms addComm
#print axioms addAssoc
#print axioms zeroAdd
#print axioms mulZero
#print axioms rawMulSucc
#print axioms nsmulSucc
#print axioms addCommMonoid
#print axioms rnatSucc
#print axioms addWithOne
end Peanlib.CleanRatAdd
