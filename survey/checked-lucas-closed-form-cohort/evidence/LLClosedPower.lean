import LLClosedHost
import LLClosedAssocReplay
import LLClosedCodesReplay
import ZModUnitSupport
import ZModMinAbsExtSupport
import Lean.Util.CollectAxioms
namespace Peanlib.LLClosedPower
open LLClosedBase.ScopeListSum
open Peanlib.SignedEncoding Peanlib.SignedBits Peanlib.ZModInt Peanlib.ZModBridge
open Peanis.Analysis
set_option maxHeartbeats 32000000
private abbrev S : NatSplitCert := Replay_divext_auto_8023228f2c6e6f69.exportedNegative
def pmul (a b:Nat×Nat) : Nat×Nat :=
 (a.1*b.1+3*(a.2*b.2),a.1*b.2+a.2*b.1)
def linearPower : Nat→Nat×Nat
 | 0 => (1,0)
 | i+1 => pmul (linearPower i) (2,1)
theorem pairEq (a b:Nat×Nat) (h:a.1=b.1) (k:a.2=b.2) : a=b := by cases a; cases b; cases h; cases k; rfl
theorem pAssoc (a b c:Nat×Nat) : pmul (pmul a b) c=pmul a (pmul b c) := by
 apply Decidable.byContradiction; intro bad
 apply LLClosedAssocReplay.exportedNegative a.1 a.2 b.1 b.2 c.1 c.2
 intro h k
 exact bad (pairEq _ _ h k)
theorem pOne (a:Nat×Nat) : pmul a (1,0)=a := by
 apply pairEq
 · change a.1*1+3*(a.2*0)=a.1
   rw [Nat.mul_one,Nat.mul_zero,Nat.mul_zero,Nat.add_zero]
 · change a.1*0+a.2*1=a.2
   rw [Nat.mul_zero,Nat.mul_one,Nat.zero_add]
theorem linearAdd (i j:Nat) : linearPower (i+j)=pmul (linearPower i) (linearPower j) := by
 induction j with
 | zero=>exact (pOne _).symm
 | succ j ih=>change pmul (linearPower (i+j)) (2,1)=pmul (linearPower i) (pmul (linearPower j) (2,1));rw [ih,pAssoc]
theorem dyadic (i:Nat) : linearPower (Nat.pow 2 i)=Peanlib.LLClosedHost.pairNat i := by
 induction i with
 | zero=>rfl
 | succ i ih=>
   change linearPower (Nat.pow 2 i*2)=_
   rw [Nat.mul_succ,Nat.mul_one,linearAdd,ih]
   apply pairEq
   · rfl
   · change (Peanlib.LLClosedHost.pairNat i).1*(Peanlib.LLClosedHost.pairNat i).2+(Peanlib.LLClosedHost.pairNat i).2*(Peanlib.LLClosedHost.pairNat i).1=2*((Peanlib.LLClosedHost.pairNat i).1*(Peanlib.LLClosedHost.pairNat i).2)
     rw [Nat.mul_comm (Peanlib.LLClosedHost.pairNat i).2, Nat.two_mul]
def pcode (a:Nat) : Code := ⟨a,0⟩
def scode (neg:Bool) (a:Nat) : Code := if neg then ⟨0,a⟩ else pcode a
theorem pcodeValue (a:Nat) : decode (pcode a)=Int.ofNat a := Difference.pos a
theorem scodeZero (neg:Bool) : decode (scode neg 0)=0 := by cases neg <;> rfl
theorem scodeOne (neg:Bool) : decode (scode neg 1) = if neg then (-1:Int) else 1 := by cases neg <;> rfl
def lift (q:Nat) (neg:Bool) (a:Nat×Nat) : LucasLehmer.X q :=
 (zint q (decode (pcode a.1)),zint q (decode (scode neg a.2)))
theorem castN (q a:Nat) : zint q (Int.ofNat a)=llZCast q a := signedCastNatCF q a
theorem castZero (q:Nat) : zint q 0=llZZero q := zintZeroCF q
abbrev RR (neg:Bool) (a b c d:Nat) := Eqv (rawAdd (rawMul (pcode a) (pcode c)) (rawMul (rawMul (pcode 3) (scode neg b)) (scode neg d))) (pcode (a*c+3*(b*d)))
abbrev II (neg:Bool) (a b c d:Nat) := Eqv (rawAdd (rawMul (pcode a) (scode neg d)) (rawMul (scode neg b) (pcode c))) (scode neg (a*d+b*c))
abbrev SS (a:Nat) := Eqv (pcode (2*a)) (rawAdd (pcode a) (pcode a))
abbrev CC (b:Nat) := Eqv (pcode 0) (rawAdd (scode false b) (scode true b))
theorem codeReal (neg:Bool) (a b c d:Nat) : RR neg a b c d := by
 cases neg
 · let : Decidable (RR false a b c d) := Nat.decEq _ _
   apply Decidable.byContradiction; intro bad
   exact LLClosedCodesReplay.exportedNegative a b c d (fun h _=>bad h)
 · let : Decidable (RR true a b c d) := Nat.decEq _ _
   apply Decidable.byContradiction; intro bad
   exact LLClosedCodesReplay.exportedNegative a b c d (fun _ rest=>rest (fun h _=>bad h))
theorem codeImag (neg:Bool) (a b c d:Nat) : II neg a b c d := by
 cases neg
 · let : Decidable (II false a b c d) := Nat.decEq _ _
   apply Decidable.byContradiction; intro bad
   exact LLClosedCodesReplay.exportedNegative a b c d (fun _ r=>r (fun _ s=>s (fun h _=>bad h)))
 · let : Decidable (II true a b c d) := Nat.decEq _ _
   apply Decidable.byContradiction; intro bad
   exact LLClosedCodesReplay.exportedNegative a b c d (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun h _=>bad h))))
theorem codeSum (a:Nat) : SS a := by
 let : Decidable (SS a) := Nat.decEq _ _
 apply Decidable.byContradiction; intro bad
 exact LLClosedCodesReplay.exportedNegative a 0 0 0 (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ u=>u (fun h _=>bad h)))))
theorem codeCancel (b:Nat) : CC b := by
 let : Decidable (CC b) := Nat.decEq _ _
 apply Decidable.byContradiction; intro bad
 exact LLClosedCodesReplay.exportedNegative 0 b 0 0 (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ u=>u (fun _ h=>bad h)))))
theorem liftMul (q:Nat) (neg:Bool) (a b:Nat×Nat) :
 llXMul q (lift q neg a) (lift q neg b)=lift q neg (pmul a b) := by
 apply llXProdEq
 · change zadd q (zmul q (zint q (decode (pcode a.1))) (zint q (decode (pcode b.1)))) (zmul q (zmul q (llZCast q 3) (zint q (decode (scode neg a.2)))) (zint q (decode (scode neg b.2))))=zint q (decode (pcode (a.1*b.1+3*(a.2*b.2))))
   rw [←castN q 3]
   have three : Int.ofNat 3=decode (pcode 3) := rfl
   rw [three,←zintMulCF S,←zintMulCF S,←zintMulCF S,←zintAddCF S,←rawMul_correct,←rawMul_correct,←rawMul_correct,←rawAdd_correct]
   apply congrArg (zint q)
   apply (eqv_iff _ _).mp
   exact codeReal neg a.1 a.2 b.1 b.2
 · change zadd q (zmul q (zint q (decode (pcode a.1))) (zint q (decode (scode neg b.2)))) (zmul q (zint q (decode (scode neg a.2))) (zint q (decode (pcode b.1))))=zint q (decode (scode neg (a.1*b.2+a.2*b.1)))
   rw [←zintMulCF S,←zintMulCF S,←zintAddCF S,←rawMul_correct,←rawMul_correct,←rawAdd_correct]
   apply congrArg (zint q)
   apply (eqv_iff _ _).mp
   exact codeImag neg a.1 a.2 b.1 b.2
theorem oneCast (q:Nat) : llZOne q=llZCast q 1 := by cases q <;> rfl
def omegaSign (q:Nat) (neg:Bool) : LucasLehmer.X q := (llZCast q 2,if neg then llZNeg q (llZOne q) else llZOne q)
theorem omegaLift (q:Nat) (neg:Bool) : omegaSign q neg=lift q neg (2,1) := by
 apply llXProdEq
 · change llZCast q 2=zint q (decode (pcode 2)); rw [pcodeValue,castN]
 · cases neg
   · change llZOne q=zint q (decode (scode false 1));rw [scodeOne]; exact (oneCast q).trans (castN q 1).symm
   · change llZNeg q (llZOne q)=zint q (decode (scode true 1));rw [scodeOne]; change llZNeg q (llZOne q)=zint q (Int.neg (Int.ofNat 1)); exact (congrArg (llZNeg q) ((oneCast q).trans (castN q 1).symm)).trans (zintNegCF S q (Int.ofNat 1)).symm
def power (q:Nat) (neg:Bool) (i:Nat) : LucasLehmer.X q :=
 @npowRec (LucasLehmer.X q) ⟨llXOne q⟩ ⟨llXMul q⟩ i (omegaSign q neg)
theorem powerLift (q:Nat) (neg:Bool) (i:Nat) : power q neg i=lift q neg (linearPower i) := by
 induction i with
 | zero=>
   apply llXProdEq
   · change llZOne q=zint q (decode (pcode 1))
     rw [pcodeValue,castN]
     exact oneCast q
   · change llZZero q=zint q (decode (scode neg 0))
     rw [scodeZero,zintZeroCF]
     rfl
 | succ i ih=>change llXMul q (power q neg i) (omegaSign q neg)=_;rw [ih,omegaLift];exact liftMul q neg _ _
theorem powerDyadic (q i:Nat) (neg:Bool) : power q neg (Nat.pow 2 i)=lift q neg (Peanlib.LLClosedHost.pairNat i) := (powerLift q neg _).trans (congrArg (lift q neg) (dyadic i))
theorem finalNormalized (q i:Nat) : llXIntCast q (cleanLLPlain i)=llXAdd q (power q false (Nat.pow 2 i)) (power q true (Nat.pow 2 i)) := by
 rw [powerDyadic,powerDyadic,llPlainIntEq,Peanlib.LLClosedHost.naturalClosedFull]
 apply llXProdEq
 · change zint q (Int.ofNat (2*(Peanlib.LLClosedHost.pairNat i).1))=zadd q (zint q (decode (pcode (Peanlib.LLClosedHost.pairNat i).1))) (zint q (decode (pcode (Peanlib.LLClosedHost.pairNat i).1)))
   rw [←zintAddCF S,←rawAdd_correct]
   apply congrArg (zint q)
   rw [←pcodeValue]
   apply (eqv_iff _ _).mp
   exact codeSum _
 · change llZZero q=zadd q (zint q (decode (scode false (Peanlib.LLClosedHost.pairNat i).2))) (zint q (decode (scode true (Peanlib.LLClosedHost.pairNat i).2)))
   rw [←castZero q,←zintAddCF S,←rawAdd_correct]
   apply congrArg (zint q)
   change decode (pcode 0)=_
   apply (eqv_iff _ _).mp
   exact codeCancel _
#print axioms pAssoc
#print axioms pOne
#print axioms dyadic
#print axioms liftMul
#print axioms powerLift
#print axioms finalNormalized
end Peanlib.LLClosedPower
