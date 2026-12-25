import BitVecSupport
import Lean.Elab.Command
namespace Peanlib.SignedBits

abbrev WFin (w:Nat) := Fin (Nat.pow 2 w)
def cleanFinLit (w n:Nat) : WFin w := ⟨n%Nat.pow 2 w,Nat.mod_lt _ (pow2PosCF w)⟩
def cleanFinAdd (w:Nat) (a b:WFin w) : WFin w := cleanFinLit w (a.val+b.val)
def cleanFinMul (w:Nat) (a b:WFin w) : WFin w := cleanFinLit w (a.val*b.val)
def cleanFinNeg (w:Nat) (a:WFin w) : WFin w := cleanFinLit w (Nat.pow 2 w-a.val)
def cleanFinNSMul (w:Nat) : Nat→WFin w→WFin w
| 0,_ => cleanFinLit w 0
| n+1,a => cleanFinAdd w (cleanFinNSMul w n a) a
def cleanFinZSMul (w:Nat) : Int→WFin w→WFin w
| .ofNat n,a => cleanFinNSMul w n a
| .negSucc n,a => cleanFinNeg w (cleanFinNSMul w (n+1) a)
def cleanFinPow (w:Nat) : Nat→WFin w→WFin w
| 0,_ => cleanFinLit w 1
| n+1,a => cleanFinMul w (cleanFinPow w n a) a

def cleanBVNSMul (w n:Nat) (a:BitVec w) : BitVec w := BitVec.ofFin (cleanFinMul w (cleanFinLit w n) a.toFin)
def cleanBVZSMul (w:Nat) (z:Int) (a:BitVec w) : BitVec w := BitVec.ofFin (cleanFinMul w (cleanBitVecCast w z).toFin a.toFin)
def cleanBVPow (w:Nat) (a:BitVec w) (n:Nat) : BitVec w :=
  match n with
  | 0 => BitVec.ofFin (cleanFinLit w 1)
  | n+1 => BitVec.ofFin (cleanFinMul w (cleanBVPow w a n).toFin a.toFin)

def nsmulType : Prop := ∀ (w n:Nat) (x:BitVec w), (cleanBVNSMul w n x).toFin=cleanFinNSMul w n x.toFin
def zsmulType : Prop := ∀ (w:Nat) (z:Int) (x:BitVec w), (cleanBVZSMul w z x).toFin=cleanFinZSMul w z x.toFin
def powType : Prop := ∀ (w:Nat) (x:BitVec w) (n:Nat), (cleanBVPow w x n).toFin=cleanFinPow w n x.toFin

open Peanlib.Compare
def ModBalanceCert:Prop := ∀ m a b q r:Nat, a=m*q+r →
  ¬(((r+b)+m*q=(a+b)+m*0) → ((r*b)+m*(q*b)=(a*b)+m*0) → False)
def NegBalanceCert:Prop := ∀ m a b q r s t u v:Nat, a=m*q+r → a*b=m*s+t →
  r+u=m → t+v=m → u*b+m*(s+1)=v+m*(b+q*b)

theorem modAddReducedCF (H:ModBalanceCert) (m a b:Nat) (hm:0<m) :
    (a%m+b)%m=(a+b)%m := by
  have E := (splitNat hm a).symm
  have h : (a%m+b)+m*(a/m)=(a+b)+m*0 := Decidable.byContradiction (fun no=>H m a b (a/m) (a%m) E (fun e _=>no e))
  exact readBalanced h

theorem modMulReducedCF (H:ModBalanceCert) (m a b:Nat) (hm:0<m) :
    ((a%m)*b)%m=(a*b)%m := by
  have E := (splitNat hm a).symm
  have h : (a%m*b)+m*((a/m)*b)=(a*b)+m*0 := Decidable.byContradiction (fun no=>H m a b (a/m) (a%m) E (fun _ e=>no e))
  exact readBalanced h

theorem modNegMulCF (H:NegBalanceCert) (m a b:Nat) (hm:0<m) :
    ((m-a%m)*b)%m=(m-(a*b)%m)%m := by
  let r:=a%m;let t:=(a*b)%m
  have R:r+(m-r)=m:=addSub (Nat.le_of_lt (Nat.mod_lt a hm))
  have T:t+(m-t)=m:=addSub (Nat.le_of_lt (Nat.mod_lt (a*b) hm))
  exact readBalanced (H m a b (a/m) r ((a*b)/m) t (m-r) (m-t)
    (splitNat hm a).symm (splitNat hm (a*b)).symm R T)

theorem finNSMulValCF (H:ModBalanceCert) (w n:Nat) (a:WFin w) :
    (cleanFinNSMul w n a).val=(n*a.val)%Nat.pow 2 w := by
  induction n with
  | zero =>
    change 0%Nat.pow 2 w=(0*a.val)%Nat.pow 2 w
    rw [Nat.zero_mul]
  | succ n ih =>
    change ((cleanFinNSMul w n a).val+a.val)%Nat.pow 2 w=(n.succ*a.val)%Nat.pow 2 w
    rw [ih,modAddReducedCF H _ _ _ (pow2PosCF w),Nat.succ_mul]

theorem bvNSMulCF (H:ModBalanceCert) (w n:Nat) (x:BitVec w) :
    (cleanBVNSMul w n x).toFin=cleanFinNSMul w n x.toFin := by
  apply finEqCF
  change (n%Nat.pow 2 w*x.toFin.val)%Nat.pow 2 w=(cleanFinNSMul w n x.toFin).val
  rw [finNSMulValCF H]
  exact modMulReducedCF H _ _ _ (pow2PosCF w)

theorem bvZSMulCF (H:ModBalanceCert) (K:NegBalanceCert) (S:NatSplitCert) (w:Nat) (z:Int) (x:BitVec w) :
    (cleanBVZSMul w z x).toFin=cleanFinZSMul w z x.toFin := by
  apply finEqCF
  let m:=Nat.pow 2 w
  cases z with
  | ofNat a =>
    change (a%m*x.toFin.val)%m=(cleanFinNSMul w a x.toFin).val
    rw [finNSMulValCF H]
    exact modMulReducedCF H _ _ _ (pow2PosCF w)
  | negSucc a =>
    change ((cleanBitVecCast w (Int.negSucc a)).toFin.val*x.toFin.val)%m=
      (m-(cleanFinNSMul w (a+1) x.toFin).val)%m
    rw [finBvCastCF S,finNSMulValCF H]
    unfold cleanFinCast
    have hn:¬0≤Int.negSucc a:=fun h=>by cases h
    rw [if_neg hn]
    change (((m-(a+1)%m)%m)*x.toFin.val)%m=(m-((a+1)*x.toFin.val)%m)%m
    exact (modMulReducedCF H _ _ _ (pow2PosCF w)).trans (modNegMulCF K _ _ _ (pow2PosCF w))

theorem finPowValCF (H:ModBalanceCert) (w n:Nat) (a:WFin w) :
    (cleanFinPow w n a).val=Nat.pow a.val n % Nat.pow 2 w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((cleanFinPow w n a).val*a.val)%Nat.pow 2 w=(Nat.pow a.val n*a.val)%Nat.pow 2 w
    rw [ih]
    exact modMulReducedCF H _ _ _ (pow2PosCF w)

theorem bvPowValCF (H:ModBalanceCert) (w:Nat) (a:BitVec w) (n:Nat) :
    (cleanBVPow w a n).toFin.val=Nat.pow a.toFin.val n % Nat.pow 2 w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((cleanBVPow w a n).toFin.val*a.toFin.val)%Nat.pow 2 w=(Nat.pow a.toFin.val n*a.toFin.val)%Nat.pow 2 w
    rw [ih]
    exact modMulReducedCF H _ _ _ (pow2PosCF w)

theorem bvPowCF (H:ModBalanceCert) (w:Nat) (a:BitVec w) (n:Nat) :
    (cleanBVPow w a n).toFin=cleanFinPow w n a.toFin :=
  finEqCF _ _ ((bvPowValCF H w a n).trans (finPowValCF H w n a.toFin).symm)
end Peanlib.SignedBits
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (n,c) in [(`BitVec.toFin_nsmul,`Peanlib.SignedBits.nsmulType),(`BitVec.toFin_zsmul,`Peanlib.SignedBits.zsmulType),(`BitVec.toFin_pow,`Peanlib.SignedBits.powType)] do
    let some (.thmInfo source) := env.find? n | throwError "source nonexistent"
    let some (.defnInfo clean) := env.find? c | throwError "clean nonexistent"
    let .ok e:=Kernel.isDefEq env {} source.type clean.value | throwError "kernel error {n}"
    logInfo m!"whole source type kernel-defeq {n}: {e}"
#print axioms Peanlib.SignedBits.cleanFinLit
#print axioms Peanlib.SignedBits.cleanFinAdd
#print axioms Peanlib.SignedBits.cleanFinMul
#print axioms Peanlib.SignedBits.cleanFinNeg
#print axioms Peanlib.SignedBits.cleanFinNSMul
#print axioms Peanlib.SignedBits.cleanFinZSMul
#print axioms Peanlib.SignedBits.cleanFinPow
#print axioms Peanlib.SignedBits.cleanBVNSMul
#print axioms Peanlib.SignedBits.cleanBVZSMul
#print axioms Peanlib.SignedBits.cleanBVPow

#print axioms Peanlib.SignedBits.modAddReducedCF
#print axioms Peanlib.SignedBits.modMulReducedCF
#print axioms Peanlib.SignedBits.modNegMulCF
#print axioms Peanlib.SignedBits.finNSMulValCF
#print axioms Peanlib.SignedBits.bvNSMulCF
#print axioms Peanlib.SignedBits.bvZSMulCF
#print axioms Peanlib.SignedBits.finPowValCF
#print axioms Peanlib.SignedBits.bvPowValCF
#print axioms Peanlib.SignedBits.bvPowCF
