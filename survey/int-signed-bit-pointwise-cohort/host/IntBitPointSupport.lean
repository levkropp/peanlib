import IntBitSupport
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
namespace Peanlib.SignedBits
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.SignedDiv

theorem ntestZeroAllCF (k:Nat) : ntest 0 k=false := by
  have E:(0:Nat) >>> k=0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change ((0:Nat) >>> k)/2=0
      rw [ih]
  unfold ntest
  rw [E];rfl

theorem ntestShiftSuccCF (a k:Nat) : ntest a k.succ=ntest (a/2) k := by
  unfold ntest
  rw [nshiftHalfCF]

abbrev BitGo (f:Bool→Bool→Bool) (fuel a b:Nat)
    (h:bitPairMeasure ⟨a,b⟩<fuel) : Nat :=
  WellFounded.Nat.fix.go bitPairMeasure (cleanBitwiseStep f) fuel ⟨a,b⟩ h

theorem goZeroLeftCF (f:Bool→Bool→Bool) (fuel b:Nat) (h:bitPairMeasure ⟨0,b⟩<fuel) :
    BitGo f fuel 0 b h=if f false true=true then b else 0 := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel => rfl

theorem goZeroRightCF (f:Bool→Bool→Bool) (fuel a:Nat) (h:bitPairMeasure ⟨a.succ,0⟩<fuel) :
    BitGo f fuel a.succ 0 h=if f true false=true then a.succ else 0 := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel => rfl

theorem goBitStepCF (f:Bool→Bool→Bool) (fuel a b:Nat) (h:bitPairMeasure ⟨a.succ,b.succ⟩<fuel.succ) :
    BitGo f fuel.succ a.succ b.succ h =
      Nat.bit (f (ntest a.succ 0) (ntest b.succ 0))
       (BitGo f fuel (a.succ/2) (b.succ/2)
          (Nat.lt_of_lt_of_le (digitDecrease (Nat.le_refl 2) (Nat.succ_pos a)) (Nat.le_of_lt_succ h))) := by
  let r:=BitGo f fuel (a.succ/2) (b.succ/2)
          (Nat.lt_of_lt_of_le (digitDecrease (Nat.le_refl 2) (Nat.succ_pos a)) (Nat.le_of_lt_succ h))
  change (if f (decide (a.succ%2=1)) (decide (b.succ%2=1))=true then r+r+1 else r+r)=_
  rw [ntestZeroCF,ntestZeroCF]
  rw [Nat.bit_val]
  have two : 2*r=r+r := (Nat.succ_mul 1 r).trans (congrArg (fun z=>z+r) (Nat.one_mul r))
  rw [two]
  cases f (decide (a.succ%2=1)) (decide (b.succ%2=1))
  · exact (Nat.add_zero _).symm
  · rfl

theorem zeroLeftPointCF (f:Bool→Bool→Bool) (ff:f false false=false) (k b:Nat) :
    ntest (if f false true=true then b else 0) k=f (ntest 0 k) (ntest b k) := by
  rw [ntestZeroAllCF]
  cases hf:f false true with
  | false =>
    change ntest 0 k=f false (ntest b k)
    rw [ntestZeroAllCF]
    cases hb:ntest b k
    · exact ff.symm
    · exact hf.symm
  | true =>
    change ntest b k=f false (ntest b k)
    cases hb:ntest b k
    · exact ff.symm
    · exact hf.symm

theorem zeroRightPointCF (f:Bool→Bool→Bool) (ff:f false false=false) (k a:Nat) :
    ntest (if f true false=true then a else 0) k=f (ntest a k) (ntest 0 k) := by
  rw [ntestZeroAllCF]
  cases hf:f true false with
  | false =>
    change ntest 0 k=f (ntest a k) false
    rw [ntestZeroAllCF]
    cases ha:ntest a k
    · exact ff.symm
    · exact hf.symm
  | true =>
    change ntest a k=f (ntest a k) false
    cases ha:ntest a k
    · exact ff.symm
    · exact hf.symm

theorem goPointwiseCF (H:NatSplitCert) (f:Bool→Bool→Bool) (ff:f false false=false)
    (k fuel a b:Nat) (h:bitPairMeasure ⟨a,b⟩<fuel) :
    ntest (BitGo f fuel a b h) k=f (ntest a k) (ntest b k) := by
  induction k generalizing fuel a b with
  | zero =>
    cases a with
    | zero => rw [goZeroLeftCF]; exact zeroLeftPointCF f ff 0 b
    | succ a =>
      cases b with
      | zero => rw [goZeroRightCF];exact zeroRightPointCF f ff 0 a.succ
      | succ b =>
        cases fuel with
        | zero => exact False.elim (Nat.not_lt_zero _ h)
        | succ fuel =>
          rw [goBitStepCF]
          exact ntestBitZeroCF H _ _
  | succ k ih =>
    cases a with
    | zero => rw [goZeroLeftCF];exact zeroLeftPointCF f ff k.succ b
    | succ a =>
      cases b with
      | zero => rw [goZeroRightCF];exact zeroRightPointCF f ff k.succ a.succ
      | succ b =>
        cases fuel with
        | zero => exact False.elim (Nat.not_lt_zero _ h)
        | succ fuel =>
          rw [goBitStepCF,ntestBitSuccCF H,ih,ntestShiftSuccCF,ntestShiftSuccCF]

theorem natPointwiseCF (H:NatSplitCert) (f:Bool→Bool→Bool) (ff:f false false=false)
    (a b k:Nat) : ntest (cleanNatBitwise f a b) k=f (ntest a k) (ntest b k) := by
  unfold cleanNatBitwise WellFounded.Nat.fix
  exact goPointwiseCF H f ff k _ a b _

def cleanSignedNatBitwise (f:Bool→Bool→Bool) (a b:Nat):Int :=
  cond (f false false) (Int.negSucc (cleanNatBitwise (fun x y=> !(f x y)) a b)) (Int.ofNat (cleanNatBitwise f a b))
def cleanIBitwise (f:Bool→Bool→Bool) : Int→Int→Int
| .ofNat a,.ofNat b => cleanSignedNatBitwise f a b
| .ofNat a,.negSucc b => cleanSignedNatBitwise (fun x y=>f x (!y)) a b
| .negSucc a,.ofNat b => cleanSignedNatBitwise (fun x y=>f (!x) y) a b
| .negSucc a,.negSucc b => cleanSignedNatBitwise (fun x y=>f (!x) (!y)) a b

theorem signedNatPointCF (H:NatSplitCert) (f:Bool→Bool→Bool) (a b k:Nat) :
    itest (cleanSignedNatBitwise f a b) k=f (ntest a k) (ntest b k) := by
  unfold cleanSignedNatBitwise
  cases h:f false false with
  | false => exact natPointwiseCF H f h a b k
  | true =>
    change Bool.not (ntest (cleanNatBitwise (fun x y=> !(f x y)) a b) k)=_
    have ff:(fun x y=> !(f x y)) false false=false := by change Bool.not (f false false)=false;rw [h];rfl
    rw [natPointwiseCF H _ ff]
    cases f (ntest a k) (ntest b k) <;> rfl

theorem signedPointwiseCF (H:NatSplitCert) (f:Bool→Bool→Bool) (a b:Int) (k:Nat) :
    itest (cleanIBitwise f a b) k=f (itest a k) (itest b k) := by
  cases a with
  | ofNat a => cases b with
    | ofNat b => exact signedNatPointCF H f a b k
    | negSucc b => exact signedNatPointCF H (fun x y=>f x (!y)) a b k
  | negSucc a => cases b with
    | ofNat b => exact signedNatPointCF H (fun x y=>f (!x) y) a b k
    | negSucc b => exact signedNatPointCF H (fun x y=>f (!x) (!y)) a b k

def cleanOr (a b:Nat) : Nat := cleanNatBitwise or a b
def cleanDiff (a b:Nat) : Nat := cleanNatBitwise (fun x y=>x && !y) a b
def cleanXor (a b:Nat) : Nat := cleanNatBitwise xor a b

def cleanILor : Int→Int→Int
| .ofNat a,.ofNat b => .ofNat (cleanOr a b)
| .ofNat a,.negSucc b => .negSucc (cleanDiff b a)
| .negSucc a,.ofNat b => .negSucc (cleanDiff a b)
| .negSucc a,.negSucc b => .negSucc (cleanLand a b)

def cleanILand : Int→Int→Int
| .ofNat a,.ofNat b => .ofNat (cleanLand a b)
| .ofNat a,.negSucc b => .ofNat (cleanDiff a b)
| .negSucc a,.ofNat b => .ofNat (cleanDiff b a)
| .negSucc a,.negSucc b => .negSucc (cleanOr a b)

def cleanILdiff : Int→Int→Int
| .ofNat a,.ofNat b => .ofNat (cleanDiff a b)
| .ofNat a,.negSucc b => .ofNat (cleanLand a b)
| .negSucc a,.ofNat b => .negSucc (cleanOr a b)
| .negSucc a,.negSucc b => .ofNat (cleanDiff b a)

def cleanIXor : Int→Int→Int
| .ofNat a,.ofNat b => .ofNat (cleanXor a b)
| .ofNat a,.negSucc b => .negSucc (cleanXor a b)
| .negSucc a,.ofNat b => .negSucc (cleanXor a b)
| .negSucc a,.negSucc b => .ofNat (cleanXor a b)

theorem signedLorPointCF (H:NatSplitCert) (a b:Int) (k:Nat) : itest (cleanILor a b) k=(itest a k || itest b k) := by
  cases a with
  | ofNat a => cases b with
    | ofNat b =>
      change ntest (cleanNatBitwise or a b) k=(ntest a k || ntest b k)
      rw [natPointwiseCF H or rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl
    | negSucc b =>
      change Bool.not (ntest (cleanNatBitwise (fun x y:Bool=>x && !y) b a) k)=(ntest a k || Bool.not (ntest b k))
      rw [natPointwiseCF H (fun x y:Bool=>x && !y) rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl
  | negSucc a => cases b with
    | ofNat b =>
      change Bool.not (ntest (cleanNatBitwise (fun x y:Bool=>x && !y) a b) k)=(Bool.not (ntest a k) || ntest b k)
      rw [natPointwiseCF H (fun x y:Bool=>x && !y) rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl
    | negSucc b =>
      change Bool.not (ntest (cleanNatBitwise and a b) k)=(Bool.not (ntest a k) || Bool.not (ntest b k))
      rw [natPointwiseCF H and rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl

theorem signedLandPointCF (H:NatSplitCert) (a b:Int) (k:Nat) : itest (cleanILand a b) k=(itest a k && itest b k) := by
  cases a with
  | ofNat a => cases b with
    | ofNat b =>
      change ntest (cleanNatBitwise and a b) k=(ntest a k && ntest b k)
      rw [natPointwiseCF H and rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl
    | negSucc b =>
      change ntest (cleanNatBitwise (fun x y:Bool=>x && !y) a b) k=(ntest a k && Bool.not (ntest b k))
      rw [natPointwiseCF H (fun x y:Bool=>x && !y) rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl
  | negSucc a => cases b with
    | ofNat b =>
      change ntest (cleanNatBitwise (fun x y:Bool=>x && !y) b a) k=(Bool.not (ntest a k) && ntest b k)
      rw [natPointwiseCF H (fun x y:Bool=>x && !y) rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl
    | negSucc b =>
      change Bool.not (ntest (cleanNatBitwise or a b) k)=(Bool.not (ntest a k) && Bool.not (ntest b k))
      rw [natPointwiseCF H or rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl

theorem signedLdiffPointCF (H:NatSplitCert) (a b:Int) (k:Nat) : itest (cleanILdiff a b) k=(itest a k && !(itest b k)) := by
  cases a with
  | ofNat a => cases b with
    | ofNat b =>
      change ntest (cleanNatBitwise (fun x y:Bool=>x && !y) a b) k=(ntest a k && !(ntest b k))
      rw [natPointwiseCF H (fun x y:Bool=>x && !y) rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl
    | negSucc b =>
      change ntest (cleanNatBitwise and a b) k=(ntest a k && !(Bool.not (ntest b k)))
      rw [natPointwiseCF H and rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl
  | negSucc a => cases b with
    | ofNat b =>
      change Bool.not (ntest (cleanNatBitwise or a b) k)=(Bool.not (ntest a k) && !(ntest b k))
      rw [natPointwiseCF H or rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl
    | negSucc b =>
      change ntest (cleanNatBitwise (fun x y:Bool=>x && !y) b a) k=(Bool.not (ntest a k) && !(Bool.not (ntest b k)))
      rw [natPointwiseCF H (fun x y:Bool=>x && !y) rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl

theorem signedXorPointCF (H:NatSplitCert) (a b:Int) (k:Nat) : itest (cleanIXor a b) k=xor (itest a k) (itest b k) := by
  cases a with
  | ofNat a => cases b with
    | ofNat b =>
      change ntest (cleanNatBitwise xor a b) k=xor (ntest a k) (ntest b k)
      rw [natPointwiseCF H xor rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl
    | negSucc b =>
      change Bool.not (ntest (cleanNatBitwise xor a b) k)=xor (ntest a k) (Bool.not (ntest b k))
      rw [natPointwiseCF H xor rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl
  | negSucc a => cases b with
    | ofNat b =>
      change Bool.not (ntest (cleanNatBitwise xor a b) k)=xor (Bool.not (ntest a k)) (ntest b k)
      rw [natPointwiseCF H xor rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl
    | negSucc b =>
      change ntest (cleanNatBitwise xor a b) k=xor (Bool.not (ntest a k)) (Bool.not (ntest b k))
      rw [natPointwiseCF H xor rfl] <;> cases ntest a k <;> cases ntest b k <;> rfl
end Peanlib.SignedBits
#print axioms Peanlib.SignedBits.ntestZeroAllCF
#print axioms Peanlib.SignedBits.ntestShiftSuccCF
#print axioms Peanlib.SignedBits.goZeroLeftCF
#print axioms Peanlib.SignedBits.goZeroRightCF
#print axioms Peanlib.SignedBits.goBitStepCF
#print axioms Peanlib.SignedBits.zeroLeftPointCF
#print axioms Peanlib.SignedBits.zeroRightPointCF
#print axioms Peanlib.SignedBits.goPointwiseCF
#print axioms Peanlib.SignedBits.natPointwiseCF

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (a,b) in [(`Int.natBitwise,`Peanlib.SignedBits.cleanSignedNatBitwise),(`Int.bitwise,`Peanlib.SignedBits.cleanIBitwise),(`Int.lor,`Peanlib.SignedBits.cleanILor),(`Int.land,`Peanlib.SignedBits.cleanILand),(`Int.ldiff,`Peanlib.SignedBits.cleanILdiff),(`Int.xor,`Peanlib.SignedBits.cleanIXor)] do
    let .ok true := Kernel.isDefEq env {} (mkConst a) (mkConst b) | throwError "clean signed bitwise mismatch: {a}"
    logInfo m!"gateway kernel defeq: {a}"

#print axioms Peanlib.SignedBits.cleanSignedNatBitwise
#print axioms Peanlib.SignedBits.cleanIBitwise
#print axioms Peanlib.SignedBits.signedNatPointCF
#print axioms Peanlib.SignedBits.signedPointwiseCF
#print axioms Peanlib.SignedBits.cleanILor
#print axioms Peanlib.SignedBits.cleanILand
#print axioms Peanlib.SignedBits.cleanILdiff
#print axioms Peanlib.SignedBits.cleanIXor

#print axioms Peanlib.SignedBits.signedLorPointCF

#print axioms Peanlib.SignedBits.signedLandPointCF

#print axioms Peanlib.SignedBits.signedLdiffPointCF

#print axioms Peanlib.SignedBits.signedXorPointCF
