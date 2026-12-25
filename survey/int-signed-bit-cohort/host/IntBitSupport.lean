import IntDivExtSupport
import Mathlib.Data.Int.Bitwise
import Lean.Elab.Command
open Peanlib.Compare
namespace Peanlib.ScopeListSum

theorem digitDecrease {b n : Nat} (hb : 2 ≤ b) (hn : 0<n) : n/b<n := by
  apply Nat.lt_of_not_ge
  intro h
  have bp : 0<b := Nat.lt_of_lt_of_le (by decide : 0<2) hb
  have split := splitNat bp n
  have qle : n+n ≤ n/b+n/b := Nat.add_le_add h h
  have dle : n/b+n/b ≤ b*(n/b) := by
    have a := Nat.mul_le_mul_right (n/b) hb
    rw [show 2*(n/b)=(n/b)+(n/b) from (Nat.succ_mul 1 _).trans (congrArg (fun x=>x+n/b) (Nat.one_mul _))] at a
    exact a
  have rle : b*(n/b) ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq split)
  have bad := Nat.le_trans (Nat.le_trans qle dle) rle
  exact Nat.not_lt_of_ge bad ((Nat.add_zero n) ▸ Nat.add_lt_add_left hn n)
end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum

abbrev NatPS := PSigma (fun _ : Nat => Nat)

def bitPairMeasure (p : NatPS) : Nat := PSigma.casesOn p (fun n _=>n)

def cleanBitwiseStep (f : Bool→Bool→Bool) (p : NatPS)
    (rec : (q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat) : Nat :=
  PSigma.casesOn (motive := fun p : NatPS => ((q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat)→Nat) p
    (fun n m r =>
      if h : n=0 then
        if _h' : f false true=true then m else 0
      else if _h' : m=0 then
        if _h'' : f true false=true then n else 0
      else
        let n' := n/2
        let m' := m/2
        let b1 := n%2=1
        let b2 := m%2=1
        let val := r ⟨n',m'⟩ (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero h))
        if _h'' : f (decide b1) (decide b2)=true then val+val+1 else val+val) rec

def cleanNatBitwise (f : Bool→Bool→Bool) (n m : Nat) : Nat :=
  WellFounded.Nat.fix bitPairMeasure (cleanBitwiseStep f) ⟨n,m⟩

def cleanLand (n m : Nat) : Nat := cleanNatBitwise and n m

end Peanlib.ScopeListSum

namespace Peanlib.SignedBits
open Peanlib.ScopeListSum Peanlib.SignedDiv Peanlib.SignedEncoding Peanlib.SignedCongr

def ntest (n i:Nat):Bool := cleanLand 1 (n >>> i) != 0
def ibodd (x:Int):Bool := match x with
| .ofNat n => ntest n 0
| .negSucc n => !(ntest n 0)
def itest (x:Int) (i:Nat):Bool := match x with
| .ofNat n => ntest n i
| .negSucc n => !(ntest n i)

theorem cleanLandGoOneCF (a fuel:Nat) (h:bitPairMeasure ⟨1,a⟩<fuel) :
    WellFounded.Nat.fix.go bitPairMeasure (cleanBitwiseStep and) fuel ⟨1,a⟩ h =
    if a%2=1 then 1 else 0 := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel =>
    cases fuel with
    | zero => exact False.elim (Nat.lt_irrefl 1 h)
    | succ fuel =>
      cases a with
      | zero => rfl
      | succ a =>
        change (if decide ((a+1)%2=1)=true then 1 else 0)=if (a+1)%2=1 then 1 else 0
        by_cases e : (a+1)%2=1
        · rw [if_pos e,decide_eq_true e];rfl
        · rw [if_neg e,decide_eq_false e];rfl

theorem cleanLandOneCF (a:Nat) : cleanLand 1 a=if a%2=1 then 1 else 0 := by
  unfold cleanLand cleanNatBitwise WellFounded.Nat.fix
  exact cleanLandGoOneCF a _ _

theorem ntestZeroCF (a:Nat) : ntest a 0=decide (a%2=1) := by
  change (cleanLand 1 a != 0)=_
  rw [cleanLandOneCF]
  by_cases h:a%2=1
  · rw [if_pos h,decide_eq_true h];rfl
  · rw [if_neg h,decide_eq_false h];rfl

def NatParityCert : Prop := ∀ r:Nat, (¬∀ w:Nat,r.succ+w=2→False) → r≠0 → r=1

theorem ntestToNatCF (H:NatParityCert) (a:Nat) : (ntest a 0).toNat=a%2 := by
  rw [ntestZeroCF]
  by_cases h:a%2=0
  · have hn:a%2≠1 := fun e=>Nat.noConfusion (h.symm.trans e)
    rw [decide_eq_false hn,h];rfl
  · have e := H (a%2) ((negLeIff _ _).mpr (Nat.mod_lt a (Nat.succ_pos 1))) h
    rw [decide_eq_true e,e];rfl

theorem signedDiv2CF (a:Int) : Int.div2 a=a/2 := by cases a <;> rfl

theorem signedBitPosCF (b:Bool) (a:Nat) : Int.bit b (Int.ofNat a)=Int.ofNat (Nat.bit b a) := by
  rw [Nat.bit_val]
  cases b
  · change Int.ofNat (2*a)=Int.ofNat (2*a+0)
    exact congrArg Int.ofNat (Nat.add_zero _).symm
  · rfl

theorem signedBitNegCF (b:Bool) (a:Nat) : Int.bit b (Int.negSucc a)=Int.negSucc (Nat.bit (!b) a) := by
  rw [Nat.bit_val]
  cases b <;> rfl

def NatSplitCert : Prop := ∀ m a b r s:Nat,
    (¬∀ w:Nat,r.succ+w=m→False) → (¬∀ w:Nat,s.succ+w=m→False) → splitNeg m a b r s

theorem natBitSplitCF (H:NatSplitCert) (b:Bool) (a:Nat) :
    Nat.bit b a / 2=a ∧ Nat.bit b a % 2=b.toNat := by
  let z:=Nat.bit b a
  have E:= (splitNat (Nat.succ_pos 1) z).trans (Nat.bit_val b a)
  have hb:b.toNat<2 := by cases b <;> decide
  exact ((recoverSplit 2 (z/2) a (z%2) b.toNat).mp
    (H 2 (z/2) a (z%2) b.toNat ((negLeIff _ _).mpr (Nat.mod_lt z (Nat.succ_pos 1))) ((negLeIff _ _).mpr hb))).mp E

theorem ntestBitZeroCF (H:NatSplitCert) (b:Bool) (a:Nat) : ntest (Nat.bit b a) 0=b := by
  rw [ntestZeroCF,(natBitSplitCF H b a).2]
  cases b <;> rfl

theorem nshiftHalfCF (x k:Nat) : x >>> k.succ = (x/2) >>> k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (x >>> k.succ)/2=((x/2) >>> k)/2
    exact congrArg (fun u:Nat=>u/2) ih

theorem ntestBitSuccCF (H:NatSplitCert) (b:Bool) (a k:Nat) : ntest (Nat.bit b a) k.succ=ntest a k := by
  unfold ntest
  rw [nshiftHalfCF,(natBitSplitCF H b a).1]

theorem signedBoddRemCF (H:NatParityCert) (a:Int) : Int.ofNat (ibodd a).toNat = a%2 := by
  cases a with
  | ofNat a => exact congrArg Int.ofNat (ntestToNatCF H a)
  | negSucc a =>
    have E:=ntestToNatCF H a
    have F: (Int.negSucc a)%(2:Int) = Int.ofNat (2-(a%2+1)) := negRemAsNat a 2 (Nat.succ_pos 1)
    change Int.ofNat (!(ntest a 0)).toNat=_
    rw [F,←E]
    cases ntest a 0 <;> rfl

theorem intAddCommCF (a b:Int) : a+b=b+a := by
  let A:=encode a
  let B:=encode b
  have x:=add_correct A B (decode_encode a) (decode_encode b)
  have y:=add_correct B A (decode_encode b) (decode_encode a)
  apply x.symm.trans
  refine ((eqv_iff _ _).mp ?_).trans y
  change (A.pos+B.pos)+(B.neg+A.neg)=(A.neg+B.neg)+(B.pos+A.pos)
  rw [Nat.add_comm A.pos B.pos,Nat.add_comm B.neg A.neg,Nat.add_comm (B.pos+A.pos) (A.neg+B.neg)]

theorem digitCondCF (b:Bool) : (cond b (1:Int) 0)=Int.ofNat b.toNat := by cases b <;> rfl

theorem signedBitValCF (b:Bool) (a:Int) : Int.bit b a=2*a+cond b 1 0 := by
  cases b
  · exact (addZeroCF (2*a)).symm
  · rfl

theorem signedBoddBitCF (H:NatSplitCert) (b:Bool) (a:Int) : ibodd (Int.bit b a)=b := by
  cases a with
  | ofNat a =>
    rw [signedBitPosCF]
    exact ntestBitZeroCF H b a
  | negSucc a =>
    rw [signedBitNegCF]
    change Bool.not (ntest (Nat.bit (!b) a) 0)=b
    rw [ntestBitZeroCF H]
    cases b <;> rfl

theorem signedDiv2BitCF (H:NatSplitCert) (b:Bool) (a:Int) : Int.div2 (Int.bit b a)=a := by
  cases a with
  | ofNat a =>
    rw [signedBitPosCF]
    exact congrArg Int.ofNat (natBitSplitCF H b a).1
  | negSucc a =>
    rw [signedBitNegCF]
    exact congrArg Int.negSucc (natBitSplitCF H (!b) a).1

theorem signedTestBitSuccCF (H:NatSplitCert) (b:Bool) (a:Int) (k:Nat) : itest (Int.bit b a) k.succ=itest a k := by
  cases a with
  | ofNat a =>
    rw [signedBitPosCF]
    exact ntestBitSuccCF H b a k
  | negSucc a =>
    rw [signedBitNegCF]
    exact congrArg Bool.not (ntestBitSuccCF H (!b) a k)

theorem signedBoddAddDiv2CF (H:NatParityCert) (a:Int) :
    cond (ibodd a) 1 0 + 2*Int.div2 a=a := by
  rw [digitCondCF,signedBoddRemCF H,signedDiv2CF]
  exact (edivDecompose a 2).symm

theorem boolFromNatCF {a b:Bool} (e:a.toNat=b.toNat) : a=b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (Nat.noConfusion e)
  · exact False.elim (Nat.noConfusion e)
  · rfl

end Peanlib.SignedBits
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (a,b) in [( `Nat.bitwise, `Peanlib.ScopeListSum.cleanNatBitwise),(`Nat.testBit,`Peanlib.SignedBits.ntest),(`Int.bodd,`Peanlib.SignedBits.ibodd),(`Int.testBit,`Peanlib.SignedBits.itest)] do
    let .ok true := Kernel.isDefEq env {} (mkConst a) (mkConst b) | throwError "gateway kernel mismatch: {a} {b}"
    logInfo m!"gateway kernel defeq: {a}"
#print axioms Peanlib.ScopeListSum.cleanNatBitwise
#print axioms Peanlib.SignedBits.ntest
#print axioms Peanlib.SignedBits.ibodd
#print axioms Peanlib.SignedBits.itest
#print axioms Peanlib.SignedBits.cleanLandOneCF

#print axioms Peanlib.SignedBits.ntestZeroCF
#print axioms Peanlib.SignedBits.ntestToNatCF
#print axioms Peanlib.SignedBits.signedDiv2CF
#print axioms Peanlib.SignedBits.signedBitPosCF
#print axioms Peanlib.SignedBits.signedBitNegCF
#print axioms Peanlib.SignedBits.natBitSplitCF
#print axioms Peanlib.SignedBits.ntestBitZeroCF
#print axioms Peanlib.SignedBits.nshiftHalfCF
#print axioms Peanlib.SignedBits.ntestBitSuccCF
#print axioms Peanlib.SignedBits.signedBoddRemCF
#print axioms Peanlib.SignedBits.intAddCommCF

#print axioms Peanlib.SignedBits.digitCondCF
#print axioms Peanlib.SignedBits.signedBitValCF
#print axioms Peanlib.SignedBits.signedBoddBitCF
#print axioms Peanlib.SignedBits.signedDiv2BitCF
#print axioms Peanlib.SignedBits.signedTestBitSuccCF
#print axioms Peanlib.SignedBits.signedBoddAddDiv2CF
#print axioms Peanlib.SignedBits.boolFromNatCF
