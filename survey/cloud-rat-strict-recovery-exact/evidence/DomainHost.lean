import Replay
import CleanRatAdd
import CloudPowReplay
import RatPowerSupport
import Mathlib.Algebra.Ring.Rat
namespace Peanlib.CloudRatDomainRecovery
open Peanlib.Compare Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatProductBridge Peanlib.RatAdditionBridge Peanlib.RatSignedNormalizeBridge Peanlib.CloudRawFrac Peanlib.RatPowerSupport
open Peanis.Analysis.Difference
set_option warn.classDefReducibility false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
abbrev ac := Peanlib.CleanRatAdd.ac
abbrev pc := Peanlib.CleanRatAdd.pc
abbrev wc : PowCert := CloudPowReplay.exportedNegative
theorem mulComm (a b:Rat) : rmul pc a b=rmul pc b a := by
 apply Peanlib.CleanRatAdd.ratEqCross
 have h:=mulRatRaw pc a b
 rw [mulFComm] at h
 exact FTrans h (FSymm (mulRatRaw pc b a))
theorem mulFAssoc (a b c:Frac) : mulF (mulF a b) c=mulF a (mulF b c) :=
 fields (intMulAssoc _ _ _) (mulAssoc _ _ _)
theorem mulAssocR (a b c:Rat) : rmul pc (rmul pc a b) c=rmul pc a (rmul pc b c) := by
 apply Peanlib.CleanRatAdd.ratEqCross
 have h1:=FTrans (mulRatRaw pc (rmul pc a b) c) (mulFCongLeft (ofRat c) (mulRatRaw pc a b))
 rw [mulFAssoc] at h1
 exact FTrans h1 (FSymm (FTrans (mulRatRaw pc a (rmul pc b c)) (mulFCongRight (ofRat a) (mulRatRaw pc b c))))
theorem mulFDistribute (a b c:Frac) : EqF (mulF a (addF b c)) (addF (mulF a b) (mulF a c)) := by
 change Int.mul (Int.mul a.num (Int.add (Int.mul b.num (Int.ofNat c.den)) (Int.mul c.num (Int.ofNat b.den)))) (Int.mul (Int.mul (Int.ofNat a.den) (Int.ofNat b.den)) (Int.mul (Int.ofNat a.den) (Int.ofNat c.den))) =
  Int.mul (Int.add (Int.mul (Int.mul a.num b.num) (Int.mul (Int.ofNat a.den) (Int.ofNat c.den))) (Int.mul (Int.mul a.num c.num) (Int.mul (Int.ofNat a.den) (Int.ofNat b.den)))) (Int.mul (Int.ofNat a.den) (Int.mul (Int.ofNat b.den) (Int.ofNat c.den)))
 conv_lhs=>simp only [rAddMul,rMulAdd,intMulAssoc,intMulComm,rMulLeftComm,rAddAssoc,rAddComm,rAddLeftComm]
 conv_rhs=>simp only [rAddMul,rMulAdd,intMulAssoc,intMulComm,rMulLeftComm,rAddAssoc,rAddComm,rAddLeftComm]
theorem mulDistrib (a b c:Rat) : rmul pc a (radd ac b c)=radd ac (rmul pc a b) (rmul pc a c) := by
 apply Peanlib.CleanRatAdd.ratEqCross
 have h1:=FTrans (mulRatRaw pc a (radd ac b c)) (mulFCongRight (ofRat a) (addRatRaw ac b c))
 have h2:=FTrans (addRatRaw ac (rmul pc a b) (rmul pc a c)) (FTrans
   (addFCongLeft (ofRat (rmul pc a c)) (mulRatRaw pc a b))
   (addFCongRight (mulF (ofRat a) (ofRat b)) (mulRatRaw pc a c)))
 exact FTrans h1 (FTrans (mulFDistribute _ _ _) (FSymm h2))
theorem evenSuccOdd (n:Nat) (h:n%2=0) : (n+1)%2=1 := by
 have h1 := writeBalanced (m:=2) (a:=n) (b:=0) h
 change n+0=0+2*(n/2) at h1
 have e : n=2*(n/2) := (Nat.add_zero n).symm.trans (h1.trans (Nat.zero_add _))
 have eq : (n+1)+2*0=1+2*(n/2) := (Nat.add_zero _).trans ((congrArg (fun q=>q+1) e).trans (Nat.add_comm _ 1))
 exact readBalanced (m:=2) (a:=n+1) (b:=1) (u:=0) (v:=n/2) eq
theorem oddSuccEven (n:Nat) (h:n%2≠0) : (n+1)%2=0 := by
 have hm:n%2=1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt n (by decide))) (Nat.pos_of_ne_zero h)
 have h1 := writeBalanced (m:=2) (a:=n) (b:=1) hm
 change n+0=1+2*(n/2) at h1
 have e : n=1+2*(n/2) := (Nat.add_zero n).symm.trans h1
 have eq : (n+1)+2*0=0+2*(n/2+1) :=
  calc
   _ = n+1 := Nat.add_zero _
   _ = (1+2*(n/2))+1 := congrArg (fun q=>q+1) e
   _ = (2*(n/2)+1)+1 := congrArg (fun q=>q+1) (Nat.add_comm 1 (2*(n/2)))
   _ = 2*(n/2)+2 := Nat.add_assoc _ 1 1
   _ = 2*(n/2+1) := (Nat.mul_add 2 (n/2) 1).symm
   _ = _ := (Nat.zero_add _).symm
 exact readBalanced (m:=2) (a:=n+1) (b:=0) (u:=0) (v:=n/2+1) eq
theorem negNatMulNegSuccCF (a b:Nat) : Int.negOfNat b * Int.negSucc a=Int.ofNat (b*a.succ) := by
 cases b with
 | zero=>exact (rZeroMul (Int.negSucc a)).trans (congrArg Int.ofNat (Nat.zero_mul a.succ).symm)
 | succ b=>rfl
theorem intPowZeroCF (a:Int) : Int.pow a 0 = (1:Int) := by cases a <;> rfl
theorem intPowSuccCF (n:Nat)(a:Int) : Int.pow a (n+1)=Int.pow a n*a := by
 cases a with
 | ofNat a=>rfl
 | negSucc a=>
   change (if (n+1)%2=0 then Int.ofNat (Nat.pow a.succ n.succ) else -Int.ofNat (Nat.pow a.succ n.succ))=(if n%2=0 then Int.ofNat (Nat.pow a.succ n) else -Int.ofNat (Nat.pow a.succ n))*Int.negSucc a
   by_cases h:n%2=0
   · have ne : (n+1)%2≠0 := fun no=>Nat.noConfusion ((evenSuccOdd n h).symm.trans no)
     rw [if_neg ne,if_pos h]
     exact (Int.ofNat_mul_negSucc _ _).symm
   · rw [if_pos (oddSuccEven n h),if_neg h]
     exact (negNatMulNegSuccCF _ _).symm

theorem powZero (a:Rat) : rpow wc a 0=rone := by
 apply ratFields
 · change Int.pow a.num 0=1
   cases a.num <;> rfl
 · rfl
theorem powSucc (n:Nat) (a:Rat) : rpow wc a (n+1)=rmul pc (rpow wc a n) a := by
 apply Peanlib.CleanRatAdd.ratEqCross
 have e : ofRat (rpow wc a (n+1))=mulF (ofRat (rpow wc a n)) (ofRat a) := by
  apply fields
  · exact intPowSuccCF n a.num
  · rfl
 rw [e]
 exact FSymm (mulRatRaw pc _ _)
def semiring : Semiring Rat where
 __ := Peanlib.CleanRatAdd.addCommMonoid
 mul := rmul pc
 one := rone
 mul_assoc := mulAssocR
 one_mul := Peanlib.CleanRatAdd.mulOne
 mul_one a := (mulComm a rone).trans (Peanlib.CleanRatAdd.mulOne a)
 zero_mul := Peanlib.CleanRatAdd.mulZero
 mul_zero a := (mulComm a rzero).trans (Peanlib.CleanRatAdd.mulZero a)
 left_distrib := mulDistrib
 right_distrib a b c := (mulComm (radd ac a b) c).trans ((mulDistrib c a b).trans (congrArg₂ (radd ac) (mulComm c a) (mulComm c b)))
 npow n a := rpow wc a n
 npow_zero := powZero
 npow_succ := powSucc
 natCast := rnat
 natCast_zero := rfl
 natCast_succ := Peanlib.CleanRatAdd.rnatSucc
theorem natCancel (a b k:Nat) (hk:k≠0) (h:a*k=b*k) : a=b :=
 Replay.exportedNegative a b k hk h
theorem intCancelPA (a b:Int) (g:Nat) (hg:0<g) (h:Int.mul a (Int.ofNat g)=Int.mul b (Int.ofNat g)) : a=b := by
 have ea:=scaleCoords a g hg
 have eb:=scaleCoords b g hg
 have ep:=ea.1.symm.trans ((congrArg ipos h).trans eb.1)
 have en:=ea.2.symm.trans ((congrArg ineg h).trans eb.2)
 exact (decode a).symm.trans ((congrArg₂ value (natCancel _ _ g (Nat.ne_of_gt hg) ep) (natCancel _ _ g (Nat.ne_of_gt hg) en)).trans (decode b))
theorem intCancelAny (a b c:Int) (hc:c≠0) (h:Int.mul a c=Int.mul b c) : a=b := by
 cases c with
 | ofNat n => exact intCancelPA a b n (Nat.pos_of_ne_zero (fun e=>hc (congrArg Int.ofNat e))) h
 | negSucc n =>
   have e0 : Int.neg (Int.mul a (Int.ofNat (n+1)))=Int.neg (Int.mul b (Int.ofNat (n+1))) :=
     (intMulNeg a (Int.ofNat (n+1))).symm.trans (h.trans (intMulNeg b (Int.ofNat (n+1))))
   have e : Int.mul a (Int.ofNat (n+1))=Int.mul b (Int.ofNat (n+1)) :=
     (Int.neg_neg _).symm.trans ((congrArg Int.neg e0).trans (Int.neg_neg _))
   exact intCancelPA a b (n+1) (Nat.succ_pos n) e
theorem numNonzero (a:Rat) (ha:a≠rzero) : a.num≠0 := by
 intro hn
 apply ha
 apply Peanlib.CleanRatAdd.ratEqCross
 change Int.mul a.num 1=Int.mul 0 (Int.ofNat a.den)
 rw [hn,intMulOne,rZeroMul]
theorem mulCancelR (a b c:Rat) (hc:c≠rzero) (h:rmul pc c a=rmul pc c b) : a=b := by
 apply Peanlib.CleanRatAdd.ratEqCross
 have h1 := mulRatRaw pc c a
 have h2 := mulRatRaw pc c b
 rw [h] at h1
 have he:=FTrans (FSymm h1) h2
 change Int.mul (Int.mul c.num a.num) (Int.mul (Int.ofNat c.den) (Int.ofNat b.den))=
    Int.mul (Int.mul c.num b.num) (Int.mul (Int.ofNat c.den) (Int.ofNat a.den)) at he
 have hw : Int.mul (Int.mul (Int.mul a.num (Int.ofNat b.den)) c.num) (Int.ofNat c.den)=
   Int.mul (Int.mul (Int.mul b.num (Int.ofNat a.den)) c.num) (Int.ofNat c.den) := by
  conv_lhs=>simp only [intMulAssoc,intMulComm,rMulLeftComm]
  conv_rhs=>simp only [intMulAssoc,intMulComm,rMulLeftComm]
  conv at he => lhs; simp only [intMulAssoc,intMulComm,rMulLeftComm]
  conv at he => rhs; simp only [intMulAssoc,intMulComm,rMulLeftComm]
  exact he
 exact intCancelAny _ _ c.num (numNonzero c hc) (intCancelPA _ _ c.den (denPos c) hw)
theorem exactDomain : @IsDomain Rat semiring := by
 letI : Semiring Rat := semiring
 refine {mul_left_cancel_of_ne_zero := ?_, mul_right_cancel_of_ne_zero := ?_, exists_pair_ne := ?_}
 · intro c hc a b h
   exact mulCancelR a b c hc h
 · intro c hc a b h
   change rmul pc a c=rmul pc b c at h
   rw [mulComm a c,mulComm b c] at h
   exact mulCancelR a b c hc h
 · exact ⟨rzero,rone,fun h=>Nat.noConfusion (congrArg (fun q:Rat=>q.num.natAbs) h)⟩
#print axioms powZero
#print axioms powSucc
#print axioms mulFDistribute
#print axioms mulAssocR
#print axioms mulDistrib
#print axioms semiring
#print axioms natCancel
#print axioms intCancelPA
#print axioms intCancelAny
#print axioms mulCancelR
#print axioms exactDomain
end Peanlib.CloudRatDomainRecovery
