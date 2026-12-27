import CleanSignedClasses
import CleanNatRing
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.CharZero.Defs
namespace Peanlib.CleanIntRing
open Peanlib.SignedEncoding Peanlib.SignedClassHost Peanlib.CleanSignedClasses
open Peanlib.CleanNatRing (addMulCF)
open Peanlib.Compare
open Peanlib.CloudCleanNatClasses (mulAssocCF)
set_option warn.classDefReducibility false
set_option linter.unusedSimpArgs false
theorem mulLeftCommCF (a b c:Nat) : a*(b*c)=b*(a*c) := ((mulAssocCF a b c).symm.trans (congrArg (fun q=>q*c) (Nat.mul_comm a b))).trans (mulAssocCF b a c)
theorem rawMulAssoc (a b c:Code) : rawMul (rawMul a b) c = rawMul a (rawMul b c) := by
 apply codeCongr
 · change (a.pos*b.pos+a.neg*b.neg)*c.pos + (a.neg*b.pos+a.pos*b.neg)*c.neg =
     a.pos*(b.pos*c.pos+b.neg*c.neg)+a.neg*(b.neg*c.pos+b.pos*c.neg)
   conv_lhs => simp only [addMulCF,Nat.mul_add,mulAssocCF,Nat.mul_comm,mulLeftCommCF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
   conv_rhs => simp only [addMulCF,Nat.mul_add,mulAssocCF,Nat.mul_comm,mulLeftCommCF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
 · change (a.neg*b.pos+a.pos*b.neg)*c.pos+(a.pos*b.pos+a.neg*b.neg)*c.neg =
     a.neg*(b.pos*c.pos+b.neg*c.neg)+a.pos*(b.neg*c.pos+b.pos*c.neg)
   conv_lhs => simp only [addMulCF,Nat.mul_add,mulAssocCF,Nat.mul_comm,mulLeftCommCF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
   conv_rhs => simp only [addMulCF,Nat.mul_add,mulAssocCF,Nat.mul_comm,mulLeftCommCF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem mulAssocIntCF (a b c:Int) : (a*b)*c=a*(b*c) := by
 let x:=encode a; let y:=encode b; let z:=encode c
 have h:=congrArg decode (rawMulAssoc x y z)
 rw [rawMul_correct,rawMul_correct,rawMul_correct,rawMul_correct,show decode x=a from decode_encode a,show decode y=b from decode_encode b,show decode z=c from decode_encode c] at h
 exact h
theorem rawMulAdd (a b c:Code) : rawMul a (rawAdd b c)=rawAdd (rawMul a b) (rawMul a c) := by
 apply codeCongr
 · change a.pos*(b.pos+c.pos)+a.neg*(b.neg+c.neg)=(a.pos*b.pos+a.neg*b.neg)+(a.pos*c.pos+a.neg*c.neg)
   conv_lhs => simp only [addMulCF,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
   conv_rhs => simp only [addMulCF,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
 · change a.neg*(b.pos+c.pos)+a.pos*(b.neg+c.neg)=(a.neg*b.pos+a.pos*b.neg)+(a.neg*c.pos+a.pos*c.neg)
   conv_lhs => simp only [addMulCF,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
   conv_rhs => simp only [addMulCF,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem mulAddIntCF (a b c:Int) : a*(b+c)=a*b+a*c := by
 let x:=encode a; let y:=encode b; let z:=encode c
 have h:=congrArg decode (rawMulAdd x y z)
 rw [rawMul_correct,rawAdd_correct,rawAdd_correct,rawMul_correct,rawMul_correct,show decode x=a from decode_encode a,show decode y=b from decode_encode b,show decode z=c from decode_encode c] at h
 exact h
theorem addMulIntCF (a b c:Int) : (a+b)*c=a*c+b*c :=
 (mulCommCF _ _).trans ((mulAddIntCF c a b).trans ((congrArg (fun q=>q+c*b) (mulCommCF c a)).trans (congrArg (fun q=>a*c+q) (mulCommCF c b))))
theorem mulZeroIntCF (a:Int) : a*0=0 := (mulCommCF a 0).trans (zeroMulCF a)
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
 | zero=>exact (zeroMulCF (Int.negSucc a)).trans (congrArg Int.ofNat (Nat.zero_mul a.succ).symm)
 | succ b=>rfl
theorem powZeroCF (a:Int) : Int.pow a 0 = (1:Int) := by cases a <;> rfl
theorem powSuccCF (n:Nat)(a:Int) : Int.pow a (n+1)=Int.pow a n*a := by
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
#print axioms evenSuccOdd
#print axioms oddSuccEven
#print axioms powZeroCF
#print axioms powSuccCF
def monoidZero : MonoidWithZero Int where
 mul := Int.mul
 mul_assoc := mulAssocIntCF
 one := Int.ofNat 1
 zero := Int.ofNat 0
 one_mul := Int.one_mul
 mul_one := fun a=>(mulCommCF a 1).trans (Int.one_mul a)
 zero_mul := zeroMulCF
 mul_zero := mulZeroIntCF
 npow n a := Int.pow a n
 npow_zero := powZeroCF
 npow_succ := powSuccCF
def semiring : Semiring Int where
 __ := addComm
 __ := monoidZero
 zero := Int.ofNat 0
 zero_mul := zeroMulCF
 mul_zero := mulZeroIntCF
 left_distrib := mulAddIntCF
 right_distrib := addMulIntCF
 natCast := Int.ofNat
 natCast_zero := rfl
 natCast_succ _ := rfl
theorem leAntisymmCF (a b:Int) (h:a≤b) (k:b≤a) : a=b := by
 let x:=encode a; let y:=encode b
 have hx:decode x=a:=decode_encode a
 have hy:decode y=b:=decode_encode b
 have h1:Le x y := (le_iff _ _).mpr (hx.symm ▸ hy.symm ▸ h)
 have h2:Le y x := (le_iff _ _).mpr (hy.symm ▸ hx.symm ▸ k)
 change y.pos+x.neg≤y.neg+x.pos at h2
 have h3:x.neg+y.pos≤x.pos+y.neg := (Nat.add_comm y.pos x.neg) ▸ (Nat.add_comm y.neg x.pos) ▸ h2
 have e:Eqv x y := Nat.le_antisymm h1 h3
 exact hx ▸ hy ▸ ((eqv_iff _ _).mp e)
def partialOrder : PartialOrder Int where
 __ := preorder
 le_antisymm := leAntisymmCF
abbrev addWithOne := semiring.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 let sem:=mkApp2 (mkConst ``CommSemiring.toSemiring [Level.zero]) (mkConst ``Int) (mkApp2 (mkConst ``CommRing.toCommSemiring [Level.zero]) (mkConst ``Int) (mkConst `Int.instCommRing))
 let po:=mkApp2 (mkConst ``SemilatticeInf.toPartialOrder [Level.zero]) (mkConst ``Int) (mkApp2 (mkConst ``Lattice.toSemilatticeInf [Level.zero]) (mkConst ``Int) (mkConst `instLatticeInt))
 for (x,y) in [(mkConst `Peanlib.CleanIntRing.semiring,sem),(mkConst `Peanlib.CleanIntRing.partialOrder,po)] do
  let .ok true:=Kernel.isDefEq env {} x y | throwError "actual Int class instance mismatch"
  IO.println "actual Int class instance kernel defeq"
#print axioms rawMulAssoc
#print axioms mulAssocIntCF
#print axioms rawMulAdd
#print axioms mulAddIntCF
#print axioms addMulIntCF
#print axioms monoidZero
#print axioms semiring
#print axioms partialOrder
#print axioms addWithOne
end Peanlib.CleanIntRing
