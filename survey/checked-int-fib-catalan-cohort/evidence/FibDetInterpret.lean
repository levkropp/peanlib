import FibDetPoly
import CassiniExact
import ExactFibAdd
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.FibDetInterpret
open Peanlib.IntFib Peanlib.IntFibRec Peanlib.IntFibRecPort Peanlib.IntCassini Peanlib.ENatPowCompare Peanlib.SignedEncoding Peanlib.SignedBits Peanlib.ZModInt

theorem subAddCF (a b:Int) : (a-b)+b=a := by
  have e:=signedSubSumRightCF a (-b)
  change (a + -b)+ -(-b)=a at e
  rw [intNegNegCF] at e
  exact e

theorem detNat (n:Nat) : Int.ofNat (fibNat n.succ)*Int.ofNat (fibNat n.succ) - Int.ofNat (fibNat n)*(Int.ofNat (fibNat n)+Int.ofNat (fibNat n.succ))=Int.pow (-1) n := by
  let a:=fibNat n;let b:=fibNat n.succ
  change Int.ofNat (b*b)-Int.ofNat (a*(a+b))=Int.pow (-1) n
  rw [subNat]
  have prod:a*(a+b)=a*b+a*a := (Nat.mul_add _ _ _).trans (Nat.add_comm _ _)
  rw [prod]
  cases cleanDecEven (Int.ofNat n) with
  | isTrue h =>
    have e: b*b=a*b+a*a+1 := (determinant n).1 ((castEven n).mp h)
    rw [powEven n h,e]
    exact subStep' _
  | isFalse h =>
    have e:b*b+1=a*b+a*a := (determinant n).2 (fun he=>h ((castEven n).mpr he))
    rw [powOdd n h,←e]
    exact subStep _

def detVal (p n:Nat) : Int := Int.ofNat (fibNat p)*Int.ofNat (fibNat n.succ)-Int.ofNat (fibNat p.succ)*Int.ofNat (fibNat n)

theorem detFormula (p n:Nat) : detVal p n = iFib (Int.ofNat p - Int.ofNat n)*Int.pow (-1) n := by
  let x:=Int.ofNat p-Int.ofNat n
  let A:=iFib (x-1);let B:=iFib x
  let C:=fibNat n;let D:=fibNat n.succ
  have eq0 : x+Int.ofNat n=Int.ofNat p := subAddCF _ _
  have eq1 : x+Int.ofNat n.succ=Int.ofNat p.succ := by
    change x+(Int.ofNat n+1)=Int.ofNat p+1
    exact (intAddAssocClean _ _ _).symm.trans (congrArg (·+1) eq0)
  have e0:=fibAddExact x (Int.ofNat n)
  rw [eq0] at e0
  change iFib (Int.ofNat p)=A*iFib (Int.ofNat n)+B*iFib (Int.ofNat n.succ) at e0
  rw [fibOfNat,fibOfNat,fibOfNat] at e0
  have e1:=fibAddExact x (Int.ofNat n.succ)
  rw [eq1] at e1
  change iFib (Int.ofNat p.succ)=A*iFib (Int.ofNat n.succ)+B*iFib (Int.ofNat n.succ.succ) at e1
  rw [fibOfNat,fibOfNat,fibOfNat,fibNext] at e1
  unfold detVal
  rw [e0,e1]
  change (A*Int.ofNat C+B*Int.ofNat D)*Int.ofNat D - (A*Int.ofNat D+B*(Int.ofNat C+Int.ofNat D))*Int.ofNat C = B*Int.pow (-1) n
  exact (Peanlib.FibDetPoly.poly A B C D).trans (congrArg (B*·) (detNat n))

theorem detEven (p n:Nat) (h:Even (Int.ofNat n)) : detVal p n=iFib (Int.ofNat p-Int.ofNat n) := by
  rw [detFormula,powEven n h,intMulOneCF]
theorem detOdd (p n:Nat) (h:¬Even (Int.ofNat n)) : detVal p n= -iFib (Int.ofNat p-Int.ofNat n) := by
  rw [detFormula,powOdd n h,Peanlib.IntUnit.intMulNegOneCF]
end Peanlib.FibDetInterpret
#print axioms Peanlib.FibDetInterpret.detNat
#print axioms Peanlib.FibDetInterpret.detFormula
#print axioms Peanlib.FibDetInterpret.detEven
#print axioms Peanlib.FibDetInterpret.detOdd
