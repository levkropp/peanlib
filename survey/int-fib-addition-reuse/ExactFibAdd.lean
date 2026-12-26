import FibAddSupport
namespace Peanlib.IntFibRecPort
open Peanlib.IntFib Peanlib.IntFibRec Peanlib.SignedEncoding Peanlib.SignedBits Peanlib.SignedCongr Peanlib.SignedDiv Peanlib.IntXgcd Peanlib.ZModInt Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev fibH : FibStepCert := IntFibReplay_fib_at_step.exportedNegative

theorem fibAddExact : ∀ (m n : Int), iFib (m+n)=iFib (m-1)*iFib n+iFib m*iFib (n+1) := fibAddRec fibH

theorem fibTwoMulExact : ∀ (n : Int), iFib (2*n)=iFib n*(2*iFib (n+1)-iFib n) := by
  intro n
  let A := iFib (n-1)
  let B := iFib n
  let C := iFib (n+1)
  have step : C=A+B := by
    have e:=fibStepSignedCF fibH (n-1)
    rw [minusOnePlusOne,minusOnePlusTwo] at e
    exact e
  have eq : 2*C-B=A+C := by
    calc
      2*C-B=(C+C)-B := congrArg (·-B) (intTwoMulClean C)
      _=(C+(A+B))-B := congrArg (fun z:Int=>(C+z)-B) step
      _=((C+A)+B)-B := congrArg (·-B) (intAddAssocClean _ _ _).symm
      _=C+A := signedSubSumRightCF _ _
      _=A+C := intAddCommCF _ _
  calc
    iFib (2*n)=iFib (n+n) := congrArg iFib (intTwoMulClean n)
    _=A*B+B*C := fibAddRec fibH n n
    _=B*A+B*C := congrArg (·+B*C) (intMulCommXCF A B)
    _=B*(A+C) := (intMulAddClean _ _ _).symm
    _=_ := congrArg (B*·) eq.symm

theorem squareClean (z:Int) : Int.pow z 2=z*z := by
  cases z with
  | ofNat a =>
    change Int.ofNat ((1*a)*a)=Int.ofNat (a*a)
    rw [Nat.one_mul]
  | negSucc a =>
    change Int.ofNat ((1*(a+1))*(a+1))=Int.ofNat ((a+1)*(a+1))
    rw [Nat.one_mul]

theorem fibTwoMulAddOneExact : ∀ (n : Int), iFib (2*n+1)=Int.pow (iFib (n+1)) 2+Int.pow (iFib n) 2 := by
  intro n
  have e : (n+1)+n=2*n+1 := by
    calc
      (n+1)+n=n+(1+n) := intAddAssocClean _ _ _
      _=n+(n+1) := congrArg (n+·) (intAddCommCF _ _)
      _=(n+n)+1 := (intAddAssocClean _ _ _).symm
      _=2*n+1 := congrArg (·+1) (intTwoMulClean n).symm
  rw [←e,fibAddExact,signedSubSumRightCF,squareClean,squareClean]
  exact intAddCommCF _ _

theorem fibTwoMulAddTwoExact : ∀ (n : Int), iFib (2*n+2)=iFib (n+1)*(2*iFib n+iFib (n+1)) := by
  intro n
  let A:=iFib n
  let B:=iFib (n+1)
  have e : 2*(n+1)=2*n+2 := (intMulAddClean 2 n 1).trans (congrArg (2*n+·) (intMulOneCF 2))
  have sh : (n+1)+1=n+2 := intAddAssocClean _ _ _
  rw [←e,fibTwoMulExact,sh,fibStepSignedCF fibH n]
  change B*(2*(A+B)-B)=B*(2*A+B)
  apply congrArg (B*·)
  calc
    2*(A+B)-B=(2*A+2*B)-B := congrArg (·-B) (intMulAddClean _ _ _)
    _=(2*A+(B+B))-B := congrArg (fun z:Int=>(2*A+z)-B) (intTwoMulClean B)
    _=((2*A+B)+B)-B := congrArg (·-B) (intAddAssocClean _ _ _).symm
    _=2*A+B := signedSubSumRightCF _ _
end Peanlib.IntFibRecPort
#print axioms Peanlib.IntFibRecPort.fibAddExact
#print axioms Peanlib.IntFibRecPort.fibTwoMulExact
#print axioms Peanlib.IntFibRecPort.fibTwoMulAddOneExact
#print axioms Peanlib.IntFibRecPort.fibTwoMulAddTwoExact
