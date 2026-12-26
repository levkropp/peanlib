import SqrtBounds
import NNRatAdditionSupport
namespace Peanlib.RatSqrtUpper
open Peanlib.RatSqrtBounds Peanlib.RatCoreBridge Peanlib.RatDivisionBridge
open Peanlib.RatSignedNormalizeBridge Peanlib.RatNormalizeBridge Peanlib.NNRatDivisionExtras
open Peanlib.RatProductBridge Peanlib.RatOrderBridge Peanlib.RatFloorSupport Peanlib.RatSquareSupport
open Peanlib.RatAdditionBridge Peanlib.Compare
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.auxLemma false

theorem oneDen (p : Nat) (hp : p≠0) : (normNat 1 p).num=1 ∧ (normNat 1 p).den=p := by
  have hg : Nat.gcd 1 p = 1 := coprimeSwap (gcdOne p)
  unfold normNat
  rw [dif_neg hp,dif_pos hg]
  exact ⟨rfl,rfl⟩

theorem addRatio (ac : AddCert) (s p : Nat) (hp : 0<p) :
  let r:=radd ac (normNat s p) (normNat 1 p)
  r.num=Int.ofNat r.num.natAbs ∧ r.num.natAbs*p=(s+1)*r.den := by
  let a := normNat s p
  let b := normNat 1 p
  let r := radd ac a b
  let g := Nat.gcd s p
  have nz : p≠0 := fun z => Nat.not_lt_zero 0 (z ▸ hp)
  have scale := nnDivScale s p nz
  have hn : g*a.num.natAbs=s := scale.2.1
  have hd : g*a.den=p := scale.2.2
  have ha : a.num=Int.ofNat a.num.natAbs := (normNumerator s p).symm
  have hb := oneDen p nz
  have hnum : rawNum a b=Int.ofNat (a.num.natAbs*p+a.den) := by
    unfold rawNum
    change Int.add (Int.mul a.num (Int.ofNat b.den)) (Int.mul b.num (Int.ofNat a.den))=_
    rw [ha,hb.1,hb.2]
    change Int.ofNat (a.num.natAbs*p+1*a.den)=_
    rw [Nat.one_mul]
    rfl
  have hsum : a.num.natAbs*p+a.den=(s+1)*a.den := by
    calc
      _ = a.num.natAbs*(g*a.den)+a.den := congrArg (fun z : Nat => a.num.natAbs*z+a.den) hd.symm
      _ = (a.num.natAbs*g)*a.den+a.den := congrArg (fun z : Nat => z+a.den) (mulAssoc _ _ _).symm
      _ = s*a.den+a.den := congrArg (fun z : Nat => z*a.den+a.den) ((Nat.mul_comm _ _).trans hn)
      _ = a.den*s+a.den := congrArg (fun z : Nat => z+a.den) (Nat.mul_comm _ _)
      _ = a.den*(s+1) := (Nat.mul_succ _ _).symm
      _ = _ := Nat.mul_comm _ _
  have hdRaw : rawDen a b=a.den*p := congrArg (Nat.mul a.den) hb.2
  have er : r=normNat ((s+1)*a.den) (a.den*p) := by
    calc
      _ = normSigned (rawNum a b) (rawDen a b) := addFullNorm ac a b
      _ = normSigned (Int.ofNat ((s+1)*a.den)) (a.den*p) := congrArg₂ normSigned (hnum.trans (congrArg Int.ofNat hsum)) hdRaw
      _ = _ := normSignedNat _ _
  let k := Nat.gcd ((s+1)*a.den) (a.den*p)
  have dp : 0<a.den*p := Nat.mul_pos (denPos a) hp
  have dnz : a.den*p≠0 := fun z => Nat.not_lt_zero _ (z ▸ dp)
  have rscale := nnDivScale ((s+1)*a.den) (a.den*p) dnz
  have hk : 0<k := rscale.1
  have rnum : k*r.num.natAbs=(s+1)*a.den :=
    (congrArg (fun z : Rat => k*z.num.natAbs) er).trans rscale.2.1
  have rden : k*r.den=a.den*p :=
    (congrArg (fun z : Rat => k*z.den) er).trans rscale.2.2
  have rsign : r.num=Int.ofNat r.num.natAbs :=
    (congrArg Rat.num er).trans ((normNumerator _ _).symm.trans (congrArg (fun z : Rat => Int.ofNat z.num.natAbs) er.symm))
  refine ⟨rsign,?_⟩
  apply mulCancel hk
  calc
    _ = (k*r.num.natAbs)*p := (mulAssoc _ _ _).symm
    _ = ((s+1)*a.den)*p := congrArg (fun z : Nat => z*p) rnum
    _ = (s+1)*(a.den*p) := mulAssoc _ _ _
    _ = (s+1)*(k*r.den) := congrArg (Nat.mul (s+1)) rden.symm
    _ = ((s+1)*k)*r.den := (mulAssoc _ _ _).symm
    _ = (k*(s+1))*r.den := congrArg (fun z : Nat => z*r.den) (Nat.mul_comm _ _)
    _ = _ := mulAssoc _ _ _

theorem squareLt (pc : ProductCert) (q : Rat) (h : q.num=Int.ofNat q.num.natAbs) (x : Nat)
  (e : x*(q.den*q.den)<q.num.natAbs*q.num.natAbs) : rlt (rnat x) (square pc q) := by
  apply (ratLtCross _ _).mpr
  unfold crossLeft crossRight
  rw [squareNum pc q h,squareDen]
  change x*(q.den*q.den)+0*1<0*(q.den*q.den)+q.num.natAbs*q.num.natAbs*1
  rw [Nat.zero_mul,Nat.add_zero,Nat.zero_mul,Nat.zero_add,Nat.mul_one]
  exact e

theorem upperBound (pc : ProductCert) (ac : AddCert) (sc : ScaleCert) (s p x : Nat) (hp : 0<p)
  (h : x*(p*p)<(s+1)*(s+1)) :
  rlt (rnat x) (square pc (radd ac (normNat s p) (normNat 1 p))) := by
  let r:=radd ac (normNat s p) (normNat 1 p)
  have ratio := addRatio ac s p hp
  let d:=r.den
  let a:=r.num.natAbs
  have Left : (x*(p*p))*(d*d)=(x*(d*d))*(p*p) := by
    exact (mulAssoc _ _ _).trans ((congrArg (Nat.mul x) (Nat.mul_comm _ _)).trans (mulAssoc _ _ _).symm)
  have Right : ((s+1)*(s+1))*(d*d)=(a*a)*(p*p) :=
    (natMulInterchange _ _ _ _).trans ((congrArg₂ Nat.mul ratio.2.symm ratio.2.symm).trans (natMulInterchange _ _ _ _).symm)
  have e := sc (x*(p*p)) ((s+1)*(s+1)) (d*d) h (Nat.mul_pos (denPos r) (denPos r))
  have e' : (x*(d*d))*(p*p)<(a*a)*(p*p) := Eq.mp (congrArg₂ Nat.lt Left Right) e
  apply squareLt pc r ratio.1 x
  apply Nat.lt_of_not_ge
  intro no
  exact Nat.not_lt_of_ge (Nat.mul_le_mul no (Nat.le_refl (p*p))) e'

theorem lt_sq (x : Nat) {p : Nat} (hp : 0<p) :
    rlt (rnat x) (square Replay.arithmetic.2.1.1
      (radd Replay.arithmetic.1
        (rdiv Replay.arithmetic.2.1.1 (rnat (Nat.sqrt (Nat.mul x (Nat.pow p 2)))) (rnat p))
        (rdiv Replay.arithmetic.2.1.1 (rnat 1) (rnat p)))) := by
  let s := Nat.sqrt (Nat.mul x (Nat.pow p 2))
  have root := Peanlib.RatSqrtCompare.rootCorrect (Nat.mul x (Nat.pow p 2))
  have hs : x*(p*p)<(s+1)*(s+1) := Eq.mp (congrArg (fun d : Nat => x*d<(s+1)*(s+1)) (natPowTwo p)) root.2
  rw [normDiv,normDiv]
  exact upperBound Replay.arithmetic.2.1.1 Replay.arithmetic.1 Replay.arithmetic.2.1.2.2.1 s p x hp hs
end Peanlib.RatSqrtUpper
#print axioms Peanlib.RatSqrtUpper.addRatio
#print axioms Peanlib.RatSqrtUpper.upperBound
#print axioms Peanlib.RatSqrtUpper.lt_sq
