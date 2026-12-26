import Arithmetic
import RatFloorSupport
import NNRatDivisionExtras
import RatSquareSupport
import RatSqrtGraph
import Mathlib.Data.Rat.NatSqrt.Defs
namespace Peanlib.RatSqrtBounds
open Peanlib.RatCoreBridge Peanlib.RatDivisionBridge Peanlib.RatSignedNormalizeBridge
open Peanlib.RatNormalizeBridge Peanlib.NNRatDivisionExtras Peanlib.RatProductBridge
open Peanlib.RatOrderBridge Peanlib.RatFloorSupport Peanlib.RatSquareSupport Peanlib.Compare
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.auxLemma false

theorem natPowTwo (n : Nat) : Nat.pow n 2=n*n := by
  change (1*n)*n=n*n
  exact congrArg (fun z : Nat => z*n) (Nat.one_mul n)

theorem intPowTwo (n : Int) : Int.pow n 2 = Int.mul n n := by
  cases n with
  | ofNat k => exact congrArg Int.ofNat (natPowTwo k)
  | negSucc k => exact congrArg Int.ofNat (natPowTwo (k+1))

def square (pc : ProductCert) (q : Rat) : Rat :=
  let r := rmul pc q q
  let f := productFields pc q q q.reduced q.reduced
  let hn : r.num=Int.pow q.num 2 := f.1.trans (intPowTwo q.num).symm
  let hd : r.den=Nat.pow q.den 2 := f.2.trans (natPowTwo q.den).symm
  ⟨Int.pow q.num 2,Nat.pow q.den 2,fun z => r.den_nz (hd.trans z),
   Eq.mp (congrArg₂ (fun z d => Nat.Coprime z.natAbs d) hn hd) r.reduced⟩

theorem normDiv (pc : ProductCert) (n d : Nat) : rdiv pc (rnat n) (rnat d)=normNat n d := by
  change rdiv pc (rint (Int.ofNat n)) (rint (Int.ofNat d))=normNat n d
  exact (rdivInt pc _ _).trans (normSignedNat n d)

theorem squareNum (pc : ProductCert) (q : Rat) (h : q.num=Int.ofNat q.num.natAbs) :
  (square pc q).num=Int.ofNat (q.num.natAbs*q.num.natAbs) := by
  change Int.pow q.num 2=_
  exact (intPowTwo _).trans (congrArg₂ Int.mul h h)

theorem squareDen (pc : ProductCert) (q : Rat) : (square pc q).den=q.den*q.den :=
  natPowTwo _

theorem squareLe (pc : ProductCert) (q : Rat) (h : q.num=Int.ofNat q.num.natAbs) (x : Nat)
  (e : q.num.natAbs*q.num.natAbs≤x*(q.den*q.den)) : rle (square pc q) (rnat x) := by
  apply (ratLeCross _ _).mpr
  unfold crossLeft crossRight
  rw [squareNum pc q h,squareDen]
  change q.num.natAbs*q.num.natAbs*1+0*(q.den*q.den)≤0*1+x*(q.den*q.den)
  rw [Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.zero_mul,Nat.zero_add]
  exact e

theorem scaleSquare (a g s : Nat) (h : g*a=s) : (a*a)*(g*g)=s*s :=
  (natMulInterchange a a g g).trans (congrArg₂ Nat.mul ((Nat.mul_comm a g).trans h) ((Nat.mul_comm a g).trans h))

theorem squareBound (pc : ProductCert) (sc : ScaleCert) (s p x : Nat) (hp : 0<p) (h : s*s≤x*(p*p)) :
    rle (square pc (normNat s p)) (rnat x) := by
  let q := normNat s p
  let g := Nat.gcd s p
  have nz : p≠0 := fun z => Nat.not_lt_zero 0 (z ▸ hp)
  have a := nnDivScale s p nz
  have hg : 0<g := a.1
  have hn : g*q.num.natAbs=s := a.2.1
  have hd : g*q.den=p := a.2.2
  have L := scaleSquare q.num.natAbs g s hn
  have R : (x*(q.den*q.den))*(g*g)=x*(p*p) :=
    (mulAssoc x (q.den*q.den) (g*g)).trans (congrArg (Nat.mul x) (scaleSquare q.den g p hd))
  apply squareLe pc q (normNumerator s p).symm x
  apply Nat.le_of_not_gt
  intro no
  have bad := sc (x*(q.den*q.den)) (q.num.natAbs*q.num.natAbs) (g*g) no (Nat.mul_pos hg hg)
  exact Nat.not_lt_of_ge h (Eq.mp (congrArg₂ Nat.lt R L) bad)

theorem sq_le (x : Nat) {p : Nat} (hp : 0<p) :
  rle (square Replay.arithmetic.1 (rdiv Replay.arithmetic.1 (rnat (Nat.sqrt (Nat.mul x (Nat.pow p 2)))) (rnat p))) (rnat x) := by
  let s := Nat.sqrt (Nat.mul x (Nat.pow p 2))
  have root := Peanlib.RatSqrtCompare.rootCorrect (Nat.mul x (Nat.pow p 2))
  have hs : s*s≤x*(p*p) := Eq.mp (congrArg (fun d : Nat => s*s≤x*d) (natPowTwo p)) root.1
  rw [normDiv]
  exact squareBound Replay.arithmetic.1 Replay.arithmetic.2.2.1 s p x hp hs
end Peanlib.RatSqrtBounds
#print axioms Peanlib.RatSqrtBounds.square
#print axioms Peanlib.RatSqrtBounds.squareBound
#print axioms Peanlib.RatSqrtBounds.sq_le
