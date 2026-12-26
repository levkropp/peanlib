import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import FermatFourSupport
import IntPrimeSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.GaussianNorm
open Peanlib.SignedEncoding Peanlib.FermatFour Peanlib.SignedMagnitude Peanlib.IntXgcd Peanlib.ZModInt Peanlib.Compare
abbrev G := GaussianInt
abbrev nr (x:G) := x.re.natAbs
abbrev ni (x:G) := x.im.natAbs
abbrev sqsum (a b:Nat) := a*a+b*b
theorem squareMul (a:Int) : a*a=Int.ofNat (a.natAbs*a.natAbs) := by
  cases a <;> rfl
theorem negOneMul (a:Int) : (-1:Int)*a=-a :=
  (intNegMulXCF 1 a).trans (congrArg Int.neg ((intMulCommXCF 1 a).trans (intMulOneCF a)))
theorem normOfNat (x:G) : x.norm=Int.ofNat (sqsum (nr x) (ni x)) := by
  change x.re*x.re - (-1:Int)*x.im*x.im=_
  rw [negOneMul,intNegMulXCF,squareMul,squareMul]
  change Int.sub (Int.ofNat (nr x*nr x)) (-Int.ofNat (ni x*ni x))=_
  have e (a b:Nat) : Int.sub (Int.ofNat a) (-Int.ofNat b)=Int.ofNat (a+b) := by
    cases b <;> rfl
  exact e _ _
abbrev NG (a b p q:Nat) := nPair (sqsum a b+q=p) (p*q=0)
theorem normGraph (x:G) : NG (nr x) (ni x) (encode x.norm).pos (encode x.norm).neg := by
  have h:=normOfNat x
  rw [h]
  exact (nAndIff Iff.rfl Iff.rfl).mpr ⟨Nat.add_zero _,Nat.mul_zero _⟩
theorem zeroMagnitude (x:G) : nr x=0∧ni x=0 ↔ x=0 := by
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨a,b⟩:=x
    change a.natAbs=0 at h1
    change b.natAbs=0 at h2
    have e1: a=0 := (natAbsZeroCF _).mp h1
    have e2: b=0 := (natAbsZeroCF _).mp h2
    subst a;subst b;rfl
  · intro h
    subst x
    exact ⟨rfl,rfl⟩
theorem ofNatCode {z:Int} (h:(encode z).neg=0) : z=Int.ofNat (encode z).pos := by
  cases z with
  | ofNat k=>rfl
  | negSucc k=>cases h
theorem posCode (z:Int) (h:(encode z).neg=0) : 0<z↔0<(encode z).pos := by
  cases z with
  | ofNat k=>
    change Int.ofNat 1≤Int.ofNat k ↔ 1≤k
    exact intNatLeCF 1 k
  | negSucc k=>cases h
end Peanlib.GaussianNorm
#print axioms Peanlib.GaussianNorm.normOfNat
#print axioms Peanlib.GaussianNorm.normGraph
#print axioms Peanlib.GaussianNorm.zeroMagnitude
#print axioms Peanlib.GaussianNorm.ofNatCode
#print axioms Peanlib.GaussianNorm.posCode
