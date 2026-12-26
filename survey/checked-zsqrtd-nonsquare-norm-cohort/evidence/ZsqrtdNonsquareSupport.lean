import GaussianNormSupport
import IntPrimeSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.ZsqrtdNonsquare
open Peanlib.SignedEncoding Peanlib.SignedMagnitude Peanlib.IntXgcd Peanlib.SignedDiv Peanlib.GaussianNorm Peanlib.Compare
abbrev NS (p q:Nat) := ∀ k:Nat,p≠q+k*k
abbrev NSNat (d:Nat) := ∀ k:Nat,d≠k*k
abbrev NormZero (dp dn a b:Nat) := a*a+dn*(b*b)=dp*(b*b)
theorem nsGraph {d:Int} (h:∀ k:Int,d≠k*k) : NS (encode d).pos (encode d).neg := by
  intro k e
  have E : Eqv (encode d) ⟨k*k,0⟩ := (Nat.add_zero _).trans e
  have equality := (eqv_iff _ _).mp E
  exact h (Int.ofNat k) ((decode_encode d).symm.trans (equality.trans (Peanis.Analysis.Difference.pos (k*k))))
theorem normRaw {d:Int} (x:Zsqrtd d) :
    x.norm=Int.sub (Int.ofNat (x.re.natAbs*x.re.natAbs)) (Int.mul d (Int.ofNat (x.im.natAbs*x.im.natAbs))) := by
  change Int.sub (x.re*x.re) ((d*x.im)*x.im)=_
  rw [squareMul x.re,intMulAssocCF,squareMul x.im]
  rfl
theorem normZeroGraph {d:Int} (x:Zsqrtd d) : x.norm=0↔NormZero (encode d).pos (encode d).neg x.re.natAbs x.im.natAbs := by
  let A:=x.re.natAbs*x.re.natAbs
  let B:=x.im.natAbs*x.im.natAbs
  let p:=(encode d).pos
  let q:=(encode d).neg
  let R:=rawAdd ⟨A,0⟩ (rawNeg ⟨p*B,q*B⟩)
  have scale : decode ⟨p*B,q*B⟩=d*Int.ofNat B :=
    (Peanis.Analysis.Difference.scale B p q).trans (congrArg (·*Int.ofNat B) (decode_encode d))
  have e : decode R=x.norm :=
    (rawAdd_correct _ _).trans ((congrArg₂ Int.add (Peanis.Analysis.Difference.pos A) ((rawNeg_correct _).trans (congrArg Int.neg scale))).trans (normRaw x).symm)
  constructor
  · intro h
    have E : Eqv R ⟨0,0⟩ := (eqv_iff _ _).mpr (e.trans h)
    change (A+q*B)+0=(0+p*B)+0 at E
    rw [Nat.add_zero,Nat.zero_add,Nat.add_zero] at E
    exact E
  · intro h
    have E : Eqv R ⟨0,0⟩ := by
      change (A+q*B)+0=(0+p*B)+0
      rw [Nat.add_zero,Nat.zero_add,Nat.add_zero]
      exact h
    exact e.symm.trans ((eqv_iff _ _).mp E)
theorem magZero {d:Int} (x:Zsqrtd d) : x.re.natAbs=0∧x.im.natAbs=0↔x=0 := by
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨a,b⟩:=x
    change a.natAbs=0 at h1
    change b.natAbs=0 at h2
    have e1:a=0 := (natAbsZeroCF _).mp h1
    have e2:b=0 := (natAbsZeroCF _).mp h2
    subst a;subst b;rfl
  · intro h;subst x;exact ⟨rfl,rfl⟩
theorem natMulAssocClean (a b c:Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero=>rfl
  | succ c ih=>rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]
theorem signedSquareNat {d:Nat} {x y:Int} (h : x*x=(Int.ofNat d)*y*y) :
    x.natAbs*x.natAbs=d*(y.natAbs*y.natAbs) := by
  have e : Int.ofNat (x.natAbs*x.natAbs)=Int.ofNat (d*(y.natAbs*y.natAbs)) :=
    (squareMul x).symm.trans (h.trans ((intMulAssocCF _ _ _).trans (congrArg (Int.mul (Int.ofNat d)) (squareMul y))))
  exact Int.ofNat.inj e
end Peanlib.ZsqrtdNonsquare
#print axioms Peanlib.ZsqrtdNonsquare.nsGraph
#print axioms Peanlib.ZsqrtdNonsquare.normRaw
#print axioms Peanlib.ZsqrtdNonsquare.normZeroGraph
#print axioms Peanlib.ZsqrtdNonsquare.magZero
#print axioms Peanlib.ZsqrtdNonsquare.signedSquareNat
