import RatPowerSupport
import RatSignedFractionSupport
namespace Peanlib.RatPowerCrossSupport
open Peanlib.RatPowerCompare Peanlib.RatPowerSupport Peanlib.RatCoreBridge
open Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport Peanlib.RatProductBridge

abbrev MulCert := ∀ a b n x y : Nat, PowG a n x → PowG b n y → PowG (a*b) n (x*y)
abbrev NegCrossCert := ∀ n d m e g h a b c f : Nat,
  nle 1 g → nle 1 h → g*a=n → g*b=d → h*c=m → h*f=e →
  NCoprime a b → NCoprime c f → nle 1 b → nle 1 f →
  nPair (n*e=m*d → nPair (a=c) (b=f)) (nPair (a=c) (b=f) → n*e=m*d)

abbrev ExtraCert := nPair PowCert (nPair MulCert NegCrossCert)

theorem powSide (cert : ExtraCert) : PowCert := fun no => cert (fun h _ => h no)
theorem mulSide (cert : ExtraCert) : MulCert :=
  fun a b n x y hx hy no => cert (fun _ h => h (fun p _ => p a b n x y hx hy no))
theorem crossSide (cert : ExtraCert) : NegCrossCert :=
  fun n d m e g h a b c f hg hh hg1 hg2 hh1 hh2 ca cb bp fp no =>
    cert (fun _ k => k (fun _ p => p n d m e g h a b c f hg hh hg1 hg2 hh1 hh2 ca cb bp fp no))

theorem crossCert (cert : ExtraCert) : CrossEqCert := by
  intro n d m e g h a b c f hg hh hg1 hg2 hh1 hh2 ca cb bp fp
  have q := crossSide cert n d m e g h a b c f ((nltIff 0 g).mpr hg) ((nltIff 0 h).mpr hh)
    hg1 hg2 hh1 hh2 ((nCoprimeIff a b).mpr (coprimeFromGraph ca)) ((nCoprimeIff c f).mpr (coprimeFromGraph cb))
    ((nltIff 0 b).mpr bp) ((nltIff 0 f).mpr fp)
  exact (nBiIff Iff.rfl (nAndIff Iff.rfl Iff.rfl)).mp q

theorem natPowMul (cert : ExtraCert) (a b n : Nat) : Nat.pow (a*b) n=Nat.pow a n*Nat.pow b n := by
  have ht := graphTotal (powSide cert)
  have h := mulSide cert a b n _ _ ((nPowerIff ht a n _).mpr rfl) ((nPowerIff ht b n _).mpr rfl)
  exact ((nPowerIff ht (a*b) n _).mp h).symm

theorem powNegOfNat (k n : Nat) :
  Int.pow (Int.negOfNat k) n =
    if n%2=0 then Int.ofNat (Nat.pow k n) else Int.neg (Int.ofNat (Nat.pow k n)) := by
  cases k with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => split <;> rfl
  | succ k => rfl

theorem intPowMul (cert : ExtraCert) (a b : Int) (n : Nat) :
    Int.pow (Int.mul a b) n=Int.mul (Int.pow a n) (Int.pow b n) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact congrArg Int.ofNat (natPowMul cert a b n)
    | negSucc b =>
      change Int.pow (Int.negOfNat (a*(b+1))) n=Int.mul (Int.ofNat (Nat.pow a n)) (Int.pow (Int.negOfNat (b+1)) n)
      rw [powNegOfNat,powNegOfNat]
      by_cases hp : n%2=0
      · rw [if_pos hp,if_pos hp]
        exact congrArg Int.ofNat (natPowMul cert a (b+1) n)
      · rw [if_neg hp,if_neg hp]
        exact (congrArg Int.neg (congrArg Int.ofNat (natPowMul cert a (b+1) n))).trans (intMulNeg (Int.ofNat (Nat.pow a n)) (Int.ofNat (Nat.pow (b+1) n))).symm
  | negSucc a =>
    cases b with
    | ofNat b =>
      change Int.pow (Int.negOfNat ((a+1)*b)) n=Int.mul (Int.pow (Int.negOfNat (a+1)) n) (Int.ofNat (Nat.pow b n))
      rw [powNegOfNat,powNegOfNat]
      by_cases hp : n%2=0
      · rw [if_pos hp,if_pos hp]
        exact congrArg Int.ofNat (natPowMul cert (a+1) b n)
      · rw [if_neg hp,if_neg hp]
        exact (congrArg Int.neg (congrArg Int.ofNat (natPowMul cert (a+1) b n))).trans (intNegMul (Int.ofNat (Nat.pow (a+1) n)) (Int.ofNat (Nat.pow b n))).symm
    | negSucc b =>
      change Int.ofNat (Nat.pow ((a+1)*(b+1)) n)=Int.mul (Int.pow (Int.negOfNat (a+1)) n) (Int.pow (Int.negOfNat (b+1)) n)
      rw [powNegOfNat,powNegOfNat]
      by_cases hp : n%2=0
      · rw [if_pos hp,if_pos hp]
        exact congrArg Int.ofNat (natPowMul cert (a+1) (b+1) n)
      · rw [if_neg hp,if_neg hp]
        exact (congrArg Int.ofNat (natPowMul cert (a+1) (b+1) n)).trans
          ((intNegMul (Int.ofNat (Nat.pow (a+1) n)) (Int.neg (Int.ofNat (Nat.pow (b+1) n)))).trans ((congrArg Int.neg (intMulNeg (Int.ofNat (Nat.pow (a+1) n)) (Int.ofNat (Nat.pow (b+1) n)))).trans (Int.neg_neg (Int.mul (Int.ofNat (Nat.pow (a+1) n)) (Int.ofNat (Nat.pow (b+1) n)))))).symm

theorem intPowNe (a : Int) (n : Nat) (ha : a≠0) : Int.pow a n≠0 := by
  intro e
  have h : Nat.pow a.natAbs n=0 := (absPow a n).symm.trans (congrArg Int.natAbs e)
  exact Nat.not_lt_zero 0 (Eq.mp (congrArg (fun x : Nat => 0<x) h) (denPowPos a.natAbs n (natAbsPos ha)))

theorem natOnePow (n : Nat) : Nat.pow 1 n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Nat.mul_one (Nat.pow 1 n)).trans ih

theorem fractionPow (cert : ExtraCert) (a b : Int) (n : Nat) :
    rpow (powSide cert) (divSigned a b) n=divSigned (Int.pow a n) (Int.pow b n) := by
  by_cases hb : b=0
  · rw [hb,divZero]
    cases n with
    | zero =>
      have ha : Int.pow a 0=1 := by cases a <;> rfl
      rw [ha]
      exact ratFields rfl rfl
    | succ n =>
      have h : rpow (powSide cert) rzero n.succ=rzero := ratFields rfl (natOnePow n.succ)
      exact h.trans (divZero (Int.pow a n.succ)).symm
  · let q := divSigned a b
    obtain ⟨g,ga,gb⟩ := divScale a b hb
    have ea : Int.pow a n=Int.mul (Int.pow g n) (Int.pow q.num n) :=
      (congrArg (fun z : Int => Int.pow z n) ga).trans (intPowMul cert g q.num n)
    have eb : Int.pow b n=Int.mul (Int.pow g n) (Int.ofNat (Nat.pow q.den n)) :=
      (congrArg (fun z : Int => Int.pow z n) gb).trans (intPowMul cert g (Int.ofNat q.den) n)
    have ec : Int.mul (Int.pow q.num n) (Int.pow b n)=Int.mul (Int.pow a n) (Int.ofNat (Nat.pow q.den n)) := by
      calc
        _ = Int.mul (Int.pow q.num n) (Int.mul (Int.pow g n) (Int.ofNat (Nat.pow q.den n))) := congrArg (Int.mul (Int.pow q.num n)) eb
        _ = Int.mul (Int.mul (Int.pow q.num n) (Int.pow g n)) (Int.ofNat (Nat.pow q.den n)) := (intMulAssoc _ _ _).symm
        _ = Int.mul (Int.mul (Int.pow g n) (Int.pow q.num n)) (Int.ofNat (Nat.pow q.den n)) := congrArg (fun z : Int => Int.mul z (Int.ofNat (Nat.pow q.den n))) (intMulComm _ _)
        _ = _ := congrArg (fun z : Int => Int.mul z (Int.ofNat (Nat.pow q.den n))) ea.symm
    exact (powNorm (powSide cert) q n).trans (divEqCross (crossCert cert) (ofNatNe (rpow (powSide cert) q n).den_nz) (intPowNe b n hb) ec)
end Peanlib.RatPowerCrossSupport
#print axioms Peanlib.RatPowerCrossSupport.powSide
#print axioms Peanlib.RatPowerCrossSupport.crossCert
#print axioms Peanlib.RatPowerCrossSupport.natPowMul
#print axioms Peanlib.RatPowerCrossSupport.intPowMul
#print axioms Peanlib.RatPowerCrossSupport.fractionPow
