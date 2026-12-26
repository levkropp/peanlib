import JacobiZeroNative
import Mathlib.NumberTheory.LegendreSymbol.Basic
namespace Peanlib.JacobiZeroGcd
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative Peanlib.LegendreGateway Peanlib.JacobiNative Peanlib.LegendreSignedNative Peanlib.JacobiSignedNative Peanlib.JacobiZeroNative
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
theorem signedBalanceIff (p:Nat) (a:Int) : CongPA p (posPart a) (negPart a) ↔ p∣a.natAbs := by
  refine (nModEqIff p (posPart a) (negPart a)).trans ?_
  cases a with
  | ofNat n =>
    change n%p=0%p ↔ p∣n
    rw [Nat.zero_mod]
    exact (Peanlib.Compare.dvdMod _ _).symm
  | negSucc n =>
    change 0%p=n.succ%p ↔ p∣n.succ
    rw [Nat.zero_mod]
    exact ⟨fun e=>(Peanlib.Compare.dvdMod _ _).mpr e.symm,fun h=>((Peanlib.Compare.dvdMod _ _).mp h).symm⟩

theorem commonIff (a:Int) (n:Nat) : Common (posPart a) (negPart a) n ↔ a.gcd (Int.ofNat n) ≠1 := by
  constructor
  · intro hc heq
    apply hc
    intro p hp
    apply hp
    intro prime rest
    apply rest
    intro hd hm
    have hp' : Nat.Prime p := primePAValue p prime
    have hA := (signedBalanceIff p a).mp hm
    have hv : p∣n := (nDvdIff _ _).mp hd
    have hdvd : p∣a.gcd (Int.ofNat n) := Nat.dvd_gcd hA hv
    exact hp'.ne_one (Nat.dvd_one.mp (heq ▸ hdvd))
  · intro h reject
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    apply reject p
    intro no
    apply no (primePAFromValue p hp)
    intro deny
    exact deny ((nDvdIff _ _).mpr (Nat.dvd_trans hd (Int.gcd_dvd_natAbs_right a (Int.ofNat n))))
      ((signedBalanceIff p a).mpr (Nat.dvd_trans hd (Int.gcd_dvd_natAbs_left a (Int.ofNat n))))
end Peanlib.JacobiZeroGcd
#print axioms Peanlib.JacobiZeroGcd.signedBalanceIff
#print axioms Peanlib.JacobiZeroGcd.commonIff
