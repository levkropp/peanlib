import QRSquareFormalLinks
import QRNative
namespace Peanlib.QRSquareExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
abbrev OneLaw := ∀ p q:Nat,PrimePA p→PrimePA q→nRem p 4 1→q≠2→SquareIff p q
abbrev ThreeLaw := ∀ p q:Nat,PrimePA p→PrimePA q→nRem p 4 3→nRem q 4 3→p≠q→
  NPair (SquarePA p q→(SquarePA q p→False)) ((SquarePA q p→False)→SquarePA p q)
abbrev CorollaryLaw := NPair OneLaw ThreeLaw
theorem checkedCorollaries : CorollaryLaw := Peanlib.QRSquareLinks.exportedNegative

theorem exists_sq_eq_prime_iff_of_mod_four_eq_one (p q : Nat) [hp : Fact (factorPrime p)] [hq : Fact (factorPrime q)]
    (hp1 : p % 4 = 1) (hq1 : q ≠ 2) :
    cleanSquare p (zcast p q) ↔ cleanSquare q (zcast q p) := by
  have pp:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp.out)
  have qp:0<q:=Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hq.out)
  constructor
  · intro hs
    apply squareNatFrom q p qp
    intro reject
    apply checkedCorollaries
    intro first _
    apply first p q (primePAFromValue _ hp.out) (primePAFromValue _ hq.out) ((nmodIff _ _ _).mpr hp1.symm) hq1
    intro forward _
    exact forward (squareNatTo p q pp hs) reject
  · intro hs
    apply squareNatFrom p q pp
    intro reject
    apply checkedCorollaries
    intro first _
    apply first p q (primePAFromValue _ hp.out) (primePAFromValue _ hq.out) ((nmodIff _ _ _).mpr hp1.symm) hq1
    intro _ backward
    exact backward (squareNatTo q p qp hs) reject

theorem exists_sq_eq_prime_iff_of_mod_four_eq_three (p q : Nat) [hp : Fact (factorPrime p)] [hq : Fact (factorPrime q)]
    (hp3 : p % 4 = 3) (hq3 : q % 4 = 3) (hpq : p ≠ q) :
    cleanSquare p (zcast p q) ↔ ¬ cleanSquare q (zcast q p) := by
  have pp:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp.out)
  have qp:0<q:=Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hq.out)
  constructor
  · intro hs hqSq
    apply checkedCorollaries
    intro _ second
    apply second p q (primePAFromValue _ hp.out) (primePAFromValue _ hq.out) ((nmodIff _ _ _).mpr hp3.symm) ((nmodIff _ _ _).mpr hq3.symm) hpq
    intro forward _
    exact forward (squareNatTo p q pp hs) (squareNatTo q p qp hqSq)
  · intro hqNot
    apply squareNatFrom p q pp
    intro reject
    apply checkedCorollaries
    intro _ second
    apply second p q (primePAFromValue _ hp.out) (primePAFromValue _ hq.out) ((nmodIff _ _ _).mpr hp3.symm) ((nmodIff _ _ _).mpr hq3.symm) hpq
    intro _ backward
    exact backward (fun h=>hqNot (squareNatFrom q p qp h)) reject
end Peanlib.QRSquareExact
#print axioms Peanlib.QRSquareExact.checkedCorollaries
#print axioms Peanlib.QRSquareExact.exists_sq_eq_prime_iff_of_mod_four_eq_one
#print axioms Peanlib.QRSquareExact.exists_sq_eq_prime_iff_of_mod_four_eq_three
