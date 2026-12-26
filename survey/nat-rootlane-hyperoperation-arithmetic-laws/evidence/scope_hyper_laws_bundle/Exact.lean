import LawsNative
namespace Peanlib.HyperArithmeticExact
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.HyperView Peanlib.HyperTraceView Peanlib.HyperPowerView Peanlib.HyperArithmeticView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev MathLaws :=
  (∀ m k:Nat, cleanHyper 1 m k=m+k) ∧
  (∀ m k:Nat, cleanHyper 2 m k=m*k) ∧
  (∀ m k:Nat, cleanHyper 3 m k=Nat.pow m k) ∧
  (∀ n m:Nat, cleanHyper (n+2) m 1=m) ∧
  (∀ n:Nat, cleanHyper (n+1) 2 2=4) ∧
  (∀ n k:Nat, cleanHyper (n+3) 1 k=1) ∧
  (∀ n k:Nat, cleanHyper (n+4) 0 k=parityChoice k)
theorem allMathLaws : MathLaws := by
  apply Stable.take; intro deny; apply Peanlib.HyperLawsNative.laws
  intro app rest; apply rest; intro pu rest; apply rest; intro b0 rest; apply rest; intro b1 rest; apply rest; intro b2 rest; apply rest; intro b3 rest; apply rest; intro rec rest
  apply rest; intro one rest; apply rest; intro two rest; apply rest; intro three rest; apply rest; intro self rest; apply rest; intro four rest; apply rest; intro highOne highZero
  have g := witnessGiven b0 b1 b2 b3 rec
  exact deny ⟨fun m k=>one m k _ (g m 1 k),
    fun m k=>two m k _ (g m 2 k),
    fun m k=>pu m k _ (Nat.pow m k) (three m k _ (g m 3 k)) (powerWitness app m k),
    fun n m=>self m n _ (g m (n+2) 1),
    fun n=>four n _ (g 2 (n+1) 2),
    fun n k=>highOne n k _ (g 1 (n+3) k),
    fun n k=>parityValue k _ (highZero n k _ (g 0 (n+4) k))⟩
theorem one : ∀ m k:Nat, cleanHyper 1 m k=m+k := allMathLaws.1
theorem two : ∀ m k:Nat, cleanHyper 2 m k=m*k := allMathLaws.2.1
theorem three : ∀ m k:Nat, cleanHyper 3 m k=Nat.pow m k := allMathLaws.2.2.1
theorem geTwoSelf : ∀ n m:Nat, cleanHyper (n+2) m 1=m := allMathLaws.2.2.2.1
theorem twoTwoFour : ∀ n:Nat, cleanHyper (n+1) 2 2=4 := allMathLaws.2.2.2.2.1
theorem highOne : ∀ n k:Nat, cleanHyper (n+3) 1 k=1 := allMathLaws.2.2.2.2.2.1
theorem highZero : ∀ n k:Nat, cleanHyper (n+4) 0 k=parityChoice k := allMathLaws.2.2.2.2.2.2
end Peanlib.HyperArithmeticExact
#print axioms Peanlib.HyperArithmeticExact.one
#print axioms Peanlib.HyperArithmeticExact.two
#print axioms Peanlib.HyperArithmeticExact.three
#print axioms Peanlib.HyperArithmeticExact.geTwoSelf
#print axioms Peanlib.HyperArithmeticExact.twoTwoFour
#print axioms Peanlib.HyperArithmeticExact.highOne
#print axioms Peanlib.HyperArithmeticExact.highZero
