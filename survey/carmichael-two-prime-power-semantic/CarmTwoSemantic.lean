import CarmTwoFormal
import CarmichaelSemantic
namespace Peanlib.CarmTwoSemantic
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView Peanlib.EulerHost Peanlib.CarmichaelSemantic
set_option maxHeartbeats 128000000
set_option maxRecDepth 32768
abbrev SubPA (n m k:Nat) := NPair (NLe m n → m+k=n) (NLe n m → k=0)
abbrev Raw := ∀ {n:Nat}, n≠2 → ArithmeticFunction.carmichael (2^n)=2^(n-2)
abbrev Coded := ∀ n m l k e, n≠2 → PowPA 2 n m → LamPA m l → SubPA n 2 k → PowPA 2 k e → l=e
theorem codedTarget : Coded := by
  apply Stable.take
  intro no
  exact Peanlib.CarmTwoFormal.exportedNegative (fun h _ => no h)
theorem rawToCoded (h:Raw) : Coded := by
  intro n m l k e hn hm hl hk he
  have em := powerGraphValue 2 n m hm
  have el := codedUnique m l _ hl (nativeLambdaGraph m)
  have ek := (nsubIff n 2 k).mp hk
  have ee := powerGraphValue 2 k e he
  rw [el,em,ee,ek]
  exact h hn
theorem codedToRaw (h:Coded) : Raw := by
  intro n hn
  exact h n _ _ _ _ hn (powerWitness app 2 n) (nativeLambdaGraph (2^n)) ((nsubIff n 2 _).mpr rfl) (powerWitness app 2 (n-2))
theorem semantic : Raw ↔ Coded := ⟨rawToCoded,codedToRaw⟩
end Peanlib.CarmTwoSemantic
#print axioms Peanlib.CarmTwoSemantic.codedTarget
#print axioms Peanlib.CarmTwoSemantic.rawToCoded
#print axioms Peanlib.CarmTwoSemantic.codedToRaw
#print axioms Peanlib.CarmTwoSemantic.semantic
