import CarmLargeTotientFormal
import CarmichaelSemantic
namespace Peanlib.CarmLargeTotientSemantic
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView Peanlib.EulerHost Peanlib.CarmichaelSemantic
set_option maxHeartbeats 128000000
set_option maxRecDepth 32768
abbrev Raw := ∀ {n:Nat}, 3≤n → 2*ArithmeticFunction.carmichael (2^n)=(2^n).totient
abbrev Coded := ∀ n m l t, NLe 3 n → PowPA 2 n m → LamPA m l → CountPA m m t → 2*l=t
theorem codedTarget : Coded := by
  apply Stable.take
  intro no
  exact Peanlib.CarmLargeTotientFormal.exportedNegative (fun _ h=>no h)
theorem rawToCoded (h:Raw) : Coded := by
  intro n m l t hn hm hl ht
  have em:=powerGraphValue 2 n m hm
  have el:=codedUnique m l _ hl (nativeLambdaGraph m)
  have et:=totValue m t ht
  rw [el,et,em]
  exact h ((nLeIff _ _).mp hn)
theorem codedToRaw (h:Coded) : Raw := by
  intro n hn
  exact h n _ _ _ ((nLeIff _ _).mpr hn) (powerWitness app 2 n) (nativeLambdaGraph (2^n)) (totWitness app (2^n))
theorem semantic : Raw ↔ Coded := ⟨rawToCoded,codedToRaw⟩
end Peanlib.CarmLargeTotientSemantic
#print axioms Peanlib.CarmLargeTotientSemantic.codedTarget
#print axioms Peanlib.CarmLargeTotientSemantic.rawToCoded
#print axioms Peanlib.CarmLargeTotientSemantic.codedToRaw
#print axioms Peanlib.CarmLargeTotientSemantic.semantic
