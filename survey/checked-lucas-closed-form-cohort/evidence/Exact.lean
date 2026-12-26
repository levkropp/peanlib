import LLClosedPower
namespace Peanlib.LLClosedExact
open LLClosedBase.ScopeListSum Peanlib.LLClosedPower
theorem exact : ∀ {q:Nat} (i:Nat), llXIntCast q (cleanLLPlain i)=llXAdd q (power q false (Nat.pow 2 i)) (power q true (Nat.pow 2 i)) :=
  fun {q} i=>finalNormalized q i
#print axioms exact
end Peanlib.LLClosedExact
