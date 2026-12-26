import SignedRootProof
namespace Peanlib.SignedRoot
open Peanlib.IntPrime Peanlib.IntUnit Peanlib.IntXgcd Peanlib.ZModInt Peanlib.SignedMagnitude Peanlib.SignedBits Peanlib.Compare
theorem sqGcdExact : ∀ {a b c:Int}, Int.gcd a b=1 → a*b=Int.pow c 2 → ∃ r:Int, a=Int.pow r 2 ∨ a= -Int.pow r 2 := by
  intro a b c hg h
  exact signedRootUpToSign Replay_divext_auto_8023228f2c6e6f69.exportedNegative a b c 2 (Nat.succ_pos 1) hg h
theorem sqCoprimeExact : ∀ {a b c:Int}, icoprimeX a b → a*b=Int.pow c 2 → ∃ r:Int, a=Int.pow r 2 ∨ a= -Int.pow r 2 := by
  intro a b c hp h
  exact sqGcdExact ((coprimeGcdSignedCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative a b).mp hp) h
theorem oddLeftExact : ∀ {a b c:Int}, icoprimeX a b → ∀ {k:Nat}, (∃ n:Nat,k=2*n+1) → a*b=Int.pow c k → ∃ r:Int, a=Int.pow r k := by
  intro a b c hp k hk h
  exact signedExtractionOddGcd Replay_divext_auto_8023228f2c6e6f69.exportedNegative a b c k hk ((coprimeGcdSignedCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative a b).mp hp) h
theorem oddRightExact : ∀ {a b c:Int}, icoprimeX a b → ∀ {k:Nat}, (∃ n:Nat,k=2*n+1) → a*b=Int.pow c k → ∃ r:Int, b=Int.pow r k := by
  intro a b c hp k hk h
  exact oddLeftExact ((icoprimeCommXCF a b).mp hp) hk ((intMulCommXCF b a).trans h)
theorem oddBothExact : ∀ {a b c:Int}, icoprimeX a b → ∀ {k:Nat}, (∃ n:Nat,k=2*n+1) → a*b=Int.pow c k → (∃ r:Int, a=Int.pow r k) ∧ (∃ r:Int, b=Int.pow r k) := by
  intro a b c hp k hk h
  exact ⟨oddLeftExact hp hk h,oddRightExact hp hk h⟩
end Peanlib.SignedRoot
#print axioms Peanlib.SignedRoot.sqGcdExact
#print axioms Peanlib.SignedRoot.sqCoprimeExact
#print axioms Peanlib.SignedRoot.oddLeftExact
#print axioms Peanlib.SignedRoot.oddRightExact
#print axioms Peanlib.SignedRoot.oddBothExact
