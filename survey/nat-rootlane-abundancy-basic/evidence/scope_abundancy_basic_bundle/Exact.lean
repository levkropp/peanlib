import Replay
import DivisorView
namespace Peanlib.AbundancyExact
open Peanlib.ScopeListSum Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
abbrev cleanA (n:Nat) := n<properPlainSum n
abbrev cleanD (n:Nat) := properPlainSum n<n
theorem notIff {P Q:Prop} (h:P↔Q) : (¬P) ↔ ¬Q := ⟨fun n q=>n (h.mpr q),fun n p=>n (h.mp p)⟩
theorem pIff (n:Nat) : NPair (properPlainSum n=n) (NLt 0 n) ↔ cleanPerfect n := nAndIff Iff.rfl (nLtIff _ _)
theorem classDef : ∀ {n:Nat}, n≠0 → (cleanD n ↔ ¬cleanA n ∧ ¬cleanPerfect n) := by
  intro n hn
  apply Stable.take
  intro deny
  apply Replay.exportedNegative
  intro law rest
  exact deny ((nBiIff (nLtIff (properPlainSum n) n) (nAndIff (notIff (nLtIff n (properPlainSum n))) (notIff (pIff n)))).mp (law n (properPlainSum n) hn))
theorem classPerfect : ∀ {n:Nat}, 0≠n → (cleanPerfect n ↔ ¬cleanA n ∧ ¬cleanD n) := by
  intro n hn
  apply Stable.take
  intro deny
  apply Replay.exportedNegative
  intro ignored rest
  apply rest
  intro law rest
  exact deny ((nBiIff (pIff n) (nAndIff (notIff (nLtIff n (properPlainSum n))) (notIff (nLtIff (properPlainSum n) n)))).mp (law n (properPlainSum n) (fun h=>hn h.symm)))
theorem classAb : ∀ {n:Nat}, 0≠n → (cleanA n ↔ ¬cleanPerfect n ∧ ¬cleanD n) := by
  intro n hn
  apply Stable.take
  intro deny
  apply Replay.exportedNegative
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact deny ((nBiIff (nLtIff n (properPlainSum n)) (nAndIff (notIff (pIff n)) (notIff (nLtIff (properPlainSum n) n)))).mp (law n (properPlainSum n) (fun h=>hn h.symm)))
theorem classTrich : ∀ {n:Nat}, 0≠n → cleanD n ∨ cleanA n ∨ cleanPerfect n := by
  intro n hn
  apply Stable.take
  intro deny
  apply Replay.exportedNegative
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact deny ((nOrIff (nLtIff (properPlainSum n) n) (nOrIff (nLtIff n (properPlainSum n)) (pIff n))).mp (law n (properPlainSum n) (fun h=>hn h.symm)))
theorem defPos : ∀ {n:Nat}, cleanD n → 0<n := by
  intro n h
  apply (nLtIff _ _).mp
  intro deny
  apply Replay.exportedNegative
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact law n (properPlainSum n) ((nLtIff _ _).mpr h) deny
theorem abPos : ∀ {n:Nat}, cleanA n → 0<n := by
  intro n h
  apply (nLtIff _ _).mp
  intro deny
  apply Replay.exportedNegative
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact law n (properPlainSum n) ((nLtIff _ _).mpr h) (fun e=>e.symm ▸ (show properPlainSum 0=0 from rfl)) deny
theorem abSum : ∀ {n:Nat}, cleanA n ↔ 2*n<divisorPlainSum n := by
  intro n
  apply Stable.take
  intro deny
  apply Replay.exportedNegative
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro self rest
  apply rest
  intro law rest
  exact deny ((nBiIff (nLtIff n (properPlainSum n)) (nLtIff _ _)).mp (law n (properPlainSum n) (divisorPlainSum n) (divisorPlainSumProperAdd self n)))
theorem notDef0 : ¬cleanD 0 := by
  intro h
  apply Replay.exportedNegative
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact law ((nLtIff 0 0).mpr h)
theorem notAb0 : ¬cleanA 0 := by
  intro h
  apply Replay.exportedNegative
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact law ((nLtIff 0 0).mpr h)
theorem defOne : cleanD 1 := by
  apply (nLtIff 0 1).mp
  intro deny
  apply Replay.exportedNegative
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact law deny
theorem defTwo : cleanD 2 := by
  apply (nLtIff 1 2).mp
  intro deny
  apply Replay.exportedNegative
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact law deny
theorem defThree : cleanD 3 := by
  apply (nLtIff 1 3).mp
  intro deny
  apply Replay.exportedNegative
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro law rest
  exact law deny
theorem abTwelve : cleanA 12 := by
  apply (nLtIff 12 16).mp
  intro deny
  apply Replay.exportedNegative
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored rest
  apply rest
  intro ignored law
  exact law deny
end Peanlib.AbundancyExact
#print axioms Peanlib.AbundancyExact.classDef
#print axioms Peanlib.AbundancyExact.classPerfect
#print axioms Peanlib.AbundancyExact.classAb
#print axioms Peanlib.AbundancyExact.classTrich
#print axioms Peanlib.AbundancyExact.defPos
#print axioms Peanlib.AbundancyExact.abPos
#print axioms Peanlib.AbundancyExact.abSum
#print axioms Peanlib.AbundancyExact.notDef0
#print axioms Peanlib.AbundancyExact.notAb0
#print axioms Peanlib.AbundancyExact.defOne
#print axioms Peanlib.AbundancyExact.defTwo
#print axioms Peanlib.AbundancyExact.defThree
#print axioms Peanlib.AbundancyExact.abTwelve
