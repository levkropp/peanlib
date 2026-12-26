import Replay
import PythagoreanBaseSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096
namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA
theorem PythagoreanTriple_even_odd_of_coprime {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) : a%2=0∧b%2=1∨a%2=1∧b%2=0 := by
  have C : PyCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no claim)
    · intro a b c h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>no (claim a b c h)))
    · intro a b c k h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>no (claim a b c k h))))
    · intro a b c k nz h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>no (claim a b c k nz h)))))
    · intro a h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>no (claim a h))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a b h no))))))
    · intro a b c h cp
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a b c h cp no)))))))
    · intro r h nz
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>no (claim r h nz)))))))))
    · intro a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>claim a h no)))))))))
    · intro a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim a h no))))))))))
    · intro a h
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a h)))))))))))
    · intro a b c r t h cp hr ht no1 no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ claim=>claim a b c r t h cp hr ht no1 no)))))))))))
  exact primitiveParityCF C h hc
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.even_odd_of_coprime
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_even_odd_of_coprime
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.even_odd_of_coprime"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_even_odd_of_coprime
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.even_odd_of_coprime: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.even_odd_of_coprime"
