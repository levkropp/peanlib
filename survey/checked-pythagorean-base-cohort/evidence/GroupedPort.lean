import Replay
import PythagoreanBaseSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096
namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA
theorem sq_ne_two_fin_zmod_four (a:Fin 4) : fin4Square a ≠ (⟨2,by decide⟩:Fin 4) := by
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
  exact fin4SqNeTwo C a
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``sq_ne_two_fin_zmod_four
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.sq_ne_two_fin_zmod_four
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: sq_ne_two_fin_zmod_four"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.sq_ne_two_fin_zmod_four
 unless ax.isEmpty do throwError "Axioms in sq_ne_two_fin_zmod_four: {ax}"
 logInfo "exact zero-axiom: sq_ne_two_fin_zmod_four"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA
theorem Int_sq_ne_two_mod_four (a:Int) : a*a%4≠2 := by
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
  exact sqNotTwoCF C a
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Int.sq_ne_two_mod_four
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Int_sq_ne_two_mod_four
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.sq_ne_two_mod_four"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Int_sq_ne_two_mod_four
 unless ax.isEmpty do throwError "Axioms in Int.sq_ne_two_mod_four: {ax}"
 logInfo "exact zero-axiom: Int.sq_ne_two_mod_four"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA
theorem pythagoreanTriple_comm {a b c:Int} : ZTriple a b c↔ZTriple b a c := by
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
  exact ⟨commCF C,commCF C⟩
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``pythagoreanTriple_comm
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.pythagoreanTriple_comm
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: pythagoreanTriple_comm"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.pythagoreanTriple_comm
 unless ax.isEmpty do throwError "Axioms in pythagoreanTriple_comm: {ax}"
 logInfo "exact zero-axiom: pythagoreanTriple_comm"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA
theorem PythagoreanTriple_zero : ZTriple 0 0 0 := by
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
  exact zeroCF C
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.zero
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_zero
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.zero"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_zero
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.zero: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.zero"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA
theorem PythagoreanTriple_eq {a b c:Int} (h:ZTriple a b c) : a*a+b*b=c*c := by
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
  exact commCF C (commCF C h)
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.eq
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_eq
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.eq"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_eq
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.eq: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.eq"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA
theorem PythagoreanTriple_symm {a b c:Int} (h:ZTriple a b c) : ZTriple b a c := by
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
  exact commCF C h
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.symm
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_symm
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.symm"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_symm
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.symm: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.symm"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA
theorem PythagoreanTriple_mul {a b c:Int} (h:ZTriple a b c) (k:Int) : ZTriple (k*a) (k*b) (k*c) := by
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
  exact scaleCF C h k
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.mul
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_mul
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.mul"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_mul
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.mul: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.mul"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA
theorem PythagoreanTriple_mul_iff {a b c:Int} (k:Int) (hk:k≠0) : ZTriple (k*a) (k*b) (k*c)↔ZTriple a b c := by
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
  exact ⟨unscaleCF C k hk,fun h=>scaleCF C h k⟩
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.mul_iff
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_mul_iff
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.mul_iff"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_mul_iff
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.mul_iff: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.mul_iff"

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

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA
theorem PythagoreanTriple_ne_zero_of_coprime {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) : c≠0 := by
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
  exact nonzeroCF C h hc
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.ne_zero_of_coprime
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_ne_zero_of_coprime
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.ne_zero_of_coprime"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_ne_zero_of_coprime
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.ne_zero_of_coprime: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.ne_zero_of_coprime"
