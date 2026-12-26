import Replay
import PellOrderSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellOrder Peanlib.Compare
theorem x_pos {a:Nat} (a1:1<a) (n:Nat) : 0<xnClean a a1 n := by
  have C : OrderCert := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f0 _ => f0 a d n no)
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d a1 n x y p no))
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d a1 n x y p no)))
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => f3 a d a1 n x y p no))))
    · intro a d a1 n m x y z w mn p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => t3 a d a1 n m x y z w mn p q no))))
  exact xposCF C a a1 n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.x_pos
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.x_pos
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.x_pos"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.x_pos
 unless ax.isEmpty do throwError "Axioms in Pell.x_pos: {ax}"
 logInfo "exact zero-axiom: Pell.x_pos"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellOrder Peanlib.Compare
theorem n_lt_xn {a:Nat} (a1:1<a) (n:Nat) : n<xnClean a a1 n := by
  have C : OrderCert := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f0 _ => f0 a d n no)
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d a1 n x y p no))
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d a1 n x y p no)))
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => f3 a d a1 n x y p no))))
    · intro a d a1 n m x y z w mn p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => t3 a d a1 n m x y z w mn p q no))))
  exact xgtCF C a a1 n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.n_lt_xn
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.n_lt_xn
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.n_lt_xn"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.n_lt_xn
 unless ax.isEmpty do throwError "Axioms in Pell.n_lt_xn: {ax}"
 logInfo "exact zero-axiom: Pell.n_lt_xn"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellOrder Peanlib.Compare
theorem yn_ge_n {a:Nat} (a1:1<a) (n:Nat) : n≤ynClean a a1 n := by
  have C : OrderCert := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f0 _ => f0 a d n no)
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d a1 n x y p no))
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d a1 n x y p no)))
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => f3 a d a1 n x y p no))))
    · intro a d a1 n m x y z w mn p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => t3 a d a1 n m x y z w mn p q no))))
  exact ygeCF C a a1 n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.yn_ge_n
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.yn_ge_n
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.yn_ge_n"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.yn_ge_n
 unless ax.isEmpty do throwError "Axioms in Pell.yn_ge_n: {ax}"
 logInfo "exact zero-axiom: Pell.yn_ge_n"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellOrder Peanlib.Compare
theorem strictMono_x {a:Nat} (a1:1<a) : ∀ {m n:Nat}, m<n→xnClean a a1 m<xnClean a a1 n := by
  have C : OrderCert := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f0 _ => f0 a d n no)
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d a1 n x y p no))
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d a1 n x y p no)))
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => f3 a d a1 n x y p no))))
    · intro a d a1 n m x y z w mn p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => t3 a d a1 n m x y z w mn p q no))))
  intro m n mn
  exact (monoCF C a a1 mn).1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.strictMono_x
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.strictMono_x
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.strictMono_x"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.strictMono_x
 unless ax.isEmpty do throwError "Axioms in Pell.strictMono_x: {ax}"
 logInfo "exact zero-axiom: Pell.strictMono_x"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellOrder Peanlib.Compare
theorem strictMono_y {a:Nat} (a1:1<a) : ∀ {m n:Nat}, m<n→ynClean a a1 m<ynClean a a1 n := by
  have C : OrderCert := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f0 _ => f0 a d n no)
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d a1 n x y p no))
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d a1 n x y p no)))
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => f3 a d a1 n x y p no))))
    · intro a d a1 n m x y z w mn p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => t3 a d a1 n m x y z w mn p q no))))
  intro m n mn
  exact (monoCF C a a1 mn).2
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.strictMono_y
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.strictMono_y
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.strictMono_y"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.strictMono_y
 unless ax.isEmpty do throwError "Axioms in Pell.strictMono_y: {ax}"
 logInfo "exact zero-axiom: Pell.strictMono_y"
