import Replay
import PellPeriodSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPeriod Peanlib.Compare
theorem xn_modEq_x2n_add_lem {a:Nat} (a1:1<a) (n j:Nat) : xnClean a a1 n ∣ (a*a-1)*ynClean a a1 n*(ynClean a a1 n*xnClean a a1 j)+xnClean a a1 j := by
  have C : PeriodCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f0 _ => f0 a d n no)
    · intro a d n j x y u v prm h0 h1 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d n j x y u v prm h0 h1 no))
    · intro a d n j x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n j x y u v z w prm h0 h1 h2 no)))
    · intro a d n j k x y u v z w prm hk h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n j k x y u v z w prm hk h0 h1 h2 no))))
    · intro a d n j x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n j x y u v z w prm h0 h1 h2 no)))))
    · intro a d n j k r x y u v z w prm hk hr h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n j k r x y u v z w prm hk hr h0 h1 h2 no)))))
  exact dvdLemCF C a a1 n j
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xn_modEq_x2n_add_lem
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xn_modEq_x2n_add_lem
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xn_modEq_x2n_add_lem"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xn_modEq_x2n_add_lem
 unless ax.isEmpty do throwError "Axioms in Pell.xn_modEq_x2n_add_lem: {ax}"
 logInfo "exact zero-axiom: Pell.xn_modEq_x2n_add_lem"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPeriod Peanlib.Compare
theorem xn_modEq_x2n_add {a:Nat} (a1:1<a) (n j:Nat) : sameMod (xnClean a a1 n) (xnClean a a1 (2*n+j)+xnClean a a1 j) 0 := by
  have C : PeriodCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f0 _ => f0 a d n no)
    · intro a d n j x y u v prm h0 h1 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d n j x y u v prm h0 h1 no))
    · intro a d n j x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n j x y u v z w prm h0 h1 h2 no)))
    · intro a d n j k x y u v z w prm hk h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n j k x y u v z w prm hk h0 h1 h2 no))))
    · intro a d n j x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n j x y u v z w prm h0 h1 h2 no)))))
    · intro a d n j k r x y u v z w prm hk hr h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n j k r x y u v z w prm hk hr h0 h1 h2 no)))))
  exact add2CF C a a1 n j
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xn_modEq_x2n_add
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xn_modEq_x2n_add
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xn_modEq_x2n_add"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xn_modEq_x2n_add
 unless ax.isEmpty do throwError "Axioms in Pell.xn_modEq_x2n_add: {ax}"
 logInfo "exact zero-axiom: Pell.xn_modEq_x2n_add"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPeriod Peanlib.Compare
theorem xn_modEq_x2n_sub_lem {a:Nat} (a1:1<a) {n j:Nat} (h:j≤n) : sameMod (xnClean a a1 n) (xnClean a a1 (2*n-j)+xnClean a a1 j) 0 := by
  have C : PeriodCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f0 _ => f0 a d n no)
    · intro a d n j x y u v prm h0 h1 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d n j x y u v prm h0 h1 no))
    · intro a d n j x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n j x y u v z w prm h0 h1 h2 no)))
    · intro a d n j k x y u v z w prm hk h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n j k x y u v z w prm hk h0 h1 h2 no))))
    · intro a d n j x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n j x y u v z w prm h0 h1 h2 no)))))
    · intro a d n j k r x y u v z w prm hk hr h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n j k r x y u v z w prm hk hr h0 h1 h2 no)))))
  exact sub2LemCF C a a1 h
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xn_modEq_x2n_sub_lem
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xn_modEq_x2n_sub_lem
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xn_modEq_x2n_sub_lem"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xn_modEq_x2n_sub_lem
 unless ax.isEmpty do throwError "Axioms in Pell.xn_modEq_x2n_sub_lem: {ax}"
 logInfo "exact zero-axiom: Pell.xn_modEq_x2n_sub_lem"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPeriod Peanlib.Compare
theorem xn_modEq_x2n_sub {a:Nat} (a1:1<a) {n j:Nat} (h:j≤2*n) : sameMod (xnClean a a1 n) (xnClean a a1 (2*n-j)+xnClean a a1 j) 0 := by
  have C : PeriodCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f0 _ => f0 a d n no)
    · intro a d n j x y u v prm h0 h1 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d n j x y u v prm h0 h1 no))
    · intro a d n j x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n j x y u v z w prm h0 h1 h2 no)))
    · intro a d n j k x y u v z w prm hk h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n j k x y u v z w prm hk h0 h1 h2 no))))
    · intro a d n j x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n j x y u v z w prm h0 h1 h2 no)))))
    · intro a d n j k r x y u v z w prm hk hr h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n j k r x y u v z w prm hk hr h0 h1 h2 no)))))
  exact sub2CF C a a1 h
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xn_modEq_x2n_sub
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xn_modEq_x2n_sub
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xn_modEq_x2n_sub"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xn_modEq_x2n_sub
 unless ax.isEmpty do throwError "Axioms in Pell.xn_modEq_x2n_sub: {ax}"
 logInfo "exact zero-axiom: Pell.xn_modEq_x2n_sub"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPeriod Peanlib.Compare
theorem xn_modEq_x4n_add {a:Nat} (a1:1<a) (n j:Nat) : sameMod (xnClean a a1 n) (xnClean a a1 (4*n+j)) (xnClean a a1 j) := by
  have C : PeriodCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f0 _ => f0 a d n no)
    · intro a d n j x y u v prm h0 h1 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d n j x y u v prm h0 h1 no))
    · intro a d n j x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n j x y u v z w prm h0 h1 h2 no)))
    · intro a d n j k x y u v z w prm hk h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n j k x y u v z w prm hk h0 h1 h2 no))))
    · intro a d n j x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n j x y u v z w prm h0 h1 h2 no)))))
    · intro a d n j k r x y u v z w prm hk hr h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n j k r x y u v z w prm hk hr h0 h1 h2 no)))))
  exact add4CF C a a1 n j
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xn_modEq_x4n_add
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xn_modEq_x4n_add
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xn_modEq_x4n_add"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xn_modEq_x4n_add
 unless ax.isEmpty do throwError "Axioms in Pell.xn_modEq_x4n_add: {ax}"
 logInfo "exact zero-axiom: Pell.xn_modEq_x4n_add"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPeriod Peanlib.Compare
theorem xn_modEq_x4n_sub {a:Nat} (a1:1<a) {n j:Nat} (h:j≤2*n) : sameMod (xnClean a a1 n) (xnClean a a1 (4*n-j)) (xnClean a a1 j) := by
  have C : PeriodCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f0 _ => f0 a d n no)
    · intro a d n j x y u v prm h0 h1 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d n j x y u v prm h0 h1 no))
    · intro a d n j x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n j x y u v z w prm h0 h1 h2 no)))
    · intro a d n j k x y u v z w prm hk h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n j k x y u v z w prm hk h0 h1 h2 no))))
    · intro a d n j x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n j x y u v z w prm h0 h1 h2 no)))))
    · intro a d n j k r x y u v z w prm hk hr h0 h1 h2 no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n j k r x y u v z w prm hk hr h0 h1 h2 no)))))
  exact sub4CF C a a1 h
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xn_modEq_x4n_sub
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xn_modEq_x4n_sub
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xn_modEq_x4n_sub"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xn_modEq_x4n_sub
 unless ax.isEmpty do throwError "Axioms in Pell.xn_modEq_x4n_sub: {ax}"
 logInfo "exact zero-axiom: Pell.xn_modEq_x4n_sub"
