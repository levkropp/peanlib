import Replay
import PellInvariantSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellInvariant Peanlib.Compare
theorem pell_eq {a:Nat} (a1:1<a) (n:Nat) : xnClean a a1 n*xnClean a a1 n-(a*a-1)*ynClean a a1 n*ynClean a a1 n=1 := by
  have C : InvCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d prm n x y h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ f=>no (f a d prm n x y h))
  exact natSubOne (normNatCF C a a1 n)
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.pell_eq
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.pell_eq
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.pell_eq"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.pell_eq
 unless ax.isEmpty do throwError "Axioms in Pell.pell_eq: {ax}"
 logInfo "exact zero-axiom: Pell.pell_eq"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellInvariant Peanlib.Compare
theorem pell_eqz {a:Nat} (a1:1<a) (n:Nat) : xzClean a a1 n*xzClean a a1 n-Int.ofNat (a*a-1)*yzClean a a1 n*yzClean a a1 n=1 := by
  have C : InvCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d prm n x y h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ f=>no (f a d prm n x y h))
  exact normIntCF C a a1 n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.pell_eqz
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.pell_eqz
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.pell_eqz"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.pell_eqz
 unless ax.isEmpty do throwError "Axioms in Pell.pell_eqz: {ax}"
 logInfo "exact zero-axiom: Pell.pell_eqz"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellInvariant Peanlib.Compare
theorem isPell_pellZd {a:Nat} (a1:1<a) (n:Nat) : isPellClean (pellZdClean a a1 n) := by
  have C : InvCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d prm n x y h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ f=>no (f a d prm n x y h))
  exact normIntCF C a a1 n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.isPell_pellZd
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.isPell_pellZd
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.isPell_pellZd"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.isPell_pellZd
 unless ax.isEmpty do throwError "Axioms in Pell.isPell_pellZd: {ax}"
 logInfo "exact zero-axiom: Pell.isPell_pellZd"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellInvariant Peanlib.Compare
theorem isPell_one {a:Nat} (a1:1<a) : isPellClean (⟨Int.ofNat a,1⟩:Zsqrtd (Int.ofNat (a*a-1))) := by
  have C : InvCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d prm n x y h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ f=>no (f a d prm n x y h))
  exact normOneCF C a a1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.isPell_one
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.isPell_one
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.isPell_one"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.isPell_one
 unless ax.isEmpty do throwError "Axioms in Pell.isPell_one: {ax}"
 logInfo "exact zero-axiom: Pell.isPell_one"
