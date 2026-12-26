import Replay
import PellCoprimeSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellCoprime Peanlib.Compare
theorem xy_coprime {a:Nat} (a1:1<a) (n:Nat) : Nat.Coprime (xnClean a a1 n) (ynClean a a1 n) := by
  have C : CoprimeCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d prm n x y h c hx hy
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ f=>no (f a d prm n x y h c hx hy))
  exact coprimeCF C a a1 n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xy_coprime
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xy_coprime
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xy_coprime"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xy_coprime
 unless ax.isEmpty do throwError "Axioms in Pell.xy_coprime: {ax}"
 logInfo "exact zero-axiom: Pell.xy_coprime"
