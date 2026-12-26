import Replay
import PellModularSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellModular Peanlib.Compare
theorem yn_modEq_a_sub_one {a:Nat} (a1:1<a) (n:Nat) : sameMod (a-1) (ynClean a a1 n) n := by
  have C : ModCert := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d m hp hd n x y h no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f a d m hp hd n x y h no))
    · intro a d hd n x y h no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun f _=>f a d hd n x y h no)))
    · intro a d b e m hp hq hm n x y z w hx hy no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun _ f=>f a d b e m hp hq hm n x y z w hx hy no)))
  exact modPredCF C a a1 n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.yn_modEq_a_sub_one
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.yn_modEq_a_sub_one
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.yn_modEq_a_sub_one"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.yn_modEq_a_sub_one
 unless ax.isEmpty do throwError "Axioms in Pell.yn_modEq_a_sub_one: {ax}"
 logInfo "exact zero-axiom: Pell.yn_modEq_a_sub_one"
