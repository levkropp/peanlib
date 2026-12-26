import Replay
import BinaryCompareSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096
namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem PosNum_lt_to_nat {a b:PosNum} : pVal a<pVal b↔pLt a b := by
  have C : CmpCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a b e f h he hf no
      exact Replay.exportedNegative (fun claim _=>claim a b e f h he hf no)
    · intro a b e f h hef no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>claim a b e f h hef no))
    · intro a e h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>claim a e h no)))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>claim a b h no))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>claim a b h no)))))
    · intro a b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ claim=>claim a b no)))))
  exact pLtCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PosNum.lt_to_nat
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PosNum_lt_to_nat
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PosNum.lt_to_nat"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PosNum_lt_to_nat
 unless ax.isEmpty do throwError "Axioms in PosNum.lt_to_nat: {ax}"
 logInfo "exact zero-axiom: PosNum.lt_to_nat"
