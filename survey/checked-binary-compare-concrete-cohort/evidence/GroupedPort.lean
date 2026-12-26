import Replay
import BinaryCompareSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096
namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem PosNum_cmp_to_nat (a b:PosNum) : pSound a b := by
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
  exact pCmp C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PosNum.cmp_to_nat
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PosNum_cmp_to_nat
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PosNum.cmp_to_nat"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PosNum_cmp_to_nat
 unless ax.isEmpty do throwError "Axioms in PosNum.cmp_to_nat: {ax}"
 logInfo "exact zero-axiom: PosNum.cmp_to_nat"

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

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem PosNum_le_to_nat {a b:PosNum} : pVal a≤pVal b↔pLe a b := by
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
  exact pLeCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PosNum.le_to_nat
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PosNum_le_to_nat
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PosNum.le_to_nat"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PosNum_le_to_nat
 unless ax.isEmpty do throwError "Axioms in PosNum.le_to_nat: {ax}"
 logInfo "exact zero-axiom: PosNum.le_to_nat"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem PosNum_cmp_swap (a b:PosNum) : (pCmpClean a b).swap=pCmpClean b a := by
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
  exact pSwapCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PosNum.cmp_swap
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PosNum_cmp_swap
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PosNum.cmp_swap"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PosNum_cmp_swap
 unless ax.isEmpty do throwError "Axioms in PosNum.cmp_swap: {ax}"
 logInfo "exact zero-axiom: PosNum.cmp_swap"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem PosNum_cmp_eq (a b:PosNum) : pCmpClean a b=.eq↔a=b := by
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
  exact pEqCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PosNum.cmp_eq
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PosNum_cmp_eq
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PosNum.cmp_eq"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PosNum_cmp_eq
 unless ax.isEmpty do throwError "Axioms in PosNum.cmp_eq: {ax}"
 logInfo "exact zero-axiom: PosNum.cmp_eq"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem PosNum_le_iff_cmp {a b:PosNum} : pLe a b↔pCmpClean a b≠.gt := by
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
  exact pLeCmpCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PosNum.le_iff_cmp
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PosNum_le_iff_cmp
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PosNum.le_iff_cmp"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PosNum_le_iff_cmp
 unless ax.isEmpty do throwError "Axioms in PosNum.le_iff_cmp: {ax}"
 logInfo "exact zero-axiom: PosNum.le_iff_cmp"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem Num_cmp_to_nat (a b:Num) : nSound a b := by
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
  exact nCmp C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Num.cmp_to_nat
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Num_cmp_to_nat
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Num.cmp_to_nat"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Num_cmp_to_nat
 unless ax.isEmpty do throwError "Axioms in Num.cmp_to_nat: {ax}"
 logInfo "exact zero-axiom: Num.cmp_to_nat"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem Num_lt_to_nat {a b:Num} : nVal a<nVal b↔nLt a b := by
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
  exact nLtCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Num.lt_to_nat
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Num_lt_to_nat
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Num.lt_to_nat"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Num_lt_to_nat
 unless ax.isEmpty do throwError "Axioms in Num.lt_to_nat: {ax}"
 logInfo "exact zero-axiom: Num.lt_to_nat"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem Num_le_to_nat {a b:Num} : nVal a≤nVal b↔nLe a b := by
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
  exact nLeCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Num.le_to_nat
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Num_le_to_nat
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Num.le_to_nat"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Num_le_to_nat
 unless ax.isEmpty do throwError "Axioms in Num.le_to_nat: {ax}"
 logInfo "exact zero-axiom: Num.le_to_nat"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem Num_cmp_swap (a b:Num) : (nCmpClean a b).swap=nCmpClean b a := by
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
  exact nSwapCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Num.cmp_swap
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Num_cmp_swap
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Num.cmp_swap"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Num_cmp_swap
 unless ax.isEmpty do throwError "Axioms in Num.cmp_swap: {ax}"
 logInfo "exact zero-axiom: Num.cmp_swap"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem Num_cmp_eq (a b:Num) : nCmpClean a b=.eq↔a=b := by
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
  exact nEqCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Num.cmp_eq
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Num_cmp_eq
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Num.cmp_eq"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Num_cmp_eq
 unless ax.isEmpty do throwError "Axioms in Num.cmp_eq: {ax}"
 logInfo "exact zero-axiom: Num.cmp_eq"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem Num_le_iff_cmp {a b:Num} : nLe a b↔nCmpClean a b≠.gt := by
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
  exact nLeCmpCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Num.le_iff_cmp
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Num_le_iff_cmp
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Num.le_iff_cmp"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Num_le_iff_cmp
 unless ax.isEmpty do throwError "Axioms in Num.le_iff_cmp: {ax}"
 logInfo "exact zero-axiom: Num.le_iff_cmp"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem ZNum_cmp_to_int (a b:ZNum) : zSound a b := by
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
  exact zCmp C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``ZNum.cmp_to_int
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.ZNum_cmp_to_int
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZNum.cmp_to_int"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.ZNum_cmp_to_int
 unless ax.isEmpty do throwError "Axioms in ZNum.cmp_to_int: {ax}"
 logInfo "exact zero-axiom: ZNum.cmp_to_int"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem ZNum_lt_to_int {a b:ZNum} : zInt a<zInt b↔zLt a b := by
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
  exact zLtCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``ZNum.lt_to_int
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.ZNum_lt_to_int
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZNum.lt_to_int"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.ZNum_lt_to_int
 unless ax.isEmpty do throwError "Axioms in ZNum.lt_to_int: {ax}"
 logInfo "exact zero-axiom: ZNum.lt_to_int"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare
theorem ZNum_le_to_int {a b:ZNum} : zInt a≤zInt b↔zLe a b := by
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
  exact zLeCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``ZNum.le_to_int
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.ZNum_le_to_int
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZNum.le_to_int"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.ZNum_le_to_int
 unless ax.isEmpty do throwError "Axioms in ZNum.le_to_int: {ax}"
 logInfo "exact zero-axiom: ZNum.le_to_int"
