import Replay
import PellSecondSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem xy_succ_succ {a:Nat} (a1:1<a) (n:Nat) : xnClean a a1 (n+2)+xnClean a a1 n=2*a*xnClean a a1 (n+1) ∧ ynClean a a1 (n+2)+ynClean a a1 n=2*a*ynClean a a1 (n+1) := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact secondCF C a a1 n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xy_succ_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xy_succ_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xy_succ_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xy_succ_succ
 unless ax.isEmpty do throwError "Axioms in Pell.xy_succ_succ: {ax}"
 logInfo "exact zero-axiom: Pell.xy_succ_succ"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem xn_succ_succ {a:Nat} (a1:1<a) (n:Nat) : xnClean a a1 (n+2)+xnClean a a1 n=2*a*xnClean a a1 (n+1) := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact (secondCF C a a1 n).1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xn_succ_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xn_succ_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xn_succ_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xn_succ_succ
 unless ax.isEmpty do throwError "Axioms in Pell.xn_succ_succ: {ax}"
 logInfo "exact zero-axiom: Pell.xn_succ_succ"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem yn_succ_succ {a:Nat} (a1:1<a) (n:Nat) : ynClean a a1 (n+2)+ynClean a a1 n=2*a*ynClean a a1 (n+1) := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact (secondCF C a a1 n).2
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.yn_succ_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.yn_succ_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.yn_succ_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.yn_succ_succ
 unless ax.isEmpty do throwError "Axioms in Pell.yn_succ_succ: {ax}"
 logInfo "exact zero-axiom: Pell.yn_succ_succ"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem xz_succ_succ {a:Nat} (a1:1<a) (n:Nat) : xzClean a a1 (n+2)=Int.ofNat (2*a)*xzClean a a1 (n+1)-xzClean a a1 n := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact (secondIntCF C a a1 n).1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xz_succ_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xz_succ_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xz_succ_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xz_succ_succ
 unless ax.isEmpty do throwError "Axioms in Pell.xz_succ_succ: {ax}"
 logInfo "exact zero-axiom: Pell.xz_succ_succ"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem yz_succ_succ {a:Nat} (a1:1<a) (n:Nat) : yzClean a a1 (n+2)=Int.ofNat (2*a)*yzClean a a1 (n+1)-yzClean a a1 n := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact (secondIntCF C a a1 n).2
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.yz_succ_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.yz_succ_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.yz_succ_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.yz_succ_succ
 unless ax.isEmpty do throwError "Axioms in Pell.yz_succ_succ: {ax}"
 logInfo "exact zero-axiom: Pell.yz_succ_succ"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem pellZd_succ_succ {a:Nat} (a1:1<a) (n:Nat) : pAdd (pellZdClean a a1 (n+2)) (pellZdClean a a1 n)=pMul ⟨Int.ofNat (2*a),0⟩ (pellZdClean a a1 (n+1)) := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact secondZdCF C a a1 n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.pellZd_succ_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.pellZd_succ_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.pellZd_succ_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.pellZd_succ_succ
 unless ax.isEmpty do throwError "Axioms in Pell.pellZd_succ_succ: {ax}"
 logInfo "exact zero-axiom: Pell.pellZd_succ_succ"
