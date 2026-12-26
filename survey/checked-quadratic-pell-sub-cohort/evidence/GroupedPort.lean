import Replay
import PellSubSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSub Peanlib.Compare
theorem xz_sub {a:Nat} (a1:1<a) {m n:Nat} (h:n≤m) : xzClean a a1 (m-n)=xzClean a a1 m*xzClean a a1 n-Int.ofNat (a*a-1)*yzClean a a1 m*yzClean a a1 n := by
  have C : SubCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d m n k x y u v z w prm hk hx hy hz no
      exact Replay.exportedNegative (fun _ f=>f a d m n k x y u v z w prm hk hx hy hz no)
  exact (subIntCF C a a1 h).1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xz_sub
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xz_sub
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xz_sub"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xz_sub
 unless ax.isEmpty do throwError "Axioms in Pell.xz_sub: {ax}"
 logInfo "exact zero-axiom: Pell.xz_sub"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSub Peanlib.Compare
theorem yz_sub {a:Nat} (a1:1<a) {m n:Nat} (h:n≤m) : yzClean a a1 (m-n)=xzClean a a1 n*yzClean a a1 m-xzClean a a1 m*yzClean a a1 n := by
  have C : SubCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d m n k x y u v z w prm hk hx hy hz no
      exact Replay.exportedNegative (fun _ f=>f a d m n k x y u v z w prm hk hx hy hz no)
  exact (subIntCF C a a1 h).2
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.yz_sub
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.yz_sub
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.yz_sub"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.yz_sub
 unless ax.isEmpty do throwError "Axioms in Pell.yz_sub: {ax}"
 logInfo "exact zero-axiom: Pell.yz_sub"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSub Peanlib.Compare
theorem pellZd_sub {a:Nat} (a1:1<a) {m n:Nat} (h:n≤m) : pellZdClean a a1 (m-n)=pMul (pellZdClean a a1 m) (pStar (pellZdClean a a1 n)) := by
  have C : SubCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d m n k x y u v z w prm hk hx hy hz no
      exact Replay.exportedNegative (fun _ f=>f a d m n k x y u v z w prm hk hx hy hz no)
  exact subZdCF C a a1 h
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.pellZd_sub
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.pellZd_sub
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.pellZd_sub"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.pellZd_sub
 unless ax.isEmpty do throwError "Axioms in Pell.pellZd_sub: {ax}"
 logInfo "exact zero-axiom: Pell.pellZd_sub"
