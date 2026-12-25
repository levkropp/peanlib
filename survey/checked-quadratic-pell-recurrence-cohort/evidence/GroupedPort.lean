import Replay
import PellRecurrenceSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem xn_zero {a:Nat} (a1:1<a) : xnClean a a1 0=1 := by
  have C : PellCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d no
      exact Replay.exportedNegative (fun f0 _ => f0 a d no)
    · intro a d x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d x y p no))
    · intro a d n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n x y p no)))
    · intro a d n no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n no))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n x y z w p q no)))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n x y z w p q no)))))
  exact (baseCF C a (a*a-1)).1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xn_zero
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xn_zero
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xn_zero"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xn_zero
 unless ax.isEmpty do throwError "Axioms in Pell.xn_zero: {ax}"
 logInfo "exact zero-axiom: Pell.xn_zero"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem yn_zero {a:Nat} (a1:1<a) : ynClean a a1 0=0 := by
  have C : PellCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d no
      exact Replay.exportedNegative (fun f0 _ => f0 a d no)
    · intro a d x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d x y p no))
    · intro a d n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n x y p no)))
    · intro a d n no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n no))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n x y z w p q no)))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n x y z w p q no)))))
  exact (baseCF C a (a*a-1)).2
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.yn_zero
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.yn_zero
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.yn_zero"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.yn_zero
 unless ax.isEmpty do throwError "Axioms in Pell.yn_zero: {ax}"
 logInfo "exact zero-axiom: Pell.yn_zero"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem xn_one {a:Nat} (a1:1<a) : xnClean a a1 1=a := by
  have C : PellCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d no
      exact Replay.exportedNegative (fun f0 _ => f0 a d no)
    · intro a d x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d x y p no))
    · intro a d n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n x y p no)))
    · intro a d n no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n no))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n x y z w p q no)))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n x y z w p q no)))))
  exact (oneCF C a (a*a-1)).1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xn_one
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xn_one
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xn_one"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xn_one
 unless ax.isEmpty do throwError "Axioms in Pell.xn_one: {ax}"
 logInfo "exact zero-axiom: Pell.xn_one"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem yn_one {a:Nat} (a1:1<a) : ynClean a a1 1=1 := by
  have C : PellCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d no
      exact Replay.exportedNegative (fun f0 _ => f0 a d no)
    · intro a d x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d x y p no))
    · intro a d n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n x y p no)))
    · intro a d n no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n no))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n x y z w p q no)))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n x y z w p q no)))))
  exact (oneCF C a (a*a-1)).2
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.yn_one
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.yn_one
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.yn_one"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.yn_one
 unless ax.isEmpty do throwError "Axioms in Pell.yn_one: {ax}"
 logInfo "exact zero-axiom: Pell.yn_one"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem xn_succ {a:Nat} (a1:1<a) (n:Nat) : xnClean a a1 (n+1)=xnClean a a1 n*a+(a*a-1)*ynClean a a1 n := by
  have C : PellCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d no
      exact Replay.exportedNegative (fun f0 _ => f0 a d no)
    · intro a d x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d x y p no))
    · intro a d n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n x y p no)))
    · intro a d n no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n no))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n x y z w p q no)))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n x y z w p q no)))))
  exact (nextCF C a (a*a-1) n).1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xn_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xn_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xn_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xn_succ
 unless ax.isEmpty do throwError "Axioms in Pell.xn_succ: {ax}"
 logInfo "exact zero-axiom: Pell.xn_succ"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem yn_succ {a:Nat} (a1:1<a) (n:Nat) : ynClean a a1 (n+1)=xnClean a a1 n+ynClean a a1 n*a := by
  have C : PellCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d no
      exact Replay.exportedNegative (fun f0 _ => f0 a d no)
    · intro a d x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d x y p no))
    · intro a d n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n x y p no)))
    · intro a d n no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n no))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n x y z w p q no)))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n x y z w p q no)))))
  exact (nextCF C a (a*a-1) n).2
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.yn_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.yn_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.yn_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.yn_succ
 unless ax.isEmpty do throwError "Axioms in Pell.yn_succ: {ax}"
 logInfo "exact zero-axiom: Pell.yn_succ"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem xz_succ {a:Nat} (a1:1<a) (n:Nat) : xzClean a a1 (n+1)=xzClean a a1 n*Int.ofNat a+Int.ofNat (a*a-1)*yzClean a a1 n := by
  have C : PellCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d no
      exact Replay.exportedNegative (fun f0 _ => f0 a d no)
    · intro a d x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d x y p no))
    · intro a d n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n x y p no)))
    · intro a d n no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n no))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n x y z w p q no)))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n x y z w p q no)))))
  exact congrArg Int.ofNat (nextCF C a (a*a-1) n).1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xz_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xz_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xz_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xz_succ
 unless ax.isEmpty do throwError "Axioms in Pell.xz_succ: {ax}"
 logInfo "exact zero-axiom: Pell.xz_succ"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem yz_succ {a:Nat} (a1:1<a) (n:Nat) : yzClean a a1 (n+1)=xzClean a a1 n+yzClean a a1 n*Int.ofNat a := by
  have C : PellCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d no
      exact Replay.exportedNegative (fun f0 _ => f0 a d no)
    · intro a d x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d x y p no))
    · intro a d n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n x y p no)))
    · intro a d n no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n no))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n x y z w p q no)))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n x y z w p q no)))))
  exact congrArg Int.ofNat (nextCF C a (a*a-1) n).2
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.yz_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.yz_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.yz_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.yz_succ
 unless ax.isEmpty do throwError "Axioms in Pell.yz_succ: {ax}"
 logInfo "exact zero-axiom: Pell.yz_succ"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem pell_val {a:Nat} (a1:1<a) (n:Nat) : pellClean a a1 n=(xnClean a a1 n,ynClean a a1 n) := by
  have C : PellCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d no
      exact Replay.exportedNegative (fun f0 _ => f0 a d no)
    · intro a d x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d x y p no))
    · intro a d n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n x y p no)))
    · intro a d n no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n no))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n x y z w p q no)))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n x y z w p q no)))))
  exact pairValCF C a (a*a-1) n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.pell_val
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.pell_val
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.pell_val"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.pell_val
 unless ax.isEmpty do throwError "Axioms in Pell.pell_val: {ax}"
 logInfo "exact zero-axiom: Pell.pell_val"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem re_pellZd {a:Nat} (a1:1<a) (n:Nat) : (pellZdClean a a1 n).re=Int.ofNat (xnClean a a1 n) := by
  have C : PellCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d no
      exact Replay.exportedNegative (fun f0 _ => f0 a d no)
    · intro a d x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d x y p no))
    · intro a d n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n x y p no)))
    · intro a d n no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n no))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n x y z w p q no)))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n x y z w p q no)))))
  exact congrArg (fun p:Nat×Nat=>Int.ofNat p.1) (pairValCF C a (a*a-1) n)
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.re_pellZd
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.re_pellZd
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.re_pellZd"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.re_pellZd
 unless ax.isEmpty do throwError "Axioms in Pell.re_pellZd: {ax}"
 logInfo "exact zero-axiom: Pell.re_pellZd"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem im_pellZd {a:Nat} (a1:1<a) (n:Nat) : (pellZdClean a a1 n).im=Int.ofNat (ynClean a a1 n) := by
  have C : PellCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d no
      exact Replay.exportedNegative (fun f0 _ => f0 a d no)
    · intro a d x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d x y p no))
    · intro a d n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n x y p no)))
    · intro a d n no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n no))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n x y z w p q no)))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n x y z w p q no)))))
  exact congrArg (fun p:Nat×Nat=>Int.ofNat p.2) (pairValCF C a (a*a-1) n)
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.im_pellZd
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.im_pellZd
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.im_pellZd"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.im_pellZd
 unless ax.isEmpty do throwError "Axioms in Pell.im_pellZd: {ax}"
 logInfo "exact zero-axiom: Pell.im_pellZd"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem pellZd_succ {a:Nat} (a1:1<a) (n:Nat) : pellZdClean a a1 (n+1)=pMul (pellZdClean a a1 n) ⟨Int.ofNat a,1⟩ := by
  have C : PellCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d no
      exact Replay.exportedNegative (fun f0 _ => f0 a d no)
    · intro a d x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d x y p no))
    · intro a d n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n x y p no)))
    · intro a d n no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n no))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n x y z w p q no)))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n x y z w p q no)))))
  have N := nextCF C a (a*a-1) n
  change (⟨Int.ofNat (xnClean a a1 (n+1)), Int.ofNat (ynClean a a1 (n+1))⟩ : Zsqrtd (Int.ofNat (a*a-1))) =
    ⟨Int.ofNat (xnClean a a1 n*a+(a*a-1)*ynClean a a1 n*1), Int.ofNat (xnClean a a1 n*1+ynClean a a1 n*a)⟩
  rw [Nat.mul_one ((a*a-1)*ynClean a a1 n),Nat.mul_one (xnClean a a1 n)]
  exact congrArg₂ (fun x y:Nat=>(⟨Int.ofNat x,Int.ofNat y⟩ : Zsqrtd (Int.ofNat (a*a-1)))) N.1 N.2
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.pellZd_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.pellZd_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.pellZd_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.pellZd_succ
 unless ax.isEmpty do throwError "Axioms in Pell.pellZd_succ: {ax}"
 logInfo "exact zero-axiom: Pell.pellZd_succ"
