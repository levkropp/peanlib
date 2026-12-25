import IntShiftSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
theorem sshift_auto_int_shiftleft_neg : ∀ (m n:Int), m <<< (-n)=m >>> n := by
  exact shiftNegLRCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem sshift_auto_int_shiftright_neg : ∀ (m n:Int), m >>> (-n)=m <<< n := by
  exact shiftNegRLCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem sshift_auto_int_shiftleft_natcast : ∀ (m n:Nat), (m:Int) <<< (n:Int)=((m<<<n:Nat):Int) := by
  intro m n
  exact (shiftLeftPosCertCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative (Int.ofNat m) n).trans ((leftStepsOfNatCF m n).trans (congrArg Int.ofNat (natShiftFalseCF m n)))

theorem sshift_auto_int_shiftright_natcast : ∀ (m n:Nat), (m:Int) >>> (n:Int)=((m>>>n:Nat):Int) := by
  intro m n
  exact (shiftRightPosCertCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative (Int.ofNat m) n).trans (rightStepsOfNatCF m n)

theorem sshift_auto_int_shiftleft_negsucc : ∀ (m n:Nat), Int.negSucc m <<< (n:Int)=Int.negSucc (Nat.shiftLeft' true m n) := by
  intro m n
  exact (shiftLeftPosCertCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative (Int.negSucc m) n).trans (leftStepsNegSuccCF m n)

theorem sshift_auto_int_shiftright_negsucc : ∀ (m n:Nat), Int.negSucc m >>> (n:Int)=Int.negSucc (m>>>n) := by
  intro m n
  exact (shiftRightPosCertCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative (Int.negSucc m) n).trans (rightStepsNegSuccCF m n)

theorem sshift_auto_int_shiftright_add_prime : ∀ (m:Int) (n k:Nat), m >>> ((n:Int)+(k:Int))=(m >>> (n:Int)) >>> (k:Int) := by
  exact shiftRightAddNatCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem sshift_auto_int_shiftleft_natcast_right : ∀ (m:Int) (n:Nat), m <<< (n:Int)=m<<<n := by
  exact shiftNatLeftFromGraphCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem sshift_auto_int_shiftright_natcast_right : ∀ (m:Int) (n:Nat), m >>> (n:Int)=m>>>n := by
  exact shiftNatRightFromGraphCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem sshift_auto_int_shiftleft_add_prime : ∀ (m:Int) (n:Nat) (k:Int), m <<< ((n:Int)+k)=(m <<< (n:Int)) <<< k := by
  exact shiftAddSignCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem sshift_auto_int_shiftleft_sub : ∀ (m:Int) (n:Nat) (k:Int), m <<< ((n:Int)-k)=(m <<< (n:Int)) >>> k := by
  exact shiftSubSignCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem sshift_auto_int_zero_shiftleft_prime : ∀ (n:Int), (0:Int)<<<n=0 := by
  exact shiftLeftZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem sshift_auto_int_zero_shiftright_prime : ∀ (n:Int), (0:Int)>>>n=0 := by
  exact shiftRightZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative
end Peanlib.SignedBits

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.shiftLeft_neg
  let t ← getConstInfo ``Peanlib.SignedBits.sshift_auto_int_shiftleft_neg
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.shiftLeft_neg"
  let ax ← collectAxioms ``Peanlib.SignedBits.sshift_auto_int_shiftleft_neg
  unless ax.isEmpty do throwError "Axioms in Int.shiftLeft_neg: {ax}"
  logInfo "exact zero-axiom: Int.shiftLeft_neg"
  let s ← getConstInfo ``Int.shiftRight_neg
  let t ← getConstInfo ``Peanlib.SignedBits.sshift_auto_int_shiftright_neg
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.shiftRight_neg"
  let ax ← collectAxioms ``Peanlib.SignedBits.sshift_auto_int_shiftright_neg
  unless ax.isEmpty do throwError "Axioms in Int.shiftRight_neg: {ax}"
  logInfo "exact zero-axiom: Int.shiftRight_neg"
  let s ← getConstInfo ``Int.shiftLeft_natCast
  let t ← getConstInfo ``Peanlib.SignedBits.sshift_auto_int_shiftleft_natcast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.shiftLeft_natCast"
  let ax ← collectAxioms ``Peanlib.SignedBits.sshift_auto_int_shiftleft_natcast
  unless ax.isEmpty do throwError "Axioms in Int.shiftLeft_natCast: {ax}"
  logInfo "exact zero-axiom: Int.shiftLeft_natCast"
  let s ← getConstInfo ``Int.shiftRight_natCast
  let t ← getConstInfo ``Peanlib.SignedBits.sshift_auto_int_shiftright_natcast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.shiftRight_natCast"
  let ax ← collectAxioms ``Peanlib.SignedBits.sshift_auto_int_shiftright_natcast
  unless ax.isEmpty do throwError "Axioms in Int.shiftRight_natCast: {ax}"
  logInfo "exact zero-axiom: Int.shiftRight_natCast"
  let s ← getConstInfo ``Int.shiftLeft_negSucc
  let t ← getConstInfo ``Peanlib.SignedBits.sshift_auto_int_shiftleft_negsucc
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.shiftLeft_negSucc"
  let ax ← collectAxioms ``Peanlib.SignedBits.sshift_auto_int_shiftleft_negsucc
  unless ax.isEmpty do throwError "Axioms in Int.shiftLeft_negSucc: {ax}"
  logInfo "exact zero-axiom: Int.shiftLeft_negSucc"
  let s ← getConstInfo ``Int.shiftRight_negSucc
  let t ← getConstInfo ``Peanlib.SignedBits.sshift_auto_int_shiftright_negsucc
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.shiftRight_negSucc"
  let ax ← collectAxioms ``Peanlib.SignedBits.sshift_auto_int_shiftright_negsucc
  unless ax.isEmpty do throwError "Axioms in Int.shiftRight_negSucc: {ax}"
  logInfo "exact zero-axiom: Int.shiftRight_negSucc"
  let s ← getConstInfo ``Int.shiftRight_add'
  let t ← getConstInfo ``Peanlib.SignedBits.sshift_auto_int_shiftright_add_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.shiftRight_add'"
  let ax ← collectAxioms ``Peanlib.SignedBits.sshift_auto_int_shiftright_add_prime
  unless ax.isEmpty do throwError "Axioms in Int.shiftRight_add': {ax}"
  logInfo "exact zero-axiom: Int.shiftRight_add'"
  let s ← getConstInfo ``Int.shiftLeft_natCast_right
  let t ← getConstInfo ``Peanlib.SignedBits.sshift_auto_int_shiftleft_natcast_right
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.shiftLeft_natCast_right"
  let ax ← collectAxioms ``Peanlib.SignedBits.sshift_auto_int_shiftleft_natcast_right
  unless ax.isEmpty do throwError "Axioms in Int.shiftLeft_natCast_right: {ax}"
  logInfo "exact zero-axiom: Int.shiftLeft_natCast_right"
  let s ← getConstInfo ``Int.shiftRight_natCast_right
  let t ← getConstInfo ``Peanlib.SignedBits.sshift_auto_int_shiftright_natcast_right
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.shiftRight_natCast_right"
  let ax ← collectAxioms ``Peanlib.SignedBits.sshift_auto_int_shiftright_natcast_right
  unless ax.isEmpty do throwError "Axioms in Int.shiftRight_natCast_right: {ax}"
  logInfo "exact zero-axiom: Int.shiftRight_natCast_right"
  let s ← getConstInfo ``Int.shiftLeft_add'
  let t ← getConstInfo ``Peanlib.SignedBits.sshift_auto_int_shiftleft_add_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.shiftLeft_add'"
  let ax ← collectAxioms ``Peanlib.SignedBits.sshift_auto_int_shiftleft_add_prime
  unless ax.isEmpty do throwError "Axioms in Int.shiftLeft_add': {ax}"
  logInfo "exact zero-axiom: Int.shiftLeft_add'"
  let s ← getConstInfo ``Int.shiftLeft_sub
  let t ← getConstInfo ``Peanlib.SignedBits.sshift_auto_int_shiftleft_sub
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.shiftLeft_sub"
  let ax ← collectAxioms ``Peanlib.SignedBits.sshift_auto_int_shiftleft_sub
  unless ax.isEmpty do throwError "Axioms in Int.shiftLeft_sub: {ax}"
  logInfo "exact zero-axiom: Int.shiftLeft_sub"
  let s ← getConstInfo ``Int.zero_shiftLeft'
  let t ← getConstInfo ``Peanlib.SignedBits.sshift_auto_int_zero_shiftleft_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.zero_shiftLeft'"
  let ax ← collectAxioms ``Peanlib.SignedBits.sshift_auto_int_zero_shiftleft_prime
  unless ax.isEmpty do throwError "Axioms in Int.zero_shiftLeft': {ax}"
  logInfo "exact zero-axiom: Int.zero_shiftLeft'"
  let s ← getConstInfo ``Int.zero_shiftRight'
  let t ← getConstInfo ``Peanlib.SignedBits.sshift_auto_int_zero_shiftright_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.zero_shiftRight'"
  let ax ← collectAxioms ``Peanlib.SignedBits.sshift_auto_int_zero_shiftright_prime
  unless ax.isEmpty do throwError "Axioms in Int.zero_shiftRight': {ax}"
  logInfo "exact zero-axiom: Int.zero_shiftRight'"
