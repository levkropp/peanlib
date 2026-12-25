import Replay
namespace NativeRules
theorem addZ : (fun (a:Nat) => Nat.add a 0) = (fun a => a) := rfl
theorem addS : (fun (a b:Nat) => Nat.add a b.succ) = (fun a b => (Nat.add a b).succ) := rfl
theorem mulZ : (fun (a:Nat) => Nat.mul a 0) = (fun _ => 0) := rfl
theorem mulS : (fun (a b:Nat) => Nat.mul a b.succ) = (fun a b => Nat.add (Nat.mul a b) a) := rfl
theorem subZ : (fun (a:Nat) => Nat.sub a 0) = (fun a => a) := rfl
theorem subS : (fun (a b:Nat) => Nat.sub a b.succ) = (fun a b => Nat.pred (Nat.sub a b)) := rfl
theorem predZ : Nat.pred 0 = 0 := rfl
theorem predS : (fun (a:Nat) => Nat.pred a.succ) = (fun a => a) := rfl
theorem beqZZ : Nat.beq 0 0 = true := rfl
theorem beqZS : (fun (b:Nat) => Nat.beq 0 b.succ) = (fun _ => false) := rfl
theorem beqSZ : (fun (a:Nat) => Nat.beq a.succ 0) = (fun _ => false) := rfl
theorem beqSS : (fun (a b:Nat) => Nat.beq a.succ b.succ) = (fun a b => Nat.beq a b) := rfl
theorem bleZ : (fun (b:Nat) => Nat.ble 0 b) = (fun _ => true) := rfl
theorem bleSZ : (fun (a:Nat) => Nat.ble a.succ 0) = (fun _ => false) := rfl
theorem bleSS : (fun (a b:Nat) => Nat.ble a.succ b.succ) = (fun a b => Nat.ble a b) := rfl
theorem powZ : (fun (a:Nat) => Nat.pow a 0) = (fun _ => 1) := rfl
theorem powS : (fun (a b:Nat) => Nat.pow a b.succ) = (fun a b => Nat.mul (Nat.pow a b) a) := rfl
#print axioms addZ
#print axioms addS
#print axioms mulZ
#print axioms mulS
#print axioms subZ
#print axioms subS
#print axioms predZ
#print axioms predS
#print axioms beqZZ
#print axioms beqZS
#print axioms beqSZ
#print axioms beqSS
#print axioms bleZ
#print axioms bleSZ
#print axioms bleSS
#print axioms powZ
#print axioms powS
end NativeRules