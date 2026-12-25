import LazyDelta
import CompactNat
open Lean4Lean CompactDependent
namespace SleanNative
def nty : VExpr := .const ``Nat []
def bty : VExpr := .const ``Bool []
def succ (a : VExpr) := VExpr.app (.const ``Nat.succ []) a
def pred (a : VExpr) := VExpr.app (.const ``Nat.pred []) a
def add (a b : VExpr) := VExpr.app (.app (.const ``Nat.add []) a) b
def mul (a b : VExpr) := VExpr.app (.app (.const ``Nat.mul []) a) b
def sub (a b : VExpr) := VExpr.app (.app (.const ``Nat.sub []) a) b
def power (a b : VExpr) := VExpr.app (.app (.const ``Nat.pow []) a) b
def beq (a b : VExpr) := VExpr.app (.app (.const ``Nat.beq []) a) b
def ble (a b : VExpr) := VExpr.app (.app (.const ``Nat.ble []) a) b
def boolSem : Bool → VExpr
  | false => .const ``Bool.false []
  | true => .const ``Bool.true []

/-- Exact stock rfl recursion equation instances, not assumed native
arithmetic results. The stock wrapper statements are NativeRules.lean.
Instantiating them must use M10 verified rule path and authenticated
fixed baseline. Generic recursion is proven below, separately from
trusted/verified Rust word arithmetic implementation. -/
structure Authority (env : VEnv) (U : Nat) (G : List VExpr) where
  zeroTy : env.HasType U G (natSem 0) nty
  succTy : env.HasType U G (.const ``Nat.succ []) (.forallE nty nty)
  predTy : env.HasType U G (.const ``Nat.pred []) (.forallE nty nty)
  addTy : env.HasType U G (.const ``Nat.add []) (.forallE nty (.forallE nty nty))
  mulTy : env.HasType U G (.const ``Nat.mul []) (.forallE nty (.forallE nty nty))
  addZ : ∀ a, env.IsDefEq U G (add (natSem a) (natSem 0)) (natSem a) nty
  addS : ∀ a b, env.IsDefEq U G (add (natSem a) (natSem (b+1)))
    (succ (add (natSem a) (natSem b))) nty
  mulZ : ∀ a, env.IsDefEq U G (mul (natSem a) (natSem 0)) (natSem 0) nty
  mulS : ∀ a b, env.IsDefEq U G (mul (natSem a) (natSem (b+1)))
    (add (mul (natSem a) (natSem b)) (natSem a)) nty
  subZ : ∀ a, env.IsDefEq U G (sub (natSem a) (natSem 0)) (natSem a) nty
  subS : ∀ a b, env.IsDefEq U G (sub (natSem a) (natSem (b+1)))
    (pred (sub (natSem a) (natSem b))) nty
  predZ : env.IsDefEq U G (pred (natSem 0)) (natSem 0) nty
  predS : ∀ a, env.IsDefEq U G (pred (natSem (a+1))) (natSem a) nty
  powZ : ∀ a, env.IsDefEq U G (power (natSem a) (natSem 0)) (natSem 1) nty
  powS : ∀ a b, env.IsDefEq U G (power (natSem a) (natSem (b+1)))
    (mul (power (natSem a) (natSem b)) (natSem a)) nty
  beqZZ : env.IsDefEq U G (beq (natSem 0) (natSem 0)) (boolSem true) bty
  beqZS : ∀ b, env.IsDefEq U G (beq (natSem 0) (natSem (b+1))) (boolSem false) bty
  beqSZ : ∀ a, env.IsDefEq U G (beq (natSem (a+1)) (natSem 0)) (boolSem false) bty
  beqSS : ∀ a b, env.IsDefEq U G (beq (natSem (a+1)) (natSem (b+1))) (beq (natSem a) (natSem b)) bty
  bleZ : ∀ b, env.IsDefEq U G (ble (natSem 0) (natSem b)) (boolSem true) bty
  bleSZ : ∀ a, env.IsDefEq U G (ble (natSem (a+1)) (natSem 0)) (boolSem false) bty
  bleSS : ∀ a b, env.IsDefEq U G (ble (natSem (a+1)) (natSem (b+1))) (ble (natSem a) (natSem b)) bty

variable {env : VEnv} {U : Nat} {G : List VExpr}
theorem numTy (h : Authority env U G) (n : Nat) : env.HasType U G (natSem n) nty := by
  induction n with
  | zero => exact h.zeroTy
  | succ n ih => exact .appDF h.succTy ih

theorem add_sound (h : Authority env U G) (a b : Nat) :
    env.IsDefEq U G (add (natSem a) (natSem b)) (natSem (a+b)) nty := by
  induction b with
  | zero => exact h.addZ a
  | succ b ih => exact .trans (h.addS a b) (.appDF h.succTy ih)

theorem mul_sound (h : Authority env U G) (a b : Nat) :
    env.IsDefEq U G (mul (natSem a) (natSem b)) (natSem (a*b)) nty := by
  induction b with
  | zero => exact h.mulZ a
  | succ b ih =>
    exact .trans (h.mulS a b) (.trans (.appDF (.appDF h.addTy ih) (numTy h a)) (add_sound h (a*b) a))

theorem pred_sound (h : Authority env U G) (a : Nat) :
    env.IsDefEq U G (pred (natSem a)) (natSem (a-1)) nty := by
  cases a with
  | zero => exact h.predZ
  | succ a => exact h.predS a

theorem sub_sound (h : Authority env U G) (a b : Nat) :
    env.IsDefEq U G (sub (natSem a) (natSem b)) (natSem (a-b)) nty := by
  induction b with
  | zero => exact h.subZ a
  | succ b ih =>
    have hh : a - (b+1) = (a-b)-1 := by omega
    rw [hh]
    exact .trans (h.subS a b) (.trans (.appDF h.predTy ih) (pred_sound h (a-b)))

theorem pow_sound (h : Authority env U G) (a b : Nat) :
    env.IsDefEq U G (power (natSem a) (natSem b)) (natSem (a^b)) nty := by
  induction b with
  | zero => exact h.powZ a
  | succ b ih =>
    exact .trans (h.powS a b) (.trans (.appDF (.appDF h.mulTy ih) (numTy h a)) (mul_sound h (a^b) a))

theorem beq_sound (h : Authority env U G) (a b : Nat) :
    env.IsDefEq U G (beq (natSem a) (natSem b)) (boolSem (a == b)) bty := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact h.beqZZ
    | succ b => exact h.beqZS b
  | succ a ih =>
    cases b with
    | zero => exact h.beqSZ a
    | succ b => simpa using (.trans (h.beqSS a b) (ih b) : env.IsDefEq U G _ _ bty)

theorem ble_sound (h : Authority env U G) (a b : Nat) :
    env.IsDefEq U G (ble (natSem a) (natSem b)) (boolSem (decide (a ≤ b))) bty := by
  induction a generalizing b with
  | zero => simpa using h.bleZ b
  | succ a ih =>
    cases b with
    | zero => exact h.bleSZ a
    | succ b => simpa using (.trans (h.bleSS a b) (ih b) : env.IsDefEq U G _ _ bty)

#print axioms numTy
#print axioms add_sound
#print axioms mul_sound
#print axioms pred_sound
#print axioms sub_sound
#print axioms pow_sound
#print axioms beq_sound
#print axioms ble_sound
end SleanNative