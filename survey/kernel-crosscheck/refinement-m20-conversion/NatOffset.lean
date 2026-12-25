import ConversionSource
import CompactNat
open Lean4Lean CompactDependent
namespace SleanNatOffset

def isZero : RExpr → Bool
  | .nat 0 => true
  | .const c [] => c == ``Nat.zero
  | _ => false

def pred : RExpr → Option RExpr
  | .nat (n+1) => some (.nat n)
  | .app (.const c []) a => if c == ``Nat.succ then some a else none
  | _ => none

theorem zero_readback (h : isZero t = true) : erase t = .const ``Nat.zero [] := by
  cases t with
  | nat n => cases n <;> simp [isZero,erase,natSem] at *
  | const c us =>
    cases us with
    | nil => simp [isZero] at h; simp [erase,h]
    | cons u us => simp [isZero] at h
  | _ => simp [isZero] at h

theorem pred_readback (h : pred t = some p) :
    erase t = .app (.const ``Nat.succ []) (erase p) := by
  cases t with
  | nat n =>
    cases n with
    | zero => simp [pred] at h
    | succ n => simp [pred] at h; subst p; rfl
  | app f a =>
    cases f with
    | const c us =>
      cases us with
      | nil =>
        simp [pred] at h
        obtain ⟨hc,ha⟩ := h
        subst c; subst p; rfl
      | cons u us => simp [pred] at h
    | _ => simp [pred] at h
  | _ => simp [pred] at h

def sourceOffset (ready : Bool) (eq : RExpr → RExpr → Bool) (t s : RExpr) : Option Bool :=
  if isZero t && isZero s then if ready then some true else none
  else if !ready then none
  else match pred t, pred s with
       | some a,some b => some (eq a b)
       | _,_ => none

variable {env : VEnv} {U : Nat} {G : List VExpr}
theorem offset_sound (ready : Bool) (eq : RExpr→RExpr→Bool)
    (zeroTy : env.HasType U G (.const ``Nat.zero []) (.const ``Nat []))
    (succTy : env.HasType U G (.const ``Nat.succ []) (.forallE (.const ``Nat []) (.const ``Nat [])))
    (eqSound : ∀ {a b}, eq a b = true → env.IsDefEq U G (erase a) (erase b) (.const ``Nat []))
    (t s : RExpr) (h : sourceOffset ready eq t s = some true) :
    env.IsDefEq U G (erase t) (erase s) (.const ``Nat []) := by
  unfold sourceOffset at h
  split at h
  next hz =>
    simp only [Bool.and_eq_true] at hz
    obtain ⟨ht,hs⟩ := hz
    rw [zero_readback ht,zero_readback hs]
    exact zeroTy
  next _ =>
    split at h
    · contradiction
    · split at h
      next a b ht hs =>
        simp at h
        rw [pred_readback ht,pred_readback hs]
        exact .appDF succTy (eqSound h)
      next => contradiction

#print axioms zero_readback
#print axioms pred_readback
#print axioms offset_sound
end SleanNatOffset