import GraphBridge
import Mathlib.Data.Nat.PSub
namespace Peanlib.PartialSubView
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def cleanPpred : Nat → Option Nat
  | 0 => none
  | Nat.succ n => some n

def cleanPsub (m : Nat) : Nat → Option Nat
  | 0 => some m
  | Nat.succ n => cleanPsub m n >>= cleanPpred

def cleanPsubFast (m n : Nat) : Option Nat := if n≤m then some (m-n) else none

def tag : Option Nat → Nat
  | none => 0
  | some _ => 1

def value : Option Nat → Nat
  | none => 0
  | some n => n

theorem optCodes (o p : Option Nat) (ht : tag o=tag p) (hv : value o=value p) : o=p := by
  cases o with
  | none => cases p with | none => rfl | some n => cases ht
  | some n => cases p with | none => cases ht | some m => exact congrArg some hv

theorem codesFromPair (o p : Option Nat) (H : nPair (tag o=tag p) (value o=value p)) : o=p :=
  optCodes o p (Decidable.byContradiction (fun no=>H (fun h _=>no h))) (Decidable.byContradiction (fun no=>H (fun _ h=>no h)))

theorem tagNone (o : Option Nat) : tag o=0 → o=none := by cases o with | none => intro; rfl | some n=>intro h;cases h

theorem tagSome (o : Option Nat) (k : Nat) : tag o=1 → value o=k → o=some k := by
  intro h1 h2
  exact optCodes o (some k) h1 h2

theorem optGetD (o : Option Nat) : o.getD 0=value o := by cases o <;> rfl

def nativeStatus (m n : Nat) (o : Option Nat) : Prop := match o with
  | none => m<n
  | some r => m=n+r

theorem psubStatus (m n : Nat) : nativeStatus m n (cleanPsub m n) := by
  induction n with
  | zero => exact (Nat.zero_add m).symm
  | succ n ih =>
    change nativeStatus m n.succ (cleanPsub m n >>= cleanPpred)
    cases h : cleanPsub m n with
    | none =>
      rw [h] at ih
      exact Nat.lt_trans ih (Nat.lt_succ_self n)
    | some r =>
      rw [h] at ih
      cases r with
      | zero =>
        change m=n+0 at ih
        change m<n.succ
        rw [ih,Nat.add_zero]
        exact Nat.lt_succ_self n
      | succ r =>
        change m=n+r.succ at ih
        change m=n.succ+r
        exact ih.trans ((Nat.add_succ n r).trans (Nat.succ_add n r).symm)

def OptSubPA (m n t r : Nat) : Prop :=
  nPair (nle n m → nPair (t=1) (n+r=m)) (nle m.succ n → nPair (t=0) (r=0))

theorem statusGraph (m n : Nat) (o : Option Nat) (H : nativeStatus m n o) : OptSubPA m n (tag o) (value o) := by
  unfold OptSubPA
  cases o with
  | none =>
    change m<n at H
    intro no; apply no
    · intro h; exact False.elim (Nat.not_lt_of_ge ((nleIff _ _).mp h) H)
    · intro _ h; exact h rfl rfl
  | some r =>
    change m=n+r at H
    intro no; apply no
    · intro _ h; exact h rfl H.symm
    · intro hr; exact False.elim (Nat.not_lt_of_ge (by rw [H];exact Nat.le_add_right n r) ((nltIff _ _).mp hr))

theorem psubGraph (m n : Nat) : OptSubPA m n (tag (cleanPsub m n)) (value (cleanPsub m n)) := statusGraph m n (cleanPsub m n) (psubStatus m n)

theorem ppredGraph (n : Nat) : OptSubPA n 1 (tag (cleanPpred n)) (value (cleanPpred n)) := psubGraph n 1

theorem psubFastGraph (m n : Nat) : OptSubPA m n (tag (cleanPsubFast m n)) (value (cleanPsubFast m n)) := by
  apply statusGraph
  unfold cleanPsubFast
  by_cases H : n≤m
  · rw [if_pos H]; exact (addSub H).symm
  · rw [if_neg H]; exact Nat.lt_of_not_ge H
end Peanlib.PartialSubView

namespace Peanlib.PartialSubExact
open Peanlib.PartialSubView Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem exactNone : ∀ {m n : Nat}, Peanlib.PartialSubView.cleanPsub m n=none ↔ m<n := by
  intro m n
  let o := cleanPsub m n
  have cert := Replay.exportedNegative m n (tag o) (value o) (psubGraph m n)
  constructor
  · intro H
    exact (nltIff _ _).mp (fun no=>cert (fun fwd _=>fwd (congrArg tag H) no))
  · intro H
    exact tagNone o (Decidable.byContradiction (fun no=>cert (fun _ rev=>no (rev ((nltIff _ _).mpr H)))))

theorem exactPredNone : ∀ {n : Nat}, Peanlib.PartialSubView.cleanPpred n=none ↔ n=0 := by
  intro n
  constructor
  · intro H
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (exactNone.mp H))
  · intro H
    exact exactNone.mpr (H.symm ▸ Nat.zero_lt_one)
end Peanlib.PartialSubExact
#print axioms Peanlib.PartialSubExact.exactNone
#print axioms Peanlib.PartialSubExact.exactPredNone
