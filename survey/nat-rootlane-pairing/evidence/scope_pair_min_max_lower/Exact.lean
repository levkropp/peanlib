import GraphBridge
import Mathlib.Data.Nat.Pairing
namespace Peanlib.PairView
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def cleanPair (a b : Nat) : Nat := if a<b then b*b+a else a*a+a+b

def cleanUnpair (n : Nat) : Nat × Nat :=
  let s := Nat.sqrt n
  if n-s*s<s then (n-s*s,s) else (s,n-s*s-s)

def PairPA (a b n : Nat) : Prop := nPair (nle a.succ b → n=b*b+a) (nle b a → n=a*a+a+b)

def UnpairCodePA (n a b s r : Nat) : Prop :=
  nPair (nPair (nle (s*s) n) (nle n.succ (s.succ*s.succ)))
    (nPair (s*s+r=n)
      (nPair (nle r.succ s → nPair (a=r) (b=s))
        (nle s r → nPair (a=s) (s+b=r))))

theorem pairGraph (a b : Nat) : PairPA a b (cleanPair a b) := by
  unfold PairPA
  intro no; apply no
  · intro h; unfold cleanPair; rw [if_pos ((nltIff _ _).mp h)]
  · intro h; unfold cleanPair; rw [if_neg (Nat.not_lt_of_ge ((nleIff _ _).mp h))]

theorem unpairCode (n : Nat) : UnpairCodePA n (cleanUnpair n).1 (cleanUnpair n).2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) := by
  let s := Nat.sqrt n
  let r := n-s*s
  unfold UnpairCodePA
  intro no; apply no ((nSqrtIff n s).mpr rfl)
  intro no; apply no (addSub (rootCorrect n).1)
  intro no; apply no
  · intro H
    have hr := (nltIff r s).mp H
    intro no; apply no
    · change (if r<s then (r,s) else (s,r-s)).1=r; rw [if_pos hr]
    · change (if r<s then (r,s) else (s,r-s)).2=s; rw [if_pos hr]
  · intro H
    have hr := (nleIff s r).mp H
    intro no; apply no
    · change (if r<s then (r,s) else (s,r-s)).1=s;rw [if_neg (Nat.not_lt_of_ge hr)]
    · change s+(if r<s then (r,s) else (s,r-s)).2=r;rw [if_neg (Nat.not_lt_of_ge hr)];exact addSub hr
end Peanlib.PairView

namespace Peanlib.PairExact
open Peanlib.PairView Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem exactMinMax : ∀ m n : Nat, (max m n)^2 + min m n ≤ (Peanlib.PairView.cleanPair m n) := by
  intro m n
  change Nat.pow (max m n) 2 + min m n ≤ cleanPair m n
  have h : Nat.pow (max m n) 2=(max m n)*(max m n) := by
    change 1*(max m n)*(max m n)=(max m n)*(max m n)
    rw [Nat.one_mul]
  rw [h]
  exact (nleIff _ _).mp (Replay.exportedNegative m n (cleanPair m n) (max m n) (min m n) (pairGraph m n) ((nmaxIff m n _).mpr rfl) ((nminIff m n _).mpr rfl))
end Peanlib.PairExact
#print axioms Peanlib.PairExact.exactMinMax
