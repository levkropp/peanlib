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
theorem exactUnpairLeft : ∀ n : Nat, (Peanlib.PairView.cleanUnpair n).1≤n := by
  intro n
  have cert := Replay.exportedNegative n (cleanUnpair n).1 (cleanUnpair n).2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) (unpairCode n)
  exact (nleIff _ _).mp (fun no=>cert (fun l rest=>l no))

theorem exactUnpairRight : ∀ n : Nat, (Peanlib.PairView.cleanUnpair n).2≤n := by
  intro n
  have cert := Replay.exportedNegative n (cleanUnpair n).1 (cleanUnpair n).2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) (unpairCode n)
  exact (nleIff _ _).mp (fun no=>cert (fun l rest=>rest (fun r rest=>r no)))

theorem exactUnpairAdd : ∀ n : Nat, (Peanlib.PairView.cleanUnpair n).1+(Peanlib.PairView.cleanUnpair n).2≤n := by
  intro n
  have cert := Replay.exportedNegative n (cleanUnpair n).1 (cleanUnpair n).2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) (unpairCode n)
  exact (nleIff _ _).mp (fun no=>cert (fun l rest=>rest (fun r rest=>rest (fun s rest=>s no))))

theorem exactUnpairLt : ∀ {n : Nat}, 1≤n → (Peanlib.PairView.cleanUnpair n).1<n := by
  intro n H
  have cert := Replay.exportedNegative n (cleanUnpair n).1 (cleanUnpair n).2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) (unpairCode n)
  exact (nltIff _ _).mp (fun no=>cert (fun l rest=>rest (fun r rest=>rest (fun s rest=>rest (fun h _=>h (Nat.ne_of_gt H) no)))))

theorem exactUnpairZero : (Peanlib.PairView.cleanUnpair 0)=(0,0) := by
  let n : Nat := 0
  have cert := Replay.exportedNegative n (cleanUnpair n).1 (cleanUnpair n).2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) (unpairCode n)
  have h1 : (cleanUnpair n).1=0 := Decidable.byContradiction (fun no=>cert (fun l rest=>rest (fun r rest=>rest (fun s rest=>rest (fun _ h=>h rfl (fun e _=>no e))))))
  have h2 : (cleanUnpair n).2=0 := Decidable.byContradiction (fun no=>cert (fun l rest=>rest (fun r rest=>rest (fun s rest=>rest (fun _ h=>h rfl (fun _ e=>no e))))))
  exact Prod.ext h1 h2
end Peanlib.PairExact
#print axioms Peanlib.PairExact.exactUnpairLeft
#print axioms Peanlib.PairExact.exactUnpairRight
#print axioms Peanlib.PairExact.exactUnpairAdd
#print axioms Peanlib.PairExact.exactUnpairLt
#print axioms Peanlib.PairExact.exactUnpairZero
