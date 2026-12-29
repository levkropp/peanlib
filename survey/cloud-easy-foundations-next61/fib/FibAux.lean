import FibStartSupport
import Mathlib.Tactic.NormNum.NatFib
namespace Peanlib.FibAux
open Peanlib.Compare
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
def aux (n a b : Nat) : Prop := fibNat n = a ∧ fibNat (n+1) = b
theorem pairGraph (n a b : Nat) (H : aux n a b) : nFib n a ∧ nFib n.succ b :=
  ⟨(nFibIff Peanlib.Checked.fib_total.exportedNegative n a).mpr H.1.symm,
   (nFibIff Peanlib.Checked.fib_total.exportedNegative n.succ b).mpr H.2.symm⟩
theorem value (n a : Nat) (H : nFib n a) : fibNat n = a :=
  ((nFibIff Peanlib.Checked.fib_total.exportedNegative n a).mp H).symm
theorem zero : aux 0 0 1 := by
  exact ⟨value 0 0 Peanlib.Checked.fib_start_zero.exportedNegative,
    value 1 1 Peanlib.Checked.fib_start_one.exportedNegative⟩
theorem even {n a b n' a' b' : Nat} (H : aux n a b)
    (hn : 2*n=n') (ha : a*(2*b-a)=a') (hb : a*a+b*b=b') : aux n' a' b' := by
  obtain ⟨hx,hy⟩ := pairGraph n a b H
  have cert := Replay.exportedNegative n a b (2*b-a) hx hy ((nsubIff _ _ _).mpr rfl)
  have ev : nFib (2*n) (a*(2*b-a)) := fun no=>cert (fun h _=>h no)
  have od : nFib (2*n).succ (b*b+a*a) := fun no=>cert (fun _ rest=>rest (fun h _=>h no))
  obtain rfl := hn.symm
  obtain rfl := ha.symm
  obtain rfl := hb.symm
  exact ⟨value _ _ ev,(value _ _ od).trans (Nat.add_comm _ _)⟩
theorem odd {n a b n' a' b' : Nat} (H : aux n a b)
    (hn : 2*n+1=n') (ha : a*a+b*b=a') (hb : b*(2*a+b)=b') : aux n' a' b' := by
  obtain ⟨hx,hy⟩ := pairGraph n a b H
  have cert := Replay.exportedNegative n a b (2*b-a) hx hy ((nsubIff _ _ _).mpr rfl)
  have od : nFib (2*n).succ (b*b+a*a) := fun no=>cert (fun _ rest=>rest (fun h _=>h no))
  have nx : nFib (2*n).succ.succ (b*(2*a+b)) := fun no=>cert (fun _ rest=>rest (fun _ h=>h no))
  obtain rfl := hn.symm
  obtain rfl := ha.symm
  obtain rfl := hb.symm
  exact ⟨(value _ _ od).trans (Nat.add_comm _ _),value _ _ nx⟩
theorem one : aux 1 1 1 := odd zero rfl rfl rfl
theorem evenDone {n a b n' a' : Nat} (H : aux n a b) (hn : 2*n=n') (h : a*(2*b-a)=a') : fibNat n'=a' :=
  (even H hn h (rfl : a*a+b*b=a*a+b*b)).1
theorem oddDone {n a b n' a' : Nat} (H : aux n a b) (hn : 2*n+1=n') (h : a*a+b*b=a') : fibNat n'=a' :=
  (odd H hn h (rfl : b*(2*a+b)=b*(2*a+b))).1
end Peanlib.FibAux
#print axioms Peanlib.FibAux.zero
#print axioms Peanlib.FibAux.one
#print axioms Peanlib.FibAux.even
#print axioms Peanlib.FibAux.odd
#print axioms Peanlib.FibAux.evenDone
#print axioms Peanlib.FibAux.oddDone
