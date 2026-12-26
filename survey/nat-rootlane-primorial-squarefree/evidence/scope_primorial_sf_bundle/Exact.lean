import Replay
import PrimorialView
namespace Peanlib.PrimorialSquareExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev PrimorialLaws (N:Nat) := 0<cleanPrimorial N ∧ (∀ m, m≤N → cleanPrimorial m∣cleanPrimorial N) ∧ (∀ p,factorPrime p→(p∣cleanPrimorial N↔p≤N))
theorem laws (N:Nat) : PrimorialLaws N := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro core extra; apply core; intro app rest; apply rest
  intro pos rest; apply rest
  intro dvd rest; apply rest
  intro prime other
  apply tableExists app cleanPrimorial (N+1)
  intro a ax; apply ax; intro b tf
  have h0 : Cell a b 0 1 := firstCell tf
  have hN := lastCell tf
  have step := stepLaw tf
  apply deny
  refine ⟨(nLtIff _ _).mp (pos a b N (cleanPrimorial N) h0 hN step),?_,?_⟩
  · intro m hm
    exact (nDvdIff _ _).mp (dvd a b N (cleanPrimorial N) m (cleanPrimorial m) (tf m ((nLtIff _ _).mpr (Nat.lt_succ_of_le hm))) hN ((nLeIff _ _).mpr hm) step)
  · intro p hp
    exact (nBiIff (nDvdIff _ _) (nLeIff _ _)).mp (prime a b N (cleanPrimorial N) p (primePAFromValue _ hp) h0 hN step)

abbrev CleanSquarefree := @Squarefree Nat factorMonoid
abbrev SqAllPA (n:Nat) := ∀ d,DvdGraphPA (d*d) n→d=1
theorem sqInterpret (n:Nat) : SqAllPA n ↔ CleanSquarefree n := by
  constructor
  · intro h d hd; exact (factorUnitOne _).mpr (h d ((nDvdIff _ _).mpr hd))
  · intro h d hd; exact (factorUnitOne _).mp (h d ((nDvdIff _ _).mp hd))
theorem squarePrim : ∀ n:Nat, CleanSquarefree (cleanPrimorial n) := by
  intro n
  apply (sqInterpret _).mp
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro core rest
  apply core; intro app other
  apply rest; intro sqTrace rest; apply rest; intro sqEquiv subprod
  apply tableExists app cleanPrimorial (n+1)
  intro a ax; apply ax; intro b tf
  have h := sqTrace a b n (cleanPrimorial n) (firstCell tf) (lastCell tf) (stepLaw tf)
  apply sqEquiv (cleanPrimorial n)
  intro toSq back
  exact deny (toSq h)
theorem squareNonzero (n:Nat) (h:CleanSquarefree n) : n≠0 := by
  intro e; cases e
  exact Nat.noConfusion ((factorUnitOne 0).mp (h 0 ⟨0,rfl⟩))
theorem squareDvd : ∀ {n:Nat}, CleanSquarefree n→n∣cleanPrimorial n := by
  intro n hn
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro core rest; apply rest; intro sqTrace rest; apply rest; intro sqEquiv subprod
  apply sqEquiv n; intro toAll toPrime
  have sf := toPrime ((sqInterpret _).mpr hn)
  have rule : ∀ p,PrimePA p→NLe p n→DvdGraphPA p (cleanPrimorial n) := by
    intro p hp hle
    exact (nDvdIff _ _).mpr ((laws n).2.2 p (primePAValue _ hp) |>.mpr ((nLeIff _ _).mp hle))
  have h:=subprod n (cleanPrimorial n) rule n ((nLtIff _ _).mpr (Nat.zero_lt_of_ne_zero (squareNonzero n hn))) ((nLeIff _ _).mpr (Nat.le_refl n)) sf
  exact deny ((nDvdIff _ _).mp h)
end Peanlib.PrimorialSquareExact
#print axioms Peanlib.PrimorialSquareExact.squarePrim
#print axioms Peanlib.PrimorialSquareExact.squareDvd
