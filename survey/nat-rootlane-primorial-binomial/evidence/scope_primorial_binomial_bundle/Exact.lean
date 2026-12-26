import Replay
import ChooseView
namespace Peanlib.PrimorialBinomialExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialView Peanlib.PrimorialSplitView Peanlib.PrimorialChooseView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev PrimorialLaws (N:Nat) := 0<cleanPrimorial N ∧ (∀ m, m≤N → cleanPrimorial m∣cleanPrimorial N) ∧ (∀ p,factorPrime p→(p∣cleanPrimorial N↔p≤N))
theorem laws (N:Nat) : PrimorialLaws N := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro square rest; apply square; intro core extra; apply core; intro app rest; apply rest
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


theorem splitValue (m n:Nat) : cleanPrimorial (m+n)=cleanPrimorial m*cleanSuffix m n := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro square rest; apply rest; intro split tail
  apply split; intro app law
  apply withTwoTables app n (fun j=>cleanPrimorial (m+j)) (cleanSuffix m)
  intro a b c d tf tg
  have hg : Cell c d 0 1 := Eq.mp (congrArg (Cell c d 0) (suffixZero m)) (firstCell tg)
  exact deny (law a b c d n (cleanPrimorial (m+n)) (cleanSuffix m n) m (cleanPrimorial m) (firstCell tf) hg (lastCell tf) (lastCell tg) (primStepOffset tf) (suffixStep tg))
abbrev SfPA (n:Nat) := ∀ p, PrimePA p→DvdGraphPA (p*p) n→False
theorem sfValue (n:Nat) : SfPA (cleanPrimorial n) := by
  intro p hp hd
  apply Replay.exportedNegative
  intro square rest; apply square; intro core rest
  apply core; intro app other
  apply rest; intro sqTrace tail
  apply tableExists app cleanPrimorial (n+1)
  intro a ax; apply ax; intro b tf
  exact sqTrace a b n (cleanPrimorial n) (firstCell tf) (lastCell tf) (stepLaw tf) p hp hd
theorem primeRule (n:Nat) : ∀ p, PrimePA p→NPair (DvdGraphPA p (cleanPrimorial n)→NLe p n) (NLe p n→DvdGraphPA p (cleanPrimorial n)) := by
  intro p hp; exact (nBiIff (nDvdIff _ _) (nLeIff _ _)).mpr ((laws n).2.2 p (primePAValue _ hp))
theorem addDvd : ∀ {m n:Nat}, n≤m→cleanPrimorial (m+n)∣cleanPrimorial m*chooseNat (m+n) m := by
  intro m n hn
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro square rest; apply square; intro core other; apply core; intro app more
  apply rest; intro split tail; apply tail; intro law leLaw
  have h := law m n (cleanPrimorial (m+n)) (cleanPrimorial m) (cleanSuffix m n) (chooseNat (m+n) m) ((nLeIff _ _).mpr hn) ((nLtIff _ _).mpr (laws (m+n)).1) (sfValue (m+n)) (splitValue m n).symm (primeRule (m+n)) (primeRule m) (chooseWitness app _ _)
  exact deny ((nDvdIff _ _).mp h)
theorem addLe : ∀ {m n:Nat}, n≤m→cleanPrimorial (m+n)≤cleanPrimorial m*chooseNat (m+n) m := by
  intro m n hn
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro square rest; apply square; intro core other; apply core; intro app more
  apply rest; intro split tail; apply tail; intro law leLaw
  have h := leLaw m n (cleanPrimorial (m+n)) (cleanPrimorial m) (cleanSuffix m n) (chooseNat (m+n) m) ((nLeIff _ _).mpr hn) ((nLtIff _ _).mpr (laws (m+n)).1) (sfValue (m+n)) (splitValue m n).symm (primeRule (m+n)) (primeRule m) (chooseWitness app _ _) ((nLtIff _ _).mpr (laws m).1)
  exact deny ((nLeIff _ _).mp h)
end Peanlib.PrimorialBinomialExact
#print axioms Peanlib.PrimorialBinomialExact.addDvd
#print axioms Peanlib.PrimorialBinomialExact.addLe
