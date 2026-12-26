import Replay
import FacView
namespace Peanlib.PspInfiniteExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView Peanlib.PspFacView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
def PartA (a p:Nat) := (Nat.pow a p-1)/(a-1)
def PartB (a p:Nat) := (Nat.pow a p+1)/(a+1)
def CleanConstruct (a p:Nat) := PartA a p*PartB a p
abbrev CleanProbable (n b : Nat) := n ∣ Nat.pow b (n-1)-1
abbrev CleanFermat (n b : Nat) := CleanProbable n b ∧ ¬factorPrime n ∧ 1<n
theorem negPrimeIff (n : Nat) : (PrimePA n → False) ↔ ¬factorPrime n :=
  ⟨fun h hp=>h (primePAFromValue _ hp),fun h hp=>h (primePAValue _ hp)⟩
theorem negDvdIff (p n : Nat) : (DvdGraphPA p n → False) ↔ ¬p∣n :=
  ⟨fun h hp=>h ((nDvdIff _ _).mpr hp),fun h hp=>h ((nDvdIff _ _).mp hp)⟩
theorem construct : ∀ {b:Nat}, 2≤b→∀ {p:Nat}, factorPrime p→2<p→¬p∣b*(Nat.pow b 2-1)→CleanFermat (CleanConstruct b p) b := by
  intro b hb p hp hg hd
  let N := CleanConstruct b p
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app more; apply more; intro law rest
  have out := law b p (b-1) (Nat.pow b p) (Nat.pow b p-1) (PartA b p) (PartB b p) (Nat.pow b (2*p)) (Nat.pow b 2) (Nat.pow b 2-1) (Nat.pow b (2*p)-1) (N-1) (Nat.pow b (N-1)) (Nat.pow b (N-1)-1)
    ((nLeIff _ _).mpr hb) (primePAFromValue _ hp) ((nLtIff _ _).mpr hg) ((negDvdIff _ _).mpr hd)
    ((nsubIff _ _ _).mpr rfl) (powerWitness app b p) ((nsubIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl)
    (powerWitness app b (2*p)) (powerWitness app b 2) ((nsubIff _ _ _).mpr rfl) ((nsubIff _ _ _).mpr rfl)
    ((nsubIff _ _ _).mpr rfl) (powerWitness app b (N-1)) ((nsubIff _ _ _).mpr rfl)
  exact deny ((nAndIff (nDvdIff _ _) (nAndIff (negPrimeIff _) (nLtIff _ _))).mp out)
theorem growth : ∀ {b:Nat}, 2≤b→∀ {p:Nat}, 2<p→p<CleanConstruct b p := by
  intro b hb p hp
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro ctor rest; apply rest; intro infinity rest; apply rest; intro glaw other
  exact deny ((nLtIff _ _).mp (glaw b (b-1) p (Nat.pow b p) (Nat.pow b p-1) (PartA b p) (PartB b p) ((nLeIff _ _).mpr hb) ((nLtIff _ _).mpr hp) ((nsubIff _ _ _).mpr rfl) (powerWitness app b p) ((nsubIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl)))
theorem primeAbove (n p : Nat) (hp : factorPrime p) (hd : p∣facNat n+1) : n<p := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro ctor rest; apply rest; intro infinity rest; apply rest; intro grow rest; apply rest; intro law other
  exact deny ((nLtIff _ _).mp (law n (facNat n) p (facWitness app n) (primePAFromValue _ hp) ((nDvdIff _ _).mpr hd)))
theorem bounds (b m p : Nat) (hb : 2≤b) (hp : b*(Nat.pow b 2-1)+1+m<p) : ¬p∣b*(Nat.pow b 2-1) ∧ 2<p ∧ m≤p := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro ctor rest; apply rest; intro infinity rest; apply rest; intro grow rest; apply rest; intro above rest; apply rest; intro law other
  exact deny ((nAndIff (negDvdIff _ _) (nAndIff (nLtIff _ _) (nLeIff _ _))).mp (law b m p (Nat.pow b 2) (Nat.pow b 2-1) ((nLeIff _ _).mpr hb) (powerWitness app b 2) ((nsubIff _ _ _).mpr rfl) ((nLtIff _ _).mpr hp)))
theorem oneWitness (m : Nat) : ¬factorPrime (2*(m+2)) ∧ 1<2*(m+2) ∧ m≤2*(m+2) := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro ctor rest; apply rest; intro infinity rest; apply rest; intro grow rest; apply rest; intro above rest; apply rest; intro bounds rest; apply rest; intro law other
  exact deny ((nAndIff (negPrimeIff _) (nAndIff (nLtIff _ _) (nLeIff _ _))).mp (law m))
theorem fermatOne (n : Nat) : CleanProbable n 1 := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro ctor rest; apply rest; intro infinity rest; apply rest; intro grow rest; apply rest; intro above rest; apply rest; intro bounds rest; apply rest; intro one rest; apply rest; intro law other
  exact deny ((nDvdIff _ _).mp (law n (n-1) (Nat.pow 1 (n-1)) (Nat.pow 1 (n-1)-1) ((nsubIff _ _ _).mpr rfl) (powerWitness app 1 (n-1)) ((nsubIff _ _ _).mpr rfl)))
theorem minFactor (n : Nat) (hn : 2≤n) : factorPrime (cleanMinFac n) ∧ cleanMinFac n∣n := by
  have l : LeastFactorPA n (cleanMinFac n) := by
    apply Stable.take; intro deny; apply Replay.exportedNegative
    intro app rest; apply rest; intro ctor rest; apply rest; intro infinity rest; apply rest; intro grow rest; apply rest; intro above rest; apply rest; intro bounds rest; apply rest; intro one rest; apply rest; intro baseOne rest; apply rest; intro base rest; apply rest; intro even rest; apply rest; intro advance rest; apply rest; intro terminal least
    exact deny (minFacLeastValue base even advance terminal n hn)
  have p : PrimePA (cleanMinFac n) := by
    apply Stable.take; intro deny; apply Replay.exportedNegative
    intro app rest; apply rest; intro ctor rest; apply rest; intro infinity rest; apply rest; intro grow rest; apply rest; intro above rest; apply rest; intro bounds rest; apply rest; intro one rest; apply rest; intro baseOne rest; apply rest; intro base rest; apply rest; intro even rest; apply rest; intro advance rest; apply rest; intro terminal least
    exact deny (least n _ l)
  refine ⟨primePAValue _ p,?_⟩
  apply (nDvdIff _ _).mp; intro no; apply l; intro hi rr; apply rr; intro hd hs; exact hd no
theorem infinite : ∀ {b:Nat}, 1≤b→∀ m:Nat, ∃ n:Nat,CleanFermat n b ∧ m≤n := by
  intro b hb m
  by_cases h:2≤b
  · let lim := b*(Nat.pow b 2-1)+1+m
    let p := cleanMinFac (facNat lim+1)
    have htwo : 2≤facNat lim+1 := Nat.succ_le_succ (facPos lim)
    have hp := minFactor (facNat lim+1) htwo
    have gt : lim<p := primeAbove lim p hp.1 hp.2
    have facts := bounds b m p h gt
    exact ⟨CleanConstruct b p, construct h hp.1 facts.2.1 facts.1, Nat.le_trans facts.2.2 (Nat.le_of_lt (growth h facts.2.1))⟩
  · have e:b=1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge h)) hb
    subst b
    have f:=oneWitness m
    exact ⟨2*(m+2), ⟨fermatOne _,f.1,f.2.1⟩,f.2.2⟩
end Peanlib.PspInfiniteExact
#print axioms Peanlib.PspInfiniteExact.construct
#print axioms Peanlib.PspInfiniteExact.infinite
