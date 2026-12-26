import Replay
import PowerView
namespace Peanlib.PrimorialPowerExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialView Peanlib.PrimorialSplitView Peanlib.PrimorialChooseView Peanlib.PrimorialPowerView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev PrimorialLaws (N:Nat) := 0<cleanPrimorial N ∧ (∀ m, m≤N → cleanPrimorial m∣cleanPrimorial N) ∧ (∀ p,factorPrime p→(p∣cleanPrimorial N↔p≤N))
theorem laws (N:Nat) : PrimorialLaws N := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro binomial strict; apply binomial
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
  intro binomial strict; apply binomial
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
  intro binomial strict; apply binomial
  intro square rest; apply square; intro core rest
  apply core; intro app other
  apply rest; intro sqTrace tail
  apply tableExists app cleanPrimorial (n+1)
  intro a ax; apply ax; intro b tf
  exact sqTrace a b n (cleanPrimorial n) (firstCell tf) (lastCell tf) (stepLaw tf) p hp hd
theorem primeRule (n:Nat) : ∀ p, PrimePA p→NPair (DvdGraphPA p (cleanPrimorial n)→NLe p n) (NLe p n→DvdGraphPA p (cleanPrimorial n)) := by
  intro p hp; exact (nBiIff (nDvdIff _ _) (nLeIff _ _)).mpr ((laws n).2.2 p (primePAValue _ hp))

abbrev OddPA (n:Nat) := NEx fun h=>n=2*h+1
abbrev OddLaw := ∀ j x y, j≠1→OddPA j→NPair (PrimePA (j+1)→y=x*(j+1)) ((PrimePA (j+1)→False)→y=x)→y=x
abbrev ChooseLeLaw := ∀ m n prim base suffix C, NLe n m→NLt 0 prim→SfPA prim→base*suffix=prim→(∀ p,PrimePA p→NPair (DvdGraphPA p prim→NLe p (m+n)) (NLe p (m+n)→DvdGraphPA p prim))→(∀ p,PrimePA p→NPair (DvdGraphPA p base→NLe p m) (NLe p m→DvdGraphPA p base))→ChoosePA (m+n) m C→NLt 0 base→NLe prim (base*C)
theorem oddValue (j:Nat) (h:j≠1) (ho:OddPA j) : cleanPrimorial (j+1)=cleanPrimorial j := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro binomial strict; apply binomial; intro square rest; apply square; intro core rest; apply core
  intro app rest; apply rest; intro pos rest; apply rest; intro dvd rest; apply rest; intro prime rest; apply rest; intro odd self
  exact deny (odd j (cleanPrimorial j) (cleanPrimorial (j+1)) h ho (valueStep j))
theorem binValue (m n C:Nat) (hn:NLe n m) (hc:ChoosePA (m+n) m C) : NLe (cleanPrimorial (m+n)) (cleanPrimorial m*C) := by
  intro deny; apply Replay.exportedNegative
  intro binomial strict; apply binomial; intro square rest; apply rest; intro split tail; apply tail; intro law leLaw
  exact leLaw m n (cleanPrimorial (m+n)) (cleanPrimorial m) (cleanSuffix m n) C hn ((nLtIff _ _).mpr (laws (m+n)).1) (sfValue (m+n)) (splitValue m n).symm (primeRule (m+n)) (primeRule m) hc ((nLtIff _ _).mpr (laws m).1) deny
theorem padLt (i n:Nat) (h:i≤n) : NLt i (n+3) := (nLtIff _ _).mpr (Nat.lt_of_le_of_lt h (Nat.lt_succ_of_le (Nat.le_add_right n 2)))
theorem primorialPowerStrict : ∀ n:Nat, n≠0→cleanPrimorial n<Nat.pow 4 n := by
  intro n hn
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro binomial strict
  apply binomial; intro square rest; apply square; intro core more; apply core; intro app rest
  apply tableExists app cleanPrimorial (n+3)
  intro a ax; apply ax; intro b tf
  have h0 : Cell a b 0 1 := tf 0 ((nLtIff _ _).mpr (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_add_left 3 n)))
  have h1 : Cell a b 1 1 := tf 1 ((nLtIff _ _).mpr (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) (Nat.le_add_left 3 n)))
  have h2 : Cell a b 2 2 := tf 2 ((nLtIff _ _).mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 n)))
  have odd : ∀ j x y, NLt j n→j≠1→OddPA j→Cell a b j x→Cell a b (j+1) y→y=x := by
    intro j x y hj hne ho hx hy
    have hj' := (nLtIff _ _).mp hj
    have ex:=cellUnique hx (tf j (padLt _ _ (Nat.le_of_lt hj')))
    have ey:=cellUnique hy (tf (j+1) (padLt _ _ hj'))
    exact ey.trans ((oddValue j hne ho).trans ex.symm)
  have bin : ∀ i j x y C, NLe (i+j) n→NLe j i→Cell a b i x→Cell a b (i+j) y→ChoosePA (i+j) i C→NLe y (x*C) := by
    intro i j x y C hij hji hx hy hc
    have h := (nLeIff _ _).mp hij
    have ex := cellUnique hx (tf i (padLt _ _ (Nat.le_trans (Nat.le_add_right i j) h)))
    have ey := cellUnique hy (tf (i+j) (padLt _ _ h))
    rw [ex,ey]
    exact binValue i j C hji hc
  have result := strict a b n h0 h1 h2 odd bin n ((nLeIff _ _).mpr (Nat.le_refl _)) ((nLtIff _ _).mpr (Nat.zero_lt_of_ne_zero hn)) (cleanPrimorial n) (Nat.pow 4 n) (tf n (padLt _ _ (Nat.le_refl _))) (powerWitness app 4 n)
  exact deny ((nLtIff _ _).mp result)
theorem primorialPowerLe : ∀ n:Nat, cleanPrimorial n≤Nat.pow 4 n := by
  intro n; cases n with
  | zero => exact Nat.le_refl 1
  | succ n => exact Nat.le_of_lt (primorialPowerStrict (n+1) (fun e=>Nat.noConfusion e))
end Peanlib.PrimorialPowerExact
#print axioms Peanlib.PrimorialPowerExact.primorialPowerStrict
#print axioms Peanlib.PrimorialPowerExact.primorialPowerLe

namespace Peanlib.PrimorialPowerExact
open Peanlib.PrimorialView
theorem primorialPowerLeAlias : ∀ n:Nat, cleanPrimorial n≤Nat.pow 4 n := primorialPowerLe
end Peanlib.PrimorialPowerExact
#print axioms Peanlib.PrimorialPowerExact.primorialPowerLeAlias
