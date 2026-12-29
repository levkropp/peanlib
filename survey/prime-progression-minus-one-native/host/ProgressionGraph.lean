import GraphHost
import FactorView
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
namespace Peanlib.PrimeProgressionNative
open Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

def predicate (m r p : Nat) : Prop := p.Prime ∧ p ≡ r [MOD m]
def predicateDec (m r p : Nat) : Decidable (predicate m r p) :=
  by unfold predicate; infer_instance
def nativeCount (m r L : Nat) : Nat :=
  @Nat.count (predicate m r) (predicateDec m r) L

abbrev ModPA (m a b : Nat) : Prop :=
  NEx fun u => NEx fun w => a+m*u=b+m*w
abbrev SelectedPA (m r p : Nat) : Prop :=
  NPair (PrimePA p) (ModPA m p r)
abbrev CountPA (m r L t : Nat) : Prop :=
  NEx fun a => NEx fun b =>
    NPair (Cell a b 0 0)
      (NPair (∀ i x, NLt i L → Cell a b i x →
        NPair (SelectedPA m r i → Cell a b (i+1) (x+1))
              (¬ SelectedPA m r i → Cell a b (i+1) x))
        (Cell a b L t))
abbrev SurjPA (m r : Nat) : Prop :=
  ∀ t : Nat, NEx fun L => CountPA m r L t

-- Explicit host classical interpretation; separate from the axiom-free PA derivation.
theorem pairTruth {P Q : Prop} (h : NPair P Q) : P ∧ Q := by
  classical
  exact Classical.byContradiction (fun no => h (fun p q => no ⟨p,q⟩))
theorem pairMake {P Q : Prop} (p : P) (q : Q) : NPair P Q := fun no => no p q
theorem exTruth {P : Nat → Prop} (h : NEx P) : ∃ n, P n := by
  classical
  exact Classical.byContradiction (fun no => h (fun n p => no ⟨n,p⟩))
theorem exMake {P : Nat → Prop} (n : Nat) (p : P n) : NEx P := fun no => no n p

theorem modIff (m a b : Nat) : ModPA m a b ↔ a ≡ b [MOD m] := by
  constructor
  · intro H
    obtain ⟨u, hu⟩ := exTruth H
    obtain ⟨w, he⟩ := exTruth hu
    change a%m = b%m
    simpa only [Nat.add_mul_mod_self_left] using congrArg (fun z : Nat => z % m) he
  · intro H
    change a%m=b%m at H
    refine exMake (b/m) (exMake (a/m) ?_)
    calc
      a + m*(b/m) = (a%m + m*(a/m)) + m*(b/m) :=
        congrArg (fun z => z + m*(b/m)) (Nat.mod_add_div a m).symm
      _ = (b%m + m*(b/m)) + m*(a/m) := by rw [H]; ring
      _ = b + m*(a/m) := congrArg (fun z => z + m*(a/m)) (Nat.mod_add_div b m)

theorem selectedIff (m r p : Nat) : SelectedPA m r p ↔ predicate m r p := by
  constructor
  · intro h
    have x := pairTruth h
    exact ⟨primePAValue p x.1,(modIff m p r).mp x.2⟩
  · intro h
    exact pairMake (primePAFromValue p h.1) ((modIff m p r).mpr h.2)

theorem nativeZero (m r : Nat) : nativeCount m r 0 = 0 := @Nat.count_zero (predicate m r) (predicateDec m r)
theorem nativeSucc (m r i : Nat) : nativeCount m r (i+1) =
    nativeCount m r i + @ite Nat (predicate m r i) (predicateDec m r i) 1 0 :=
  @Nat.count_succ (predicate m r) (predicateDec m r) i

theorem countCorrect {m r L t : Nat} (h : CountPA m r L t) : t = nativeCount m r L := by
  obtain ⟨a,ha⟩ := exTruth h
  obtain ⟨b,hb⟩ := exTruth ha
  have rows := pairTruth hb
  have advance := (pairTruth rows.2).1
  have finish := (pairTruth rows.2).2
  have atIndex : ∀ i, i ≤ L → Cell a b i (nativeCount m r i) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa only [nativeZero] using rows.1
    | succ i ih =>
      intro hi
      have step := pairTruth (advance i _ ((nLtIff _ _).mpr hi) (ih (Nat.le_of_lt hi)))
      rw [nativeSucc]
      let _ : Decidable (predicate m r i) := predicateDec m r i
      by_cases yes : predicate m r i
      · rw [if_pos yes]
        exact step.1 ((selectedIff m r i).mpr yes)
      · rw [if_neg yes, Nat.add_zero]
        exact step.2 (fun h => yes ((selectedIff m r i).mp h))
  exact cellUnique finish (atIndex L (Nat.le_refl _))

-- This direction needs only the independently checked PA beta append law
-- as an explicit hypothesis, never the closed count-surjectivity theorem.
theorem graphRealize (append : AppendLaw) (m r L : Nat) :
    CountPA m r L (nativeCount m r L) := by
  intro no
  apply tableExists append (nativeCount m r) (L+1)
  intro a ha
  apply ha
  intro b table
  apply no a
  intro reject
  apply reject b
  apply pairMake
  · simpa only [nativeZero] using firstCell table
  apply pairMake
  · intro i x hi hx
    have live : i < L := (nLtIff _ _).mp hi
    have here := table i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _)))
    have next := table (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ live))
    have ex := cellUnique hx here
    subst x
    rw [nativeSucc] at next
    let _ : Decidable (predicate m r i) := predicateDec m r i
    exact pairMake (fun yes => by
      simpa only [if_pos ((selectedIff m r i).mp yes)] using next)
      (fun no => by
        simpa only [if_neg (fun h => no ((selectedIff m r i).mpr h)),Nat.add_zero] using next)
  · exact lastCell table

theorem countIff (append : AppendLaw) (m r L t : Nat) :
    CountPA m r L t ↔ t = nativeCount m r L :=
  ⟨countCorrect, fun e => e.symm ▸ graphRealize append m r L⟩

theorem surjIff (append : AppendLaw) (m r : Nat) :
    SurjPA m r ↔ Function.Surjective (nativeCount m r) := by
  constructor
  · intro H t
    obtain ⟨L,hL⟩ := exTruth (H t)
    exact ⟨L,(countCorrect hL).symm⟩
  · intro H t
    obtain ⟨L,hL⟩ := H t
    exact exMake L ((countIff append m r L t).mpr hL.symm)
end Peanlib.PrimeProgressionNative
#print axioms Peanlib.PrimeProgressionNative.modIff
#print axioms Peanlib.PrimeProgressionNative.countCorrect
#print axioms Peanlib.PrimeProgressionNative.graphRealize
#print axioms Peanlib.PrimeProgressionNative.countIff
#print axioms Peanlib.PrimeProgressionNative.surjIff

