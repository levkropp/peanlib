import Replay
import ValLcmView
import PowerView
namespace Peanlib.MaxPowAliasExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.LcmValNative Peanlib.LcmPowerView
abbrev val := Peanlib.ValuationView.padicValNat
theorem leOfDvd : ∀ {p k n:Nat}, p≠1→n≠0→k≤val p n→Nat.pow p k∣n := by
  intro p k n hp hn h
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app law
  have bound : ∀ e:Nat, Peanlib.ValuationView.nVal p n e→NLe k e := by
    intro e he
    have eq := (Peanlib.ValuationView.nValIff (powTotal app) p n e).mp he
    exact (nLeIff _ _).mpr (Eq.mpr (congrArg (fun v=>k≤v) eq) h)
  exact deny ((nDvdIff _ _).mp (law p n k hp hn bound (Nat.pow p k) (powerWitness app p k)))
end Peanlib.MaxPowAliasExact
#print axioms Peanlib.MaxPowAliasExact.leOfDvd
