namespace Peanlib.ParityExtra
open Peanlib.Compare Peanlib.BitView Peanlib.ScopeListSum
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

theorem exact : ∀ n : Nat, cleanBoddDiv2 n = (Peanlib.BitView.cleanBodd n,Nat.div2 n) := by
  intro n
  let p := cleanBoddDiv2 n
  have cert := Replay.exportedNegative n p.1.toNat p.2 (n%2) (n/2) (pairSplit n) ((nleIff _ _).mpr (codeBound p.1)) ((nmodIff n 2 (n%2)).mpr rfl) ((ndivIff n 2 (n/2)).mpr rfl)
  have hb : p.1.toNat=n%2 := Decidable.byContradiction (fun bad => cert (fun h _ => bad h))
  have hq : p.2=n/2 := Decidable.byContradiction (fun bad => cert (fun _ h => bad h))
  have hb' := (codeEq p.1 (cleanBodd n)).mpr (hb.trans (codeBodd n).symm)
  change p=(cleanBodd n,n/2)
  exact Prod.ext hb' hq
end Peanlib.ParityExtra
#print axioms Peanlib.ParityExtra.exact
