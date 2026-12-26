import FinTypeCardExact
namespace Peanlib.FinTypeCardExact
open Peanlib.FinCountClean Peanlib.ListUnitShape

theorem filterCard (c:Cert) (m n:Nat) : (prefixList m n).length=Nat.min n m := by
  by_cases h:m≤n
  · exact ((pmapLen _ _ (prefixProof m n)).symm.trans (prefixCard c m n h)).trans (Nat.min_eq_right h).symm
  · have hn:n≤m:=Nat.le_of_lt (Nat.lt_of_not_ge h)
    have he:tally (mark m) n=tally unit n := tallyCongr n (fun j hj=>if_pos (Nat.lt_of_lt_of_le hj hn))
    exact ((foldPrefixShape n n m (Nat.le_refl _) []).trans ((Nat.add_zero _).trans (he.trans (unitIdentity (sumCert c) n)))).trans (Nat.min_eq_left hn).symm
end Peanlib.FinTypeCardExact
#print axioms Peanlib.FinTypeCardExact.filterCard
