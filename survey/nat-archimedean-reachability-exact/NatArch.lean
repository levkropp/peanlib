import IterateExact
namespace Peanlib.NatArchimedean
open Peanlib.Compare Peanlib.IterateExact
theorem succArch : IsSuccArchimedean Nat := by
  constructor
  intro a b h
  refine ⟨b-a,?_⟩
  change Nat.iterate Nat.succ (b-a) a=b
  exact (succIterate a (b-a)).trans (addSub h)
theorem predArch : IsPredArchimedean Nat := by
  constructor
  intro a b h
  refine ⟨b-a,?_⟩
  change Nat.iterate Nat.pred (b-a) b=a
  have e : (b-a)+a=b := (Nat.add_comm _ _).trans (addSub h)
  exact (predIterate b (b-a)).trans (readSub e).symm
end Peanlib.NatArchimedean
#print axioms Peanlib.NatArchimedean.succArch
#print axioms Peanlib.NatArchimedean.predArch
