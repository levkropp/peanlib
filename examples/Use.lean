-- Generate a module containing Nat.even_add and Nat.dist_comm.
import Peanlib

open Peanlib.Checked

-- A theorem in ordinary Lean arithmetic, with no classical argument.
theorem doubleEven (a : Nat) : ∃ k : Nat, a + a = k + k :=
  (nat_even_add.original a a).mpr Iff.rfl

-- Inspect the PA derivation independently of the source comparison.
theorem evenAddChecked : Peanlib.PAResult nat_even_add.target :=
  Peanlib.certify nat_even_add.verified

example : Peanis.Derives .pa [] nat_dist_comm.target :=
  nat_dist_comm.paProof.2.2

example : ¬ ∃ d, Peanis.accept .pa .bot d :=
  Peanlib.noAcceptedFalse

#print axioms doubleEven
#print axioms evenAddChecked
