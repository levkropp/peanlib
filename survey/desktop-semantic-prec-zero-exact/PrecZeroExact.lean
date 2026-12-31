import Raw_exactUnpairPair
import Mathlib.Computability.PartrecCode

namespace Peanlib.SemanticUpgrade.PrecZero
open Nat.Partrec.Code

theorem exact (cf cg : Nat.Partrec.Code) (a : Nat) :
    eval (.prec cf cg) (Nat.pair a 0) = eval cf a := by
  rw [eval, Nat.unpaired, Peanlib.PairExact.raw_exactUnpairPair]
  rfl

#print axioms exact
end Peanlib.SemanticUpgrade.PrecZero
