import Raw_exactUnpairPair
import Mathlib.Computability.PartrecCode
namespace Peanlib.CloudPrecSucc
open Nat.Partrec.Code
theorem exact (cf cg:Nat.Partrec.Code) (a k:Nat) :
  eval (.prec cf cg) (Nat.pair a (Nat.succ k)) =
    (eval (.prec cf cg) (Nat.pair a k)).bind (fun ih=>eval cg (Nat.pair a (Nat.pair k ih))) := by
  rw [eval,Nat.unpaired,Peanlib.PairExact.raw_exactUnpairPair]
  rw [Nat.unpaired,Peanlib.PairExact.raw_exactUnpairPair]
  rfl
#print axioms exact
end Peanlib.CloudPrecSucc
