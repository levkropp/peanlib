import RatIntCongrBridge
import Replay
namespace Peanlib.IntModEqAliases
open Peanlib.SignedCongr Peanlib.SignedEncoding
set_option linter.deprecated false

theorem iff_dvd (n a b : Int) : Int.ModEq n a b ↔ n∣(b-a) := by
  exact (stableIffBridge (modEqBridge (encode n) (encode a) (encode b) (decode_encode n) (decode_encode a) (decode_encode b)) (dvdBridge (encode n) (rawAdd (encode b) (rawNeg (encode a))) (decode_encode n) (add_correct (encode b) (rawNeg (encode a)) (decode_encode b) (neg_correct (encode a) (decode_encode a)))) (stableModEq n a b) (stableDvd n (b-a))).mp (Replay.exportedNegative (encode n).pos (encode n).neg (encode a).pos (encode a).neg (encode b).pos (encode b).neg)

theorem dvd {n a b : Int} (h : Int.ModEq n a b) : n ∣ (b-a) := (iff_dvd n a b).mp h
theorem of_dvd {n a b : Int} (h : n ∣ (b-a)) : Int.ModEq n a b := (iff_dvd n a b).mpr h

end Peanlib.IntModEqAliases
#print axioms Peanlib.IntModEqAliases.iff_dvd
#print axioms Peanlib.IntModEqAliases.dvd
#print axioms Peanlib.IntModEqAliases.of_dvd
