import RatIntDivGraph
import NNRatProductSupport
import Replay
import Mathlib.Data.Int.Init
namespace Peanlib.IntDvdDivIff
open Peanlib.SignedEncoding Peanlib.SignedCongr Peanlib.SignedDiv
open Peanlib.RatProductBridge
set_option linter.auxLemma false

theorem dvdMulLeft {a b c : Int} (h : a*b∣c) : a∣c := by
  obtain ⟨q,e⟩ := h
  exact ⟨b*q,e.trans (intMulAssoc a b q)⟩

theorem backward (a b c : Int) : a*b ∣ c → b ∣ c/a := by
  intro hd
  have hgraph : c=a*(c/a) := edivExact a c (dvdMulLeft hd)
  have hz : a=0 → c/a=0 := by
    intro h; subst a; exact Peanlib.SignedDiv.divZero c
  have g := (eqBridge (encode c) (rawMul (encode a) (encode (c/a))) (decode_encode c) (mul_correct _ _ (decode_encode a) (decode_encode (c/a)))).mpr hgraph
  have z := (congrImp (eqBridge (encode a) (natCode 0) (decode_encode a) (natCode_correct 0)) (eqBridge (encode (c/a)) (natCode 0) (decode_encode (c/a)) (natCode_correct 0))).mpr hz
  have h := (dvdBridge (rawMul (encode a) (encode b)) (encode c) (mul_correct _ _ (decode_encode a) (decode_encode b)) (decode_encode c)).mpr hd
  exact (dvdBridge (encode b) (encode (c/a)) (decode_encode b) (decode_encode (c/a))).mp
    (Replay.exportedNegative (encode a).pos (encode a).neg (encode b).pos (encode b).neg (encode c).pos (encode c).neg (encode (c/a)).pos (encode (c/a)).neg g z h)

theorem dvd_div_iff_mul_dvd {a b c : Int} (hbc : c∣b) : a∣b/c ↔ c*a∣b := by
  constructor
  · intro ha
    obtain ⟨t,e⟩ := ha
    exact ⟨t,(edivExact c b hbc).trans ((congrArg (Int.mul c) e).trans (intMulAssoc c a t).symm)⟩
  · exact backward c a b
end Peanlib.IntDvdDivIff
#print axioms Peanlib.IntDvdDivIff.dvd_div_iff_mul_dvd
