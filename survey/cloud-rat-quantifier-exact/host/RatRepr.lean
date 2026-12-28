import NNRatExactNormalized_e1ada4332e0c
import Mathlib.Data.Rat.Lemmas
namespace Peanlib.RatRepr
open Peanlib.RatCoreBridge Peanlib.RatDivisionBridge
private abbrev ratio (a b : Int) : Rat := rdiv Replay.arithmetic (rint a) (rint b)
theorem universal {p : Rat → Prop} :
    (∀ r, p r) ↔ ∀ a b : Int, b ≠ 0 → p (ratio a b) :=
  ⟨fun h a b _=>h (ratio a b),fun h q=> Peanlib.NNRatStructural.exact_e1ada4332e0c q ▸
    h q.num (Int.ofNat q.den) (fun e=>q.den_nz (Int.ofNat.inj e))⟩
theorem existential {p : Rat → Prop} :
    (∃ r, p r) ↔ ∃ a b : Int, b ≠ 0 ∧ p (ratio a b) :=
  ⟨fun ⟨q,h⟩=>⟨q.num,Int.ofNat q.den,fun e=>q.den_nz (Int.ofNat.inj e),
    Eq.mpr (congrArg p (Peanlib.NNRatStructural.exact_e1ada4332e0c q)) h⟩,
   fun ⟨a,b,_,h⟩=>⟨ratio a b,h⟩⟩
end Peanlib.RatRepr
#print axioms Peanlib.RatRepr.universal
#print axioms Peanlib.RatRepr.existential
