import Arithmetic
import SentinelBridge
import SentinelExtendedBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
open Peanlib.ENatExtendedBridge
theorem top_sub_natCast : type_of% @ENat.top_sub_natCast := by
  intro n
  let a : ENat := ⊤
  let b : ENat := (n : ENat)
  have cert := Replay.arithmetic (code a) (code b) (code (a-b))
    (subTopResult a b) (subFiniteResult a b) (subRightTopResult a b)
  exact (topIff _).mp (cert.mpr ⟨rfl,Nat.noConfusion⟩)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.top_sub_natCast
