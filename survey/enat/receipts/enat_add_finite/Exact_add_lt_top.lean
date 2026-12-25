import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem add_lt_top : type_of% @ENat.add_lt_top := by
  intro a b
  have cert := Replay.arithmetic (code a) (code b) (code (a+b))
    (addZeroCode a b) (addZeroCodeR a b) (addFiniteCode a b)
  constructor
  · intro h
    have h' := cert.mp ((finiteLt _).mpr h)
    exact ⟨(finiteLt a).mp h'.1, (finiteLt b).mp h'.2⟩
  · intro h
    exact (finiteLt _).mp (cert.mpr ⟨(finiteLt a).mpr h.1, (finiteLt b).mpr h.2⟩)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.add_lt_top
