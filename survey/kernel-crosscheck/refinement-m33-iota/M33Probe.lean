import Init
namespace M33Probe
theorem natOrdinary (z : Nat) (s : Nat → Nat → Nat) :
    Nat.rec (motive := fun _ => Nat) z s (Nat.succ Nat.zero) = s Nat.zero z := Eq.refl _
end M33Probe
#print axioms M33Probe.natOrdinary