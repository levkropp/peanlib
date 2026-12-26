import Init
namespace M31Probe
theorem dependent : ∀ P : Prop, ∀ h : P, h = h := fun P h => Eq.refl h
end M31Probe
#print axioms M31Probe.dependent