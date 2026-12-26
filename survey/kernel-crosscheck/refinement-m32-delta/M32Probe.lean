import Init
namespace M32Probe
theorem deltaUnit (x y : Unit) : id (x = y) := Eq.refl x
end M32Probe
#print axioms M32Probe.deltaUnit