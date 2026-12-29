import Exact
namespace Peanlib.MersennePos
theorem positive : ∀ {p : Nat}, 0<p → 0<Peanlib.MersenneView.mersenneVal p := by
  intro p hp
  exact (Peanlib.MersenneExact.exactPos (n:=p)).mpr hp
end Peanlib.MersennePos
#print axioms Peanlib.MersennePos.positive
