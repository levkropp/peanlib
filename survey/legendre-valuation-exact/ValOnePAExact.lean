import ValOnePABridge
import Mathlib.NumberTheory.Padics.PadicVal.Defs
open ValOnePA.Compare
namespace ValOnePA.StructuralExtra
theorem exact : (∀ a0 : Nat, ((ValOnePA.ValuationView.padicValNat a0 1) = 0)) := ValOnePA.Structural.original
end ValOnePA.StructuralExtra
#print axioms ValOnePA.StructuralExtra.exact
