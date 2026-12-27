import OrderSupport
namespace Peanlib.QuadOrderRecoveredExact
open Peanlib.QuadOrderRecovered
theorem exactArch {d:Nat}(z:Zsqrtd (Int.ofNat d)) : ∃ n:Nat,qLe z (qNat n) := Peanlib.QuadOrderRecovered.exactArch z
theorem exactTotal {d:Nat}(a b:Zsqrtd (Int.ofNat d)) : qLe a b∨qLe b a := Peanlib.QuadOrderRecovered.exactTotal a b
theorem exactCoord {d:Nat}{x y z w:Int}(h:x≤z)(k:y≤w) : qLe (⟨x,y⟩:Zsqrtd (Int.ofNat d)) ⟨z,w⟩ := Peanlib.QuadOrderRecovered.exactCoord h k
end Peanlib.QuadOrderRecoveredExact
#print axioms Peanlib.QuadOrderRecoveredExact.exactArch
#print axioms Peanlib.QuadOrderRecoveredExact.exactTotal
#print axioms Peanlib.QuadOrderRecoveredExact.exactCoord
