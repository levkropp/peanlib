import ClassSupport
namespace Peanlib.QuadScalarClassesExact
open Peanlib.QuadScalarClasses
theorem exactNontriv {d:Int} : Nontrivial (Zsqrtd d) := Peanlib.QuadScalarClasses.exactNontriv
def cleanLE (d:Nat) : LE (Zsqrtd (Int.ofNat d)) := @LE.mk _ (@qLe d)
def cleanZero (d:Nat) : Zero (Zsqrtd (Int.ofNat d)) := ⟨qNat 0⟩
def cleanOne (d:Nat) : One (Zsqrtd (Int.ofNat d)) := ⟨qNat 1⟩
theorem exactZeroLEOne {d:Nat} : @ZeroLEOneClass (Zsqrtd (Int.ofNat d)) (cleanZero d) (cleanOne d) (cleanLE d) := @ZeroLEOneClass.mk _ (cleanZero d) (cleanOne d) (cleanLE d) exactPositiveOne
end Peanlib.QuadScalarClassesExact
#print axioms Peanlib.QuadScalarClassesExact.exactNontriv
#print axioms Peanlib.QuadScalarClassesExact.exactZeroLEOne
