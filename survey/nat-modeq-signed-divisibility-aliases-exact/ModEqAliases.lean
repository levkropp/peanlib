import RootNatModEq
namespace Peanlib.NatModEqAliases
theorem toDvd : ∀ {n a b:Nat}, a%n=b%n → (Int.ofNat n) ∣ Int.sub (Int.ofNat b) (Int.ofNat a) := by
  intro n a b h; exact Peanlib.RootNatModEq.modEqDvd.mp h
theorem fromDvd : ∀ {n a b:Nat}, (Int.ofNat n) ∣ Int.sub (Int.ofNat b) (Int.ofNat a) → a%n=b%n := by
  intro n a b h; exact Peanlib.RootNatModEq.modEqDvd.mpr h
end Peanlib.NatModEqAliases
#print axioms Peanlib.NatModEqAliases.toDvd
#print axioms Peanlib.NatModEqAliases.fromDvd
