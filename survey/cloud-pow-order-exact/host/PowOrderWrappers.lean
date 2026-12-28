import PowOrderPort
namespace Peanlib.CloudPowOrder
universe v u
theorem strictPowConstFull {β : Type v} {M : Type u} [Monoid M] [Preorder M]
    [Preorder β] [MulLeftStrictMono M] [MulRightStrictMono M]
    {f : β → M} (hf : StrictMono f) :
    ∀ {n : Nat}, n ≠ 0 → StrictMono (f · ^ n) :=
  strictPowConst hf

theorem monoPowConstFull {β : Type v} {M : Type u} [Monoid M] [Preorder M]
    [Preorder β] [MulLeftMono M] [MulRightMono M]
    {f : β → M} (hf : Monotone f) : ∀ n : Nat, Monotone fun a => f a ^ n :=
  monoPowConst hf
end Peanlib.CloudPowOrder
#print axioms Peanlib.CloudPowOrder.strictPowConstFull
#print axioms Peanlib.CloudPowOrder.monoPowConstFull
