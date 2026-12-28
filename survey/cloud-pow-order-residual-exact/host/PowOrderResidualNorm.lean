-- Explicit exact original binder order; prior verified residual proofs
-- are imported unchanged. No carrier specialization.
import PowOrderResidual
namespace Peanlib.CloudPowOrderResidualNorm
open Peanlib.CloudPowOrderResidual
universe u
section Linear
variable {M : Type u} [Monoid M] [l : LinearOrder M]
local instance cleanLinearPartial : PartialOrder M := l.toPartialOrder
local instance cleanLinearPreorder : Preorder M := l.toPartialOrder.toPreorder
theorem oneLeIffExact [MulLeftMono M] {x : M} {n : Nat} (hn : n≠0) :
    1≤x^n ↔ 1≤x := oneLeIffCF hn
theorem leOneIffExact [MulLeftMono M] {x : M} {n : Nat} (hn : n≠0) :
    x^n≤1 ↔ x≤1 := leOneIffCF hn
theorem gtOneIffExact [MulLeftMono M] {x : M} {n : Nat} (hn : n≠0) :
    1<x^n ↔ 1<x := gtOneIffCF hn
theorem ltOneIffExact [MulLeftMono M] {x : M} {n : Nat} (hn : n≠0) :
    x^n<1 ↔ x<1 := ltOneIffCF hn
theorem exponentLeIffExact [MulLeftStrictMono M] {a : M} {m n : Nat} (ha : 1<a) :
    a^m≤a^n ↔ m≤n := exponentLeIffCF ha
theorem exponentLtIffExact [MulLeftStrictMono M] {a : M} {m n : Nat} (ha : 1<a) :
    a^m<a^n ↔ m<n := exponentLtIffCF ha
theorem baseReflectLtExact [MulLeftMono M] [MulRightMono M] {a b : M} (n : Nat) :
    a^n<b^n → a<b := baseReflectLtCF n
theorem baseLeIffExact [MulLeftStrictMono M] [MulRightStrictMono M] {a b : M} {n : Nat}
    (hn : n≠0) : a^n≤b^n ↔ a≤b := baseLeIffCF hn
theorem baseLeReflectExact [MulLeftStrictMono M] [MulRightStrictMono M] {a b : M} {n : Nat}
    (hn : n≠0) : a^n≤b^n → a≤b := baseLeReflectCF hn
theorem leftStrictIffExact [MulLeftStrictMono M] {n : Nat} {x : M} (hn : 0<n) :
    x^n<1 ↔ x<1 := leftStrictIffCF hn
theorem rightStrictIffExact [MulRightStrictMono M] {n : Nat} {x : M} (hn : 0<n) :
    x^n<1 ↔ x<1 := rightStrictIffCF hn
end Linear
end Peanlib.CloudPowOrderResidualNorm
