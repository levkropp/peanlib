import OldProjection
import AntidiagonalDivisorFold
namespace Peanlib.AntidiagonalDivisorFold
open Peanlib.PrimeDivisorFold
universe u
theorem certProduct : QuotProductLaw := by
  intro n a q hg no
  exact OldProjection.exportedNegative (fun law _=>law n a q hg no)
theorem certInv : QuotInvolutionLaw := by
  intro n a q t hn hd hx hy no
  exact OldProjection.exportedNegative (fun _ rest=>rest (fun law _=>law n a q t hn hd hx hy no))
theorem certStrict : QuotStrictLaw := by
  intro n a b x y hn hab ha hb hx hy no
  exact OldProjection.exportedNegative (fun _ rest=>rest (fun _ law=>law n a b x y hn hab ha hb hx hy no))

theorem exactAntiProd : ∀ {α:Type u} [CommMonoid α] (f:Nat→Nat→α) {n:Nat}, antiP f (antiList n)=foldP (fun i=>f i (n/i)) (divList n) := by
  intro α mon f n
  exact antiProduct certProduct f
theorem exactAntiSwapProd : ∀ {α:Type u} [CommMonoid α] (f:Nat→Nat→α) {n:Nat}, antiP f (antiList n)=foldP (fun i=>f (n/i) i) (divList n) := by
  intro α mon f n
  exact antiProductSwap certProduct certInv certStrict f
theorem exactAntiSum : ∀ {α:Type u} [AddCommMonoid α] (f:Nat→Nat→α) {n:Nat}, antiS f (antiList n)=foldS (fun i=>f i (n/i)) (divList n) := by
  intro α mon f n
  exact antiSum certProduct f
theorem exactAntiSwapSum : ∀ {α:Type u} [AddCommMonoid α] (f:Nat→Nat→α) {n:Nat}, antiS f (antiList n)=foldS (fun i=>f (n/i) i) (divList n) := by
  intro α mon f n
  exact antiSumSwap certProduct certInv certStrict f
theorem exactQuotProd : ∀ {α:Type u} [CommMonoid α] (n:Nat) (f:Nat→α), foldP (fun d=>f (n/d)) (divList n)=foldP f (divList n) := by
  intro α mon n f
  exact quotientFoldP certInv certStrict n f
theorem exactQuotSum : ∀ {α:Type u} [AddCommMonoid α] (n:Nat) (f:Nat→α), foldS (fun d=>f (n/d)) (divList n)=foldS f (divList n) := by
  intro α mon n f
  exact quotientFoldS certInv certStrict n f
end Peanlib.AntidiagonalDivisorFold
#print axioms Peanlib.AntidiagonalDivisorFold.exactAntiProd
#print axioms Peanlib.AntidiagonalDivisorFold.exactAntiSwapProd
#print axioms Peanlib.AntidiagonalDivisorFold.exactAntiSum
#print axioms Peanlib.AntidiagonalDivisorFold.exactAntiSwapSum
#print axioms Peanlib.AntidiagonalDivisorFold.exactQuotProd
#print axioms Peanlib.AntidiagonalDivisorFold.exactQuotSum
