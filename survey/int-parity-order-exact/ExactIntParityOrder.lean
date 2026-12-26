import IntParityOrderSupport
namespace Peanlib.IntParityOrder
theorem twoLeEvenExact : ∀ {m:Int}, Even m → ((2:Int)≤m ↔ (0:Int)<m) := fun {m} h => twoLeEven Replay_parity_auto_b08834f2b77d044a.exportedNegative m h
theorem addTwoLeEvenExact : ∀ {m n:Int}, Even (n-m) → (m+2≤n ↔ m<n) := fun {m n} h => addTwoLeEven Replay_parity_auto_b08834f2b77d044a.exportedNegative m n h
end Peanlib.IntParityOrder
#print axioms Peanlib.IntParityOrder.twoLeEvenExact
#print axioms Peanlib.IntParityOrder.addTwoLeEvenExact
