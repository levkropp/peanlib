import GraphBridge
import Mathlib.NumberTheory.LucasLehmer
namespace Peanlib.MersenneView
open Peanlib.Compare

def mersenneVal (n : Nat) := Nat.pow 2 n-1

abbrev TotalPower : Prop := ∀ a n, nEx (nTrace (fun _ x=>x*a) n)

theorem powerTotal : TotalPower := by
  intro a n deny
  apply Replay.exportedNegative
  intro total remaining
  exact total a n deny

theorem mersenneGraph (n : Nat) : nTrace (fun _ x=>x*2) n (mersenneVal n+1) := by
  apply (nPowerIff powerTotal 2 n _).mpr
  unfold mersenneVal
  exact (Nat.add_comm _ _).trans (addSub (Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos 1))))

end Peanlib.MersenneView

namespace Peanlib.MersenneExact
open Peanlib.Compare Peanlib.MersenneView
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem exactStrict : ∀ {m n : Nat}, m<n → mersenneVal m<mersenneVal n := by
  intro m n H
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _p0 rest0
  apply rest0
  intro law _remaining
  exact deny ((nltIff _ _).mp (law m n (mersenneVal m) (mersenneVal n) ((nltIff _ _).mpr H) (mersenneGraph m) (mersenneGraph n)))

theorem exactLt : ∀ {m n : Nat}, mersenneVal m<mersenneVal n ↔ m<n := by
  intro m n
  constructor
  · intro H
    apply (nltIff _ _).mp
    intro deny
    apply Replay.exportedNegative
    intro _p0 rest0
    apply rest0
    intro _p1 rest1
    apply rest1
    intro law _remaining
    exact law m n (mersenneVal m) (mersenneVal n) (mersenneGraph m) (mersenneGraph n) (fun fwd rev=>fwd ((nltIff _ _).mpr H) deny)
  · intro H
    apply (nltIff _ _).mp
    intro deny
    apply Replay.exportedNegative
    intro _p0 rest0
    apply rest0
    intro _p1 rest1
    apply rest1
    intro law _remaining
    exact law m n (mersenneVal m) (mersenneVal n) (mersenneGraph m) (mersenneGraph n) (fun fwd rev=>rev ((nltIff _ _).mpr H) deny)

theorem exactLe : ∀ {m n : Nat}, mersenneVal m≤mersenneVal n ↔ m≤n := by
  intro m n
  constructor
  · intro H
    apply (nleIff _ _).mp
    intro deny
    apply Replay.exportedNegative
    intro _p0 rest0
    apply rest0
    intro _p1 rest1
    apply rest1
    intro _p2 rest2
    apply rest2
    intro law _remaining
    exact law m n (mersenneVal m) (mersenneVal n) (mersenneGraph m) (mersenneGraph n) (fun fwd rev=>fwd ((nleIff _ _).mpr H) deny)
  · intro H
    apply (nleIff _ _).mp
    intro deny
    apply Replay.exportedNegative
    intro _p0 rest0
    apply rest0
    intro _p1 rest1
    apply rest1
    intro _p2 rest2
    apply rest2
    intro law _remaining
    exact law m n (mersenneVal m) (mersenneVal n) (mersenneGraph m) (mersenneGraph n) (fun fwd rev=>rev ((nleIff _ _).mpr H) deny)

theorem exactZero : mersenneVal 0=0 := by
  change mersenneVal 0=0
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _p0 rest0
  apply rest0
  intro _p1 rest1
  apply rest1
  intro _p2 rest2
  apply rest2
  intro _p3 rest3
  apply rest3
  intro law _remaining
  exact deny (law (mersenneVal 0) (mersenneGraph 0))

theorem exactOdd : ∀ {n : Nat}, oddNat (mersenneVal n) ↔ n≠0 := by
  intro n
  constructor
  · intro H e
    apply Replay.exportedNegative
    intro _p0 rest0
    apply rest0
    intro _p1 rest1
    apply rest1
    intro _p2 rest2
    apply rest2
    intro _p3 rest3
    apply rest3
    intro _p4 rest4
    apply rest4
    intro law _remaining
    exact law n (mersenneVal n) (mersenneGraph n) (fun fwd rev=>fwd ((nOddIff _).mpr H) e)
  · intro H
    apply (nOddIff _).mp
    intro deny
    apply Replay.exportedNegative
    intro _p0 rest0
    apply rest0
    intro _p1 rest1
    apply rest1
    intro _p2 rest2
    apply rest2
    intro _p3 rest3
    apply rest3
    intro _p4 rest4
    apply rest4
    intro law _remaining
    exact law n (mersenneVal n) (mersenneGraph n) (fun fwd rev=>rev H deny)

theorem exactPos : ∀ {n : Nat}, 0<mersenneVal n ↔ 0<n := by
  intro n
  constructor
  · intro H
    apply (nltIff _ _).mp
    intro deny
    apply Replay.exportedNegative
    intro _p0 rest0
    apply rest0
    intro _p1 rest1
    apply rest1
    intro _p2 rest2
    apply rest2
    intro _p3 rest3
    apply rest3
    intro _p4 rest4
    apply rest4
    intro _p5 rest5
    apply rest5
    intro law _remaining
    exact law n (mersenneVal n) (mersenneGraph n) (fun fwd rev=>fwd ((nltIff _ _).mpr H) deny)
  · intro H
    apply (nltIff _ _).mp
    intro deny
    apply Replay.exportedNegative
    intro _p0 rest0
    apply rest0
    intro _p1 rest1
    apply rest1
    intro _p2 rest2
    apply rest2
    intro _p3 rest3
    apply rest3
    intro _p4 rest4
    apply rest4
    intro _p5 rest5
    apply rest5
    intro law _remaining
    exact law n (mersenneVal n) (mersenneGraph n) (fun fwd rev=>rev ((nltIff _ _).mpr H) deny)

theorem exactSucc : ∀ n : Nat, mersenneVal (n+1)=2*mersenneVal n+1 := by
  intro n
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _p0 rest0
  apply rest0
  intro _p1 rest1
  apply rest1
  intro _p2 rest2
  apply rest2
  intro _p3 rest3
  apply rest3
  intro _p4 rest4
  apply rest4
  intro _p5 rest5
  apply rest5
  intro _p6 rest6
  apply rest6
  intro law _remaining
  exact deny (law n (mersenneVal n) (mersenneVal (n+1)) (mersenneGraph n) (mersenneGraph (n+1)))

theorem exactOneLt : ∀ {n : Nat}, 1<mersenneVal n ↔ 1<n := by
  intro n
  constructor
  · intro H
    apply (nltIff _ _).mp
    intro deny
    apply Replay.exportedNegative
    intro _p0 rest0
    apply rest0
    intro _p1 rest1
    apply rest1
    intro _p2 rest2
    apply rest2
    intro _p3 rest3
    apply rest3
    intro _p4 rest4
    apply rest4
    intro _p5 rest5
    apply rest5
    intro _p6 rest6
    apply rest6
    intro _p7 rest7
    apply rest7
    intro law _remaining
    exact law n (mersenneVal n) (mersenneGraph n) (fun fwd rev=>fwd ((nltIff _ _).mpr H) deny)
  · intro H
    apply (nltIff _ _).mp
    intro deny
    apply Replay.exportedNegative
    intro _p0 rest0
    apply rest0
    intro _p1 rest1
    apply rest1
    intro _p2 rest2
    apply rest2
    intro _p3 rest3
    apply rest3
    intro _p4 rest4
    apply rest4
    intro _p5 rest5
    apply rest5
    intro _p6 rest6
    apply rest6
    intro _p7 rest7
    apply rest7
    intro law _remaining
    exact law n (mersenneVal n) (mersenneGraph n) (fun fwd rev=>rev ((nltIff _ _).mpr H) deny)

theorem exactSuccVal : ∀ n : Nat, mersenneVal n+1=Nat.pow 2 n := by
  intro n
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _p0 rest0
  apply rest0
  intro _p1 rest1
  apply rest1
  intro _p2 rest2
  apply rest2
  intro _p3 rest3
  apply rest3
  intro _p4 rest4
  apply rest4
  intro _p5 rest5
  apply rest5
  intro _p6 rest6
  apply rest6
  intro _p7 rest7
  apply rest7
  intro _p8 rest8
  apply rest8
  intro law _remaining
  exact deny (law n (mersenneVal n) (Nat.pow 2 n) (mersenneGraph n) ((nPowerIff powerTotal 2 n _).mpr rfl))

theorem exactModFour : ∀ {n : Nat}, 2≤n → mersenneVal n%4=3 := by
  intro n H
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _p0 rest0
  apply rest0
  intro _p1 rest1
  apply rest1
  intro _p2 rest2
  apply rest2
  intro _p3 rest3
  apply rest3
  intro _p4 rest4
  apply rest4
  intro _p5 rest5
  apply rest5
  intro _p6 rest6
  apply rest6
  intro _p7 rest7
  apply rest7
  intro _p8 rest8
  apply rest8
  intro _p9 rest9
  apply rest9
  intro law _remaining
  exact deny (law n (mersenneVal n) (mersenneVal n%4) ((nleIff _ _).mpr H) (mersenneGraph n) ((nmodIff _ _ _).mpr rfl))

theorem exactModThree : ∀ {n : Nat}, oddNat n → 3≤n → mersenneVal n%3=1 := by
  intro n H1 H2
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _p0 rest0
  apply rest0
  intro _p1 rest1
  apply rest1
  intro _p2 rest2
  apply rest2
  intro _p3 rest3
  apply rest3
  intro _p4 rest4
  apply rest4
  intro _p5 rest5
  apply rest5
  intro _p6 rest6
  apply rest6
  intro _p7 rest7
  apply rest7
  intro _p8 rest8
  apply rest8
  intro _p9 rest9
  apply rest9
  intro _p10 rest10
  apply rest10
  intro law _remaining
  exact deny (law n (mersenneVal n) (mersenneVal n%3) ((nOddIff _).mpr H1) ((nleIff _ _).mpr H2) (mersenneGraph n) ((nmodIff _ _ _).mpr rfl))

theorem exactModEight : ∀ {n : Nat}, 3≤n → mersenneVal n%8=7 := by
  intro n H
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _p0 rest0
  apply rest0
  intro _p1 rest1
  apply rest1
  intro _p2 rest2
  apply rest2
  intro _p3 rest3
  apply rest3
  intro _p4 rest4
  apply rest4
  intro _p5 rest5
  apply rest5
  intro _p6 rest6
  apply rest6
  intro _p7 rest7
  apply rest7
  intro _p8 rest8
  apply rest8
  intro _p9 rest9
  apply rest9
  intro _p10 rest10
  apply rest10
  intro _p11 rest11
  apply rest11
  intro law _remaining
  exact deny (law n (mersenneVal n) (mersenneVal n%8) ((nleIff _ _).mpr H) (mersenneGraph n) ((nmodIff _ _ _).mpr rfl))

theorem exactModFold : ∀ n k : Nat, k%(mersenneVal n)=(k/(Nat.pow 2 n)+k%(Nat.pow 2 n))%(mersenneVal n) := by
  intro n k
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _p0 rest0
  apply rest0
  intro _p1 rest1
  apply rest1
  intro _p2 rest2
  apply rest2
  intro _p3 rest3
  apply rest3
  intro _p4 rest4
  apply rest4
  intro _p5 rest5
  apply rest5
  intro _p6 rest6
  apply rest6
  intro _p7 rest7
  apply rest7
  intro _p8 rest8
  apply rest8
  intro _p9 rest9
  apply rest9
  intro _p10 rest10
  apply rest10
  intro _p11 rest11
  apply rest11
  intro _previous law
  exact deny ((nModEqIff _ _ _).mp (law n (mersenneVal n) k (Nat.pow 2 n) (k/Nat.pow 2 n) (k%Nat.pow 2 n) (mersenneGraph n) ((nPowerIff powerTotal 2 n _).mpr rfl) ((ndivIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl)))
end Peanlib.MersenneExact
#print axioms Peanlib.MersenneExact.exactStrict
#print axioms Peanlib.MersenneExact.exactLt
#print axioms Peanlib.MersenneExact.exactLe
#print axioms Peanlib.MersenneExact.exactZero
#print axioms Peanlib.MersenneExact.exactOdd
#print axioms Peanlib.MersenneExact.exactPos
#print axioms Peanlib.MersenneExact.exactSucc
#print axioms Peanlib.MersenneExact.exactOneLt
#print axioms Peanlib.MersenneExact.exactSuccVal
#print axioms Peanlib.MersenneExact.exactModFour
#print axioms Peanlib.MersenneExact.exactModThree
#print axioms Peanlib.MersenneExact.exactModEight
#print axioms Peanlib.MersenneExact.exactModFold
