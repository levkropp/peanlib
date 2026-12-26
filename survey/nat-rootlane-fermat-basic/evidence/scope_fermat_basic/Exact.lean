import GraphBridge
import Mathlib.NumberTheory.Fermat
namespace Peanlib.FermatView
open Peanlib.Compare

def fermatVal (n : Nat) : Nat := Nat.pow 2 (Nat.pow 2 n)+1

abbrev FermatGraph (n f : Nat) :=
  nEx fun a => nEx fun p => nPair (nTrace (fun _ x=>x*2) n a)
    (nPair (nTrace (fun _ x=>x*2) a p) (f=p+1))

abbrev TotalPower : Prop := ∀ a n, nEx (nTrace (fun _ x=>x*a) n)

theorem powerTotal : TotalPower := by
  intro a n deny
  apply Replay.exportedNegative
  intro total remaining
  exact total a n deny

theorem fermatGraph (n : Nat) : FermatGraph n (fermatVal n) := by
  intro no
  apply no (Nat.pow 2 n)
  intro no'
  apply no' (Nat.pow 2 (Nat.pow 2 n))
  intro deny
  apply deny ((nPowerIff powerTotal 2 n _).mpr rfl)
  intro deny'
  exact deny' ((nPowerIff powerTotal 2 (Nat.pow 2 n) _).mpr rfl) rfl

theorem squareView (u : Nat) : Nat.pow u 2=u*u :=
  congrArg (fun x=>x*u) (Nat.one_mul u)

end Peanlib.FermatView

namespace Peanlib.FermatExact
open Peanlib.Compare Peanlib.FermatView
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem exactConst0 : (fermatVal 0)=3 := by
  change (fermatVal 0)=3
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _p0 rest0
  apply rest0
  intro law _remaining
  exact deny (law (fermatVal 0) (fermatGraph 0))

theorem exactConst1 : (fermatVal 1)=5 := by
  change (fermatVal 1)=5
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _p0 rest0
  apply rest0
  intro _p1 rest1
  apply rest1
  intro law _remaining
  exact deny (law (fermatVal 1) (fermatGraph 1))

theorem exactConst2 : (fermatVal 2)=17 := by
  change (fermatVal 2)=17
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _p0 rest0
  apply rest0
  intro _p1 rest1
  apply rest1
  intro _p2 rest2
  apply rest2
  intro law _remaining
  exact deny (law (fermatVal 2) (fermatGraph 2))

theorem exactStrict : ∀ {m n : Nat}, m<n → (fermatVal m)<(fermatVal n) := by
  intro m n H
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
  exact deny ((nltIff _ _).mp (law m n (fermatVal m) (fermatVal n) ((nltIff _ _).mpr H) (fermatGraph m) (fermatGraph n)))

theorem exactMono : ∀ {m n : Nat}, m≤n → (fermatVal m)≤(fermatVal n) := by
  intro m n H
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
  intro law _remaining
  exact deny ((nleIff _ _).mp (law m n (fermatVal m) (fermatVal n) ((nleIff _ _).mpr H) (fermatGraph m) (fermatGraph n)))

theorem exactInj : ∀ {m n : Nat}, (fermatVal m)=(fermatVal n) → m=n := by
  intro m n H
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
  intro law _remaining
  exact deny (law m n (fermatVal m) (fermatVal n) (fermatGraph m) (fermatGraph n) H)

theorem exactLower : ∀ n : Nat, 3≤(fermatVal n) := by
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
  exact deny ((nleIff _ _).mp (law n (fermatVal n) (fermatGraph n)))

theorem exactLowerStrict : ∀ n : Nat, 2<(fermatVal n) := by
  intro n; exact exactLower n

theorem exactOdd : ∀ n : Nat, oddNat (fermatVal n) := by
  intro n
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
  intro _p5 rest5
  apply rest5
  intro _p6 rest6
  apply rest6
  intro _p7 rest7
  apply rest7
  intro law _remaining
  exact law n (fermatVal n) (fermatGraph n) deny

theorem exactSucc : ∀ n : Nat, fermatVal (n+1)=Nat.pow (fermatVal n-1) 2+1 := by
  intro n
  rw [squareView]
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
  exact deny (law n (fermatVal n) (fermatVal (n+1)) (fermatVal n-1) (fermatGraph n) (fermatGraph (n+1)) ((nsubIff _ _ _).mpr rfl))

theorem exactSquareBound : ∀ n : Nat, 2*Nat.pow (fermatVal n-1) 2≤Nat.pow (fermatVal (n+1)) 2 := by
  intro n
  rw [squareView,squareView]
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
  exact deny ((nleIff _ _).mp (law n (fermatVal n) (fermatVal (n+1)) (fermatVal n-1) (fermatGraph n) (fermatGraph (n+1)) ((nsubIff _ _ _).mpr rfl)))

theorem exactSecond : ∀ n : Nat, fermatVal (n+2)=Nat.pow (fermatVal (n+1)) 2-2*Nat.pow (fermatVal n-1) 2 := by
  intro n
  rw [squareView,squareView]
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
  exact deny (law n (fermatVal n) (fermatVal (n+1)) (fermatVal (n+2)) (fermatVal n-1) _ (fermatGraph n) (fermatGraph (n+1)) (fermatGraph (n+2)) ((nsubIff _ _ _).mpr rfl) ((nsubIff _ _ _).mpr rfl))

theorem exactNeOne : ∀ n : Nat, fermatVal n≠1 := by
  intro n deny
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
  exact _remaining n (fermatVal n) (fermatGraph n) deny
end Peanlib.FermatExact
#print axioms Peanlib.FermatExact.exactConst0
#print axioms Peanlib.FermatExact.exactConst1
#print axioms Peanlib.FermatExact.exactConst2
#print axioms Peanlib.FermatExact.exactStrict
#print axioms Peanlib.FermatExact.exactMono
#print axioms Peanlib.FermatExact.exactInj
#print axioms Peanlib.FermatExact.exactLower
#print axioms Peanlib.FermatExact.exactLowerStrict
#print axioms Peanlib.FermatExact.exactOdd
#print axioms Peanlib.FermatExact.exactSucc
#print axioms Peanlib.FermatExact.exactSquareBound
#print axioms Peanlib.FermatExact.exactSecond
#print axioms Peanlib.FermatExact.exactNeOne
