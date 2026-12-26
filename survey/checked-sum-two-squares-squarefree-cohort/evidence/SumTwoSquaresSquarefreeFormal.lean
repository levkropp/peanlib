import QuadraticNegOneFormal
import SumTwoSquaresCRTLinked
import SumTwoSquaresSquarefreeLinked
namespace Peanlib.SumTwoSquaresSquarefreeFormal
open Peanis
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
noncomputable def fullTarget : Form := Peanlib.QuadraticLinks.dropPremises 2 SumTwoSquaresSquarefreeLinked.target
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 5 3
= 27 11
imp 28 7
all 29
imp 30 7
* 5 5
+ 32 1
* 13 11
+ 33 34
* 13 3
+ 0 36
= 35 37
imp 38 7
all 39
imp 40 7
imp 41 7
all 42
imp 43 7
imp 44 7
all 45
imp 46 7
s 2
s 48
* 49 11
+ 13 50
* 49 3
+ 48 52
= 51 53
imp 54 7
all 55
imp 56 7
imp 57 7
all 58
imp 59 7
imp 60 7
imp 47 61
imp 31 62
imp 26 63
all 64
all 65
* 11 11
* 67 3
= 68 5
imp 69 7
all 70
imp 71 7
imp 72 18
all 73
= 4 11
imp 75 7
all 76
imp 77 7
= 12 5
imp 79 7
all 80
imp 81 7
= 3 11
imp 19 83
imp 82 84
all 85
imp 86 7
imp 78 87
imp 88 7
+ 5 50
= 90 53
imp 91 7
all 92
imp 93 7
imp 94 7
all 95
imp 96 7
imp 97 7
imp 82 98
imp 89 99
all 100
imp 101 47
imp 74 102
all 103
imp 104 7
imp 66 105
imp 106 7"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl SumTwoSquaresSquarefreeLinked.paProof.2.2 Peanlib.QuadraticNegOneFormal.fullDerivation) SumTwoSquaresCRTLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4))) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False)))))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0)))) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False)))) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end Peanlib.SumTwoSquaresSquarefreeFormal
#print axioms Peanlib.SumTwoSquaresSquarefreeFormal.fullTargetExact
#print axioms Peanlib.SumTwoSquaresSquarefreeFormal.fullDerivation
#print axioms Peanlib.SumTwoSquaresSquarefreeFormal.fullPA
#print axioms Peanlib.SumTwoSquaresSquarefreeFormal.exportedNegative
