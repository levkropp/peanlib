import SumTwoSquaresSquarefreeFormal
import SumTwoSquaresDivisorLinked
namespace Peanlib.SumTwoSquaresDivisorFormal
open Peanis
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
noncomputable def fullTarget : Form := Peanlib.QuadraticLinks.dropPremises 1 SumTwoSquaresDivisorLinked.target
def expectedFullTarget : Form := peanis_table% "v n1
* 0 0
v n0
* 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
= 2 11
imp 9 12
all 13
* 4 4
+ 15 11
v n3
* 17 0
+ 16 18
* 17 2
+ 10 20
= 19 21
imp 22 6
all 23
imp 24 6
imp 25 6
all 26
imp 27 6
imp 28 6
all 29
imp 30 6
* 0 2
= 32 4
imp 33 6
all 34
imp 35 6
s 11
s 37
s 38
* 39 0
+ 4 40
* 39 2
+ 38 42
= 41 43
imp 44 6
all 45
imp 46 6
imp 47 6
all 48
imp 49 6
imp 50 6
imp 36 51
all 52
imp 31 53
imp 53 31
imp 55 6
imp 54 56
imp 57 6
imp 14 58
all 59"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl SumTwoSquaresDivisorLinked.paProof.2.2 Peanlib.SumTwoSquaresSquarefreeFormal.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0)))) → (((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False)))) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False))) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))) :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end Peanlib.SumTwoSquaresDivisorFormal
#print axioms Peanlib.SumTwoSquaresDivisorFormal.fullTargetExact
#print axioms Peanlib.SumTwoSquaresDivisorFormal.fullDerivation
#print axioms Peanlib.SumTwoSquaresDivisorFormal.fullPA
#print axioms Peanlib.SumTwoSquaresDivisorFormal.exportedNegative
