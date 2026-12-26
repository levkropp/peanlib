import QuadraticNegOneFormal
import SumTwoSquaresGridLinked
import SumTwoSquaresPrimeLinked
namespace Peanlib.SumTwoSquaresPrimeFormal
open Peanis
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
noncomputable def fullTarget : Form := Peanlib.QuadraticLinks.dropPremises 2 SumTwoSquaresPrimeLinked.target
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
s 2
s 26
* 27 5
+ 12 28
* 27 3
+ 26 30
= 29 31
imp 32 7
all 33
imp 34 7
imp 35 7
all 36
imp 37 7
imp 38 7
* 5 5
* 3 3
+ 40 41
= 12 42
imp 43 7
all 44
imp 45 7
imp 46 7
all 47
imp 48 7
imp 39 49
imp 25 50
all 51"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl SumTwoSquaresPrimeLinked.paProof.2.2 Peanlib.QuadraticNegOneFormal.fullDerivation) SumTwoSquaresGridLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → False)) → False) → False)) → False)))) :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end Peanlib.SumTwoSquaresPrimeFormal
#print axioms Peanlib.SumTwoSquaresPrimeFormal.fullTargetExact
#print axioms Peanlib.SumTwoSquaresPrimeFormal.fullDerivation
#print axioms Peanlib.SumTwoSquaresPrimeFormal.fullPA
#print axioms Peanlib.SumTwoSquaresPrimeFormal.exportedNegative
