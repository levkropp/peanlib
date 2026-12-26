import SumTwoSquaresCoprimeLinked
import SumTwoSquaresGridLinked
import SumTwoSquaresDecompLinked
namespace Peanlib.SumTwoSquaresDecompRebasedFormal
open Peanis
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
noncomputable def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
noncomputable def fullTarget : Form := implicationBody (implicationBody SumTwoSquaresDecompLinked.target)
def expectedFullTarget : Form := peanis_table% "v n2
v n1
* 1 1
v n0
* 3 3
+ 2 4
= 0 5
bot
imp 6 7
all 8
imp 9 7
imp 10 7
all 11
imp 12 7
* 2 3
= 0 14
* 0 0
z
s 17
+ 16 18
v n3
* 20 1
+ 19 21
* 20 3
+ 17 23
= 22 24
imp 25 7
all 26
imp 27 7
imp 28 7
all 29
imp 30 7
imp 31 7
all 32
imp 33 7
imp 34 7
imp 15 35
imp 36 7
imp 37 7
all 38
imp 39 7
imp 40 7
all 41
imp 42 7
imp 13 43
imp 43 13
imp 45 7
imp 44 46
imp 47 7
all 48"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl SumTwoSquaresDecompLinked.paProof.2.2 SumTwoSquaresCoprimeLinked.paProof.2.2) SumTwoSquaresGridLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (∀ n0 : Nat, (((((∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 = ((n1 * n1) * n2)) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n3 * n3) + (Nat.succ 0)) + (n2 * n4)) = (0 + (n2 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 = ((n1 * n1) * n2)) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n3 * n3) + (Nat.succ 0)) + (n2 * n4)) = (0 + (n2 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → False)) → False) → False)) → False)) → False)) → False)) :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end Peanlib.SumTwoSquaresDecompRebasedFormal
#print axioms Peanlib.SumTwoSquaresDecompRebasedFormal.fullTargetExact
#print axioms Peanlib.SumTwoSquaresDecompRebasedFormal.fullDerivation
#print axioms Peanlib.SumTwoSquaresDecompRebasedFormal.fullPA
#print axioms Peanlib.SumTwoSquaresDecompRebasedFormal.exportedNegative
