import FourSquaresOddFormal
import FourSquaresInitialLinked
import FourSquaresHalfLinked
import FourSquaresLagrangeLinked
namespace Peanlib.FourSquaresLagrangeFormal
open Peanis
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
noncomputable def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
noncomputable def dropPremises (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n
noncomputable def fullTarget : Form := dropPremises 4 FourSquaresLagrangeLinked.target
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
v n3
* 26 26
* 12 12
+ 27 28
* 5 5
+ 29 30
* 3 3
+ 31 32
v n4
= 33 34
imp 35 7
all 36
imp 37 7
imp 38 7
all 39
imp 40 7
imp 41 7
all 42
imp 43 7
imp 44 7
all 45
imp 46 7
imp 25 47
all 48
all 47
imp 50 7
imp 49 51
imp 52 7"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl FourSquaresLagrangeLinked.paProof.2.2 FourSquaresInitialLinked.paProof.2.2) FourSquaresHalfLinked.paProof.2.2) Peanlib.FourSquaresOddFormal.fullDerivation) Replay.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((((n1 * n1) + (n2 * n2)) + (n3 * n3)) + (n4 * n4)) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((((n1 * n1) + (n2 * n2)) + (n3 * n3)) + (n4 * n4)) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end Peanlib.FourSquaresLagrangeFormal
#print axioms Peanlib.FourSquaresLagrangeFormal.fullTargetExact
#print axioms Peanlib.FourSquaresLagrangeFormal.fullDerivation
#print axioms Peanlib.FourSquaresLagrangeFormal.fullPA
#print axioms Peanlib.FourSquaresLagrangeFormal.exportedNegative
