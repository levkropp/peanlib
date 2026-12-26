import FourSquaresCenteredLinked
import FourSquaresOddLinked
namespace Peanlib.FourSquaresOddFormal
open Peanis
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
noncomputable def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
noncomputable def dropPremises (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n
noncomputable def fullTarget : Form := dropPremises 2 FourSquaresOddLinked.target
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n6
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n7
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
v n5
= 4 27
imp 28 7
all 29
imp 30 7
s 27
+ 32 3
= 33 5
imp 34 7
all 35
imp 36 7
* 2 3
+ 38 1
= 27 39
imp 40 7
all 41
imp 42 7
v n3
* 44 44
v n2
* 46 46
+ 45 47
* 11 11
+ 48 49
* 3 3
+ 50 51
v n4
* 53 27
= 52 54
+ 1 3
= 56 11
imp 57 7
all 58
imp 59 7
s 11
+ 61 3
= 62 5
imp 63 7
all 64
imp 65 7
v n10
* 53 67
= 52 68
imp 69 7
all 70
imp 71 7
imp 72 7
all 73
imp 74 7
imp 75 7
all 76
imp 77 7
imp 78 7
all 79
imp 80 7
imp 81 7
imp 66 82
imp 83 7
imp 84 7
imp 60 85
imp 86 7
imp 87 7
all 88
imp 89 7
imp 55 90
imp 43 91
imp 37 92
imp 31 93
imp 26 94
all 95
all 96
all 97
all 98
all 99
all 100"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl FourSquaresOddLinked.paProof.2.2 FourSquaresCenteredLinked.paProof.2.2) Replay.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0))) → False)) → False) → ((((((n2 * n2) + (n3 * n3)) + (n4 * n4)) + (n5 * n5)) = (n1 * n0)) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n6) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((((n7 * n7) + (n8 * n8)) + (n9 * n9)) + (n10 * n10)) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))) :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end Peanlib.FourSquaresOddFormal
#print axioms Peanlib.FourSquaresOddFormal.fullTargetExact
#print axioms Peanlib.FourSquaresOddFormal.fullDerivation
#print axioms Peanlib.FourSquaresOddFormal.fullPA
#print axioms Peanlib.FourSquaresOddFormal.exportedNegative
