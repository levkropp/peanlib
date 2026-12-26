import Replay
import EisensteinHBridgeLinked
import EisensteinInductionFormal
namespace Peanlib.EisensteinHBridgeFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (EisensteinHBridgeLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n5
v n4
* 0 1
z
= 2 3
v n3
v n2
* 5 6
= 7 3
v n1
v n0
* 9 10
= 11 3
+ 9 10
= 13 3
bot
imp 14 15
s 3
s 17
s 18
* 19 10
v n6
+ 21 0
= 20 22
imp 23 15
all 24
imp 25 15
imp 26 15
+ 1 5
= 20 28
imp 29 15
all 30
imp 31 15
imp 32 15
+ 6 9
= 20 34
imp 35 15
all 36
imp 37 15
v n7
+ 39 21
= 11 40
imp 41 15
all 42
imp 43 15
+ 0 1
= 11 45
imp 46 15
all 47
imp 48 15
= 10 17
imp 49 50
imp 44 51
all 52
* 0 0
* 1 1
+ 54 55
* 56 0
* 1 0
+ 58 2
* 59 1
+ 57 60
* 5 5
* 6 6
+ 62 63
* 64 5
* 6 5
+ 66 7
* 67 6
+ 65 68
+ 61 69
* 10 9
+ 71 11
* 72 9
* 9 9
* 10 10
+ 74 75
* 76 10
+ 73 77
+ 70 78
* 59 0
* 56 1
+ 80 81
* 67 5
* 64 6
+ 83 84
+ 82 85
* 76 9
* 72 10
+ 87 88
+ 86 89
= 79 90
imp 91 15
imp 53 92
imp 38 93
imp 33 94
imp 27 95
imp 16 96
imp 12 97
imp 8 98
imp 4 99
all 100
all 101
all 102
all 103
all 104
all 105"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinHBridgeLinked.target = (.imp Peanlib.EisensteinInductionFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.EisensteinInductionFormal.fullTarget fullTarget) := terminalExact ▸ EisensteinHBridgeLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.EisensteinInductionFormal.fullTarget)
    Peanlib.EisensteinInductionFormal.fullPA.2.1 h0 Peanlib.EisensteinInductionFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinHBridgeFormal

#print axioms Peanlib.EisensteinHBridgeFormal.fullTargetExact
#print axioms Peanlib.EisensteinHBridgeFormal.fullDerivation
#print axioms Peanlib.EisensteinHBridgeFormal.fullPA
#print axioms Peanlib.EisensteinHBridgeFormal.exportedNegative
