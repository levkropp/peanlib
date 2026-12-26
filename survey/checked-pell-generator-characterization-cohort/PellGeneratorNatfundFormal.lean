import Replay
import PellGeneratorNatfundLinked
import PellApproxMnonzeroLinked
namespace Peanlib.PellGeneratorNatfundFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellGeneratorNatfundLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "z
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
+ 1 3
v n1
= 11 12
imp 13 7
all 14
imp 15 7
* 12 12
* 3 3
* 5 18
+ 19 1
= 17 20
imp 21 7
imp 16 22
imp 23 7
v n4
* 25 18
+ 26 1
= 17 27
imp 28 7
imp 16 29
imp 30 7
imp 31 7
all 32
imp 33 7
v n3
+ 35 3
= 36 12
imp 37 7
all 38
imp 39 7
imp 34 40
all 41
* 12 0
= 43 0
* 3 0
= 45 0
* 0 0
+ 17 47
+ 18 47
* 0 49
* 0 3
+ 51 45
* 5 52
+ 50 53
+ 48 54
+ 55 0
* 0 12
+ 57 43
* 5 49
* 0 52
+ 59 60
+ 58 61
+ 62 1
= 56 63
+ 1 0
s 65
+ 66 3
= 67 5
imp 68 7
all 69
imp 70 7
* 35 5
= 72 0
* 12 3
= 74 0
* 35 35
* 5 5
+ 76 77
+ 17 18
* 0 79
v n6
* 3 12
+ 82 74
* 81 83
+ 80 84
+ 78 85
+ 86 0
* 5 35
+ 88 72
* 81 79
* 0 83
+ 90 91
+ 89 92
+ 93 1
= 87 94
+ 1 35
s 96
+ 97 3
= 98 25
imp 99 7
all 100
imp 101 7
+ 81 0
+ 103 3
+ 25 35
= 104 105
imp 106 7
all 107
imp 108 7
imp 102 109
imp 95 110
imp 75 111
imp 73 112
all 113
all 114
all 115
all 116
imp 117 7
imp 16 118
imp 119 7
imp 120 7
imp 71 121
imp 122 7
imp 123 7
imp 64 124
imp 125 7
imp 126 7
imp 46 127
imp 128 7
imp 129 7
imp 44 130
imp 131 7
imp 42 132
imp 24 133
imp 10 134
all 135
all 136
all 137"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellGeneratorNatfundLinked.target = (.imp PellApproxMnonzeroLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxMnonzeroLinked.target fullTarget) := terminalExact ▸ PellGeneratorNatfundLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxMnonzeroLinked.target)
    PellApproxMnonzeroLinked.paProof.2.1 h0 PellApproxMnonzeroLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellGeneratorNatfundFormal
#print axioms Peanlib.PellGeneratorNatfundFormal.fullTargetExact
#print axioms Peanlib.PellGeneratorNatfundFormal.fullDerivation
#print axioms Peanlib.PellGeneratorNatfundFormal.fullPA
#print axioms Peanlib.PellGeneratorNatfundFormal.exportedNegative
