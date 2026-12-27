import Replay
import PriorUnitLinked
namespace Peanlib.QuadNormUnitFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail Replay.target
def expectedFullTarget : Form :=
  peanis_table% "v n11
z
= 0 1
v n10
* 0 3
= 4 1
v n9
v n8
* 6 7
= 8 1
v n7
v n6
* 10 11
= 12 1
v n5
v n4
* 14 15
= 16 1
* 6 6
* 7 7
+ 18 19
* 3 10
* 0 11
+ 21 22
* 23 10
* 0 10
* 3 11
+ 25 26
* 27 11
+ 24 28
+ 20 29
+ 30 15
* 7 6
+ 32 8
* 27 10
* 23 11
+ 34 35
+ 33 36
+ 37 14
= 31 38
v n3
v n2
* 40 41
= 42 1
v n1
v n0
* 44 45
= 46 1
* 6 40
* 7 41
+ 48 49
* 27 44
* 23 45
+ 51 52
+ 50 53
+ 54 1
* 7 40
* 6 41
+ 56 57
* 23 44
* 27 45
+ 59 60
+ 58 61
s 1
+ 62 63
= 55 64
* 6 44
* 7 45
+ 66 67
* 10 40
* 11 41
+ 69 70
+ 68 71
+ 72 1
* 7 44
* 6 45
+ 74 75
* 11 40
* 10 41
+ 77 78
+ 76 79
+ 80 1
= 73 81
+ 14 1
+ 15 63
= 83 84
imp 82 85
imp 65 86
imp 47 87
imp 43 88
imp 39 89
imp 17 90
imp 13 91
imp 9 92
imp 5 93
imp 2 94
all 95
all 96
all 97
all 98
all 99
all 100
all 101
all 102
all 103
all 104
all 105
all 106
* 14 14
* 15 15
+ 108 109
* 79 40
* 71 41
+ 111 112
+ 110 113
+ 114 45
* 15 14
+ 116 16
* 71 40
* 79 41
+ 118 119
+ 117 120
+ 121 44
= 115 122
+ 44 1
+ 45 63
= 124 125
+ 112 111
+ 110 127
+ 128 1
+ 119 118
+ 117 130
+ 131 63
= 129 132
* 14 41
* 15 40
+ 134 135
* 40 14
* 41 15
+ 137 138
+ 136 139
+ 140 1
* 15 41
* 14 40
+ 142 143
* 41 14
* 40 15
+ 145 146
+ 144 147
+ 148 1
= 141 149
bot
imp 150 151
imp 133 152
imp 153 151
imp 126 154
imp 123 155
imp 47 156
imp 43 157
imp 17 158
imp 13 159
all 160
all 161
all 162
all 163
all 164
all 165
all 166
all 167
imp 168 151
imp 107 169
imp 170 151"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : Replay.target = (.imp PriorUnitLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PriorUnitLinked.target fullTarget) := terminalExact ▸ Replay.paProof.2.2
  exact Derives.app (m := .pa) (a := PriorUnitLinked.target) PriorUnitLinked.paProof.2.1 h0 PriorUnitLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.QuadNormUnitFormal
#print axioms Peanlib.QuadNormUnitFormal.fullTargetExact
#print axioms Peanlib.QuadNormUnitFormal.fullDerivation
#print axioms Peanlib.QuadNormUnitFormal.fullPA
#print axioms Peanlib.QuadNormUnitFormal.exportedNegative
