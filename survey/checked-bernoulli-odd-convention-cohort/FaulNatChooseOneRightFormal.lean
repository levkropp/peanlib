import Replay
import FaulNatChooseOneRightLinked
import FaulChooseUniqueLinked
import FaulChooseSingletonFormal
namespace Peanlib.FaulNatChooseOneRightFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulNatChooseOneRightLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
z
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
= 2 4
imp 10 11
+ 5 2
= 13 0
imp 14 7
all 15
imp 16 7
v n3
+ 5 18
v n5
= 19 20
s 5
+ 22 2
v n1
* 5 24
s 25
= 23 26
imp 27 7
all 28
imp 29 7
* 2 26
+ 31 5
= 0 32
imp 33 7
all 34
imp 35 7
imp 36 7
imp 30 37
imp 38 7
v n10
= 3 40
imp 41 7
all 42
imp 43 7
s 24
+ 45 2
* 1 18
s 47
= 46 48
imp 49 7
all 50
imp 51 7
v n4
* 2 48
+ 54 24
= 53 55
imp 56 7
all 57
imp 58 7
imp 59 7
imp 52 60
imp 61 7
* 1 24
s 63
+ 64 2
s 1
* 66 18
s 67
= 65 68
imp 69 7
all 70
imp 71 7
* 2 68
+ 73 63
= 53 74
imp 75 7
all 76
imp 77 7
imp 78 7
imp 72 79
imp 80 7
imp 62 81
imp 44 82
all 83
all 84
s 20
+ 86 2
v n8
s 88
* 89 24
s 90
= 87 91
imp 92 7
all 93
imp 94 7
* 2 91
+ 96 20
= 0 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 104 7
imp 85 105
imp 106 7
imp 107 7
imp 39 108
imp 109 7
imp 110 7
all 111
imp 112 7
imp 113 7
all 114
imp 115 7
imp 10 82
all 117
all 118
s 53
+ 120 2
* 22 24
s 122
= 121 123
imp 124 7
all 125
imp 126 7
* 2 123
+ 128 53
= 0 129
imp 130 7
all 131
imp 132 7
imp 133 7
imp 127 134
imp 135 7
imp 136 7
imp 119 137
imp 138 7
imp 139 7
imp 39 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 145 7
all 146
imp 147 7
= 3 88
imp 149 7
all 150
imp 151 7
imp 152 82
all 153
all 154
s 18
+ 156 2
v n6
s 158
* 159 24
s 160
= 157 161
imp 162 7
all 163
imp 164 7
* 2 161
+ 166 18
= 0 167
imp 168 7
all 169
imp 170 7
imp 171 7
imp 165 172
imp 173 7
imp 174 7
imp 155 175
imp 176 7
imp 177 7
imp 39 178
imp 179 7
imp 180 7
all 181
imp 182 7
imp 183 7
all 184
imp 185 7
* 24 2
* 187 53
= 188 0
imp 189 7
imp 186 190
imp 191 7
imp 192 7
imp 148 193
imp 194 7
imp 195 7
imp 116 196
imp 197 7
imp 198 7
imp 21 199
imp 200 7
imp 201 7
all 202
imp 203 7
imp 204 7
all 205
imp 206 7
imp 207 7
all 208
imp 209 7
imp 210 7
all 211
imp 212 7
imp 17 213
imp 214 7
imp 12 215
imp 216 7
= 2 24
imp 217 218
all 219
all 220"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulNatChooseOneRightLinked.target = (.imp FaulChooseUniqueLinked.target (.imp Peanlib.FaulChooseSingletonFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulChooseUniqueLinked.target (.imp Peanlib.FaulChooseSingletonFormal.fullTarget fullTarget)) := terminalExact ▸ FaulNatChooseOneRightLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulChooseUniqueLinked.target)
    FaulChooseUniqueLinked.paProof.2.1 h0 FaulChooseUniqueLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulChooseSingletonFormal.fullTarget)
    Peanlib.FaulChooseSingletonFormal.fullPA.2.1 h1 Peanlib.FaulChooseSingletonFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulNatChooseOneRightFormal
#print axioms Peanlib.FaulNatChooseOneRightFormal.fullTargetExact
#print axioms Peanlib.FaulNatChooseOneRightFormal.fullDerivation
#print axioms Peanlib.FaulNatChooseOneRightFormal.fullPA
#print axioms Peanlib.FaulNatChooseOneRightFormal.exportedNegative
