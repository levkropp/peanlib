import Replay
import FaulChooseSingletonLinked
import FaulChoosePascalFormal
namespace Peanlib.FaulChooseSingletonFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulChooseSingletonLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n1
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
v n4
= 19 20
s 5
+ 22 2
* 5 0
s 24
= 23 25
imp 26 7
all 27
imp 28 7
v n2
* 2 25
+ 31 5
= 30 32
imp 33 7
all 34
imp 35 7
imp 36 7
imp 29 37
imp 38 7
s 30
+ 40 2
v n9
= 41 42
imp 43 7
all 44
imp 45 7
* 40 18
s 47
= 3 48
imp 49 7
all 50
imp 51 7
* 2 48
+ 53 0
= 20 54
imp 55 7
all 56
imp 57 7
imp 58 7
imp 52 59
imp 60 7
* 40 0
s 62
+ 63 2
s 40
* 65 18
s 66
= 64 67
imp 68 7
all 69
imp 70 7
* 2 67
+ 72 62
= 20 73
imp 74 7
all 75
imp 76 7
imp 77 7
imp 71 78
imp 79 7
imp 61 80
imp 46 81
all 82
all 83
v n5
s 85
+ 86 2
v n7
s 88
* 89 0
s 90
= 87 91
imp 92 7
all 93
imp 94 7
* 2 91
+ 96 85
= 30 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 104 7
imp 84 105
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
= 41 5
imp 117 7
all 118
imp 119 7
imp 120 81
all 121
all 122
s 20
+ 124 2
* 22 0
s 126
= 125 127
imp 128 7
all 129
imp 130 7
* 2 127
+ 132 20
= 30 133
imp 134 7
all 135
imp 136 7
imp 137 7
imp 131 138
imp 139 7
imp 140 7
imp 123 141
imp 142 7
imp 143 7
imp 39 144
imp 145 7
imp 146 7
all 147
imp 148 7
imp 149 7
all 150
imp 151 7
v n8
= 41 153
imp 154 7
all 155
imp 156 7
imp 157 81
all 158
all 159
s 18
+ 161 2
v n6
s 163
* 164 0
s 165
= 162 166
imp 167 7
all 168
imp 169 7
* 2 166
+ 171 18
= 30 172
imp 173 7
all 174
imp 175 7
imp 176 7
imp 170 177
imp 178 7
imp 179 7
imp 160 180
imp 181 7
imp 182 7
imp 39 183
imp 184 7
imp 185 7
all 186
imp 187 7
imp 188 7
all 189
imp 190 7
* 0 2
* 192 20
= 193 30
imp 194 7
imp 191 195
imp 196 7
imp 197 7
imp 152 198
imp 199 7
imp 200 7
imp 116 201
imp 202 7
imp 203 7
imp 21 204
imp 205 7
imp 206 7
all 207
imp 208 7
imp 209 7
all 210
imp 211 7
imp 212 7
all 213
imp 214 7
imp 215 7
all 216
imp 217 7
imp 17 218
imp 219 7
imp 12 220
imp 221 7
all 222"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulChooseSingletonLinked.target = (.imp Peanlib.FaulChoosePascalFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulChoosePascalFormal.fullTarget fullTarget) := terminalExact ▸ FaulChooseSingletonLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulChoosePascalFormal.fullTarget)
    Peanlib.FaulChoosePascalFormal.fullPA.2.1 h0 Peanlib.FaulChoosePascalFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulChooseSingletonFormal
#print axioms Peanlib.FaulChooseSingletonFormal.fullTargetExact
#print axioms Peanlib.FaulChooseSingletonFormal.fullDerivation
#print axioms Peanlib.FaulChooseSingletonFormal.fullPA
#print axioms Peanlib.FaulChooseSingletonFormal.exportedNegative
