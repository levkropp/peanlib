import Replay
import PellPowerTotalLinked
import PellPowerBaseFormal
namespace Peanlib.PellPowerTotalFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellPowerTotalLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
+ 1 0
* 2 2
+ 3 1
+ 0 0
* 5 5
+ 6 0
+ 4 7
* 8 8
+ 9 4
s 10
v n0
+ 11 12
v n1
* 1 14
s 15
= 13 16
bot
imp 17 18
all 19
imp 20 18
v n2
* 12 16
+ 23 10
= 22 24
imp 25 18
all 26
imp 27 18
imp 28 18
imp 21 29
imp 30 18
v n6
v n5
+ 32 33
* 34 34
+ 35 32
v n4
v n3
+ 37 38
* 39 39
+ 40 37
+ 36 41
* 42 42
+ 43 36
s 44
+ 45 12
v n7
s 47
* 48 14
s 49
= 46 50
imp 51 18
all 52
imp 53 18
* 12 50
+ 55 44
= 22 56
imp 57 18
all 58
imp 59 18
imp 60 18
imp 54 61
imp 62 18
s 38
+ 64 12
v n10
= 65 66
imp 67 18
all 68
imp 69 18
s 22
+ 71 12
* 64 37
s 73
= 72 74
imp 75 18
all 76
imp 77 18
* 12 74
+ 79 22
= 33 80
imp 81 18
all 82
imp 83 18
imp 84 18
imp 78 85
imp 86 18
s 14
+ 88 12
s 64
* 90 37
s 91
= 89 92
imp 93 18
all 94
imp 95 18
* 12 92
+ 97 14
= 33 98
imp 99 18
all 100
imp 101 18
imp 102 18
imp 96 103
imp 104 18
v n9
+ 47 32
* 107 107
+ 108 47
+ 33 37
* 110 110
+ 111 33
+ 109 112
* 113 113
+ 114 109
= 106 115
v n8
+ 38 22
* 118 118
+ 119 38
+ 14 12
* 121 121
+ 122 14
+ 120 123
* 124 124
+ 125 120
= 117 126
* 38 22
= 128 0
v n21
* 47 130
v n20
* 32 132
+ 131 133
v n23
v n19
* 33 136
v n18
* 37 138
+ 137 139
* 135 140
v n22
* 37 136
* 33 138
+ 143 144
* 142 145
+ 141 146
+ 134 147
+ 148 22
* 32 130
* 47 132
+ 150 151
* 142 140
* 135 145
+ 153 154
+ 152 155
+ 156 38
= 149 157
* 14 12
= 159 0
* 47 136
* 32 138
+ 161 162
* 33 130
* 37 132
+ 164 165
+ 163 166
+ 167 12
* 32 136
* 47 138
+ 169 170
* 37 130
* 33 132
+ 172 173
+ 171 174
+ 175 14
= 168 176
imp 177 18
imp 160 178
imp 179 18
imp 180 18
imp 158 181
imp 182 18
imp 183 18
imp 129 184
imp 185 18
imp 186 18
imp 127 187
imp 188 18
imp 189 18
imp 116 190
imp 191 18
imp 192 18
all 193
imp 194 18
imp 195 18
all 196
imp 197 18
imp 198 18
all 199
imp 200 18
imp 201 18
all 202
imp 203 18
imp 204 18
all 205
imp 206 18
imp 207 18
all 208
imp 209 18
imp 210 18
all 211
imp 212 18
imp 213 18
all 214
imp 215 18
imp 105 216
imp 87 217
imp 70 218
all 219
all 220
all 221
imp 222 18
imp 63 223
imp 224 18
imp 225 18
imp 31 226
imp 227 18
imp 228 18
all 229
imp 230 18
imp 231 18
all 232
imp 233 18
imp 234 18
all 235
imp 236 18
imp 237 18
all 238
imp 239 18
imp 240 18
all 241
imp 242 18
imp 243 18
all 244
imp 245 18
all 246
all 247
all 248
all 249
all 250
all 251
all 252"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellPowerTotalLinked.target = (.imp Peanlib.PellPowerBaseFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellPowerBaseFormal.fullTarget fullTarget) := terminalExact ▸ PellPowerTotalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellPowerBaseFormal.fullTarget)
    Peanlib.PellPowerBaseFormal.fullPA.2.1 h0 Peanlib.PellPowerBaseFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellPowerTotalFormal
#print axioms Peanlib.PellPowerTotalFormal.fullTargetExact
#print axioms Peanlib.PellPowerTotalFormal.fullDerivation
#print axioms Peanlib.PellPowerTotalFormal.fullPA
#print axioms Peanlib.PellPowerTotalFormal.exportedNegative
