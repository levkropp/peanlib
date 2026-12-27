import Replay
import FaulOddSecondTermLinked
import FaulNatChooseOneRightFormal
namespace Peanlib.FaulOddSecondTermFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulOddSecondTermLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
z
s 4
s 5
v n6
* 6 7
s 8
= 3 9
bot
imp 10 11
all 12
imp 13 11
v n7
* 2 9
+ 16 0
= 15 17
imp 18 11
all 19
imp 20 11
imp 21 11
imp 14 22
imp 23 11
v n5
s 25
+ 26 2
= 27 5
imp 28 11
all 29
imp 30 11
= 2 4
imp 31 32
+ 5 2
= 34 25
imp 35 11
all 36
imp 37 11
v n3
+ 5 39
v n8
= 40 41
+ 6 2
v n1
* 5 44
s 45
= 43 46
imp 47 11
all 48
imp 49 11
* 2 46
+ 51 5
= 0 52
imp 53 11
all 54
imp 55 11
imp 56 11
imp 50 57
imp 58 11
v n13
= 3 60
imp 61 11
all 62
imp 63 11
s 44
+ 65 2
* 1 39
s 67
= 66 68
imp 69 11
all 70
imp 71 11
v n4
* 2 68
+ 74 44
= 73 75
imp 76 11
all 77
imp 78 11
imp 79 11
imp 72 80
imp 81 11
* 1 44
s 83
+ 84 2
s 1
* 86 39
s 87
= 85 88
imp 89 11
all 90
imp 91 11
* 2 88
+ 93 83
= 73 94
imp 95 11
all 96
imp 97 11
imp 98 11
imp 92 99
imp 100 11
imp 82 101
imp 64 102
all 103
all 104
v n11
s 106
* 107 44
s 108
= 27 109
imp 110 11
all 111
imp 112 11
* 2 109
+ 114 25
= 0 115
imp 116 11
all 117
imp 118 11
imp 119 11
imp 113 120
imp 121 11
imp 122 11
imp 105 123
imp 124 11
imp 125 11
imp 59 126
imp 127 11
imp 128 11
all 129
imp 130 11
imp 131 11
all 132
imp 133 11
= 3 5
imp 135 11
all 136
imp 137 11
imp 138 102
all 139
all 140
s 73
+ 142 2
* 6 44
s 144
= 143 145
imp 146 11
all 147
imp 148 11
* 2 145
+ 150 73
= 0 151
imp 152 11
all 153
imp 154 11
imp 155 11
imp 149 156
imp 157 11
imp 158 11
imp 141 159
imp 160 11
imp 161 11
imp 59 162
imp 163 11
imp 164 11
all 165
imp 166 11
imp 167 11
all 168
imp 169 11
= 3 41
imp 171 11
all 172
imp 173 11
imp 174 102
all 175
all 176
s 39
+ 178 2
s 7
* 180 44
s 181
= 179 182
imp 183 11
all 184
imp 185 11
* 2 182
+ 187 39
= 0 188
imp 189 11
all 190
imp 191 11
imp 192 11
imp 186 193
imp 194 11
imp 195 11
imp 177 196
imp 197 11
imp 198 11
imp 59 199
imp 200 11
imp 201 11
all 202
imp 203 11
imp 204 11
all 205
imp 206 11
* 44 2
* 208 73
= 209 0
imp 210 11
imp 207 211
imp 212 11
imp 213 11
imp 170 214
imp 215 11
imp 216 11
imp 134 217
imp 218 11
imp 219 11
imp 42 220
imp 221 11
imp 222 11
all 223
imp 224 11
imp 225 11
all 226
imp 227 11
imp 228 11
all 229
imp 230 11
imp 231 11
all 232
imp 233 11
imp 38 234
imp 235 11
imp 33 236
imp 237 11
= 39 208
imp 239 11
imp 238 240
imp 241 11
imp 242 11
imp 24 243
imp 244 11
imp 245 11
all 246
imp 247 11
imp 248 11
all 249
imp 250 11
* 6 73
s 252
= 66 253
imp 254 11
all 255
imp 256 11
* 2 253
+ 258 44
= 25 259
imp 260 11
all 261
imp 262 11
imp 263 11
imp 257 264
imp 265 11
* 0 2
= 44 267
imp 266 268
imp 251 269
all 270
all 271
all 272
all 273
all 274"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulOddSecondTermLinked.target = (.imp Peanlib.FaulNatChooseOneRightFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulNatChooseOneRightFormal.fullTarget fullTarget) := terminalExact ▸ FaulOddSecondTermLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulNatChooseOneRightFormal.fullTarget)
    Peanlib.FaulNatChooseOneRightFormal.fullPA.2.1 h0 Peanlib.FaulNatChooseOneRightFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulOddSecondTermFormal
#print axioms Peanlib.FaulOddSecondTermFormal.fullTargetExact
#print axioms Peanlib.FaulOddSecondTermFormal.fullDerivation
#print axioms Peanlib.FaulOddSecondTermFormal.fullPA
#print axioms Peanlib.FaulOddSecondTermFormal.exportedNegative
