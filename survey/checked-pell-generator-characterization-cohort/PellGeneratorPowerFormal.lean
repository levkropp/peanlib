import Replay
import PellGeneratorPowerLinked
import PellGeneratorStepFormal
import PellPowerGraphFormal
namespace Peanlib.PellGeneratorPowerFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellGeneratorPowerLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n10
v n9
* 0 1
z
= 2 3
v n8
v n7
* 5 6
= 7 3
v n6
v n5
* 9 10
= 11 3
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
+ 32 5
s 35
v n0
+ 36 37
= 38 1
bot
imp 39 40
all 41
imp 42 40
s 9
+ 44 37
= 45 6
imp 46 40
all 47
imp 48 40
+ 32 37
= 50 10
imp 51 40
all 52
imp 53 40
+ 32 3
* 55 55
+ 56 32
+ 3 3
* 58 58
+ 59 3
+ 57 60
* 61 61
+ 62 57
s 63
+ 64 37
v n1
* 32 66
s 67
= 65 68
imp 69 40
all 70
imp 71 40
v n2
* 37 68
+ 74 63
= 73 75
imp 76 40
all 77
imp 78 40
imp 79 40
imp 72 80
imp 81 40
+ 9 10
* 83 83
+ 84 9
v n4
v n3
+ 86 87
* 88 88
+ 89 86
+ 85 90
* 91 91
+ 92 85
s 93
+ 94 37
s 6
* 96 66
s 97
= 95 98
imp 99 40
all 100
imp 101 40
* 37 98
+ 103 93
= 73 104
imp 105 40
all 106
imp 107 40
imp 108 40
imp 102 109
imp 110 40
s 87
+ 112 37
= 113 0
imp 114 40
all 115
imp 116 40
s 73
+ 118 37
* 112 86
s 120
= 119 121
imp 122 40
all 123
imp 124 40
* 37 121
+ 126 73
= 10 127
imp 128 40
all 129
imp 130 40
imp 131 40
imp 125 132
imp 133 40
s 66
+ 135 37
s 112
* 137 86
s 138
= 136 139
imp 140 40
all 141
imp 142 40
* 37 139
+ 144 66
= 10 145
imp 146 40
all 147
imp 148 40
imp 149 40
imp 143 150
imp 151 40
+ 6 9
* 153 153
+ 154 6
+ 10 86
* 156 156
+ 157 10
+ 155 158
* 159 159
+ 160 155
= 1 161
+ 87 73
* 163 163
+ 164 87
+ 66 37
* 166 166
+ 167 66
+ 165 168
* 169 169
+ 170 165
= 5 171
* 87 73
= 173 3
v n21
* 6 175
v n20
* 9 177
+ 176 178
v n23
v n19
* 10 181
v n18
* 86 183
+ 182 184
* 180 185
v n22
* 86 181
* 10 183
+ 188 189
* 187 190
+ 186 191
+ 179 192
+ 193 73
* 9 175
* 6 177
+ 195 196
* 187 185
* 180 190
+ 198 199
+ 197 200
+ 201 87
= 194 202
* 66 37
= 204 3
* 6 181
* 9 183
+ 206 207
* 10 175
* 86 177
+ 209 210
+ 208 211
+ 212 37
* 9 181
* 6 183
+ 214 215
* 86 175
* 10 177
+ 217 218
+ 216 219
+ 220 66
= 213 221
imp 222 40
imp 205 223
imp 224 40
imp 225 40
imp 203 226
imp 227 40
imp 228 40
imp 174 229
imp 230 40
imp 231 40
imp 172 232
imp 233 40
imp 234 40
imp 162 235
imp 236 40
imp 237 40
all 238
imp 239 40
imp 240 40
all 241
imp 242 40
imp 243 40
all 244
imp 245 40
imp 246 40
all 247
imp 248 40
imp 249 40
all 250
imp 251 40
imp 252 40
all 253
imp 254 40
imp 255 40
all 256
imp 257 40
imp 258 40
all 259
imp 260 40
imp 152 261
imp 134 262
imp 117 263
all 264
all 265
all 266
imp 267 40
imp 111 268
imp 269 40
imp 270 40
imp 82 271
imp 272 40
imp 273 40
all 274
imp 275 40
imp 276 40
all 277
imp 278 40
+ 1 5
+ 280 37
= 281 88
imp 282 40
all 283
imp 284 40
imp 279 285
imp 54 286
imp 49 287
imp 43 288
imp 34 289
imp 12 290
imp 8 291
imp 4 292
all 293
all 294
all 295
all 296
all 297
all 298
all 299
all 300
all 301
all 302
all 303"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellGeneratorPowerLinked.target = (.imp Peanlib.PellGeneratorStepFormal.fullTarget (.imp Peanlib.PellPowerGraphFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellGeneratorStepFormal.fullTarget (.imp Peanlib.PellPowerGraphFormal.fullTarget fullTarget)) := terminalExact ▸ PellGeneratorPowerLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellGeneratorStepFormal.fullTarget)
    Peanlib.PellGeneratorStepFormal.fullPA.2.1 h0 Peanlib.PellGeneratorStepFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellPowerGraphFormal.fullTarget)
    Peanlib.PellPowerGraphFormal.fullPA.2.1 h1 Peanlib.PellPowerGraphFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellGeneratorPowerFormal
#print axioms Peanlib.PellGeneratorPowerFormal.fullTargetExact
#print axioms Peanlib.PellGeneratorPowerFormal.fullDerivation
#print axioms Peanlib.PellGeneratorPowerFormal.fullPA
#print axioms Peanlib.PellGeneratorPowerFormal.exportedNegative
