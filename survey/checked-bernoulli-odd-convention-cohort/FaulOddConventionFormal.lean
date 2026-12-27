import Replay
import FaulOddConventionLinked
import FaulOddSwapEntry1Linked
import FaulOddSwapEntry0Linked
namespace Peanlib.FaulOddConventionFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulOddConventionLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n4
s 30
v n12
* 31 32
s 33
= 3 34
imp 35 6
all 36
imp 37 6
v n13
* 2 34
+ 40 0
= 39 41
imp 42 6
all 43
imp 44 6
imp 45 6
imp 38 46
imp 47 6
v n10
* 31 49
s 50
= 12 51
imp 52 6
all 53
imp 54 6
v n11
* 2 51
+ 57 10
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
+ 2 2
= 30 66
imp 67 6
all 68
imp 69 6
= 0 10
imp 70 71
imp 70 6
= 0 2
imp 73 74
imp 75 6
imp 72 76
imp 77 6
imp 78 6
imp 65 79
imp 80 6
imp 81 6
imp 48 82
imp 83 6
imp 84 6
all 85
imp 86 6
imp 87 6
all 88
imp 89 6
imp 29 90
imp 9 91
all 92
all 93
* 1 30
s 95
= 12 96
imp 97 6
all 98
imp 99 6
v n5
* 2 96
+ 102 10
= 101 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 100 108
imp 109 6
= 3 51
imp 111 6
all 112
imp 113 6
+ 57 0
= 56 115
imp 116 6
all 117
imp 118 6
imp 119 6
imp 114 120
imp 121 6
= 12 34
imp 123 6
all 124
imp 125 6
+ 40 10
= 39 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 126 132
imp 133 6
imp 134 79
imp 135 6
imp 136 6
imp 122 137
imp 138 6
imp 139 6
all 140
imp 141 6
imp 142 6
all 143
imp 144 6
imp 110 145
imp 9 146
all 147
all 148
s 4
+ 150 2
= 151 30
imp 152 6
all 153
imp 154 6
z
s 156
s 157
+ 158 2
= 159 4
imp 160 6
all 161
imp 162 6
= 4 66
imp 164 6
all 165
imp 166 6
imp 167 6
* 150 56
s 169
= 3 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 0
= 32 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
v n9
* 150 184
s 185
= 12 186
imp 187 6
all 188
imp 189 6
* 2 186
+ 191 10
= 49 192
imp 193 6
all 194
imp 195 6
imp 196 6
imp 190 197
imp 198 6
= 10 2
imp 199 200
imp 183 201
imp 168 202
imp 163 203
imp 155 204
all 205
all 206
all 207
s 101
+ 209 2
= 210 13
imp 211 6
all 212
imp 213 6
= 30 157
imp 215 6
+ 31 2
* 209 39
s 218
= 217 219
imp 220 6
all 221
imp 222 6
v n14
* 2 219
+ 225 30
= 224 226
imp 227 6
all 228
imp 229 6
imp 230 6
imp 223 231
imp 232 6
* 209 56
s 234
= 151 235
imp 236 6
all 237
imp 238 6
* 2 235
+ 240 4
= 32 241
imp 242 6
all 243
imp 244 6
imp 245 6
imp 239 246
imp 247 6
* 209 184
s 249
= 3 250
imp 251 6
all 252
imp 253 6
* 2 250
+ 255 0
= 49 256
imp 257 6
all 258
imp 259 6
imp 260 6
imp 254 261
imp 262 6
* 209 20
s 264
= 12 265
imp 266 6
all 267
imp 268 6
v n8
* 2 265
+ 271 10
= 270 272
imp 273 6
all 274
imp 275 6
imp 276 6
imp 269 277
imp 278 6
= 4 10
imp 74 6
imp 280 281
imp 282 6
imp 279 283
imp 263 284
imp 248 285
imp 233 286
imp 216 287
imp 214 288
all 289
all 290
all 291
all 292
all 293
imp 208 294
imp 149 295
imp 94 296
all 297
all 298
all 299
all 300
all 301
all 302
all 303
all 304
all 305"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulOddConventionLinked.target = (.imp FaulOddSwapEntry1Linked.target (.imp FaulOddSwapEntry0Linked.target fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulOddSwapEntry1Linked.target (.imp FaulOddSwapEntry0Linked.target fullTarget)) := terminalExact ▸ FaulOddConventionLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulOddSwapEntry1Linked.target)
    FaulOddSwapEntry1Linked.paProof.2.1 h0 FaulOddSwapEntry1Linked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulOddSwapEntry0Linked.target)
    FaulOddSwapEntry0Linked.paProof.2.1 h1 FaulOddSwapEntry0Linked.paProof.2.2
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulOddConventionFormal
#print axioms Peanlib.FaulOddConventionFormal.fullTargetExact
#print axioms Peanlib.FaulOddConventionFormal.fullDerivation
#print axioms Peanlib.FaulOddConventionFormal.fullPA
#print axioms Peanlib.FaulOddConventionFormal.exportedNegative
