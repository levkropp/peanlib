import Replay
import PellPowerSuccLinked
import PellPowerBaseFormal
import PellPowerUniqueFormal
namespace Peanlib.PellPowerSuccFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellPowerSuccLinked.target))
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
v n10
v n9
+ 32 33
* 34 34
+ 35 32
v n8
v n7
+ 37 38
* 39 39
+ 40 37
+ 36 41
* 42 42
+ 43 36
s 44
+ 45 12
v n11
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
v n3
s 64
+ 65 12
v n14
= 66 67
imp 68 18
all 69
imp 70 18
s 22
+ 72 12
v n4
* 65 74
s 75
= 73 76
imp 77 18
all 78
imp 79 18
v n5
* 12 76
+ 82 22
= 81 83
imp 84 18
all 85
imp 86 18
imp 87 18
imp 80 88
imp 89 18
s 14
+ 91 12
s 65
* 93 74
s 94
= 92 95
imp 96 18
all 97
imp 98 18
* 12 95
+ 100 14
= 81 101
imp 102 18
all 103
imp 104 18
imp 105 18
imp 99 106
imp 107 18
v n6
+ 38 109
* 110 110
+ 111 38
+ 81 74
* 113 113
+ 114 81
+ 112 115
* 116 116
+ 117 112
= 33 118
+ 64 22
* 120 120
+ 121 64
+ 14 12
* 123 123
+ 124 14
+ 122 125
* 126 126
+ 127 122
= 37 128
* 64 22
= 130 0
v n25
* 38 132
v n24
* 109 134
+ 133 135
v n27
v n23
* 81 138
v n22
* 74 140
+ 139 141
* 137 142
v n26
* 74 138
* 81 140
+ 145 146
* 144 147
+ 143 148
+ 136 149
+ 150 22
* 109 132
* 38 134
+ 152 153
* 144 142
* 137 147
+ 155 156
+ 154 157
+ 158 64
= 151 159
* 14 12
= 161 0
* 38 138
* 109 140
+ 163 164
* 81 132
* 74 134
+ 166 167
+ 165 168
+ 169 12
* 109 138
* 38 140
+ 171 172
* 74 132
* 81 134
+ 174 175
+ 173 176
+ 177 14
= 170 178
imp 179 18
imp 162 180
imp 181 18
imp 182 18
imp 160 183
imp 184 18
imp 185 18
imp 131 186
imp 187 18
imp 188 18
imp 129 189
imp 190 18
imp 191 18
imp 119 192
imp 193 18
imp 194 18
all 195
imp 196 18
imp 197 18
all 198
imp 199 18
imp 200 18
all 201
imp 202 18
imp 203 18
all 204
imp 205 18
imp 206 18
all 207
imp 208 18
imp 209 18
all 210
imp 211 18
imp 212 18
all 213
imp 214 18
imp 215 18
all 216
imp 217 18
imp 108 218
imp 90 219
imp 71 220
all 221
all 222
all 223
imp 224 18
imp 63 225
imp 226 18
imp 227 18
imp 31 228
imp 229 18
imp 230 18
all 231
imp 232 18
imp 233 18
all 234
imp 235 18
+ 109 81
* 237 237
+ 238 109
+ 74 64
* 240 240
+ 241 74
+ 239 242
* 243 243
+ 244 239
s 245
+ 246 12
s 48
* 248 14
s 249
= 247 250
imp 251 18
all 252
imp 253 18
* 12 250
+ 255 245
= 22 256
imp 257 18
all 258
imp 259 18
imp 260 18
imp 254 261
imp 262 18
s 67
= 66 264
imp 265 18
all 266
imp 267 18
imp 268 220
all 269
all 270
all 271
imp 272 18
imp 263 273
imp 274 18
imp 275 18
imp 31 276
imp 277 18
imp 278 18
all 279
imp 280 18
imp 281 18
all 282
imp 283 18
v n12
* 38 285
* 109 47
+ 286 287
* 81 32
* 74 33
+ 289 290
* 67 291
v n13
* 74 32
* 81 33
+ 294 295
* 293 296
+ 292 297
+ 288 298
+ 299 22
* 109 285
* 38 47
+ 301 302
* 293 291
* 67 296
+ 304 305
+ 303 306
+ 307 64
= 300 308
* 38 32
* 109 33
+ 310 311
* 81 285
* 74 47
+ 313 314
+ 312 315
+ 316 12
* 109 32
* 38 33
+ 318 319
* 74 285
* 81 47
+ 321 322
+ 320 323
+ 324 14
= 317 325
imp 326 18
imp 162 327
imp 328 18
imp 329 18
imp 309 330
imp 331 18
imp 332 18
imp 131 333
imp 334 18
imp 284 335
imp 236 336
all 337
all 338
all 339
all 340
all 341
all 342
all 343
all 344
all 345
all 346
all 347
all 348
all 349
all 350
all 351"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellPowerSuccLinked.target = (.imp Peanlib.PellPowerBaseFormal.fullTarget (.imp Peanlib.PellPowerUniqueFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellPowerBaseFormal.fullTarget (.imp Peanlib.PellPowerUniqueFormal.fullTarget fullTarget)) := terminalExact ▸ PellPowerSuccLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellPowerBaseFormal.fullTarget)
    Peanlib.PellPowerBaseFormal.fullPA.2.1 h0 Peanlib.PellPowerBaseFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellPowerUniqueFormal.fullTarget)
    Peanlib.PellPowerUniqueFormal.fullPA.2.1 h1 Peanlib.PellPowerUniqueFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellPowerSuccFormal
#print axioms Peanlib.PellPowerSuccFormal.fullTargetExact
#print axioms Peanlib.PellPowerSuccFormal.fullDerivation
#print axioms Peanlib.PellPowerSuccFormal.fullPA
#print axioms Peanlib.PellPowerSuccFormal.exportedNegative
