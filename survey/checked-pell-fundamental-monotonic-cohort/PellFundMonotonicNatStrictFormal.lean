import Replay
import PellFundMonotonicNatStrictLinked
import PellPowerGraphFormal
import PellFundMonotonicNatSuccFormal
namespace Peanlib.PellFundMonotonicNatStrictFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellFundMonotonicNatStrictLinked.target))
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
+ 36 10
= 37 1
bot
imp 38 39
all 40
imp 41 39
s 9
+ 43 10
= 44 6
imp 45 39
all 46
imp 47 39
v n9
s 49
+ 50 10
v n10
= 51 52
imp 53 39
all 54
imp 55 39
+ 32 3
* 57 57
+ 58 32
+ 3 3
* 60 60
+ 61 3
+ 59 62
* 63 63
+ 64 59
s 65
+ 66 10
* 32 9
s 68
= 67 69
imp 70 39
all 71
imp 72 39
* 10 69
+ 74 65
= 6 75
imp 76 39
all 77
imp 78 39
imp 79 39
imp 73 80
imp 81 39
+ 52 49
* 83 83
+ 84 52
v n8
v n7
+ 86 87
* 88 88
+ 89 86
+ 85 90
* 91 91
+ 92 85
s 93
+ 94 10
v n11
s 96
* 97 9
s 98
= 95 99
imp 100 39
all 101
imp 102 39
* 10 99
+ 104 93
= 6 105
imp 106 39
all 107
imp 108 39
imp 109 39
imp 103 110
imp 111 39
s 5
+ 113 10
v n14
= 114 115
imp 116 39
all 117
imp 118 39
s 6
+ 120 10
* 113 1
s 122
= 121 123
imp 124 39
all 125
imp 126 39
* 10 123
+ 128 6
= 0 129
imp 130 39
all 131
imp 132 39
imp 133 39
imp 127 134
imp 135 39
s 113
* 137 1
s 138
= 44 139
imp 140 39
all 141
imp 142 39
* 10 139
+ 144 9
= 0 145
imp 146 39
all 147
imp 148 39
imp 149 39
imp 143 150
imp 151 39
v n6
+ 87 153
* 154 154
+ 155 87
+ 0 1
* 157 157
+ 158 0
+ 156 159
* 160 160
+ 161 156
= 49 162
+ 5 6
* 164 164
+ 165 5
+ 9 10
* 167 167
+ 168 9
+ 166 169
* 170 170
+ 171 166
= 86 172
v n26
* 87 174
v n25
* 153 176
+ 175 177
v n28
v n24
* 0 180
v n23
* 1 182
+ 181 183
* 179 184
v n27
* 1 180
* 0 182
+ 187 188
* 186 189
+ 185 190
+ 178 191
+ 192 6
* 153 174
* 87 176
+ 194 195
* 186 184
* 179 189
+ 197 198
+ 196 199
+ 200 5
= 193 201
* 87 180
* 153 182
+ 203 204
* 0 174
* 1 176
+ 206 207
+ 205 208
+ 209 10
* 153 180
* 87 182
+ 211 212
* 1 174
* 0 176
+ 214 215
+ 213 216
+ 217 9
= 210 218
imp 219 39
imp 12 220
imp 221 39
imp 222 39
imp 202 223
imp 224 39
imp 225 39
imp 8 226
imp 227 39
imp 228 39
imp 173 229
imp 230 39
imp 231 39
imp 163 232
imp 233 39
imp 234 39
all 235
imp 236 39
imp 237 39
all 238
imp 239 39
imp 240 39
all 241
imp 242 39
imp 243 39
all 244
imp 245 39
imp 246 39
all 247
imp 248 39
imp 249 39
all 250
imp 251 39
imp 252 39
all 253
imp 254 39
imp 255 39
all 256
imp 257 39
imp 152 258
imp 136 259
imp 119 260
all 261
all 262
all 263
imp 264 39
imp 112 265
imp 266 39
imp 267 39
imp 82 268
imp 269 39
imp 270 39
all 271
imp 272 39
imp 273 39
all 274
imp 275 39
+ 153 0
* 277 277
+ 278 153
+ 1 5
* 280 280
+ 281 1
+ 279 282
* 283 283
+ 284 279
s 285
+ 286 10
v n12
s 288
* 289 9
s 290
= 287 291
imp 292 39
all 293
imp 294 39
* 10 291
+ 296 285
= 6 297
imp 298 39
all 299
imp 300 39
imp 301 39
imp 295 302
imp 303 39
v n15
= 114 305
imp 306 39
all 307
imp 308 39
imp 309 260
all 310
all 311
all 312
imp 313 39
imp 304 314
imp 315 39
imp 316 39
imp 82 317
imp 318 39
imp 319 39
all 320
imp 321 39
imp 322 39
all 323
imp 324 39
s 277
+ 326 10
+ 6 9
= 327 328
imp 329 39
all 330
imp 331 39
imp 325 332
imp 276 333
imp 56 334
all 335
all 336
all 337
all 338
all 339
all 340
all 341
all 342
all 343
all 344
imp 48 345
imp 42 346
imp 34 347
imp 12 348
imp 8 349
imp 4 350
all 351
all 352
all 353
all 354
all 355
all 356"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFundMonotonicNatStrictLinked.target = (.imp Peanlib.PellPowerGraphFormal.fullTarget (.imp Peanlib.PellFundMonotonicNatSuccFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellPowerGraphFormal.fullTarget (.imp Peanlib.PellFundMonotonicNatSuccFormal.fullTarget fullTarget)) := terminalExact ▸ PellFundMonotonicNatStrictLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellPowerGraphFormal.fullTarget)
    Peanlib.PellPowerGraphFormal.fullPA.2.1 h0 Peanlib.PellPowerGraphFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellFundMonotonicNatSuccFormal.fullTarget)
    Peanlib.PellFundMonotonicNatSuccFormal.fullPA.2.1 h1 Peanlib.PellFundMonotonicNatSuccFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFundMonotonicNatStrictFormal
#print axioms Peanlib.PellFundMonotonicNatStrictFormal.fullTargetExact
#print axioms Peanlib.PellFundMonotonicNatStrictFormal.fullDerivation
#print axioms Peanlib.PellFundMonotonicNatStrictFormal.fullPA
#print axioms Peanlib.PellFundMonotonicNatStrictFormal.exportedNegative
