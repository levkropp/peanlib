import Replay
import FaulFixedRow3Linked
import FaulUniformPeelLinked
import FaulFixedRow3Prefix2Formal
import FaulFixedTermValueFormal
import FaulChoosePascalFormal
namespace Peanlib.FaulFixedRow3Formal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulFixedRow3Linked.target))))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n3
s 22
+ 23 2
s 1
s 25
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
= 44 26
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n4
* 23 51
s 52
= 50 53
imp 54 8
all 55
imp 56 8
v n5
* 2 53
+ 59 12
= 58 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 57 65
imp 66 8
s 58
v n12
* 68 69
s 70
= 50 71
imp 72 8
all 73
imp 74 8
v n13
* 2 71
+ 77 12
= 76 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 75 83
imp 84 8
+ 27 2
= 86 58
imp 87 8
all 88
imp 89 8
= 2 0
imp 90 91
+ 58 2
= 93 26
imp 94 8
all 95
imp 96 8
v n8
+ 98 22
= 99 26
+ 25 2
= 101 6
imp 102 8
all 103
imp 104 8
+ 13 1
= 12 106
imp 107 8
all 108
imp 109 8
imp 110 8
imp 105 111
imp 112 8
= 50 26
imp 114 8
all 115
imp 116 8
* 49 22
s 118
= 44 119
imp 120 8
all 121
imp 122 8
* 2 119
+ 124 4
= 51 125
imp 126 8
all 127
imp 128 8
imp 129 8
imp 123 130
imp 131 8
* 49 4
s 133
+ 134 2
s 49
* 136 22
s 137
= 135 138
imp 139 8
all 140
imp 141 8
* 2 138
+ 143 133
= 51 144
imp 145 8
all 146
imp 147 8
imp 148 8
imp 142 149
imp 150 8
imp 132 151
imp 117 152
all 153
all 154
+ 68 2
= 156 29
imp 157 8
all 158
imp 159 8
+ 34 58
= 12 161
imp 162 8
all 163
imp 164 8
imp 165 8
imp 160 166
imp 167 8
imp 168 8
imp 155 169
imp 170 8
imp 171 8
imp 113 172
imp 173 8
imp 174 8
all 175
imp 176 8
imp 177 8
all 178
imp 179 8
= 50 76
imp 181 8
all 182
imp 183 8
imp 184 152
all 185
all 186
s 51
+ 188 2
v n11
s 190
* 191 4
s 192
= 189 193
imp 194 8
all 195
imp 196 8
* 2 193
+ 198 51
= 12 199
imp 200 8
all 201
imp 202 8
imp 203 8
imp 197 204
imp 205 8
imp 206 8
imp 187 207
imp 208 8
imp 209 8
imp 113 210
imp 211 8
imp 212 8
all 213
imp 214 8
imp 215 8
all 216
imp 217 8
= 50 98
imp 219 8
all 220
imp 221 8
imp 222 152
all 223
all 224
v n6
s 226
* 227 4
s 228
= 24 229
imp 230 8
all 231
imp 232 8
* 2 229
+ 234 22
= 12 235
imp 236 8
all 237
imp 238 8
imp 239 8
imp 233 240
imp 241 8
imp 242 8
imp 225 243
imp 244 8
imp 245 8
imp 113 246
imp 247 8
imp 248 8
all 249
imp 250 8
imp 251 8
all 252
imp 253 8
* 4 2
* 255 51
= 256 12
imp 257 8
imp 254 258
imp 259 8
imp 260 8
imp 218 261
imp 262 8
imp 263 8
imp 180 264
imp 265 8
imp 266 8
imp 100 267
imp 268 8
imp 269 8
all 270
imp 271 8
imp 272 8
all 273
imp 274 8
imp 275 8
all 276
imp 277 8
imp 278 8
all 279
imp 280 8
imp 97 281
imp 282 8
imp 92 283
imp 284 8
= 12 255
imp 286 8
imp 285 287
imp 288 8
imp 289 8
imp 85 290
imp 291 8
imp 292 8
all 293
imp 294 8
imp 295 8
all 296
imp 297 8
+ 12 4
s 299
+ 300 2
s 23
* 302 51
s 303
= 301 304
imp 305 8
all 306
imp 307 8
* 2 304
+ 309 299
= 58 310
imp 311 8
all 312
imp 313 8
imp 314 8
imp 308 315
imp 316 8
imp 317 8
imp 298 318
imp 319 8
imp 320 8
imp 67 321
imp 322 8
imp 323 8
all 324
imp 325 8
imp 326 8
all 327
imp 328 8
imp 48 329
all 330
imp 331 8
imp 42 332
imp 333 8
imp 334 8
imp 21 335
imp 336 8
imp 337 8
all 338
imp 339 8
imp 340 8
all 341
imp 342 8
* 1 58
s 344
= 189 345
imp 346 8
all 347
imp 348 8
* 2 345
+ 350 51
= 226 351
imp 352 8
all 353
imp 354 8
imp 355 8
imp 349 356
imp 357 8
* 25 58
s 359
= 24 360
imp 361 8
all 362
imp 363 8
* 2 360
+ 365 22
= 226 366
imp 367 8
all 368
imp 369 8
imp 370 8
imp 364 371
imp 372 8
* 26 58
s 374
= 50 375
imp 376 8
all 377
imp 378 8
* 2 375
+ 380 12
= 226 381
imp 382 8
all 383
imp 384 8
imp 385 8
imp 379 386
imp 387 8
* 1 22
+ 0 389
* 26 12
+ 390 391
* 26 4
+ 392 393
= 2 394
imp 388 395
imp 373 396
imp 358 397
imp 343 398
all 399
all 400
all 401
all 402
all 403
all 404"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedRow3Linked.target = (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulFixedRow3Prefix2Formal.fullTarget (.imp Peanlib.FaulFixedTermValueFormal.fullTarget (.imp Peanlib.FaulChoosePascalFormal.fullTarget fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulFixedRow3Prefix2Formal.fullTarget (.imp Peanlib.FaulFixedTermValueFormal.fullTarget (.imp Peanlib.FaulChoosePascalFormal.fullTarget fullTarget)))) := terminalExact ▸ FaulFixedRow3Linked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformPeelLinked.target)
    FaulUniformPeelLinked.paProof.2.1 h0 FaulUniformPeelLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulFixedRow3Prefix2Formal.fullTarget)
    Peanlib.FaulFixedRow3Prefix2Formal.fullPA.2.1 h1 Peanlib.FaulFixedRow3Prefix2Formal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulFixedTermValueFormal.fullTarget)
    Peanlib.FaulFixedTermValueFormal.fullPA.2.1 h2 Peanlib.FaulFixedTermValueFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulChoosePascalFormal.fullTarget)
    Peanlib.FaulChoosePascalFormal.fullPA.2.1 h3 Peanlib.FaulChoosePascalFormal.fullDerivation
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulFixedRow3Formal
#print axioms Peanlib.FaulFixedRow3Formal.fullTargetExact
#print axioms Peanlib.FaulFixedRow3Formal.fullDerivation
#print axioms Peanlib.FaulFixedRow3Formal.fullPA
#print axioms Peanlib.FaulFixedRow3Formal.exportedNegative
