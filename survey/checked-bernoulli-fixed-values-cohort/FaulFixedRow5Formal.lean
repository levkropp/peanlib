import Replay
import FaulFixedRow5Linked
import FaulUniformPeelLinked
import FaulFixedRow5Prefix4Formal
import FaulFixedTermValueFormal
import FaulChoosePascalFormal
namespace Peanlib.FaulFixedRow5Formal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulFixedRow5Linked.target))))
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
s 27
s 28
* 29 4
s 30
= 24 31
imp 32 8
all 33
imp 34 8
* 2 31
+ 36 22
= 12 37
imp 38 8
all 39
imp 40 8
imp 41 8
imp 35 42
imp 43 8
s 4
+ 45 2
= 46 28
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
v n4
* 23 53
s 54
= 52 55
imp 56 8
all 57
imp 58 8
v n5
* 2 55
+ 61 12
= 60 62
imp 63 8
all 64
imp 65 8
imp 66 8
imp 59 67
imp 68 8
s 60
v n14
* 70 71
s 72
= 52 73
imp 74 8
all 75
imp 76 8
v n15
* 2 73
+ 79 12
= 78 80
imp 81 8
all 82
imp 83 8
imp 84 8
imp 77 85
imp 86 8
+ 29 2
= 88 60
imp 89 8
all 90
imp 91 8
= 2 0
imp 92 93
+ 60 2
= 95 28
imp 96 8
all 97
imp 98 8
v n8
+ 100 22
= 101 28
+ 25 2
= 103 6
imp 104 8
all 105
imp 106 8
+ 13 1
= 12 108
imp 109 8
all 110
imp 111 8
imp 112 8
imp 107 113
imp 114 8
= 52 28
imp 116 8
all 117
imp 118 8
* 51 22
s 120
= 46 121
imp 122 8
all 123
imp 124 8
* 2 121
+ 126 4
= 53 127
imp 128 8
all 129
imp 130 8
imp 131 8
imp 125 132
imp 133 8
* 51 4
s 135
+ 136 2
s 51
* 138 22
s 139
= 137 140
imp 141 8
all 142
imp 143 8
* 2 140
+ 145 135
= 53 146
imp 147 8
all 148
imp 149 8
imp 150 8
imp 144 151
imp 152 8
imp 134 153
imp 119 154
all 155
all 156
+ 70 2
= 158 31
imp 159 8
all 160
imp 161 8
+ 36 60
= 12 163
imp 164 8
all 165
imp 166 8
imp 167 8
imp 162 168
imp 169 8
imp 170 8
imp 157 171
imp 172 8
imp 173 8
imp 115 174
imp 175 8
imp 176 8
all 177
imp 178 8
imp 179 8
all 180
imp 181 8
v n13
= 52 183
imp 184 8
all 185
imp 186 8
imp 187 154
all 188
all 189
s 53
+ 191 2
v n11
s 193
* 194 4
s 195
= 192 196
imp 197 8
all 198
imp 199 8
* 2 196
+ 201 53
= 12 202
imp 203 8
all 204
imp 205 8
imp 206 8
imp 200 207
imp 208 8
imp 209 8
imp 190 210
imp 211 8
imp 212 8
imp 115 213
imp 214 8
imp 215 8
all 216
imp 217 8
imp 218 8
all 219
imp 220 8
= 52 100
imp 222 8
all 223
imp 224 8
imp 225 154
all 226
all 227
v n6
s 229
* 230 4
s 231
= 24 232
imp 233 8
all 234
imp 235 8
* 2 232
+ 237 22
= 12 238
imp 239 8
all 240
imp 241 8
imp 242 8
imp 236 243
imp 244 8
imp 245 8
imp 228 246
imp 247 8
imp 248 8
imp 115 249
imp 250 8
imp 251 8
all 252
imp 253 8
imp 254 8
all 255
imp 256 8
* 4 2
* 258 53
= 259 12
imp 260 8
imp 257 261
imp 262 8
imp 263 8
imp 221 264
imp 265 8
imp 266 8
imp 182 267
imp 268 8
imp 269 8
imp 102 270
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
imp 281 8
all 282
imp 283 8
imp 99 284
imp 285 8
imp 94 286
imp 287 8
= 12 258
imp 289 8
imp 288 290
imp 291 8
imp 292 8
imp 87 293
imp 294 8
imp 295 8
all 296
imp 297 8
imp 298 8
all 299
imp 300 8
+ 12 4
s 302
+ 303 2
s 23
* 305 53
s 306
= 304 307
imp 308 8
all 309
imp 310 8
* 2 307
+ 312 302
= 60 313
imp 314 8
all 315
imp 316 8
imp 317 8
imp 311 318
imp 319 8
imp 320 8
imp 301 321
imp 322 8
imp 323 8
imp 69 324
imp 325 8
imp 326 8
all 327
imp 328 8
imp 329 8
all 330
imp 331 8
imp 50 332
all 333
imp 334 8
imp 44 335
imp 336 8
imp 337 8
imp 21 338
imp 339 8
imp 340 8
all 341
imp 342 8
imp 343 8
all 344
imp 345 8
+ 230 2
v n7
* 1 348
s 349
= 347 350
imp 351 8
all 352
imp 353 8
* 2 350
+ 355 229
= 100 356
imp 357 8
all 358
imp 359 8
imp 360 8
imp 354 361
imp 362 8
* 25 348
s 364
= 158 365
imp 366 8
all 367
imp 368 8
* 2 365
+ 370 60
= 100 371
imp 372 8
all 373
imp 374 8
imp 375 8
imp 369 376
imp 377 8
* 26 348
s 379
= 192 380
imp 381 8
all 382
imp 383 8
* 2 380
+ 385 53
= 100 386
imp 387 8
all 388
imp 389 8
imp 390 8
imp 384 391
imp 392 8
* 27 348
s 394
= 24 395
imp 396 8
all 397
imp 398 8
* 2 395
+ 400 22
= 100 401
imp 402 8
all 403
imp 404 8
imp 405 8
imp 399 406
imp 407 8
* 28 348
s 409
= 52 410
imp 411 8
all 412
imp 413 8
* 2 410
+ 415 12
= 100 416
imp 417 8
all 418
imp 419 8
imp 420 8
imp 414 421
imp 422 8
* 1 60
+ 0 424
* 28 53
+ 425 426
s 29
s 428
s 429
s 430
* 431 22
+ 427 432
* 431 12
+ 433 434
* 28 4
+ 435 436
= 2 437
imp 423 438
imp 408 439
imp 393 440
imp 378 441
imp 363 442
imp 346 443
all 444
all 445
all 446
all 447
all 448
all 449
all 450
all 451"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedRow5Linked.target = (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulFixedRow5Prefix4Formal.fullTarget (.imp Peanlib.FaulFixedTermValueFormal.fullTarget (.imp Peanlib.FaulChoosePascalFormal.fullTarget fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulFixedRow5Prefix4Formal.fullTarget (.imp Peanlib.FaulFixedTermValueFormal.fullTarget (.imp Peanlib.FaulChoosePascalFormal.fullTarget fullTarget)))) := terminalExact ▸ FaulFixedRow5Linked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformPeelLinked.target)
    FaulUniformPeelLinked.paProof.2.1 h0 FaulUniformPeelLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulFixedRow5Prefix4Formal.fullTarget)
    Peanlib.FaulFixedRow5Prefix4Formal.fullPA.2.1 h1 Peanlib.FaulFixedRow5Prefix4Formal.fullDerivation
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
end Peanlib.FaulFixedRow5Formal
#print axioms Peanlib.FaulFixedRow5Formal.fullTargetExact
#print axioms Peanlib.FaulFixedRow5Formal.fullDerivation
#print axioms Peanlib.FaulFixedRow5Formal.fullPA
#print axioms Peanlib.FaulFixedRow5Formal.exportedNegative
