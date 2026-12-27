import Replay
import FaulOddHalfLinked
import FaulUniformTotalLinked
import FaulOddFirstSumFormal
import FaulOddSecondSumFormal
namespace Peanlib.FaulOddHalfFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulOddHalfLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n0
+ 0 1
v n9
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 5
all 16
imp 17 5
v n2
* 1 14
+ 20 9
= 19 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 18 26
imp 27 5
v n4
s 29
+ 30 1
v n5
s 32
* 33 12
s 34
= 31 35
imp 36 5
all 37
imp 38 5
* 1 35
+ 40 29
= 19 41
imp 42 5
all 43
imp 44 5
imp 45 5
imp 39 46
imp 47 5
s 12
+ 49 1
v n6
= 50 51
imp 52 5
all 53
imp 54 5
s 19
+ 56 1
s 0
* 58 29
s 59
= 57 60
imp 61 5
all 62
imp 63 5
* 1 60
+ 65 19
= 32 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 64 71
imp 72 5
v n19
* 33 74
s 75
= 57 76
imp 77 5
all 78
imp 79 5
v n20
* 1 76
+ 82 19
= 81 83
imp 84 5
all 85
imp 86 5
imp 87 5
imp 80 88
imp 89 5
v n10
s 91
+ 92 1
= 93 32
imp 94 5
all 95
imp 96 5
= 1 9
imp 97 98
+ 32 1
= 100 91
imp 101 5
all 102
imp 103 5
v n8
+ 105 0
v n13
= 106 107
s 10
+ 109 1
= 110 14
imp 111 5
all 112
imp 113 5
+ 20 10
= 19 115
imp 116 5
all 117
imp 118 5
imp 119 5
imp 114 120
imp 121 5
v n18
= 57 123
imp 124 5
all 125
imp 126 5
* 56 0
s 128
= 50 129
imp 130 5
all 131
imp 132 5
* 1 129
+ 134 12
= 29 135
imp 136 5
all 137
imp 138 5
imp 139 5
imp 133 140
imp 141 5
* 56 12
s 143
+ 144 1
s 56
* 146 0
s 147
= 145 148
imp 149 5
all 150
imp 151 5
* 1 148
+ 153 143
= 29 154
imp 155 5
all 156
imp 157 5
imp 158 5
imp 152 159
imp 160 5
imp 142 161
imp 127 162
all 163
all 164
+ 33 1
v n16
s 167
* 168 12
s 169
= 166 170
imp 171 5
all 172
imp 173 5
* 1 170
+ 175 32
= 19 176
imp 177 5
all 178
imp 179 5
imp 180 5
imp 174 181
imp 182 5
imp 183 5
imp 165 184
imp 185 5
imp 186 5
imp 122 187
imp 188 5
imp 189 5
all 190
imp 191 5
imp 192 5
all 193
imp 194 5
= 57 107
imp 196 5
all 197
imp 198 5
imp 199 162
all 200
all 201
v n11
s 203
* 204 12
s 205
= 31 206
imp 207 5
all 208
imp 209 5
* 1 206
+ 211 29
= 19 212
imp 213 5
all 214
imp 215 5
imp 216 5
imp 210 217
imp 218 5
imp 219 5
imp 202 220
imp 221 5
imp 222 5
imp 122 223
imp 224 5
imp 225 5
all 226
imp 227 5
imp 228 5
all 229
imp 230 5
= 57 105
imp 232 5
all 233
imp 234 5
imp 235 162
all 236
all 237
+ 58 1
s 51
* 240 12
s 241
= 239 242
imp 243 5
all 244
imp 245 5
* 1 242
+ 247 0
= 19 248
imp 249 5
all 250
imp 251 5
imp 252 5
imp 246 253
imp 254 5
imp 255 5
imp 238 256
imp 257 5
imp 258 5
imp 122 259
imp 260 5
imp 261 5
all 262
imp 263 5
imp 264 5
all 265
imp 266 5
* 12 1
* 268 29
= 269 19
imp 270 5
imp 267 271
imp 272 5
imp 273 5
imp 231 274
imp 275 5
imp 276 5
imp 195 277
imp 278 5
imp 279 5
imp 108 280
imp 281 5
imp 282 5
all 283
imp 284 5
imp 285 5
all 286
imp 287 5
imp 288 5
all 289
imp 290 5
imp 291 5
all 292
imp 293 5
imp 104 294
imp 295 5
imp 99 296
imp 297 5
= 19 268
imp 299 5
imp 298 300
imp 301 5
imp 302 5
imp 90 303
imp 304 5
imp 305 5
all 306
imp 307 5
imp 308 5
all 309
imp 310 5
+ 19 12
s 312
+ 313 1
s 58
* 315 29
s 316
= 314 317
imp 318 5
all 319
imp 320 5
* 1 317
+ 322 312
= 32 323
imp 324 5
all 325
imp 326 5
imp 327 5
imp 321 328
imp 329 5
imp 330 5
imp 311 331
imp 332 5
imp 333 5
imp 73 334
imp 335 5
imp 336 5
all 337
imp 338 5
imp 339 5
all 340
imp 341 5
imp 55 342
all 343
imp 344 5
imp 48 345
imp 346 5
imp 347 5
imp 28 348
imp 349 5
imp 350 5
all 351
imp 352 5
imp 353 5
all 354
imp 355 5
= 239 35
imp 357 5
all 358
imp 359 5
+ 40 0
= 19 361
imp 362 5
all 363
imp 364 5
imp 365 5
imp 360 366
imp 367 5
v n17
* 33 369
s 370
= 57 371
imp 372 5
all 373
imp 374 5
* 1 371
+ 376 19
= 123 377
imp 378 5
all 379
imp 380 5
imp 381 5
imp 375 382
imp 383 5
imp 384 303
imp 385 5
imp 386 5
all 387
imp 388 5
imp 389 5
all 390
imp 391 5
imp 392 331
imp 393 5
imp 394 5
imp 73 395
imp 396 5
imp 397 5
all 398
imp 399 5
imp 400 5
all 401
imp 402 5
imp 55 403
all 404
imp 405 5
imp 368 406
imp 407 5
imp 408 5
imp 28 409
imp 410 5
imp 411 5
all 412
imp 413 5
imp 414 5
all 415
imp 416 5
v n7
* 19 418
+ 1 419
= 12 420
imp 417 421
imp 356 422
imp 8 423
all 424
all 425
all 426
= 11 51
imp 428 5
all 429
imp 430 5
= 110 51
imp 432 5
all 433
imp 434 5
* 10 3
s 436
= 31 437
imp 438 5
all 439
imp 440 5
* 1 437
+ 442 29
= 91 443
imp 444 5
all 445
imp 446 5
imp 447 5
imp 441 448
imp 449 5
* 10 418
s 451
= 239 452
imp 453 5
all 454
imp 455 5
* 1 452
+ 457 0
= 105 458
imp 459 5
all 460
imp 461 5
imp 462 5
imp 456 463
imp 464 5
* 109 3
s 466
= 57 467
imp 468 5
all 469
imp 470 5
* 1 467
+ 472 19
= 91 473
imp 474 5
all 475
imp 476 5
imp 477 5
imp 471 478
imp 479 5
* 109 418
s 481
= 50 482
imp 483 5
all 484
imp 485 5
* 1 482
+ 487 12
= 105 488
imp 489 5
all 490
imp 491 5
imp 492 5
imp 486 493
imp 494 5
* 109 12
* 109 1
+ 497 29
= 496 498
imp 495 499
imp 480 500
imp 465 501
imp 450 502
imp 435 503
imp 431 504
imp 427 505
all 506
all 507
all 508
all 509
all 510
all 511
all 512
all 513
all 514
all 515"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulOddHalfLinked.target = (.imp FaulUniformTotalLinked.target (.imp Peanlib.FaulOddFirstSumFormal.fullTarget (.imp Peanlib.FaulOddSecondSumFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformTotalLinked.target (.imp Peanlib.FaulOddFirstSumFormal.fullTarget (.imp Peanlib.FaulOddSecondSumFormal.fullTarget fullTarget))) := terminalExact ▸ FaulOddHalfLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformTotalLinked.target)
    FaulUniformTotalLinked.paProof.2.1 h0 FaulUniformTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulOddFirstSumFormal.fullTarget)
    Peanlib.FaulOddFirstSumFormal.fullPA.2.1 h1 Peanlib.FaulOddFirstSumFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulOddSecondSumFormal.fullTarget)
    Peanlib.FaulOddSecondSumFormal.fullPA.2.1 h2 Peanlib.FaulOddSecondSumFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulOddHalfFormal
#print axioms Peanlib.FaulOddHalfFormal.fullTargetExact
#print axioms Peanlib.FaulOddHalfFormal.fullDerivation
#print axioms Peanlib.FaulOddHalfFormal.fullPA
#print axioms Peanlib.FaulOddHalfFormal.exportedNegative
