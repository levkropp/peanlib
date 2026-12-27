import Replay
import FaulOddEqualCellLinked
import FaulChooseUniqueLinked
import FaulOddSwapEntry1Linked
import FaulOddSwapEntry0Linked
namespace Peanlib.FaulOddEqualCellFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulOddEqualCellLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n7
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n9
= 12 13
imp 14 6
all 15
imp 16 6
v n1
s 18
+ 19 2
v n12
* 11 21
s 22
= 20 23
imp 24 6
all 25
imp 26 6
v n13
* 2 23
+ 29 18
= 28 30
imp 31 6
all 32
imp 33 6
imp 34 6
imp 27 35
imp 36 6
v n4
s 38
v n18
* 39 40
s 41
= 12 42
imp 43 6
all 44
imp 45 6
v n19
* 2 42
+ 48 10
= 47 49
imp 50 6
all 51
imp 52 6
imp 53 6
imp 46 54
imp 55 6
v n16
* 39 57
s 58
= 20 59
imp 60 6
all 61
imp 62 6
v n17
* 2 59
+ 65 18
= 64 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 63 71
imp 72 6
+ 2 2
= 38 74
imp 75 6
all 76
imp 77 6
= 10 18
imp 78 79
imp 78 6
= 10 2
imp 81 82
imp 83 6
imp 80 84
imp 85 6
imp 86 6
imp 73 87
imp 88 6
imp 89 6
imp 56 90
imp 91 6
imp 92 6
all 93
imp 94 6
imp 95 6
all 96
imp 97 6
imp 37 98
imp 17 99
all 100
all 101
v n10
* 11 103
s 104
= 20 105
imp 106 6
all 107
imp 108 6
v n11
* 2 105
+ 111 18
= 110 112
imp 113 6
all 114
imp 115 6
imp 116 6
imp 109 117
imp 118 6
= 12 59
imp 120 6
all 121
imp 122 6
+ 65 10
= 64 124
imp 125 6
all 126
imp 127 6
imp 128 6
imp 123 129
imp 130 6
= 20 42
imp 132 6
all 133
imp 134 6
+ 48 18
= 47 136
imp 137 6
all 138
imp 139 6
imp 140 6
imp 135 141
imp 142 6
imp 143 87
imp 144 6
imp 145 6
imp 131 146
imp 147 6
imp 148 6
all 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 119 154
imp 17 155
all 156
all 157
s 4
* 159 57
s 160
= 12 161
imp 162 6
all 163
imp 164 6
* 2 161
+ 166 10
= 64 167
imp 168 6
all 169
imp 170 6
imp 171 6
imp 165 172
imp 173 6
v n8
s 175
+ 176 2
= 177 4
imp 178 6
all 179
imp 180 6
z
= 2 182
imp 181 183
+ 4 2
= 185 175
imp 186 6
all 187
imp 188 6
v n3
+ 103 190
= 191 110
s 182
s 193
+ 194 2
* 193 18
s 196
= 195 197
imp 198 6
all 199
imp 200 6
* 2 197
+ 202 193
= 10 203
imp 204 6
all 205
imp 206 6
imp 207 6
imp 201 208
imp 209 6
= 12 57
imp 211 6
all 212
imp 213 6
* 11 190
s 215
= 20 216
imp 217 6
all 218
imp 219 6
* 2 216
+ 221 18
= 38 222
imp 223 6
all 224
imp 225 6
imp 226 6
imp 220 227
imp 228 6
* 11 18
s 230
+ 231 2
s 11
* 233 190
s 234
= 232 235
imp 236 6
all 237
imp 238 6
* 2 235
+ 240 230
= 38 241
imp 242 6
all 243
imp 244 6
imp 245 6
imp 239 246
imp 247 6
imp 229 248
imp 214 249
all 250
all 251
v n14
s 253
* 254 18
s 255
= 3 256
imp 257 6
all 258
imp 259 6
* 2 256
+ 261 0
= 10 262
imp 263 6
all 264
imp 265 6
imp 266 6
imp 260 267
imp 268 6
imp 269 6
imp 252 270
imp 271 6
imp 272 6
imp 210 273
imp 274 6
imp 275 6
all 276
imp 277 6
imp 278 6
all 279
imp 280 6
v n15
= 12 282
imp 283 6
all 284
imp 285 6
imp 286 249
all 287
all 288
+ 39 2
s 28
* 291 18
s 292
= 290 293
imp 294 6
all 295
imp 296 6
* 2 293
+ 298 38
= 10 299
imp 300 6
all 301
imp 302 6
imp 303 6
imp 297 304
imp 305 6
imp 306 6
imp 289 307
imp 308 6
imp 309 6
imp 210 310
imp 311 6
imp 312 6
all 313
imp 314 6
imp 315 6
all 316
imp 317 6
= 12 175
imp 319 6
all 320
imp 321 6
imp 322 249
all 323
all 324
s 190
+ 326 2
v n6
s 328
* 329 18
s 330
= 327 331
imp 332 6
all 333
imp 334 6
* 2 331
+ 336 190
= 10 337
imp 338 6
all 339
imp 340 6
imp 341 6
imp 335 342
imp 343 6
imp 344 6
imp 325 345
imp 346 6
imp 347 6
imp 210 348
imp 349 6
imp 350 6
all 351
imp 352 6
imp 353 6
all 354
imp 355 6
* 18 2
* 357 38
= 358 10
imp 359 6
imp 356 360
imp 361 6
imp 362 6
imp 318 363
imp 364 6
imp 365 6
imp 281 366
imp 367 6
imp 368 6
imp 192 369
imp 370 6
imp 371 6
all 372
imp 373 6
imp 374 6
all 375
imp 376 6
imp 377 6
all 378
imp 379 6
imp 380 6
all 381
imp 382 6
imp 189 383
imp 384 6
imp 184 385
imp 386 6
= 0 357
imp 388 6
imp 387 389
imp 390 6
imp 391 6
imp 174 392
imp 393 6
imp 394 6
all 395
imp 396 6
imp 397 6
all 398
imp 399 6
* 159 253
s 401
= 12 402
imp 403 6
all 404
imp 405 6
* 2 402
+ 407 10
= 282 408
imp 409 6
all 410
imp 411 6
imp 412 6
imp 406 413
imp 414 6
= 38 357
imp 416 6
imp 387 417
imp 418 6
imp 419 6
imp 415 420
imp 421 6
imp 422 6
all 423
imp 424 6
imp 425 6
all 426
imp 427 6
* 159 21
s 429
= 12 430
imp 431 6
all 432
imp 433 6
* 2 430
+ 435 10
= 28 436
imp 437 6
all 438
imp 439 6
imp 440 6
imp 434 441
imp 442 6
= 190 357
imp 444 6
imp 387 445
imp 446 6
imp 447 6
imp 443 448
imp 449 6
imp 450 6
all 451
imp 452 6
imp 453 6
all 454
imp 455 6
* 159 103
s 457
= 12 458
imp 459 6
all 460
imp 461 6
* 2 458
+ 463 10
= 110 464
imp 465 6
all 466
imp 467 6
imp 468 6
imp 462 469
imp 470 6
= 10 357
imp 472 6
imp 387 473
imp 474 6
imp 475 6
imp 471 476
imp 477 6
imp 478 6
all 479
imp 480 6
imp 481 6
all 482
imp 483 6
= 0 74
imp 485 6
all 486
imp 487 6
imp 488 6
= 20 402
imp 490 6
all 491
imp 492 6
+ 407 18
= 282 494
imp 495 6
all 496
imp 497 6
imp 498 6
imp 493 499
imp 500 6
= 18 2
imp 501 502
imp 174 503
all 504
all 505
imp 489 506
+ 190 2
+ 10 18
+ 509 182
= 508 510
imp 507 511
imp 484 512
imp 456 513
imp 428 514
imp 400 515
imp 158 516
imp 102 517
imp 9 518
all 519
all 520
all 521
all 522
all 523
all 524
all 525
all 526
all 527
all 528
all 529
all 530
all 531
all 532
all 533"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulOddEqualCellLinked.target = (.imp FaulChooseUniqueLinked.target (.imp FaulOddSwapEntry1Linked.target (.imp FaulOddSwapEntry0Linked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulChooseUniqueLinked.target (.imp FaulOddSwapEntry1Linked.target (.imp FaulOddSwapEntry0Linked.target fullTarget))) := terminalExact ▸ FaulOddEqualCellLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulChooseUniqueLinked.target)
    FaulChooseUniqueLinked.paProof.2.1 h0 FaulChooseUniqueLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulOddSwapEntry1Linked.target)
    FaulOddSwapEntry1Linked.paProof.2.1 h1 FaulOddSwapEntry1Linked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulOddSwapEntry0Linked.target)
    FaulOddSwapEntry0Linked.paProof.2.1 h2 FaulOddSwapEntry0Linked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulOddEqualCellFormal
#print axioms Peanlib.FaulOddEqualCellFormal.fullTargetExact
#print axioms Peanlib.FaulOddEqualCellFormal.fullDerivation
#print axioms Peanlib.FaulOddEqualCellFormal.fullPA
#print axioms Peanlib.FaulOddEqualCellFormal.exportedNegative
