import Replay
import FaulOddCancelCellLinked
import FaulChoosePositiveLinked
import FaulOddSwapEntry1Linked
import FaulChooseUniqueLinked
namespace Peanlib.FaulOddCancelCellFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulOddCancelCellLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n7
s 0
v n0
+ 1 2
v n9
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n11
= 12 13
imp 14 6
all 15
imp 16 6
v n1
s 18
+ 19 2
v n14
* 11 21
s 22
= 20 23
imp 24 6
all 25
imp 26 6
v n15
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
v n20
* 39 40
s 41
= 12 42
imp 43 6
all 44
imp 45 6
v n21
* 2 42
+ 48 10
= 47 49
imp 50 6
all 51
imp 52 6
imp 53 6
imp 46 54
imp 55 6
v n18
* 39 57
s 58
= 20 59
imp 60 6
all 61
imp 62 6
v n19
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
v n12
* 11 103
s 104
= 20 105
imp 106 6
all 107
imp 108 6
v n13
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
v n10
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
v n5
s 253
+ 254 2
v n16
s 256
* 257 18
s 258
= 255 259
imp 260 6
all 261
imp 262 6
* 2 259
+ 264 253
= 10 265
imp 266 6
all 267
imp 268 6
imp 269 6
imp 263 270
imp 271 6
imp 272 6
imp 252 273
imp 274 6
imp 275 6
imp 210 276
imp 277 6
imp 278 6
all 279
imp 280 6
imp 281 6
all 282
imp 283 6
v n17
= 12 285
imp 286 6
all 287
imp 288 6
imp 289 249
all 290
all 291
+ 39 2
s 28
* 294 18
s 295
= 293 296
imp 297 6
all 298
imp 299 6
* 2 296
+ 301 38
= 10 302
imp 303 6
all 304
imp 305 6
imp 306 6
imp 300 307
imp 308 6
imp 309 6
imp 292 310
imp 311 6
imp 312 6
imp 210 313
imp 314 6
imp 315 6
all 316
imp 317 6
imp 318 6
all 319
imp 320 6
v n8
= 12 322
imp 323 6
all 324
imp 325 6
imp 326 249
all 327
all 328
s 190
+ 330 2
v n6
s 332
* 333 18
s 334
= 331 335
imp 336 6
all 337
imp 338 6
* 2 335
+ 340 190
= 10 341
imp 342 6
all 343
imp 344 6
imp 345 6
imp 339 346
imp 347 6
imp 348 6
imp 329 349
imp 350 6
imp 351 6
imp 210 352
imp 353 6
imp 354 6
all 355
imp 356 6
imp 357 6
all 358
imp 359 6
* 18 2
* 361 38
= 362 10
imp 363 6
imp 360 364
imp 365 6
imp 366 6
imp 321 367
imp 368 6
imp 369 6
imp 284 370
imp 371 6
imp 372 6
imp 192 373
imp 374 6
imp 375 6
all 376
imp 377 6
imp 378 6
all 379
imp 380 6
imp 381 6
all 382
imp 383 6
imp 384 6
all 385
imp 386 6
imp 189 387
imp 388 6
imp 184 389
imp 390 6
= 0 361
imp 392 6
imp 391 393
imp 394 6
imp 395 6
imp 174 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 401 6
all 402
imp 403 6
* 159 256
s 405
= 12 406
imp 407 6
all 408
imp 409 6
* 2 406
+ 411 10
= 285 412
imp 413 6
all 414
imp 415 6
imp 416 6
imp 410 417
imp 418 6
= 332 361
imp 420 6
imp 391 421
imp 422 6
imp 423 6
imp 419 424
imp 425 6
imp 426 6
all 427
imp 428 6
imp 429 6
all 430
imp 431 6
* 159 21
s 433
= 12 434
imp 435 6
all 436
imp 437 6
* 2 434
+ 439 10
= 28 440
imp 441 6
all 442
imp 443 6
imp 444 6
imp 438 445
imp 446 6
= 253 361
imp 448 6
imp 391 449
imp 450 6
imp 451 6
imp 447 452
imp 453 6
imp 454 6
all 455
imp 456 6
imp 457 6
all 458
imp 459 6
* 159 103
s 461
= 12 462
imp 463 6
all 464
imp 465 6
* 2 462
+ 467 10
= 110 468
imp 469 6
all 470
imp 471 6
imp 472 6
imp 466 473
imp 474 6
= 38 361
imp 476 6
imp 391 477
imp 478 6
imp 479 6
imp 475 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
+ 0 2
= 489 322
imp 490 6
all 491
imp 492 6
= 0 74
imp 494 6
all 495
imp 496 6
imp 497 6
* 1 256
s 499
= 12 500
imp 501 6
all 502
imp 503 6
* 2 500
+ 505 10
= 285 506
imp 507 6
all 508
imp 509 6
imp 510 6
imp 504 511
imp 512 6
* 1 21
s 514
= 20 515
imp 516 6
all 517
imp 518 6
* 2 515
+ 520 18
= 28 521
imp 522 6
all 523
imp 524 6
imp 525 6
imp 519 526
imp 527 6
+ 253 10
+ 38 190
+ 530 182
= 529 531
= 18 2
imp 532 533
imp 528 534
imp 513 535
imp 498 536
imp 493 537
imp 488 538
imp 460 539
imp 432 540
imp 404 541
imp 158 542
imp 102 543
imp 9 544
all 545
all 546
all 547
all 548
all 549
all 550
all 551
all 552
all 553
all 554
all 555
all 556
all 557
all 558
all 559
all 560
all 561"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulOddCancelCellLinked.target = (.imp FaulChoosePositiveLinked.target (.imp FaulOddSwapEntry1Linked.target (.imp FaulChooseUniqueLinked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulChoosePositiveLinked.target (.imp FaulOddSwapEntry1Linked.target (.imp FaulChooseUniqueLinked.target fullTarget))) := terminalExact ▸ FaulOddCancelCellLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulChoosePositiveLinked.target)
    FaulChoosePositiveLinked.paProof.2.1 h0 FaulChoosePositiveLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulOddSwapEntry1Linked.target)
    FaulOddSwapEntry1Linked.paProof.2.1 h1 FaulOddSwapEntry1Linked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulChooseUniqueLinked.target)
    FaulChooseUniqueLinked.paProof.2.1 h2 FaulChooseUniqueLinked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulOddCancelCellFormal
#print axioms Peanlib.FaulOddCancelCellFormal.fullTargetExact
#print axioms Peanlib.FaulOddCancelCellFormal.fullDerivation
#print axioms Peanlib.FaulOddCancelCellFormal.fullPA
#print axioms Peanlib.FaulOddCancelCellFormal.exportedNegative
