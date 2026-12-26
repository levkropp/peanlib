import Replay
import FaulSignedConvPairUOddLinked
import FaulUniformTotalLinked
namespace Peanlib.FaulSignedConvPairUOddFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulSignedConvPairUOddLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n0
+ 0 1
v n5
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
s 3
* 32 12
s 33
= 31 34
imp 35 5
all 36
imp 37 5
* 1 34
+ 39 29
= 19 40
imp 41 5
all 42
imp 43 5
imp 44 5
imp 38 45
imp 46 5
s 12
+ 48 1
v n6
= 49 50
imp 51 5
all 52
imp 53 5
s 19
+ 55 1
s 0
* 57 29
s 58
= 56 59
imp 60 5
all 61
imp 62 5
* 1 59
+ 64 19
= 3 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
v n15
* 32 73
s 74
= 56 75
imp 76 5
all 77
imp 78 5
v n16
* 1 75
+ 81 19
= 80 82
imp 83 5
all 84
imp 85 5
imp 86 5
imp 79 87
imp 88 5
v n10
s 90
+ 91 1
= 92 3
imp 93 5
all 94
imp 95 5
= 1 9
imp 96 97
+ 3 1
= 99 90
imp 100 5
all 101
imp 102 5
v n8
+ 104 0
v n13
= 105 106
s 10
+ 108 1
= 109 14
imp 110 5
all 111
imp 112 5
+ 20 10
= 19 114
imp 115 5
all 116
imp 117 5
imp 118 5
imp 113 119
imp 120 5
v n18
= 56 122
imp 123 5
all 124
imp 125 5
* 55 0
s 127
= 49 128
imp 129 5
all 130
imp 131 5
* 1 128
+ 133 12
= 29 134
imp 135 5
all 136
imp 137 5
imp 138 5
imp 132 139
imp 140 5
* 55 12
s 142
+ 143 1
s 55
* 145 0
s 146
= 144 147
imp 148 5
all 149
imp 150 5
* 1 147
+ 152 142
= 29 153
imp 154 5
all 155
imp 156 5
imp 157 5
imp 151 158
imp 159 5
imp 141 160
imp 126 161
all 162
all 163
+ 32 1
s 80
* 166 12
s 167
= 165 168
imp 169 5
all 170
imp 171 5
* 1 168
+ 173 3
= 19 174
imp 175 5
all 176
imp 177 5
imp 178 5
imp 172 179
imp 180 5
imp 181 5
imp 164 182
imp 183 5
imp 184 5
imp 121 185
imp 186 5
imp 187 5
all 188
imp 189 5
imp 190 5
all 191
imp 192 5
= 56 106
imp 194 5
all 195
imp 196 5
imp 197 161
all 198
all 199
v n11
s 201
* 202 12
s 203
= 31 204
imp 205 5
all 206
imp 207 5
* 1 204
+ 209 29
= 19 210
imp 211 5
all 212
imp 213 5
imp 214 5
imp 208 215
imp 216 5
imp 217 5
imp 200 218
imp 219 5
imp 220 5
imp 121 221
imp 222 5
imp 223 5
all 224
imp 225 5
imp 226 5
all 227
imp 228 5
= 56 104
imp 230 5
all 231
imp 232 5
imp 233 161
all 234
all 235
+ 57 1
s 50
* 238 12
s 239
= 237 240
imp 241 5
all 242
imp 243 5
* 1 240
+ 245 0
= 19 246
imp 247 5
all 248
imp 249 5
imp 250 5
imp 244 251
imp 252 5
imp 253 5
imp 236 254
imp 255 5
imp 256 5
imp 121 257
imp 258 5
imp 259 5
all 260
imp 261 5
imp 262 5
all 263
imp 264 5
* 12 1
* 266 29
= 267 19
imp 268 5
imp 265 269
imp 270 5
imp 271 5
imp 229 272
imp 273 5
imp 274 5
imp 193 275
imp 276 5
imp 277 5
imp 107 278
imp 279 5
imp 280 5
all 281
imp 282 5
imp 283 5
all 284
imp 285 5
imp 286 5
all 287
imp 288 5
imp 289 5
all 290
imp 291 5
imp 103 292
imp 293 5
imp 98 294
imp 295 5
= 19 266
imp 297 5
imp 296 298
imp 299 5
imp 300 5
imp 89 301
imp 302 5
imp 303 5
all 304
imp 305 5
imp 306 5
all 307
imp 308 5
+ 19 12
s 310
+ 311 1
s 57
* 313 29
s 314
= 312 315
imp 316 5
all 317
imp 318 5
* 1 315
+ 320 310
= 3 321
imp 322 5
all 323
imp 324 5
imp 325 5
imp 319 326
imp 327 5
imp 328 5
imp 309 329
imp 330 5
imp 331 5
imp 72 332
imp 333 5
imp 334 5
all 335
imp 336 5
imp 337 5
all 338
imp 339 5
imp 54 340
all 341
imp 342 5
imp 47 343
imp 344 5
imp 345 5
imp 28 346
imp 347 5
imp 348 5
all 349
imp 350 5
imp 351 5
all 352
imp 353 5
= 237 34
imp 355 5
all 356
imp 357 5
+ 39 0
= 19 359
imp 360 5
all 361
imp 362 5
imp 363 5
imp 358 364
imp 365 5
* 32 106
s 367
= 56 368
imp 369 5
all 370
imp 371 5
v n14
* 1 368
+ 374 19
= 373 375
imp 376 5
all 377
imp 378 5
imp 379 5
imp 372 380
imp 381 5
imp 382 301
imp 383 5
imp 384 5
all 385
imp 386 5
imp 387 5
all 388
imp 389 5
imp 390 329
imp 391 5
imp 392 5
imp 72 393
imp 394 5
imp 395 5
all 396
imp 397 5
imp 398 5
all 399
imp 400 5
imp 54 401
all 402
imp 403 5
imp 366 404
imp 405 5
imp 406 5
imp 28 407
imp 408 5
imp 409 5
all 410
imp 411 5
imp 412 5
all 413
imp 414 5
* 19 0
+ 1 416
= 12 417
imp 415 418
imp 354 419
imp 8 420
all 421
all 422
all 423
= 31 240
imp 425 5
all 426
imp 427 5
+ 245 29
= 19 429
imp 430 5
all 431
imp 432 5
imp 433 5
imp 428 434
imp 435 5
v n7
= 49 437
imp 438 5
all 439
imp 440 5
* 32 373
s 442
= 56 443
imp 444 5
all 445
imp 446 5
* 1 443
+ 448 19
= 73 449
imp 450 5
all 451
imp 452 5
imp 453 5
imp 447 454
imp 455 5
+ 202 1
= 457 3
imp 458 5
all 459
imp 460 5
imp 461 97
= 99 201
imp 463 5
all 464
imp 465 5
= 105 373
v n19
= 56 468
imp 469 5
all 470
imp 471 5
imp 472 161
all 473
all 474
v n17
s 476
* 477 12
s 478
= 165 479
imp 480 5
all 481
imp 482 5
* 1 479
+ 484 3
= 19 485
imp 486 5
all 487
imp 488 5
imp 489 5
imp 483 490
imp 491 5
imp 492 5
imp 475 493
imp 494 5
imp 495 5
imp 121 496
imp 497 5
imp 498 5
all 499
imp 500 5
imp 501 5
all 502
imp 503 5
imp 504 275
imp 505 5
imp 506 5
imp 467 507
imp 508 5
imp 509 5
all 510
imp 511 5
imp 512 5
all 513
imp 514 5
imp 515 5
all 516
imp 517 5
imp 518 5
all 519
imp 520 5
imp 466 521
imp 522 5
imp 462 523
imp 524 5
imp 525 298
imp 526 5
imp 527 5
imp 456 528
imp 529 5
imp 530 5
all 531
imp 532 5
imp 533 5
all 534
imp 535 5
imp 536 329
imp 537 5
imp 538 5
imp 72 539
imp 540 5
imp 541 5
all 542
imp 543 5
imp 544 5
all 545
imp 546 5
imp 441 547
all 548
imp 549 5
imp 436 550
imp 551 5
imp 552 5
imp 28 553
imp 554 5
imp 555 5
all 556
imp 557 5
imp 558 5
all 559
imp 560 5
v n12
* 32 562
s 563
= 56 564
imp 565 5
all 566
imp 567 5
* 1 564
+ 569 19
= 106 570
imp 571 5
all 572
imp 573 5
imp 574 5
imp 568 575
imp 576 5
imp 577 528
imp 578 5
imp 579 5
all 580
imp 581 5
imp 582 5
all 583
imp 584 5
imp 585 329
imp 586 5
imp 587 5
imp 72 588
imp 589 5
imp 590 5
all 591
imp 592 5
imp 593 5
all 594
imp 595 5
imp 441 596
all 597
imp 598 5
imp 253 599
imp 600 5
imp 601 5
imp 28 602
imp 603 5
imp 604 5
all 605
imp 606 5
imp 607 5
all 608
imp 609 5
* 0 19
+ 1 611
= 12 612
imp 613 5
imp 610 614
imp 615 5
imp 616 5
imp 561 617
imp 618 5
imp 619 5
all 620
imp 621 5
imp 622 5
all 623
imp 624 5
imp 424 625
all 626
all 627
all 628
all 629
all 630
all 631"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulSignedConvPairUOddLinked.target = (.imp FaulUniformTotalLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformTotalLinked.target fullTarget) := terminalExact ▸ FaulSignedConvPairUOddLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformTotalLinked.target)
    FaulUniformTotalLinked.paProof.2.1 h0 FaulUniformTotalLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulSignedConvPairUOddFormal
#print axioms Peanlib.FaulSignedConvPairUOddFormal.fullTargetExact
#print axioms Peanlib.FaulSignedConvPairUOddFormal.fullDerivation
#print axioms Peanlib.FaulSignedConvPairUOddFormal.fullPA
#print axioms Peanlib.FaulSignedConvPairUOddFormal.exportedNegative
