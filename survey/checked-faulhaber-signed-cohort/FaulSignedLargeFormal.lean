import Replay
import FaulSignedLargeLinked
import FaulTransformEvenAltTotalLinked
import FaulTransformOddAltTotalLinked
import FaulSignedSwapSumLinked
import FaulSignedConvOddFormal
import FaulSignedConvEvenFormal
namespace Peanlib.FaulSignedLargeFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulSignedLargeLinked.target)))))
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n0
+ 0 1
v n12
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
v n22
* 33 74
s 75
= 57 76
imp 77 5
all 78
imp 79 5
v n23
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
v n20
* 33 369
s 370
= 57 371
imp 372 5
all 373
imp 374 5
v n21
* 1 371
+ 377 19
= 376 378
imp 379 5
all 380
imp 381 5
imp 382 5
imp 375 383
imp 384 5
imp 385 303
imp 386 5
imp 387 5
all 388
imp 389 5
imp 390 5
all 391
imp 392 5
imp 393 331
imp 394 5
imp 395 5
imp 73 396
imp 397 5
imp 398 5
all 399
imp 400 5
imp 401 5
all 402
imp 403 5
imp 55 404
all 405
imp 406 5
imp 368 407
imp 408 5
imp 409 5
imp 28 410
imp 411 5
imp 412 5
all 413
imp 414 5
imp 415 5
all 416
imp 417 5
* 19 91
+ 1 419
= 12 420
imp 418 421
imp 356 422
imp 8 423
all 424
all 425
all 426
= 57 203
imp 428 5
all 429
imp 430 5
* 56 105
s 432
= 50 433
imp 434 5
all 435
imp 436 5
v n9
* 1 433
+ 439 12
= 438 440
imp 441 5
all 442
imp 443 5
imp 444 5
imp 437 445
imp 446 5
* 30 167
s 448
= 57 449
imp 450 5
all 451
imp 452 5
v n17
* 1 449
+ 455 19
= 454 456
imp 457 5
all 458
imp 459 5
imp 460 5
imp 453 461
imp 462 5
v n14
* 30 464
s 465
= 50 466
imp 467 5
all 468
imp 469 5
v n15
* 1 466
+ 472 12
= 471 473
imp 474 5
all 475
imp 476 5
imp 477 5
imp 470 478
imp 479 5
+ 1 1
= 29 481
imp 482 5
all 483
imp 484 5
= 19 12
imp 485 486
imp 485 5
= 19 1
imp 488 489
imp 490 5
imp 487 491
imp 492 5
imp 493 5
imp 480 494
imp 495 5
imp 496 5
imp 463 497
imp 498 5
imp 499 5
all 500
imp 501 5
imp 502 5
all 503
imp 504 5
imp 447 505
imp 431 506
all 507
all 508
* 56 51
s 510
= 50 511
imp 512 5
all 513
imp 514 5
v n7
* 1 511
+ 517 12
= 516 518
imp 519 5
all 520
imp 521 5
imp 522 5
imp 515 523
imp 524 5
= 57 466
imp 526 5
all 527
imp 528 5
+ 472 19
= 471 530
imp 531 5
all 532
imp 533 5
imp 534 5
imp 529 535
imp 536 5
= 50 449
imp 538 5
all 539
imp 540 5
+ 455 12
= 454 542
imp 543 5
all 544
imp 545 5
imp 546 5
imp 541 547
imp 548 5
imp 549 494
imp 550 5
imp 551 5
imp 537 552
imp 553 5
imp 554 5
all 555
imp 556 5
imp 557 5
all 558
imp 559 5
imp 525 560
imp 431 561
all 562
all 563
= 110 0
imp 565 5
all 566
imp 567 5
= 2 438
imp 569 5
all 570
imp 571 5
* 33 107
s 573
= 57 574
imp 575 5
all 576
imp 577 5
* 1 574
+ 579 19
= 464 580
imp 581 5
all 582
imp 583 5
imp 584 5
imp 578 585
imp 586 5
imp 587 303
imp 588 5
imp 589 5
all 590
imp 591 5
imp 592 5
all 593
imp 594 5
imp 595 331
imp 596 5
imp 597 5
imp 73 598
imp 599 5
imp 600 5
all 601
imp 602 5
imp 603 5
all 604
imp 605 5
imp 55 606
all 607
imp 608 5
imp 48 609
imp 610 5
imp 611 5
imp 28 612
imp 613 5
imp 614 5
all 615
imp 616 5
imp 617 5
all 618
imp 619 5
* 33 203
s 621
= 57 622
imp 623 5
all 624
imp 625 5
* 1 622
+ 627 19
= 3 628
imp 629 5
all 630
imp 631 5
imp 632 5
imp 626 633
imp 634 5
imp 635 303
imp 636 5
imp 637 5
all 638
imp 639 5
imp 640 5
all 641
imp 642 5
imp 643 331
imp 644 5
imp 645 5
imp 73 646
imp 647 5
imp 648 5
all 649
imp 650 5
imp 651 5
all 652
imp 653 5
imp 55 654
all 655
imp 656 5
imp 368 657
imp 658 5
imp 659 5
imp 28 660
imp 661 5
imp 662 5
all 663
imp 664 5
imp 665 5
all 666
imp 667 5
= 12 1
imp 668 669
imp 620 670
imp 572 671
imp 568 672
imp 564 673
imp 509 674
imp 427 675
all 676
all 677
all 678
all 679
all 680
all 681
all 682
all 683
all 684
all 685
all 686
all 687
all 688"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulSignedLargeLinked.target = (.imp FaulTransformEvenAltTotalLinked.target (.imp FaulTransformOddAltTotalLinked.target (.imp FaulSignedSwapSumLinked.target (.imp Peanlib.FaulSignedConvOddFormal.fullTarget (.imp Peanlib.FaulSignedConvEvenFormal.fullTarget fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulTransformEvenAltTotalLinked.target (.imp FaulTransformOddAltTotalLinked.target (.imp FaulSignedSwapSumLinked.target (.imp Peanlib.FaulSignedConvOddFormal.fullTarget (.imp Peanlib.FaulSignedConvEvenFormal.fullTarget fullTarget))))) := terminalExact ▸ FaulSignedLargeLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulTransformEvenAltTotalLinked.target)
    FaulTransformEvenAltTotalLinked.paProof.2.1 h0 FaulTransformEvenAltTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulTransformOddAltTotalLinked.target)
    FaulTransformOddAltTotalLinked.paProof.2.1 h1 FaulTransformOddAltTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulSignedSwapSumLinked.target)
    FaulSignedSwapSumLinked.paProof.2.1 h2 FaulSignedSwapSumLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulSignedConvOddFormal.fullTarget)
    Peanlib.FaulSignedConvOddFormal.fullPA.2.1 h3 Peanlib.FaulSignedConvOddFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := Peanlib.FaulSignedConvEvenFormal.fullTarget)
    Peanlib.FaulSignedConvEvenFormal.fullPA.2.1 h4 Peanlib.FaulSignedConvEvenFormal.fullDerivation
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulSignedLargeFormal
#print axioms Peanlib.FaulSignedLargeFormal.fullTargetExact
#print axioms Peanlib.FaulSignedLargeFormal.fullDerivation
#print axioms Peanlib.FaulSignedLargeFormal.fullPA
#print axioms Peanlib.FaulSignedLargeFormal.exportedNegative
