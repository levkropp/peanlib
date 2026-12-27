import Replay
import FaulOddStrongLinked
import FaulOddInductionCellFormal
namespace Peanlib.FaulOddStrongFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulOddStrongLinked.target)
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
v n19
* 32 73
s 74
= 56 75
imp 76 5
all 77
imp 78 5
v n20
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
v n16
s 166
* 167 12
s 168
= 165 169
imp 170 5
all 171
imp 172 5
* 1 169
+ 174 3
= 19 175
imp 176 5
all 177
imp 178 5
imp 179 5
imp 173 180
imp 181 5
imp 182 5
imp 164 183
imp 184 5
imp 185 5
imp 121 186
imp 187 5
imp 188 5
all 189
imp 190 5
imp 191 5
all 192
imp 193 5
= 56 106
imp 195 5
all 196
imp 197 5
imp 198 161
all 199
all 200
v n11
s 202
* 203 12
s 204
= 31 205
imp 206 5
all 207
imp 208 5
* 1 205
+ 210 29
= 19 211
imp 212 5
all 213
imp 214 5
imp 215 5
imp 209 216
imp 217 5
imp 218 5
imp 201 219
imp 220 5
imp 221 5
imp 121 222
imp 223 5
imp 224 5
all 225
imp 226 5
imp 227 5
all 228
imp 229 5
= 56 104
imp 231 5
all 232
imp 233 5
imp 234 161
all 235
all 236
+ 57 1
s 50
* 239 12
s 240
= 238 241
imp 242 5
all 243
imp 244 5
* 1 241
+ 246 0
= 19 247
imp 248 5
all 249
imp 250 5
imp 251 5
imp 245 252
imp 253 5
imp 254 5
imp 237 255
imp 256 5
imp 257 5
imp 121 258
imp 259 5
imp 260 5
all 261
imp 262 5
imp 263 5
all 264
imp 265 5
* 12 1
* 267 29
= 268 19
imp 269 5
imp 266 270
imp 271 5
imp 272 5
imp 230 273
imp 274 5
imp 275 5
imp 194 276
imp 277 5
imp 278 5
imp 107 279
imp 280 5
imp 281 5
all 282
imp 283 5
imp 284 5
all 285
imp 286 5
imp 287 5
all 288
imp 289 5
imp 290 5
all 291
imp 292 5
imp 103 293
imp 294 5
imp 98 295
imp 296 5
= 19 267
imp 298 5
imp 297 299
imp 300 5
imp 301 5
imp 89 302
imp 303 5
imp 304 5
all 305
imp 306 5
imp 307 5
all 308
imp 309 5
+ 19 12
s 311
+ 312 1
s 57
* 314 29
s 315
= 313 316
imp 317 5
all 318
imp 319 5
* 1 316
+ 321 311
= 3 322
imp 323 5
all 324
imp 325 5
imp 326 5
imp 320 327
imp 328 5
imp 329 5
imp 310 330
imp 331 5
imp 332 5
imp 72 333
imp 334 5
imp 335 5
all 336
imp 337 5
imp 338 5
all 339
imp 340 5
imp 54 341
all 342
imp 343 5
imp 47 344
imp 345 5
imp 346 5
imp 28 347
imp 348 5
imp 349 5
all 350
imp 351 5
imp 352 5
all 353
imp 354 5
= 238 34
imp 356 5
all 357
imp 358 5
+ 39 0
= 19 360
imp 361 5
all 362
imp 363 5
imp 364 5
imp 359 365
imp 366 5
v n17
* 32 368
s 369
= 56 370
imp 371 5
all 372
imp 373 5
* 1 370
+ 375 19
= 122 376
imp 377 5
all 378
imp 379 5
imp 380 5
imp 374 381
imp 382 5
imp 383 302
imp 384 5
imp 385 5
all 386
imp 387 5
imp 388 5
all 389
imp 390 5
imp 391 330
imp 392 5
imp 393 5
imp 72 394
imp 395 5
imp 396 5
all 397
imp 398 5
imp 399 5
all 400
imp 401 5
imp 54 402
all 403
imp 404 5
imp 367 405
imp 406 5
imp 407 5
imp 28 408
imp 409 5
imp 410 5
all 411
imp 412 5
imp 413 5
all 414
imp 415 5
* 19 0
+ 1 417
= 12 418
imp 416 419
imp 355 420
imp 8 421
all 422
all 423
all 424
v n15
* 32 426
s 427
= 56 428
imp 429 5
all 430
imp 431 5
* 1 428
+ 433 19
= 166 434
imp 435 5
all 436
imp 437 5
imp 438 5
imp 432 439
imp 440 5
imp 441 302
imp 442 5
imp 443 5
all 444
imp 445 5
imp 446 5
all 447
imp 448 5
imp 449 330
imp 450 5
imp 451 5
imp 72 452
imp 453 5
imp 454 5
all 455
imp 456 5
imp 457 5
all 458
imp 459 5
imp 54 460
all 461
imp 462 5
imp 47 463
imp 464 5
imp 465 5
imp 28 466
imp 467 5
imp 468 5
all 469
imp 470 5
imp 471 5
all 472
imp 473 5
* 32 106
s 475
= 56 476
imp 477 5
all 478
imp 479 5
v n14
* 1 476
+ 482 19
= 481 483
imp 484 5
all 485
imp 486 5
imp 487 5
imp 480 488
imp 489 5
imp 490 302
imp 491 5
imp 492 5
all 493
imp 494 5
imp 495 5
all 496
imp 497 5
imp 498 330
imp 499 5
imp 500 5
imp 72 501
imp 502 5
imp 503 5
all 504
imp 505 5
imp 506 5
all 507
imp 508 5
imp 54 509
all 510
imp 511 5
imp 367 512
imp 513 5
imp 514 5
imp 28 515
imp 516 5
imp 517 5
all 518
imp 519 5
imp 520 5
all 521
imp 522 5
= 19 10
+ 1 0
= 12 525
imp 524 526
imp 524 5
= 12 1
imp 528 529
imp 530 5
imp 527 531
imp 532 5
imp 523 533
imp 474 534
imp 8 535
all 536
all 537
all 538
= 56 29
imp 540 5
all 541
imp 542 5
v n7
* 55 544
s 545
= 49 546
imp 547 5
all 548
imp 549 5
* 1 546
+ 551 12
= 104 552
imp 553 5
all 554
imp 555 5
imp 556 5
imp 550 557
imp 558 5
* 30 106
s 560
= 56 561
imp 562 5
all 563
imp 564 5
* 1 561
+ 566 19
= 481 567
imp 568 5
all 569
imp 570 5
imp 571 5
imp 565 572
imp 573 5
* 30 202
s 575
= 49 576
imp 577 5
all 578
imp 579 5
v n12
* 1 576
+ 582 12
= 581 583
imp 584 5
all 585
imp 586 5
imp 587 5
imp 580 588
imp 589 5
+ 1 1
= 29 591
imp 592 5
all 593
imp 594 5
= 19 12
imp 595 596
imp 595 5
= 19 1
imp 598 599
imp 600 5
imp 597 601
imp 602 5
imp 603 5
imp 590 604
imp 605 5
imp 606 5
imp 574 607
imp 608 5
imp 609 5
all 610
imp 611 5
imp 612 5
all 613
imp 614 5
imp 559 615
imp 543 616
all 617
all 618
* 55 3
s 620
= 49 621
imp 622 5
all 623
imp 624 5
* 1 621
+ 626 12
= 50 627
imp 628 5
all 629
imp 630 5
imp 631 5
imp 625 632
imp 633 5
= 56 576
imp 635 5
all 636
imp 637 5
+ 582 19
= 581 639
imp 640 5
all 641
imp 642 5
imp 643 5
imp 638 644
imp 645 5
= 49 561
imp 647 5
all 648
imp 649 5
+ 566 12
= 481 651
imp 652 5
all 653
imp 654 5
imp 655 5
imp 650 656
imp 657 5
imp 658 604
imp 659 5
imp 660 5
imp 646 661
imp 662 5
imp 663 5
all 664
imp 665 5
imp 666 5
all 667
imp 668 5
imp 634 669
imp 543 670
all 671
all 672
= 238 29
imp 674 5
all 675
imp 676 5
= 238 50
imp 678 5
all 679
imp 680 5
= 109 0
imp 682 5
all 683
imp 684 5
= 0 591
imp 686 5
all 687
imp 688 5
imp 689 5
* 57 106
s 691
= 56 692
imp 693 5
all 694
imp 695 5
* 1 692
+ 697 19
= 481 698
imp 699 5
all 700
imp 701 5
imp 702 5
imp 696 703
imp 704 5
* 57 202
s 706
= 49 707
imp 708 5
all 709
imp 710 5
* 1 707
+ 712 12
= 581 713
imp 714 5
all 715
imp 716 5
imp 717 5
imp 711 718
imp 719 5
imp 720 529
imp 705 721
imp 690 722
imp 685 723
imp 681 724
imp 677 725
all 726
all 727
all 728
all 729
imp 673 730
imp 619 731
imp 539 732
imp 425 733
all 734
all 735
all 736
all 737
all 738
all 739
all 740
all 741
all 742
all 743"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulOddStrongLinked.target = (.imp Peanlib.FaulOddInductionCellFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulOddInductionCellFormal.fullTarget fullTarget) := terminalExact ▸ FaulOddStrongLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulOddInductionCellFormal.fullTarget)
    Peanlib.FaulOddInductionCellFormal.fullPA.2.1 h0 Peanlib.FaulOddInductionCellFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulOddStrongFormal
#print axioms Peanlib.FaulOddStrongFormal.fullTargetExact
#print axioms Peanlib.FaulOddStrongFormal.fullDerivation
#print axioms Peanlib.FaulOddStrongFormal.fullPA
#print axioms Peanlib.FaulOddStrongFormal.exportedNegative
