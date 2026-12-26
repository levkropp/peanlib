import Replay
import EisensteinNormLinked
import EisensteinGcdLinked

namespace Peanlib.EisensteinGcdFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail EisensteinGcdLinked.target)

def expectedFullTarget : Form :=
  peanis_table% "v n15
v n3
* 0 1
v n14
v n2
* 3 4
+ 2 5
v n12
v n1
* 7 8
v n13
v n0
* 10 11
+ 9 12
+ 6 13
v n10
+ 14 15
* 3 1
* 0 4
+ 17 18
* 10 8
* 7 11
+ 20 21
+ 19 22
v n11
+ 23 24
= 16 25
* 0 8
* 3 11
+ 27 28
* 10 1
* 7 4
+ 30 31
+ 29 32
+ 33 13
v n8
+ 34 35
* 3 8
* 0 11
+ 37 38
* 7 1
* 10 4
+ 40 41
+ 39 42
+ 43 22
v n9
+ 44 45
= 36 46
bot
imp 47 48
imp 26 49
imp 50 48
imp 51 48
all 52
imp 53 48
imp 54 48
all 55
imp 56 48
imp 57 48
all 58
imp 59 48
imp 60 48
all 61
imp 62 48
v n6
+ 14 64
v n7
+ 23 66
= 65 67
v n4
+ 34 69
v n5
+ 44 71
= 70 72
imp 73 48
imp 68 74
imp 75 48
imp 76 48
all 77
imp 78 48
imp 79 48
all 80
imp 81 48
imp 82 48
all 83
imp 84 48
imp 85 48
all 86
imp 87 48
+ 15 64
+ 14 89
+ 24 66
+ 23 91
= 90 92
+ 35 69
+ 34 94
+ 45 71
+ 44 96
= 95 97
imp 98 48
imp 93 99
imp 100 48
imp 101 48
all 102
imp 103 48
imp 104 48
all 105
imp 106 48
imp 107 48
all 108
imp 109 48
imp 110 48
all 111
imp 112 48
imp 88 113
imp 63 114
all 115
all 116
all 117
all 118
all 119
all 120
all 121
all 122
all 123
all 124
all 125
all 126
* 15 66
* 24 64
+ 128 129
* 45 71
* 35 69
+ 131 132
+ 130 133
+ 14 134
* 24 66
* 15 64
+ 136 137
* 35 71
* 45 69
+ 139 140
+ 138 141
+ 23 142
= 135 143
* 15 71
* 24 69
+ 145 146
* 35 66
* 45 64
+ 148 149
+ 147 150
+ 151 133
+ 34 152
* 24 71
* 15 69
+ 154 155
* 45 66
* 35 64
+ 157 158
+ 156 159
+ 160 141
+ 44 161
= 153 162
imp 163 48
imp 144 164
imp 165 48
imp 166 48
all 167
imp 168 48
imp 169 48
all 170
imp 171 48
imp 172 48
all 173
imp 174 48
imp 175 48
all 176
imp 177 48
imp 63 178
all 179
all 180
all 181
all 182
all 183
all 184
all 185
all 186
all 187
all 188
all 189
all 190
v n23
* 192 1
v n22
* 194 4
+ 193 195
v n20
* 197 8
v n21
* 199 11
+ 198 200
+ 196 201
+ 202 3
* 194 1
* 192 4
+ 204 205
* 199 8
* 197 11
+ 207 208
+ 206 209
+ 210 0
= 203 211
* 192 8
* 194 11
+ 213 214
* 199 1
* 197 4
+ 216 217
+ 215 218
+ 219 201
+ 220 7
* 194 8
* 192 11
+ 222 223
* 197 1
* 199 4
+ 225 226
+ 224 227
+ 228 209
+ 229 10
= 221 230
imp 231 48
imp 212 232
imp 233 48
imp 234 48
all 235
imp 236 48
imp 237 48
all 238
imp 239 48
imp 240 48
all 241
imp 242 48
imp 243 48
all 244
imp 245 48
+ 202 64
+ 210 66
= 247 248
+ 220 69
+ 229 71
= 250 251
imp 252 48
imp 249 253
imp 254 48
imp 255 48
all 256
imp 257 48
imp 258 48
all 259
imp 260 48
imp 261 48
all 262
imp 263 48
imp 264 48
all 265
imp 266 48
+ 134 4
+ 0 268
+ 142 1
+ 3 270
= 269 271
+ 152 11
+ 10 273
+ 161 8
+ 7 275
= 274 276
imp 277 48
imp 272 278
imp 279 48
v n18
+ 202 281
v n19
+ 210 283
= 282 284
v n16
+ 220 286
v n17
+ 229 288
= 287 289
imp 290 48
imp 285 291
imp 292 48
imp 293 48
all 294
imp 295 48
imp 296 48
all 297
imp 298 48
imp 299 48
all 300
imp 301 48
imp 302 48
all 303
imp 304 48
imp 280 305
imp 267 306
imp 246 307
all 308
all 309
all 310
all 311
all 312
all 313
all 314
all 315
all 316
all 317
all 318
all 319
all 320
all 321
all 322
all 323
all 324
all 325
all 326
all 327
* 3 24
* 0 15
+ 329 330
* 10 45
* 7 35
+ 332 333
+ 331 334
+ 335 64
+ 283 336
* 0 24
* 3 15
+ 338 339
* 7 45
* 10 35
+ 341 342
+ 340 343
+ 344 66
+ 281 345
= 337 346
* 3 45
* 0 35
+ 348 349
* 7 24
* 10 15
+ 351 352
+ 350 353
+ 354 334
+ 355 69
+ 288 356
* 0 45
* 3 35
+ 358 359
* 10 24
* 7 15
+ 361 362
+ 360 363
+ 364 343
+ 365 71
+ 286 366
= 357 367
imp 368 48
imp 347 369
imp 370 48
* 66 192
* 64 194
+ 372 373
* 69 199
* 71 197
+ 375 376
+ 374 377
* 1 0
* 4 3
+ 379 380
* 11 10
* 8 7
+ 382 383
+ 381 384
+ 378 385
+ 386 15
* 64 192
* 66 194
+ 388 389
* 71 199
* 69 197
+ 391 392
+ 390 393
* 4 0
* 1 3
+ 395 396
* 8 10
* 11 7
+ 398 399
+ 397 400
+ 394 401
+ 402 24
= 387 403
* 66 199
* 64 197
+ 405 406
* 71 192
* 69 194
+ 408 409
+ 407 410
+ 411 377
* 1 10
* 4 7
+ 413 414
* 8 0
* 11 3
+ 416 417
+ 415 418
+ 419 384
+ 412 420
+ 421 35
* 64 199
* 66 197
+ 423 424
* 69 192
* 71 194
+ 426 427
+ 425 428
+ 429 393
* 4 10
* 1 7
+ 431 432
* 11 0
* 8 3
+ 434 435
+ 433 436
+ 437 400
+ 430 438
+ 439 45
= 422 440
imp 441 48
imp 404 442
imp 443 48
imp 444 48
all 445
imp 446 48
imp 447 48
all 448
imp 449 48
imp 450 48
all 451
imp 452 48
imp 453 48
all 454
imp 455 48
imp 456 48
all 457
imp 458 48
imp 459 48
all 460
imp 461 48
imp 462 48
all 463
imp 464 48
imp 465 48
all 466
imp 467 48
v n27
* 66 469
v n26
* 64 471
+ 470 472
v n25
* 69 474
v n24
* 71 476
+ 475 477
+ 473 478
* 1 192
* 4 194
+ 480 481
* 11 199
* 8 197
+ 483 484
+ 482 485
+ 479 486
+ 487 15
* 64 469
* 66 471
+ 489 490
* 71 474
* 69 476
+ 492 493
+ 491 494
* 4 192
* 1 194
+ 496 497
* 8 199
* 11 197
+ 499 500
+ 498 501
+ 495 502
+ 503 24
= 488 504
* 66 474
* 64 476
+ 506 507
* 71 469
* 69 471
+ 509 510
+ 508 511
+ 512 478
* 1 199
* 4 197
+ 514 515
* 8 192
* 11 194
+ 517 518
+ 516 519
+ 520 485
+ 513 521
+ 522 35
* 64 474
* 66 476
+ 524 525
* 69 469
* 71 471
+ 527 528
+ 526 529
+ 530 494
* 4 199
* 1 197
+ 532 533
* 11 192
* 8 194
+ 535 536
+ 534 537
+ 538 501
+ 531 539
+ 540 45
= 523 541
imp 542 48
imp 505 543
imp 544 48
imp 545 48
all 546
imp 547 48
imp 548 48
all 549
imp 550 48
imp 551 48
all 552
imp 553 48
imp 554 48
all 555
imp 556 48
imp 557 48
all 558
imp 559 48
imp 560 48
all 561
imp 562 48
imp 563 48
all 564
imp 565 48
imp 566 48
all 567
imp 568 48
imp 468 569
imp 371 570
all 571
all 572
all 573
all 574
all 575
all 576
all 577
all 578
all 579
all 580
all 581
all 582
all 583
all 584
all 585
all 586
all 587
all 588
all 589
all 590
* 66 64
z
= 592 593
* 71 69
= 595 593
imp 596 48
imp 594 597
imp 598 48
* 1 4
= 600 593
* 8 11
= 602 593
imp 603 48
imp 601 604
imp 605 48
* 1 1
* 4 4
+ 607 608
* 4 8
* 1 11
+ 610 611
+ 609 612
* 8 8
* 11 11
+ 614 615
+ 613 616
+ 617 593
* 4 1
+ 619 600
* 1 8
* 4 11
+ 621 622
+ 620 623
* 11 8
+ 625 602
+ 624 626
+ 627 35
= 618 628
* 66 1
* 64 4
+ 630 631
* 69 8
* 71 11
+ 633 634
+ 632 635
+ 636 3
* 64 1
* 66 4
+ 638 639
* 71 8
* 69 11
+ 641 642
+ 640 643
+ 644 0
= 637 645
* 66 8
* 64 11
+ 647 648
* 71 1
* 69 4
+ 650 651
+ 649 652
+ 653 635
+ 654 7
* 64 8
* 66 11
+ 656 657
* 69 1
* 71 4
+ 659 660
+ 658 661
+ 662 643
+ 663 10
= 655 664
imp 665 48
imp 646 666
imp 667 48
imp 668 48
all 669
imp 670 48
imp 671 48
all 672
imp 673 48
imp 674 48
all 675
imp 676 48
imp 677 48
all 678
imp 679 48
+ 636 15
+ 644 24
= 681 682
+ 654 35
+ 663 45
= 684 685
imp 686 48
imp 683 687
imp 688 48
imp 689 48
all 690
imp 691 48
imp 692 48
all 693
imp 694 48
imp 695 48
all 696
imp 697 48
imp 698 48
all 699
imp 700 48
* 66 283
* 64 281
+ 702 703
* 69 288
* 71 286
+ 705 706
+ 704 707
+ 708 385
+ 709 15
* 64 283
* 66 281
+ 711 712
* 71 288
* 69 286
+ 714 715
+ 713 716
+ 717 401
+ 718 24
= 710 719
* 66 288
* 64 286
+ 721 722
* 71 283
* 69 281
+ 724 725
+ 723 726
+ 727 707
+ 728 420
+ 729 35
* 64 288
* 66 286
+ 731 732
* 69 283
* 71 281
+ 734 735
+ 733 736
+ 737 716
+ 738 438
+ 739 45
= 730 740
imp 741 48
imp 720 742
imp 743 48
imp 744 48
all 745
imp 746 48
imp 747 48
all 748
imp 749 48
imp 750 48
all 751
imp 752 48
imp 753 48
all 754
imp 755 48
imp 756 48
all 757
imp 758 48
imp 759 48
all 760
imp 761 48
imp 762 48
all 763
imp 764 48
imp 765 48
all 766
imp 767 48
imp 768 48
imp 701 769
imp 770 48
imp 771 48
imp 680 772
imp 773 48
imp 774 48
imp 606 775
imp 776 48
imp 777 48
all 778
imp 779 48
imp 780 48
all 781
imp 782 48
imp 783 48
all 784
imp 785 48
imp 786 48
all 787
imp 788 48
imp 629 789
imp 606 790
imp 599 791
all 792
all 793
all 794
all 795
all 796
all 797
all 798
all 799
all 800
imp 801 48
imp 591 802
imp 803 48
imp 804 48
imp 328 805
imp 806 48
imp 807 48
imp 191 808
imp 809 48
imp 810 48
imp 127 811
imp 812 48"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl

theorem terminalExact : EisensteinGcdLinked.target =
    .imp Replay.target (.imp EisensteinNormLinked.target fullTarget) := rfl

theorem fullDerivation : Derives .pa [] fullTarget := by
  have h : Derives .pa [] (.imp Replay.target (.imp EisensteinNormLinked.target fullTarget)) :=
    terminalExact ▸ EisensteinGcdLinked.paProof.2.2
  have first : Derives .pa [] (.imp EisensteinNormLinked.target fullTarget) :=
    Derives.app (a := Replay.target) Replay.paProof.2.1 h Replay.paProof.2.2
  exact Derives.app (a := EisensteinNormLinked.target) EisensteinNormLinked.paProof.2.1 first EisensteinNormLinked.paProof.2.2

theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩

theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinGcdFormal

#print axioms Peanlib.EisensteinGcdFormal.fullTargetExact
#print axioms Peanlib.EisensteinGcdFormal.fullDerivation
#print axioms Peanlib.EisensteinGcdFormal.fullPA
#print axioms Peanlib.EisensteinGcdFormal.exportedNegative
