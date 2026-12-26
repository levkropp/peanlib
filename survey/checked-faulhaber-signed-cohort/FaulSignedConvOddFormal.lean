import Replay
import FaulSignedConvOddLinked
import FaulSignedConvPairUOddFormal
import FaulSignedConvPairKOddFormal
import FaulSignedConvRowEqsOddFormal
import FaulSignedTransformAlgebraOddLinked
namespace Peanlib.FaulSignedConvOddFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulSignedConvOddLinked.target))))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n6
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 3 3
= 5 11
imp 12 7
all 13
imp 14 7
imp 15 7
v n3
+ 17 3
v n9
= 18 19
imp 20 7
all 21
imp 22 7
+ 1 3
v n1
* 1 25
s 26
= 24 27
imp 28 7
all 29
imp 30 7
v n2
* 3 27
+ 33 0
= 32 34
imp 35 7
all 36
imp 37 7
imp 38 7
imp 31 39
imp 40 7
v n4
s 42
+ 43 3
v n5
s 45
* 46 25
s 47
= 44 48
imp 49 7
all 50
imp 51 7
* 3 48
+ 53 42
= 32 54
imp 55 7
all 56
imp 57 7
imp 58 7
imp 52 59
imp 60 7
s 25
+ 62 3
= 63 5
imp 64 7
all 65
imp 66 7
s 32
+ 68 3
s 17
* 70 42
s 71
= 69 72
imp 73 7
all 74
imp 75 7
* 3 72
+ 77 32
= 45 78
imp 79 7
all 80
imp 81 7
imp 82 7
imp 76 83
imp 84 7
v n19
* 46 86
s 87
= 69 88
imp 89 7
all 90
imp 91 7
v n20
* 3 88
+ 94 32
= 93 95
imp 96 7
all 97
imp 98 7
imp 99 7
imp 92 100
imp 101 7
v n10
s 103
+ 104 3
= 105 45
imp 106 7
all 107
imp 108 7
= 3 0
imp 109 110
+ 45 3
= 112 103
imp 113 7
all 114
imp 115 7
v n8
+ 117 17
v n13
= 118 119
= 4 27
imp 121 7
all 122
imp 123 7
+ 33 1
= 32 125
imp 126 7
all 127
imp 128 7
imp 129 7
imp 124 130
imp 131 7
v n18
= 69 133
imp 134 7
all 135
imp 136 7
* 68 17
s 138
= 63 139
imp 140 7
all 141
imp 142 7
* 3 139
+ 144 25
= 42 145
imp 146 7
all 147
imp 148 7
imp 149 7
imp 143 150
imp 151 7
* 68 25
s 153
+ 154 3
s 68
* 156 17
s 157
= 155 158
imp 159 7
all 160
imp 161 7
* 3 158
+ 163 153
= 42 164
imp 165 7
all 166
imp 167 7
imp 168 7
imp 162 169
imp 170 7
imp 152 171
imp 137 172
all 173
all 174
+ 46 3
v n16
s 177
* 178 25
s 179
= 176 180
imp 181 7
all 182
imp 183 7
* 3 180
+ 185 45
= 32 186
imp 187 7
all 188
imp 189 7
imp 190 7
imp 184 191
imp 192 7
imp 193 7
imp 175 194
imp 195 7
imp 196 7
imp 132 197
imp 198 7
imp 199 7
all 200
imp 201 7
imp 202 7
all 203
imp 204 7
= 69 119
imp 206 7
all 207
imp 208 7
imp 209 172
all 210
all 211
v n11
s 213
* 214 25
s 215
= 44 216
imp 217 7
all 218
imp 219 7
* 3 216
+ 221 42
= 32 222
imp 223 7
all 224
imp 225 7
imp 226 7
imp 220 227
imp 228 7
imp 229 7
imp 212 230
imp 231 7
imp 232 7
imp 132 233
imp 234 7
imp 235 7
all 236
imp 237 7
imp 238 7
all 239
imp 240 7
= 69 117
imp 242 7
all 243
imp 244 7
imp 245 172
all 246
all 247
+ 70 3
s 5
* 250 25
s 251
= 249 252
imp 253 7
all 254
imp 255 7
* 3 252
+ 257 17
= 32 258
imp 259 7
all 260
imp 261 7
imp 262 7
imp 256 263
imp 264 7
imp 265 7
imp 248 266
imp 267 7
imp 268 7
imp 132 269
imp 270 7
imp 271 7
all 272
imp 273 7
imp 274 7
all 275
imp 276 7
* 25 3
* 278 42
= 279 32
imp 280 7
imp 277 281
imp 282 7
imp 283 7
imp 241 284
imp 285 7
imp 286 7
imp 205 287
imp 288 7
imp 289 7
imp 120 290
imp 291 7
imp 292 7
all 293
imp 294 7
imp 295 7
all 296
imp 297 7
imp 298 7
all 299
imp 300 7
imp 301 7
all 302
imp 303 7
imp 116 304
imp 305 7
imp 111 306
imp 307 7
= 32 278
imp 309 7
imp 308 310
imp 311 7
imp 312 7
imp 102 313
imp 314 7
imp 315 7
all 316
imp 317 7
imp 318 7
all 319
imp 320 7
+ 32 25
s 322
+ 323 3
s 70
* 325 42
s 326
= 324 327
imp 328 7
all 329
imp 330 7
* 3 327
+ 332 322
= 45 333
imp 334 7
all 335
imp 336 7
imp 337 7
imp 331 338
imp 339 7
imp 340 7
imp 321 341
imp 342 7
imp 343 7
imp 85 344
imp 345 7
imp 346 7
all 347
imp 348 7
imp 349 7
all 350
imp 351 7
imp 67 352
all 353
imp 354 7
imp 61 355
imp 356 7
imp 357 7
imp 41 358
imp 359 7
imp 360 7
all 361
imp 362 7
imp 363 7
all 364
imp 365 7
= 249 48
imp 367 7
all 368
imp 369 7
+ 53 17
= 32 371
imp 372 7
all 373
imp 374 7
imp 375 7
imp 370 376
imp 377 7
v n17
* 46 379
s 380
= 69 381
imp 382 7
all 383
imp 384 7
* 3 381
+ 386 32
= 133 387
imp 388 7
all 389
imp 390 7
imp 391 7
imp 385 392
imp 393 7
imp 394 313
imp 395 7
imp 396 7
all 397
imp 398 7
imp 399 7
all 400
imp 401 7
imp 402 341
imp 403 7
imp 404 7
imp 85 405
imp 406 7
imp 407 7
all 408
imp 409 7
imp 410 7
all 411
imp 412 7
imp 67 413
all 414
imp 415 7
imp 378 416
imp 417 7
imp 418 7
imp 41 419
imp 420 7
imp 421 7
all 422
imp 423 7
imp 424 7
all 425
imp 426 7
v n7
* 32 428
+ 3 429
= 25 430
imp 427 431
imp 366 432
imp 23 433
all 434
all 435
all 436
+ 250 3
s 117
* 439 25
s 440
= 438 441
imp 442 7
all 443
imp 444 7
* 3 441
+ 446 5
= 32 447
imp 448 7
all 449
imp 450 7
imp 451 7
imp 445 452
imp 453 7
= 63 19
imp 455 7
all 456
imp 457 7
v n14
s 459
+ 460 3
= 461 5
imp 462 7
all 463
imp 464 7
imp 465 110
+ 5 3
= 467 459
imp 468 7
all 469
imp 470 7
+ 19 17
= 472 379
v n22
= 69 474
imp 475 7
all 476
imp 477 7
imp 478 172
all 479
all 480
s 93
* 482 25
s 483
= 176 484
imp 485 7
all 486
imp 487 7
* 3 484
+ 489 45
= 32 490
imp 491 7
all 492
imp 493 7
imp 494 7
imp 488 495
imp 496 7
imp 497 7
imp 481 498
imp 499 7
imp 500 7
imp 132 501
imp 502 7
imp 503 7
all 504
imp 505 7
imp 506 7
all 507
imp 508 7
= 69 459
imp 510 7
all 511
imp 512 7
imp 513 172
all 514
all 515
v n12
s 517
* 518 25
s 519
= 44 520
imp 521 7
all 522
imp 523 7
* 3 520
+ 525 42
= 32 526
imp 527 7
all 528
imp 529 7
imp 530 7
imp 524 531
imp 532 7
imp 533 7
imp 516 534
imp 535 7
imp 536 7
imp 132 537
imp 538 7
imp 539 7
all 540
imp 541 7
imp 542 7
all 543
imp 544 7
imp 545 284
imp 546 7
imp 547 7
imp 509 548
imp 549 7
imp 550 7
imp 473 551
imp 552 7
imp 553 7
all 554
imp 555 7
imp 556 7
all 557
imp 558 7
imp 559 7
all 560
imp 561 7
imp 562 7
all 563
imp 564 7
imp 471 565
imp 566 7
imp 466 567
imp 568 7
= 32 3
imp 15 570
= 32 0
imp 16 572
imp 573 7
imp 571 574
imp 575 7
imp 576 7
imp 569 577
imp 578 7
imp 579 7
all 580
imp 581 7
* 46 177
s 583
= 63 584
imp 585 7
all 586
imp 587 7
* 3 584
+ 589 25
= 379 590
imp 591 7
all 592
imp 593 7
imp 594 7
imp 588 595
imp 596 7
imp 597 310
imp 598 7
imp 599 7
imp 582 600
imp 601 7
imp 602 7
all 603
imp 604 7
imp 605 7
all 606
imp 607 7
imp 608 341
imp 609 7
imp 610 7
imp 85 611
imp 612 7
imp 613 7
all 614
imp 615 7
imp 616 7
all 617
imp 618 7
imp 458 619
all 620
imp 621 7
imp 454 622
imp 623 7
imp 624 7
imp 41 625
imp 626 7
imp 627 7
all 628
imp 629 7
imp 630 7
all 631
imp 632 7
= 176 441
imp 634 7
all 635
imp 636 7
+ 446 45
= 32 638
imp 639 7
all 640
imp 641 7
imp 642 7
imp 637 643
imp 644 7
imp 16 570
imp 15 572
imp 647 7
imp 646 648
imp 649 7
imp 650 7
imp 569 651
imp 652 7
imp 653 7
all 654
imp 655 7
imp 656 600
imp 657 7
imp 658 7
all 659
imp 660 7
imp 661 7
all 662
imp 663 7
imp 664 341
imp 665 7
imp 666 7
imp 85 667
imp 668 7
imp 669 7
all 670
imp 671 7
imp 672 7
all 673
imp 674 7
imp 458 675
all 676
imp 677 7
imp 645 678
imp 679 7
imp 680 7
imp 41 681
imp 682 7
imp 683 7
all 684
imp 685 7
imp 686 7
all 687
imp 688 7
= 44 441
imp 690 7
all 691
imp 692 7
+ 446 42
= 32 694
imp 695 7
all 696
imp 697 7
imp 698 7
imp 693 699
imp 700 7
* 46 459
s 702
= 63 703
imp 704 7
all 705
imp 706 7
v n15
* 3 703
+ 709 25
= 708 710
imp 711 7
all 712
imp 713 7
imp 714 7
imp 707 715
imp 716 7
imp 717 310
imp 718 7
imp 719 7
imp 582 720
imp 721 7
imp 722 7
all 723
imp 724 7
imp 725 7
all 726
imp 727 7
imp 728 341
imp 729 7
imp 730 7
imp 85 731
imp 732 7
imp 733 7
all 734
imp 735 7
imp 736 7
all 737
imp 738 7
imp 458 739
all 740
imp 741 7
imp 701 742
imp 743 7
imp 744 7
imp 41 745
imp 746 7
imp 747 7
all 748
imp 749 7
imp 750 7
all 751
imp 752 7
= 249 441
imp 754 7
all 755
imp 756 7
+ 446 17
= 32 758
imp 759 7
all 760
imp 761 7
imp 762 7
imp 757 763
imp 764 7
imp 656 720
imp 766 7
imp 767 7
all 768
imp 769 7
imp 770 7
all 771
imp 772 7
imp 773 341
imp 774 7
imp 775 7
imp 85 776
imp 777 7
imp 778 7
all 779
imp 780 7
imp 781 7
all 782
imp 783 7
imp 458 784
all 785
imp 786 7
imp 765 787
imp 788 7
imp 789 7
imp 41 790
imp 791 7
imp 792 7
all 793
imp 794 7
imp 795 7
all 796
imp 797 7
+ 25 32
= 18 799
imp 798 800
imp 753 801
imp 689 802
imp 633 803
imp 437 804
imp 16 805
imp 10 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
all 814
all 815
all 816"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulSignedConvOddLinked.target = (.imp Peanlib.FaulSignedConvPairUOddFormal.fullTarget (.imp Peanlib.FaulSignedConvPairKOddFormal.fullTarget (.imp Peanlib.FaulSignedConvRowEqsOddFormal.fullTarget (.imp FaulSignedTransformAlgebraOddLinked.target fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulSignedConvPairUOddFormal.fullTarget (.imp Peanlib.FaulSignedConvPairKOddFormal.fullTarget (.imp Peanlib.FaulSignedConvRowEqsOddFormal.fullTarget (.imp FaulSignedTransformAlgebraOddLinked.target fullTarget)))) := terminalExact ▸ FaulSignedConvOddLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulSignedConvPairUOddFormal.fullTarget)
    Peanlib.FaulSignedConvPairUOddFormal.fullPA.2.1 h0 Peanlib.FaulSignedConvPairUOddFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulSignedConvPairKOddFormal.fullTarget)
    Peanlib.FaulSignedConvPairKOddFormal.fullPA.2.1 h1 Peanlib.FaulSignedConvPairKOddFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulSignedConvRowEqsOddFormal.fullTarget)
    Peanlib.FaulSignedConvRowEqsOddFormal.fullPA.2.1 h2 Peanlib.FaulSignedConvRowEqsOddFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := FaulSignedTransformAlgebraOddLinked.target)
    FaulSignedTransformAlgebraOddLinked.paProof.2.1 h3 FaulSignedTransformAlgebraOddLinked.paProof.2.2
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulSignedConvOddFormal
#print axioms Peanlib.FaulSignedConvOddFormal.fullTargetExact
#print axioms Peanlib.FaulSignedConvOddFormal.fullDerivation
#print axioms Peanlib.FaulSignedConvOddFormal.fullPA
#print axioms Peanlib.FaulSignedConvOddFormal.exportedNegative
