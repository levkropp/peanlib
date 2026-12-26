import Replay
import FaulSignedConvPairREvenLinked
import FaulTransformEvenRowsTotalLinked
import FaulTransformOddRowsTotalLinked
import FaulTransformRowcolEvenFormal
namespace Peanlib.FaulSignedConvPairREvenFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulSignedConvPairREvenLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n2
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
z
s 8
+ 9 1
v n1
* 9 11
s 12
= 10 13
imp 14 4
all 15
imp 16 4
* 1 13
+ 18 8
= 0 19
imp 20 4
all 21
imp 22 4
imp 23 4
imp 17 24
imp 25 4
v n3
s 27
+ 28 1
v n4
s 30
* 31 11
s 32
= 29 33
imp 34 4
all 35
imp 36 4
* 1 33
+ 38 27
= 0 39
imp 40 4
all 41
imp 42 4
imp 43 4
imp 37 44
imp 45 4
s 11
+ 47 1
v n5
= 48 49
imp 50 4
all 51
imp 52 4
s 0
+ 54 1
* 28 30
s 56
= 55 57
imp 58 4
all 59
imp 60 4
* 1 57
+ 62 0
= 49 63
imp 64 4
all 65
imp 66 4
imp 67 4
imp 61 68
imp 69 4
s 49
v n10
* 71 72
s 73
= 55 74
imp 75 4
all 76
imp 77 4
v n11
* 1 74
+ 80 0
= 79 81
imp 82 4
all 83
imp 84 4
imp 85 4
imp 78 86
imp 87 4
v n9
s 89
+ 90 1
= 91 49
imp 92 4
all 93
imp 94 4
= 1 8
imp 95 96
+ 49 1
= 98 89
imp 99 4
all 100
imp 101 4
v n8
+ 103 27
v n12
= 104 105
s 9
+ 107 1
= 108 13
imp 109 4
all 110
imp 111 4
+ 18 9
= 0 113
imp 114 4
all 115
imp 116 4
imp 117 4
imp 112 118
imp 119 4
v n17
= 55 121
imp 122 4
all 123
imp 124 4
* 54 27
s 126
= 48 127
imp 128 4
all 129
imp 130 4
* 1 127
+ 132 11
= 30 133
imp 134 4
all 135
imp 136 4
imp 137 4
imp 131 138
imp 139 4
* 54 11
s 141
+ 142 1
s 54
* 144 27
s 145
= 143 146
imp 147 4
all 148
imp 149 4
* 1 146
+ 151 141
= 30 152
imp 153 4
all 154
imp 155 4
imp 156 4
imp 150 157
imp 158 4
imp 140 159
imp 125 160
all 161
all 162
+ 71 1
v n15
s 165
* 166 11
s 167
= 164 168
imp 169 4
all 170
imp 171 4
* 1 168
+ 173 49
= 0 174
imp 175 4
all 176
imp 177 4
imp 178 4
imp 172 179
imp 180 4
imp 181 4
imp 163 182
imp 183 4
imp 184 4
imp 120 185
imp 186 4
imp 187 4
all 188
imp 189 4
imp 190 4
all 191
imp 192 4
v n13
= 55 194
imp 195 4
all 196
imp 197 4
imp 198 160
all 199
all 200
+ 31 1
s 79
* 203 11
s 204
= 202 205
imp 206 4
all 207
imp 208 4
* 1 205
+ 210 30
= 0 211
imp 212 4
all 213
imp 214 4
imp 215 4
imp 209 216
imp 217 4
imp 218 4
imp 201 219
imp 220 4
imp 221 4
imp 120 222
imp 223 4
imp 224 4
all 225
imp 226 4
imp 227 4
all 228
imp 229 4
= 55 103
imp 231 4
all 232
imp 233 4
imp 234 160
all 235
all 236
v n6
s 238
* 239 11
s 240
= 29 241
imp 242 4
all 243
imp 244 4
* 1 241
+ 246 27
= 0 247
imp 248 4
all 249
imp 250 4
imp 251 4
imp 245 252
imp 253 4
imp 254 4
imp 237 255
imp 256 4
imp 257 4
imp 120 258
imp 259 4
imp 260 4
all 261
imp 262 4
imp 263 4
all 264
imp 265 4
* 11 1
* 267 30
= 268 0
imp 269 4
imp 266 270
imp 271 4
imp 272 4
imp 230 273
imp 274 4
imp 275 4
imp 193 276
imp 277 4
imp 278 4
imp 106 279
imp 280 4
imp 281 4
all 282
imp 283 4
imp 284 4
all 285
imp 286 4
imp 287 4
all 288
imp 289 4
imp 290 4
all 291
imp 292 4
imp 102 293
imp 294 4
imp 97 295
imp 296 4
= 0 267
imp 298 4
imp 297 299
imp 300 4
imp 301 4
imp 88 302
imp 303 4
imp 304 4
all 305
imp 306 4
imp 307 4
all 308
imp 309 4
+ 0 11
s 311
+ 312 1
s 28
* 314 30
s 315
= 313 316
imp 317 4
all 318
imp 319 4
* 1 316
+ 321 311
= 49 322
imp 323 4
all 324
imp 325 4
imp 326 4
imp 320 327
imp 328 4
imp 329 4
imp 310 330
imp 331 4
imp 332 4
imp 70 333
imp 334 4
imp 335 4
all 336
imp 337 4
imp 338 4
all 339
imp 340 4
imp 53 341
all 342
imp 343 4
imp 46 344
imp 345 4
imp 346 4
imp 26 347
imp 348 4
imp 349 4
all 350
imp 351 4
imp 352 4
all 353
imp 354 4
= 202 241
imp 356 4
all 357
imp 358 4
+ 246 30
= 0 360
imp 361 4
all 362
imp 363 4
imp 364 4
imp 359 365
imp 366 4
v n7
= 48 368
imp 369 4
all 370
imp 371 4
= 29 205
imp 373 4
all 374
imp 375 4
+ 210 27
= 0 377
imp 378 4
all 379
imp 380 4
imp 381 4
imp 376 382
imp 383 4
= 48 105
imp 385 4
all 386
imp 387 4
v n19
s 389
+ 390 1
= 391 194
imp 392 4
all 393
imp 394 4
imp 395 96
+ 194 1
= 397 389
imp 398 4
all 399
imp 400 4
v n16
+ 402 27
v n22
= 403 404
v n27
= 55 406
imp 407 4
all 408
imp 409 4
imp 410 160
all 411
all 412
v n25
s 414
* 415 11
s 416
= 164 417
imp 418 4
all 419
imp 420 4
* 1 417
+ 422 49
= 0 423
imp 424 4
all 425
imp 426 4
imp 427 4
imp 421 428
imp 429 4
imp 430 4
imp 413 431
imp 432 4
imp 433 4
imp 120 434
imp 435 4
imp 436 4
all 437
imp 438 4
imp 439 4
all 440
imp 441 4
v n21
= 55 443
imp 444 4
all 445
imp 446 4
imp 447 160
all 448
all 449
* 390 11
s 451
= 202 452
imp 453 4
all 454
imp 455 4
* 1 452
+ 457 30
= 0 458
imp 459 4
all 460
imp 461 4
imp 462 4
imp 456 463
imp 464 4
imp 465 4
imp 450 466
imp 467 4
imp 468 4
imp 120 469
imp 470 4
imp 471 4
all 472
imp 473 4
imp 474 4
all 475
imp 476 4
imp 477 273
imp 478 4
imp 479 4
imp 442 480
imp 481 4
imp 482 4
imp 405 483
imp 484 4
imp 485 4
all 486
imp 487 4
imp 488 4
all 489
imp 490 4
imp 491 4
all 492
imp 493 4
imp 494 4
all 495
imp 496 4
imp 401 497
imp 498 4
imp 396 499
imp 500 4
= 194 2
imp 502 4
all 503
imp 504 4
= 0 1
imp 505 506
imp 505 4
= 0 8
imp 508 509
imp 510 4
imp 507 511
imp 512 4
imp 513 4
imp 501 514
imp 515 4
imp 516 4
all 517
imp 518 4
s 105
+ 520 1
= 521 368
imp 522 4
all 523
imp 524 4
imp 525 96
+ 368 1
= 527 105
imp 528 4
all 529
imp 530 4
+ 72 27
= 532 165
v n20
= 55 534
imp 535 4
all 536
imp 537 4
imp 538 160
all 539
all 540
v n18
s 542
* 543 11
s 544
= 164 545
imp 546 4
all 547
imp 548 4
* 1 545
+ 550 49
= 0 551
imp 552 4
all 553
imp 554 4
imp 555 4
imp 549 556
imp 557 4
imp 558 4
imp 541 559
imp 560 4
imp 561 4
imp 120 562
imp 563 4
imp 564 4
all 565
imp 566 4
imp 567 4
all 568
imp 569 4
= 55 165
imp 571 4
all 572
imp 573 4
imp 574 160
all 575
all 576
s 194
* 578 11
s 579
= 202 580
imp 581 4
all 582
imp 583 4
* 1 580
+ 585 30
= 0 586
imp 587 4
all 588
imp 589 4
imp 590 4
imp 584 591
imp 592 4
imp 593 4
imp 577 594
imp 595 4
imp 596 4
imp 120 597
imp 598 4
imp 599 4
all 600
imp 601 4
imp 602 4
all 603
imp 604 4
imp 605 273
imp 606 4
imp 607 4
imp 570 608
imp 609 4
imp 610 4
imp 533 611
imp 612 4
imp 613 4
all 614
imp 615 4
imp 616 4
all 617
imp 618 4
imp 619 4
all 620
imp 621 4
imp 622 4
all 623
imp 624 4
imp 531 625
imp 626 4
imp 526 627
imp 628 4
= 27 267
imp 630 4
imp 629 631
imp 632 4
imp 633 4
imp 519 634
imp 635 4
imp 636 4
all 637
imp 638 4
imp 639 4
all 640
imp 641 4
* 71 121
s 643
= 48 644
imp 645 4
all 646
imp 647 4
* 1 644
+ 649 11
= 542 650
imp 651 4
all 652
imp 653 4
imp 654 4
imp 648 655
imp 656 4
imp 657 299
imp 658 4
imp 659 4
imp 642 660
imp 661 4
imp 662 4
all 663
imp 664 4
imp 665 4
all 666
imp 667 4
imp 668 330
imp 669 4
imp 670 4
imp 70 671
imp 672 4
imp 673 4
all 674
imp 675 4
imp 676 4
all 677
imp 678 4
imp 388 679
all 680
imp 681 4
imp 384 682
imp 683 4
imp 684 4
imp 26 685
imp 686 4
imp 687 4
all 688
imp 689 4
imp 690 4
all 691
imp 692 4
imp 693 330
imp 694 4
imp 695 4
imp 70 696
imp 697 4
imp 698 4
all 699
imp 700 4
imp 701 4
all 702
imp 703 4
imp 372 704
all 705
imp 706 4
imp 367 707
imp 708 4
imp 709 4
imp 26 710
imp 711 4
imp 712 4
all 713
imp 714 4
imp 715 4
all 716
imp 717 4
imp 508 506
imp 505 509
imp 720 4
imp 719 721
imp 722 4
imp 723 4
imp 501 724
imp 725 4
imp 726 4
all 727
imp 728 4
imp 729 634
imp 730 4
imp 731 4
all 732
imp 733 4
imp 734 4
all 735
imp 736 4
imp 737 660
imp 738 4
imp 739 4
all 740
imp 741 4
imp 742 4
all 743
imp 744 4
imp 745 330
imp 746 4
imp 747 4
imp 70 748
imp 749 4
imp 750 4
all 751
imp 752 4
imp 753 4
all 754
imp 755 4
imp 388 756
all 757
imp 758 4
imp 384 759
imp 760 4
imp 761 4
imp 26 762
imp 763 4
imp 764 4
all 765
imp 766 4
imp 767 4
all 768
imp 769 4
imp 770 330
imp 771 4
imp 772 4
imp 70 773
imp 774 4
imp 775 4
all 776
imp 777 4
imp 778 4
all 779
imp 780 4
imp 372 781
all 782
imp 783 4
imp 254 784
imp 785 4
imp 786 4
imp 26 787
imp 788 4
imp 789 4
all 790
imp 791 4
imp 792 4
all 793
imp 794 4
+ 11 0
= 796 1
imp 797 4
imp 795 798
imp 799 4
imp 800 4
imp 718 801
imp 802 4
imp 803 4
all 804
imp 805 4
imp 806 4
all 807
imp 808 4
imp 355 809
imp 7 810
all 811
all 812
all 813
all 814"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulSignedConvPairREvenLinked.target = (.imp FaulTransformEvenRowsTotalLinked.target (.imp FaulTransformOddRowsTotalLinked.target (.imp Peanlib.FaulTransformRowcolEvenFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulTransformEvenRowsTotalLinked.target (.imp FaulTransformOddRowsTotalLinked.target (.imp Peanlib.FaulTransformRowcolEvenFormal.fullTarget fullTarget))) := terminalExact ▸ FaulSignedConvPairREvenLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulTransformEvenRowsTotalLinked.target)
    FaulTransformEvenRowsTotalLinked.paProof.2.1 h0 FaulTransformEvenRowsTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulTransformOddRowsTotalLinked.target)
    FaulTransformOddRowsTotalLinked.paProof.2.1 h1 FaulTransformOddRowsTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulTransformRowcolEvenFormal.fullTarget)
    Peanlib.FaulTransformRowcolEvenFormal.fullPA.2.1 h2 Peanlib.FaulTransformRowcolEvenFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulSignedConvPairREvenFormal
#print axioms Peanlib.FaulSignedConvPairREvenFormal.fullTargetExact
#print axioms Peanlib.FaulSignedConvPairREvenFormal.fullDerivation
#print axioms Peanlib.FaulSignedConvPairREvenFormal.fullPA
#print axioms Peanlib.FaulSignedConvPairREvenFormal.exportedNegative
