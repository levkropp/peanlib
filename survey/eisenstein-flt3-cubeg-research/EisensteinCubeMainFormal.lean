import Replay
import EisensteinNormLinked
import EisensteinGcdLinked
import EisensteinGcdFormal
import EisensteinCoprimeLinked
import EisensteinGcdAppsLinked
import EisensteinGcdAppsFormal
import EisensteinDomainLinked
import EisensteinCubeAlgebraLinked
import EisensteinCubeAlgebraFormal
import EisensteinCubeGraphLinked
import EisensteinCubeMainLinked

namespace Peanlib.EisensteinCubeMainFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def fullTarget : Form :=
  Peanlib.EisensteinCubeAlgebraFormal.implicationTail
    (Peanlib.EisensteinCubeAlgebraFormal.implicationTail
      (Peanlib.EisensteinCubeAlgebraFormal.implicationTail
        (Peanlib.EisensteinCubeAlgebraFormal.implicationTail
          (Peanlib.EisensteinCubeAlgebraFormal.implicationTail EisensteinCubeMainLinked.target))))
def expectedFullTarget : Form :=
  peanis_table% "v n7
v n19
* 0 1
v n6
v n18
* 3 4
+ 2 5
v n4
v n17
* 7 8
v n5
v n16
* 10 11
+ 9 12
+ 6 13
v n3
v n15
* 15 16
v n2
v n14
* 18 19
+ 17 20
v n0
v n13
* 22 23
v n1
v n12
* 25 26
+ 24 27
+ 21 28
+ 14 29
z
+ 30 31
* 3 1
* 0 4
+ 33 34
* 10 8
* 7 11
+ 36 37
+ 35 38
* 18 16
* 15 19
+ 40 41
* 25 23
* 22 26
+ 43 44
+ 42 45
+ 39 46
s 31
+ 47 48
= 32 49
* 0 8
* 3 11
+ 51 52
* 10 1
* 7 4
+ 54 55
+ 53 56
+ 57 13
* 15 23
* 18 26
+ 59 60
* 25 16
* 22 19
+ 62 63
+ 61 64
+ 65 28
+ 58 66
+ 67 31
* 3 8
* 0 11
+ 69 70
* 7 1
* 10 4
+ 72 73
+ 71 74
+ 75 38
* 18 23
* 15 26
+ 77 78
* 22 16
* 25 19
+ 80 81
+ 79 82
+ 83 45
+ 76 84
+ 85 31
= 68 86
bot
imp 87 88
imp 50 89
imp 90 88
imp 91 88
all 92
imp 93 88
imp 94 88
all 95
imp 96 88
imp 97 88
all 98
imp 99 88
imp 100 88
all 101
imp 102 88
imp 103 88
all 104
imp 105 88
imp 106 88
all 107
imp 108 88
imp 109 88
all 110
imp 111 88
imp 112 88
all 113
imp 114 88
v n11
* 116 116
v n10
* 118 118
+ 117 119
v n8
v n9
* 121 122
* 122 121
+ 123 124
+ 120 125
+ 126 18
* 118 116
* 116 118
+ 128 129
* 122 122
* 121 121
+ 131 132
+ 130 133
+ 134 15
= 127 135
* 116 122
* 118 121
+ 137 138
* 122 116
* 121 118
+ 140 141
+ 139 142
+ 143 125
+ 144 22
* 118 122
* 116 121
+ 146 147
* 121 116
* 122 118
+ 149 150
+ 148 151
+ 152 133
+ 153 25
= 145 154
imp 155 88
imp 136 156
imp 157 88
* 15 116
* 18 118
+ 159 160
* 22 122
* 25 121
+ 162 163
+ 161 164
+ 165 3
* 18 116
* 15 118
+ 167 168
* 25 122
* 22 121
+ 170 171
+ 169 172
+ 173 0
= 166 174
* 15 122
* 18 121
+ 176 177
* 25 116
* 22 118
+ 179 180
+ 178 181
+ 182 164
+ 183 7
* 18 122
* 15 121
+ 185 186
* 22 116
* 25 118
+ 188 189
+ 187 190
+ 191 172
+ 192 10
= 184 193
imp 194 88
imp 175 195
imp 196 88
imp 197 88
imp 158 198
imp 199 88
imp 200 88
all 201
imp 202 88
imp 203 88
all 204
imp 205 88
imp 206 88
all 207
imp 208 88
imp 209 88
all 210
imp 211 88
+ 14 165
+ 213 31
+ 39 173
+ 215 48
= 214 216
+ 58 183
+ 218 31
+ 76 192
+ 220 31
= 219 221
imp 222 88
imp 217 223
imp 224 88
imp 225 88
all 226
imp 227 88
imp 228 88
all 229
imp 230 88
imp 231 88
all 232
imp 233 88
imp 234 88
all 235
imp 236 88
imp 237 88
all 238
imp 239 88
imp 240 88
all 241
imp 242 88
imp 243 88
all 244
imp 245 88
imp 246 88
all 247
imp 248 88
imp 212 249
imp 115 250
all 251
all 252
all 253
all 254
all 255
all 256
all 257
all 258
all 259
all 260
all 261
all 262
* 0 116
* 3 118
+ 264 265
* 7 122
* 10 121
+ 267 268
+ 266 269
+ 270 29
+ 271 31
* 3 116
* 0 118
+ 273 274
* 10 122
* 7 121
+ 276 277
+ 275 278
+ 279 46
+ 280 48
= 272 281
* 0 122
* 3 121
+ 283 284
* 10 116
* 7 118
+ 286 287
+ 285 288
+ 289 269
+ 290 66
+ 291 31
* 3 122
* 0 121
+ 293 294
* 7 116
* 10 118
+ 296 297
+ 295 298
+ 299 278
+ 300 84
+ 301 31
= 292 302
imp 303 88
imp 282 304
imp 305 88
imp 306 88
all 307
imp 308 88
imp 309 88
all 310
imp 311 88
imp 312 88
all 313
imp 314 88
imp 315 88
all 316
imp 317 88
imp 318 88
all 319
imp 320 88
imp 321 88
all 322
imp 323 88
imp 324 88
all 325
imp 326 88
imp 327 88
all 328
imp 329 88
imp 158 330
imp 115 331
all 332
all 333
all 334
all 335
all 336
all 337
all 338
all 339
all 340
all 341
all 342
all 343
* 16 116
* 19 118
+ 345 346
* 26 122
* 23 121
+ 348 349
+ 347 350
+ 351 4
* 19 116
* 16 118
+ 353 354
* 23 122
* 26 121
+ 356 357
+ 355 358
+ 359 1
= 352 360
* 16 122
* 19 121
+ 362 363
* 23 116
* 26 118
+ 365 366
+ 364 367
+ 368 350
+ 369 11
* 19 122
* 16 121
+ 371 372
* 26 116
* 23 118
+ 374 375
+ 373 376
+ 377 358
+ 378 8
= 370 379
imp 380 88
imp 361 381
imp 382 88
* 16 16
* 19 19
+ 384 385
* 26 23
* 23 26
+ 387 388
+ 386 389
+ 390 3
* 19 16
* 16 19
+ 392 393
* 23 23
* 26 26
+ 395 396
+ 394 397
+ 398 0
= 391 399
* 16 23
* 19 26
+ 401 402
* 23 16
* 26 19
+ 404 405
+ 403 406
+ 407 389
+ 408 7
* 19 23
* 16 26
+ 410 411
* 26 16
* 23 19
+ 413 414
+ 412 415
+ 416 397
+ 417 10
= 409 418
imp 419 88
imp 400 420
imp 421 88
* 0 16
* 3 19
+ 423 424
* 7 23
* 10 26
+ 426 427
+ 425 428
+ 429 18
* 3 16
* 0 19
+ 431 432
* 10 23
* 7 26
+ 434 435
+ 433 436
+ 437 15
= 430 438
* 0 23
* 3 26
+ 440 441
* 10 16
* 7 19
+ 443 444
+ 442 445
+ 446 428
+ 447 22
* 3 23
* 0 26
+ 449 450
* 7 16
* 10 19
+ 452 453
+ 451 454
+ 455 436
+ 456 25
= 448 457
imp 458 88
imp 439 459
imp 460 88
* 0 15
* 3 18
+ 462 463
* 7 25
* 10 22
+ 465 466
+ 464 467
+ 468 31
* 3 15
* 0 18
+ 470 471
* 10 25
* 7 22
+ 473 474
+ 472 475
+ 476 48
= 469 477
* 0 25
* 3 22
+ 479 480
* 10 15
* 7 18
+ 482 483
+ 481 484
+ 485 467
+ 486 31
* 3 25
* 0 22
+ 488 489
* 7 15
* 10 18
+ 491 492
+ 490 493
+ 494 475
+ 495 31
= 487 496
imp 497 88
imp 478 498
imp 499 88
imp 500 88
all 501
imp 502 88
imp 503 88
all 504
imp 505 88
imp 506 88
all 507
imp 508 88
imp 509 88
all 510
imp 511 88
* 116 15
* 118 18
+ 513 514
* 121 25
* 122 22
+ 516 517
+ 515 518
+ 519 19
* 118 15
* 116 18
+ 521 522
* 122 25
* 121 22
+ 524 525
+ 523 526
+ 527 16
= 520 528
* 116 25
* 118 22
+ 530 531
* 122 15
* 121 18
+ 533 534
+ 532 535
+ 536 518
+ 537 26
* 118 25
* 116 22
+ 539 540
* 121 15
* 122 18
+ 542 543
+ 541 544
+ 545 526
+ 546 23
= 538 547
imp 548 88
imp 529 549
imp 550 88
imp 551 88
imp 512 552
imp 553 88
imp 554 88
all 555
imp 556 88
imp 557 88
all 558
imp 559 88
imp 560 88
all 561
imp 562 88
imp 563 88
all 564
imp 565 88
+ 390 18
+ 398 15
= 567 568
+ 408 22
+ 417 25
= 570 571
imp 572 88
imp 569 573
imp 574 88
+ 29 118
+ 46 116
= 576 577
+ 66 121
+ 84 122
= 579 580
imp 581 88
imp 578 582
imp 583 88
imp 584 88
imp 575 585
imp 586 88
imp 587 88
all 588
imp 589 88
imp 590 88
all 591
imp 592 88
imp 593 88
all 594
imp 595 88
imp 596 88
all 597
imp 598 88
v n30
+ 468 600
v n31
+ 476 602
= 601 603
v n28
+ 486 605
v n29
+ 495 607
= 606 608
imp 609 88
imp 604 610
imp 611 88
imp 612 88
imp 512 613
imp 614 88
imp 615 88
imp 599 616
imp 617 88
imp 618 88
all 619
imp 620 88
imp 621 88
all 622
imp 623 88
imp 624 88
all 625
imp 626 88
imp 627 88
all 628
imp 629 88
imp 630 88
all 631
imp 632 88
imp 633 88
all 634
imp 635 88
imp 636 88
all 637
imp 638 88
imp 639 88
all 640
imp 641 88
imp 642 88
all 643
imp 644 88
imp 645 88
all 646
imp 647 88
imp 648 88
all 649
imp 650 88
imp 651 88
all 652
imp 653 88
imp 566 654
imp 461 655
imp 422 656
imp 383 657
all 658
all 659
all 660
all 661
all 662
all 663
all 664
all 665
all 666
all 667
all 668
all 669
all 670
all 671
all 672
all 673
all 674
all 675
all 676
all 677
+ 16 31
+ 19 31
= 679 680
+ 23 31
+ 26 31
= 682 683
imp 684 88
imp 681 685
imp 686 88
imp 687 88
v n23
* 0 689
v n22
* 3 691
+ 690 692
v n21
* 7 694
v n20
* 10 696
+ 695 697
+ 693 698
* 15 1
* 18 4
+ 700 701
* 22 8
* 25 11
+ 703 704
+ 702 705
+ 699 706
+ 707 31
* 3 689
* 0 691
+ 709 710
* 10 694
* 7 696
+ 712 713
+ 711 714
* 18 1
* 15 4
+ 716 717
* 25 8
* 22 11
+ 719 720
+ 718 721
+ 715 722
+ 723 48
= 708 724
* 0 694
* 3 696
+ 726 727
* 10 689
* 7 691
+ 729 730
+ 728 731
+ 732 698
* 15 8
* 18 11
+ 734 735
* 25 1
* 22 4
+ 737 738
+ 736 739
+ 740 705
+ 733 741
+ 742 31
* 3 694
* 0 696
+ 744 745
* 7 689
* 10 691
+ 747 748
+ 746 749
+ 750 714
* 18 8
* 15 11
+ 752 753
* 22 1
* 25 4
+ 755 756
+ 754 757
+ 758 721
+ 751 759
+ 760 31
= 743 761
imp 762 88
imp 725 763
imp 764 88
imp 765 88
all 766
imp 767 88
imp 768 88
all 769
imp 770 88
imp 771 88
all 772
imp 773 88
imp 774 88
all 775
imp 776 88
imp 777 88
all 778
imp 779 88
imp 780 88
all 781
imp 782 88
imp 783 88
all 784
imp 785 88
imp 786 88
all 787
imp 788 88
+ 351 18
+ 359 15
= 790 791
+ 369 22
+ 378 25
= 793 794
imp 795 88
imp 792 796
imp 797 88
v n26
+ 468 799
v n27
+ 476 801
= 800 802
v n24
+ 486 804
v n25
+ 495 806
= 805 807
imp 808 88
imp 803 809
imp 810 88
imp 811 88
imp 512 812
imp 813 88
imp 814 88
imp 599 815
imp 816 88
imp 817 88
all 818
imp 819 88
imp 820 88
all 821
imp 822 88
imp 823 88
all 824
imp 825 88
imp 826 88
all 827
imp 828 88
imp 829 88
all 830
imp 831 88
imp 832 88
all 833
imp 834 88
imp 835 88
all 836
imp 837 88
imp 838 88
all 839
imp 840 88
imp 841 88
all 842
imp 843 88
imp 844 88
all 845
imp 846 88
imp 847 88
all 848
imp 849 88
imp 850 88
all 851
imp 852 88
imp 798 853
imp 212 854
imp 789 855
imp 688 856
all 857
all 858
all 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
all 872
imp 873 88
imp 678 874
imp 875 88
imp 876 88
imp 344 877
imp 878 88
imp 879 88
imp 263 880
imp 881 88"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinCubeMainLinked.target =
    .imp EisensteinCubeGraphLinked.target
      (.imp Peanlib.EisensteinCubeAlgebraFormal.fullTarget
        (.imp Peanlib.EisensteinGcdAppsFormal.fullTarget
          (.imp EisensteinCoprimeLinked.target (.imp EisensteinDomainLinked.target fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h : Derives .pa [] (.imp EisensteinCubeGraphLinked.target
      (.imp Peanlib.EisensteinCubeAlgebraFormal.fullTarget
        (.imp Peanlib.EisensteinGcdAppsFormal.fullTarget
          (.imp EisensteinCoprimeLinked.target (.imp EisensteinDomainLinked.target fullTarget))))) :=
    terminalExact ▸ EisensteinCubeMainLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := EisensteinCubeGraphLinked.target)
    EisensteinCubeGraphLinked.paProof.2.1 h EisensteinCubeGraphLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.EisensteinCubeAlgebraFormal.fullTarget)
    Peanlib.EisensteinCubeAlgebraFormal.fullPA.2.1 h1 Peanlib.EisensteinCubeAlgebraFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.EisensteinGcdAppsFormal.fullTarget)
    Peanlib.EisensteinGcdAppsFormal.fullPA.2.1 h2 Peanlib.EisensteinGcdAppsFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := EisensteinCoprimeLinked.target)
    EisensteinCoprimeLinked.paProof.2.1 h3 EisensteinCoprimeLinked.paProof.2.2
  exact Derives.app (m := .pa) (a := EisensteinDomainLinked.target)
    EisensteinDomainLinked.paProof.2.1 h4 EisensteinDomainLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinCubeMainFormal

#print axioms Peanlib.EisensteinCubeMainFormal.fullTargetExact
#print axioms Peanlib.EisensteinCubeMainFormal.fullDerivation
#print axioms Peanlib.EisensteinCubeMainFormal.fullPA
#print axioms Peanlib.EisensteinCubeMainFormal.exportedNegative
