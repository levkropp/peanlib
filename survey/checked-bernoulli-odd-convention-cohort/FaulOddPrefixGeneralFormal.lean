import Replay
import FaulOddPrefixGeneralLinked
import FaulOddPrefixTwoFormal
import FaulUniformPeelLinked
import FaulOddEqualCellFormal
namespace Peanlib.FaulOddPrefixGeneralFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulOddPrefixGeneralLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
= 11 4
imp 12 6
all 13
imp 14 6
v n1
+ 16 2
= 17 4
imp 18 6
all 19
imp 20 6
v n3
+ 22 2
v n7
= 23 24
imp 25 6
all 26
imp 27 6
* 1 16
s 29
= 3 30
imp 31 6
all 32
imp 33 6
v n2
* 2 30
+ 36 0
= 35 37
imp 38 6
all 39
imp 40 6
imp 41 6
imp 34 42
imp 43 6
s 4
+ 45 2
v n5
s 47
* 48 16
s 49
= 46 50
imp 51 6
all 52
imp 53 6
* 2 50
+ 55 4
= 35 56
imp 57 6
all 58
imp 59 6
imp 60 6
imp 54 61
imp 62 6
s 16
+ 64 2
v n6
= 65 66
imp 67 6
all 68
imp 69 6
s 35
+ 71 2
s 22
* 73 4
s 74
= 72 75
imp 76 6
all 77
imp 78 6
* 2 75
+ 80 35
= 47 81
imp 82 6
all 83
imp 84 6
imp 85 6
imp 79 86
imp 87 6
v n21
* 48 89
s 90
= 72 91
imp 92 6
all 93
imp 94 6
v n22
* 2 91
+ 97 35
= 96 98
imp 99 6
all 100
imp 101 6
imp 102 6
imp 95 103
imp 104 6
v n10
s 106
+ 107 2
= 108 47
imp 109 6
all 110
imp 111 6
= 2 0
imp 112 113
+ 47 2
= 115 106
imp 116 6
all 117
imp 118 6
v n8
+ 120 22
v n13
= 121 122
= 11 30
imp 124 6
all 125
imp 126 6
+ 36 1
= 35 128
imp 129 6
all 130
imp 131 6
imp 132 6
imp 127 133
imp 134 6
v n18
= 72 136
imp 137 6
all 138
imp 139 6
* 71 22
s 141
= 65 142
imp 143 6
all 144
imp 145 6
* 2 142
+ 147 16
= 4 148
imp 149 6
all 150
imp 151 6
imp 152 6
imp 146 153
imp 154 6
* 71 16
s 156
+ 157 2
s 71
* 159 22
s 160
= 158 161
imp 162 6
all 163
imp 164 6
* 2 161
+ 166 156
= 4 167
imp 168 6
all 169
imp 170 6
imp 171 6
imp 165 172
imp 173 6
imp 155 174
imp 140 175
all 176
all 177
+ 48 2
v n16
s 180
* 181 16
s 182
= 179 183
imp 184 6
all 185
imp 186 6
* 2 183
+ 188 47
= 35 189
imp 190 6
all 191
imp 192 6
imp 193 6
imp 187 194
imp 195 6
imp 196 6
imp 178 197
imp 198 6
imp 199 6
imp 135 200
imp 201 6
imp 202 6
all 203
imp 204 6
imp 205 6
all 206
imp 207 6
= 72 122
imp 209 6
all 210
imp 211 6
imp 212 175
all 213
all 214
v n11
s 216
* 217 16
s 218
= 46 219
imp 220 6
all 221
imp 222 6
* 2 219
+ 224 4
= 35 225
imp 226 6
all 227
imp 228 6
imp 229 6
imp 223 230
imp 231 6
imp 232 6
imp 215 233
imp 234 6
imp 235 6
imp 135 236
imp 237 6
imp 238 6
all 239
imp 240 6
imp 241 6
all 242
imp 243 6
= 72 120
imp 245 6
all 246
imp 247 6
imp 248 175
all 249
all 250
+ 73 2
s 66
* 253 16
s 254
= 252 255
imp 256 6
all 257
imp 258 6
* 2 255
+ 260 22
= 35 261
imp 262 6
all 263
imp 264 6
imp 265 6
imp 259 266
imp 267 6
imp 268 6
imp 251 269
imp 270 6
imp 271 6
imp 135 272
imp 273 6
imp 274 6
all 275
imp 276 6
imp 277 6
all 278
imp 279 6
* 16 2
* 281 4
= 282 35
imp 283 6
imp 280 284
imp 285 6
imp 286 6
imp 244 287
imp 288 6
imp 289 6
imp 208 290
imp 291 6
imp 292 6
imp 123 293
imp 294 6
imp 295 6
all 296
imp 297 6
imp 298 6
all 299
imp 300 6
imp 301 6
all 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 119 307
imp 308 6
imp 114 309
imp 310 6
= 35 281
imp 312 6
imp 311 313
imp 314 6
imp 315 6
imp 105 316
imp 317 6
imp 318 6
all 319
imp 320 6
imp 321 6
all 322
imp 323 6
+ 35 16
s 325
+ 326 2
s 73
* 328 4
s 329
= 327 330
imp 331 6
all 332
imp 333 6
* 2 330
+ 335 325
= 47 336
imp 337 6
all 338
imp 339 6
imp 340 6
imp 334 341
imp 342 6
imp 343 6
imp 324 344
imp 345 6
imp 346 6
imp 88 347
imp 348 6
imp 349 6
all 350
imp 351 6
imp 352 6
all 353
imp 354 6
imp 70 355
all 356
imp 357 6
imp 63 358
imp 359 6
imp 360 6
imp 44 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 252 50
imp 370 6
all 371
imp 372 6
+ 55 22
= 35 374
imp 375 6
all 376
imp 377 6
imp 378 6
imp 373 379
imp 380 6
v n19
* 48 382
s 383
= 72 384
imp 385 6
all 386
imp 387 6
v n20
* 2 384
+ 390 35
= 389 391
imp 392 6
all 393
imp 394 6
imp 395 6
imp 388 396
imp 397 6
imp 398 316
imp 399 6
imp 400 6
all 401
imp 402 6
imp 403 6
all 404
imp 405 6
imp 406 344
imp 407 6
imp 408 6
imp 88 409
imp 410 6
imp 411 6
all 412
imp 413 6
imp 414 6
all 415
imp 416 6
imp 70 417
all 418
imp 419 6
imp 381 420
imp 421 6
imp 422 6
imp 44 423
imp 424 6
imp 425 6
all 426
imp 427 6
imp 428 6
all 429
imp 430 6
* 35 47
+ 2 432
= 16 433
imp 431 434
imp 369 435
imp 28 436
all 437
all 438
all 439
= 72 66
imp 441 6
all 442
imp 443 6
v n9
* 71 445
s 446
= 65 447
imp 448 6
all 449
imp 450 6
* 2 447
+ 452 16
= 106 453
imp 454 6
all 455
imp 456 6
imp 457 6
imp 451 458
imp 459 6
v n15
* 45 461
s 462
= 72 463
imp 464 6
all 465
imp 466 6
* 2 463
+ 468 35
= 180 469
imp 470 6
all 471
imp 472 6
imp 473 6
imp 467 474
imp 475 6
* 45 122
s 477
= 65 478
imp 479 6
all 480
imp 481 6
v n14
* 2 478
+ 484 16
= 483 485
imp 486 6
all 487
imp 488 6
imp 489 6
imp 482 490
imp 491 6
+ 2 2
= 4 493
imp 494 6
all 495
imp 496 6
= 35 16
imp 497 498
imp 497 6
= 35 2
imp 500 501
imp 502 6
imp 499 503
imp 504 6
imp 505 6
imp 492 506
imp 507 6
imp 508 6
imp 476 509
imp 510 6
imp 511 6
all 512
imp 513 6
imp 514 6
all 515
imp 516 6
imp 460 517
imp 444 518
all 519
all 520
* 71 24
s 522
= 65 523
imp 524 6
all 525
imp 526 6
* 2 523
+ 528 16
= 120 529
imp 530 6
all 531
imp 532 6
imp 533 6
imp 527 534
imp 535 6
= 72 478
imp 537 6
all 538
imp 539 6
+ 484 35
= 483 541
imp 542 6
all 543
imp 544 6
imp 545 6
imp 540 546
imp 547 6
= 65 463
imp 549 6
all 550
imp 551 6
+ 468 16
= 180 553
imp 554 6
all 555
imp 556 6
imp 557 6
imp 552 558
imp 559 6
imp 560 506
imp 561 6
imp 562 6
imp 548 563
imp 564 6
imp 565 6
all 566
imp 567 6
imp 568 6
all 569
imp 570 6
imp 536 571
imp 444 572
all 573
all 574
= 252 4
imp 576 6
all 577
imp 578 6
= 11 22
imp 580 6
all 581
imp 582 6
= 22 493
imp 584 6
all 585
imp 586 6
imp 587 6
* 73 483
s 589
= 72 590
imp 591 6
all 592
imp 593 6
* 2 590
+ 595 35
= 461 596
imp 597 6
all 598
imp 599 6
imp 600 6
imp 594 601
imp 602 6
v n12
* 73 604
s 605
= 65 606
imp 607 6
all 608
imp 609 6
* 2 606
+ 611 16
= 122 612
imp 613 6
all 614
imp 615 6
imp 616 6
imp 610 617
imp 618 6
= 16 2
imp 619 620
imp 603 621
imp 588 622
imp 583 623
imp 579 624
all 625
all 626
all 627
+ 10 16
+ 629 2
= 630 35
imp 631 6
all 632
imp 633 6
+ 253 2
+ 10 24
s 636
* 637 16
s 638
= 635 639
imp 640 6
all 641
imp 642 6
* 2 639
+ 644 66
= 35 645
imp 646 6
all 647
imp 648 6
imp 649 6
imp 643 650
imp 651 6
+ 10 120
= 65 653
imp 654 6
all 655
imp 656 6
v n23
* 48 658
s 659
= 72 660
imp 661 6
all 662
imp 663 6
v n24
* 2 660
+ 666 35
= 665 667
imp 668 6
all 669
imp 670 6
imp 671 6
imp 664 672
imp 673 6
s 483
+ 675 2
= 676 47
imp 677 6
all 678
imp 679 6
imp 680 113
= 115 483
imp 682 6
all 683
imp 684 6
v n17
= 121 686
= 72 96
imp 688 6
all 689
imp 690 6
imp 691 175
all 692
all 693
s 389
* 695 16
s 696
= 179 697
imp 698 6
all 699
imp 700 6
* 2 697
+ 702 47
= 35 703
imp 704 6
all 705
imp 706 6
imp 707 6
imp 701 708
imp 709 6
imp 710 6
imp 694 711
imp 712 6
imp 713 6
imp 135 714
imp 715 6
imp 716 6
all 717
imp 718 6
imp 719 6
all 720
imp 721 6
imp 722 290
imp 723 6
imp 724 6
imp 687 725
imp 726 6
imp 727 6
all 728
imp 729 6
imp 730 6
all 731
imp 732 6
imp 733 6
all 734
imp 735 6
imp 736 6
all 737
imp 738 6
imp 685 739
imp 740 6
imp 681 741
imp 742 6
imp 743 313
imp 744 6
imp 745 6
imp 674 746
imp 747 6
imp 748 6
all 749
imp 750 6
imp 751 6
all 752
imp 753 6
imp 754 344
imp 755 6
imp 756 6
imp 88 757
imp 758 6
imp 759 6
all 760
imp 761 6
imp 762 6
all 763
imp 764 6
imp 657 765
all 766
imp 767 6
imp 652 768
imp 769 6
imp 770 6
imp 44 771
imp 772 6
imp 773 6
all 774
imp 775 6
imp 776 6
all 777
imp 778 6
= 179 639
imp 780 6
all 781
imp 782 6
+ 644 47
= 35 784
imp 785 6
all 786
imp 787 6
imp 788 6
imp 783 789
imp 790 6
imp 105 746
imp 792 6
imp 793 6
all 794
imp 795 6
imp 796 6
all 797
imp 798 6
imp 799 344
imp 800 6
imp 801 6
imp 88 802
imp 803 6
imp 804 6
all 805
imp 806 6
imp 807 6
all 808
imp 809 6
imp 657 810
all 811
imp 812 6
imp 791 813
imp 814 6
imp 815 6
imp 44 816
imp 817 6
imp 818 6
all 819
imp 820 6
imp 821 6
all 822
imp 823 6
= 46 639
imp 825 6
all 826
imp 827 6
+ 644 4
= 35 829
imp 830 6
all 831
imp 832 6
imp 833 6
imp 828 834
imp 835 6
imp 398 746
imp 837 6
imp 838 6
all 839
imp 840 6
imp 841 6
all 842
imp 843 6
imp 844 344
imp 845 6
imp 846 6
imp 88 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 657 855
all 856
imp 857 6
imp 836 858
imp 859 6
imp 860 6
imp 44 861
imp 862 6
imp 863 6
all 864
imp 865 6
imp 866 6
all 867
imp 868 6
= 252 639
imp 870 6
all 871
imp 872 6
+ 644 22
= 35 874
imp 875 6
all 876
imp 877 6
imp 878 6
imp 873 879
imp 880 6
* 48 686
s 882
= 72 883
imp 884 6
all 885
imp 886 6
* 2 883
+ 888 35
= 136 889
imp 890 6
all 891
imp 892 6
imp 893 6
imp 887 894
imp 895 6
imp 896 746
imp 897 6
imp 898 6
all 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 344
imp 905 6
imp 906 6
imp 88 907
imp 908 6
imp 909 6
all 910
imp 911 6
imp 912 6
all 913
imp 914 6
imp 657 915
all 916
imp 917 6
imp 881 918
imp 919 6
imp 920 6
imp 44 921
imp 922 6
imp 923 6
all 924
imp 925 6
imp 926 6
all 927
imp 928 6
* 66 24
+ 325 930
= 23 931
imp 929 932
imp 869 933
imp 824 934
imp 779 935
all 936
all 937
all 938
all 939
imp 634 940
all 941
imp 628 942
imp 575 943
imp 521 944
imp 440 945
imp 21 946
imp 15 947
imp 9 948
all 949
all 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
all 958
all 959
all 960"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulOddPrefixGeneralLinked.target = (.imp Peanlib.FaulOddPrefixTwoFormal.fullTarget (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulOddEqualCellFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulOddPrefixTwoFormal.fullTarget (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulOddEqualCellFormal.fullTarget fullTarget))) := terminalExact ▸ FaulOddPrefixGeneralLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulOddPrefixTwoFormal.fullTarget)
    Peanlib.FaulOddPrefixTwoFormal.fullPA.2.1 h0 Peanlib.FaulOddPrefixTwoFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := FaulUniformPeelLinked.target)
    FaulUniformPeelLinked.paProof.2.1 h1 FaulUniformPeelLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulOddEqualCellFormal.fullTarget)
    Peanlib.FaulOddEqualCellFormal.fullPA.2.1 h2 Peanlib.FaulOddEqualCellFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulOddPrefixGeneralFormal
#print axioms Peanlib.FaulOddPrefixGeneralFormal.fullTargetExact
#print axioms Peanlib.FaulOddPrefixGeneralFormal.fullDerivation
#print axioms Peanlib.FaulOddPrefixGeneralFormal.fullPA
#print axioms Peanlib.FaulOddPrefixGeneralFormal.exportedNegative
