import Replay
import FaulPmRowsDifferenceLinked
import FaulPmRowsDifferenceFoldLinked
import FaulPmRowDifferenceFormal
namespace Peanlib.FaulPmRowsDifferenceFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulPmRowsDifferenceLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n5
s 22
+ 23 2
v n7
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 4
+ 42 2
v n8
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n3
s 51
v n4
* 52 53
s 54
= 50 55
imp 56 8
all 57
imp 58 8
* 2 55
+ 60 12
= 22 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 59 66
imp 67 8
+ 25 2
v n14
= 69 70
imp 71 8
all 72
imp 73 8
v n6
+ 75 51
v n13
= 76 77
imp 74 78
+ 70 2
= 80 25
imp 81 8
all 82
imp 83 8
= 51 0
imp 84 85
imp 86 8
imp 79 87
imp 88 8
+ 52 2
v n15
* 26 91
s 92
= 90 93
imp 94 8
all 95
imp 96 8
v n16
* 2 93
+ 99 51
= 98 100
imp 101 8
all 102
imp 103 8
imp 104 8
imp 97 105
imp 106 8
s 70
+ 108 2
= 109 25
imp 110 8
all 111
imp 112 8
= 4 0
imp 113 114
v n10
+ 116 51
v n17
= 117 118
s 1
+ 120 2
= 121 6
imp 122 8
all 123
imp 124 8
+ 13 1
= 12 126
imp 127 8
all 128
imp 129 8
imp 130 8
imp 125 131
imp 132 8
v n22
= 50 134
imp 135 8
all 136
imp 137 8
* 49 51
s 139
= 43 140
imp 141 8
all 142
imp 143 8
* 2 140
+ 145 4
= 53 146
imp 147 8
all 148
imp 149 8
imp 150 8
imp 144 151
imp 152 8
* 49 4
s 154
+ 155 2
s 49
* 157 51
s 158
= 156 159
imp 160 8
all 161
imp 162 8
* 2 159
+ 164 154
= 53 165
imp 166 8
all 167
imp 168 8
imp 169 8
imp 163 170
imp 171 8
imp 153 172
imp 138 173
all 174
all 175
v n20
s 177
* 178 4
s 179
= 24 180
imp 181 8
all 182
imp 183 8
* 2 180
+ 185 22
= 12 186
imp 187 8
all 188
imp 189 8
imp 190 8
imp 184 191
imp 192 8
imp 193 8
imp 176 194
imp 195 8
imp 196 8
imp 133 197
imp 198 8
imp 199 8
all 200
imp 201 8
imp 202 8
all 203
imp 204 8
= 50 91
imp 206 8
all 207
imp 208 8
imp 209 173
all 210
all 211
s 53
+ 213 2
s 77
* 215 4
s 216
= 214 217
imp 218 8
all 219
imp 220 8
* 2 217
+ 222 53
= 12 223
imp 224 8
all 225
imp 226 8
imp 227 8
imp 221 228
imp 229 8
imp 230 8
imp 212 231
imp 232 8
imp 233 8
imp 133 234
imp 235 8
imp 236 8
all 237
imp 238 8
imp 239 8
all 240
imp 241 8
= 50 44
imp 243 8
all 244
imp 245 8
imp 246 173
all 247
all 248
s 75
* 250 4
s 251
= 90 252
imp 253 8
all 254
imp 255 8
* 2 252
+ 257 51
= 12 258
imp 259 8
all 260
imp 261 8
imp 262 8
imp 256 263
imp 264 8
imp 265 8
imp 249 266
imp 267 8
imp 268 8
imp 133 269
imp 270 8
imp 271 8
all 272
imp 273 8
imp 274 8
all 275
imp 276 8
* 4 2
* 278 22
= 279 12
imp 280 8
imp 277 281
imp 282 8
imp 283 8
imp 242 284
imp 285 8
imp 286 8
imp 205 287
imp 288 8
imp 289 8
imp 119 290
imp 291 8
imp 292 8
all 293
imp 294 8
imp 295 8
all 296
imp 297 8
imp 298 8
all 299
imp 300 8
imp 301 8
all 302
imp 303 8
imp 74 304
imp 305 8
imp 115 306
imp 307 8
* 4 118
s 309
+ 310 2
= 311 159
imp 312 8
all 313
imp 314 8
+ 164 309
= 53 316
imp 317 8
all 318
imp 319 8
imp 320 8
imp 315 321
imp 322 8
imp 153 323
imp 246 324
all 325
all 326
imp 327 266
imp 328 8
imp 329 8
imp 133 330
imp 331 8
imp 332 8
all 333
imp 334 8
imp 335 8
all 336
imp 337 8
* 12 4
* 339 2
= 53 340
imp 341 8
imp 338 342
imp 343 8
imp 344 8
imp 308 345
imp 346 8
imp 347 8
imp 107 348
imp 349 8
imp 350 8
imp 89 351
imp 352 8
imp 353 8
all 354
imp 355 8
imp 356 8
all 357
imp 358 8
imp 359 8
all 360
imp 361 8
imp 362 8
all 363
imp 364 8
+ 12 4
s 366
+ 367 2
s 52
* 369 53
s 370
= 368 371
imp 372 8
all 373
imp 374 8
* 2 371
+ 376 366
= 22 377
imp 378 8
all 379
imp 380 8
imp 381 8
imp 375 382
imp 383 8
imp 384 8
imp 365 385
imp 386 8
imp 387 8
imp 68 388
imp 389 8
imp 390 8
all 391
imp 392 8
imp 393 8
all 394
imp 395 8
imp 48 396
all 397
imp 398 8
imp 41 399
imp 400 8
imp 401 8
imp 21 402
imp 403 8
imp 404 8
all 405
imp 406 8
imp 407 8
all 408
imp 409 8
= 214 28
imp 411 8
all 412
imp 413 8
+ 33 53
= 12 415
imp 416 8
all 417
imp 418 8
imp 419 8
imp 414 420
imp 421 8
s 118
* 4 423
s 424
+ 425 2
= 426 159
imp 427 8
all 428
imp 429 8
+ 164 424
= 53 431
imp 432 8
all 433
imp 434 8
imp 435 8
imp 430 436
imp 437 8
imp 153 438
imp 246 439
all 440
all 441
imp 442 266
imp 443 8
imp 444 8
imp 133 445
imp 446 8
imp 447 8
all 448
imp 449 8
imp 450 8
all 451
imp 452 8
imp 453 342
imp 454 8
imp 455 8
imp 308 456
imp 457 8
imp 458 8
imp 107 459
imp 460 8
imp 461 8
imp 89 462
imp 463 8
imp 464 8
all 465
imp 466 8
imp 467 8
all 468
imp 469 8
imp 470 8
all 471
imp 472 8
imp 473 8
all 474
imp 475 8
imp 476 385
imp 477 8
imp 478 8
imp 68 479
imp 480 8
imp 481 8
all 482
imp 483 8
imp 484 8
all 485
imp 486 8
imp 48 487
all 488
imp 489 8
imp 422 490
imp 491 8
imp 492 8
imp 21 493
imp 494 8
imp 495 8
all 496
imp 497 8
imp 498 8
all 499
imp 500 8
= 90 28
imp 502 8
all 503
imp 504 8
+ 33 51
= 12 506
imp 507 8
all 508
imp 509 8
imp 510 8
imp 505 511
imp 512 8
v n12
s 514
* 515 4
s 516
= 90 517
imp 518 8
all 519
imp 520 8
* 2 517
+ 522 51
= 12 523
imp 524 8
all 525
imp 526 8
imp 527 8
imp 521 528
imp 529 8
= 43 77
imp 531 8
all 532
imp 533 8
+ 44 51
s 535
+ 536 2
= 537 91
imp 538 8
all 539
imp 540 8
+ 77 2
= 542 177
imp 543 8
all 544
imp 545 8
+ 514 53
v n19
= 547 548
imp 546 549
+ 177 2
= 551 77
imp 552 8
all 553
imp 554 8
= 53 0
imp 555 556
imp 557 8
imp 550 558
imp 559 8
+ 178 2
= 561 77
imp 562 8
all 563
imp 564 8
imp 565 85
+ 98 51
v n23
= 567 568
v n28
= 50 570
imp 571 8
all 572
imp 573 8
imp 574 173
all 575
all 576
v n26
s 578
* 579 4
s 580
= 24 581
imp 582 8
all 583
imp 584 8
* 2 581
+ 586 22
= 12 587
imp 588 8
all 589
imp 590 8
imp 591 8
imp 585 592
imp 593 8
imp 594 8
imp 577 595
imp 596 8
imp 597 8
imp 133 598
imp 599 8
imp 600 8
all 601
imp 602 8
imp 603 8
all 604
imp 605 8
v n21
= 50 607
imp 608 8
all 609
imp 610 8
imp 611 173
all 612
all 613
s 548
* 615 4
s 616
= 214 617
imp 618 8
all 619
imp 620 8
* 2 617
+ 622 53
= 12 623
imp 624 8
all 625
imp 626 8
imp 627 8
imp 621 628
imp 629 8
imp 630 8
imp 614 631
imp 632 8
imp 633 8
imp 133 634
imp 635 8
imp 636 8
all 637
imp 638 8
imp 639 8
all 640
imp 641 8
* 278 25
= 643 12
imp 644 8
imp 277 645
imp 646 8
imp 647 8
imp 642 648
imp 649 8
imp 650 8
imp 606 651
imp 652 8
imp 653 8
imp 569 654
imp 655 8
imp 656 8
all 657
imp 658 8
imp 659 8
all 660
imp 661 8
imp 662 8
all 663
imp 664 8
imp 665 8
all 666
imp 667 8
imp 546 668
imp 669 8
imp 566 670
imp 671 8
= 24 44
imp 673 8
all 674
imp 675 8
= 12 0
imp 676 677
+ 44 2
= 679 22
imp 680 8
all 681
imp 682 8
v n11
+ 684 51
= 685 44
= 50 77
imp 687 8
all 688
imp 689 8
imp 690 173
all 691
all 692
s 684
* 694 4
s 695
= 24 696
imp 697 8
all 698
imp 699 8
* 2 696
+ 701 22
= 12 702
imp 703 8
all 704
imp 705 8
imp 706 8
imp 700 707
imp 708 8
imp 709 8
imp 693 710
imp 711 8
imp 712 8
imp 133 713
imp 714 8
imp 715 8
all 716
imp 717 8
imp 718 8
all 719
imp 720 8
= 50 98
imp 722 8
all 723
imp 724 8
imp 725 173
all 726
all 727
* 108 4
s 729
= 214 730
imp 731 8
all 732
imp 733 8
* 2 730
+ 735 53
= 12 736
imp 737 8
all 738
imp 739 8
imp 740 8
imp 734 741
imp 742 8
imp 743 8
imp 728 744
imp 745 8
imp 746 8
imp 133 747
imp 748 8
imp 749 8
all 750
imp 751 8
imp 752 8
all 753
imp 754 8
* 278 75
= 756 12
imp 757 8
imp 277 758
imp 759 8
imp 760 8
imp 755 761
imp 762 8
imp 763 8
imp 721 764
imp 765 8
imp 766 8
imp 686 767
imp 768 8
imp 769 8
all 770
imp 771 8
imp 772 8
all 773
imp 774 8
imp 775 8
all 776
imp 777 8
imp 778 8
all 779
imp 780 8
imp 683 781
imp 782 8
imp 678 783
imp 784 8
= 50 514
imp 786 8
all 787
imp 788 8
* 4 568
s 790
+ 791 2
= 792 159
imp 793 8
all 794
imp 795 8
+ 164 790
= 53 797
imp 798 8
all 799
imp 800 8
imp 801 8
imp 796 802
imp 803 8
imp 153 804
imp 789 805
all 806
all 807
s 116
* 809 4
s 810
= 214 811
imp 812 8
all 813
imp 814 8
* 2 811
+ 816 53
= 12 817
imp 818 8
all 819
imp 820 8
imp 821 8
imp 815 822
imp 823 8
imp 824 8
imp 808 825
imp 826 8
imp 827 8
imp 133 828
imp 829 8
imp 830 8
all 831
imp 832 8
imp 833 8
all 834
imp 835 8
* 215 607
s 837
= 43 838
imp 839 8
all 840
imp 841 8
* 2 838
+ 843 4
= 134 844
imp 845 8
all 846
imp 847 8
imp 848 8
imp 842 849
imp 850 8
* 51 12
* 852 4
* 853 2
= 22 854
imp 855 8
imp 851 856
imp 857 8
imp 858 8
imp 836 859
imp 860 8
imp 861 8
imp 785 862
imp 863 8
imp 864 8
imp 672 865
imp 866 8
imp 867 8
imp 560 868
imp 869 8
imp 870 8
all 871
imp 872 8
imp 873 8
all 874
imp 875 8
imp 876 8
all 877
imp 878 8
imp 879 8
all 880
imp 881 8
imp 882 8
all 883
imp 884 8
imp 541 885
imp 541 8
= 2 0
imp 887 888
imp 889 8
imp 886 890
imp 891 8
imp 892 385
imp 893 8
imp 894 8
imp 68 895
imp 896 8
imp 897 8
all 898
imp 899 8
imp 900 8
all 901
imp 902 8
imp 534 903
all 904
imp 905 8
imp 530 906
imp 907 8
imp 908 8
imp 21 909
imp 910 8
imp 911 8
all 912
imp 913 8
imp 914 8
all 915
imp 916 8
imp 917 385
imp 918 8
imp 919 8
imp 68 920
imp 921 8
imp 922 8
all 923
imp 924 8
imp 925 8
all 926
imp 927 8
imp 48 928
all 929
imp 930 8
imp 513 931
imp 932 8
imp 933 8
imp 21 934
imp 935 8
imp 936 8
all 937
imp 938 8
imp 939 8
all 940
imp 941 8
+ 12 2
= 4 943
imp 942 944
imp 501 945
imp 410 946
all 947
all 948
all 949
all 950
all 951
all 952
all 953"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulPmRowsDifferenceLinked.target = (.imp FaulPmRowsDifferenceFoldLinked.target (.imp Peanlib.FaulPmRowDifferenceFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulPmRowsDifferenceFoldLinked.target (.imp Peanlib.FaulPmRowDifferenceFormal.fullTarget fullTarget)) := terminalExact ▸ FaulPmRowsDifferenceLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulPmRowsDifferenceFoldLinked.target)
    FaulPmRowsDifferenceFoldLinked.paProof.2.1 h0 FaulPmRowsDifferenceFoldLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulPmRowDifferenceFormal.fullTarget)
    Peanlib.FaulPmRowDifferenceFormal.fullPA.2.1 h1 Peanlib.FaulPmRowDifferenceFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulPmRowsDifferenceFormal
#print axioms Peanlib.FaulPmRowsDifferenceFormal.fullTargetExact
#print axioms Peanlib.FaulPmRowsDifferenceFormal.fullDerivation
#print axioms Peanlib.FaulPmRowsDifferenceFormal.fullPA
#print axioms Peanlib.FaulPmRowsDifferenceFormal.exportedNegative
