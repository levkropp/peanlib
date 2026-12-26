import Replay
import FaulPositiveColDifferenceLinked
import FaulUniformTotalLinked
import FaulPmColTotalLinked
import FaulPmColTailLinked
import FaulPmColValueLinked
namespace Peanlib.FaulPositiveColDifferenceFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulPositiveColDifferenceLinked.target))))
def expectedFullTarget : Form :=
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n7
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n3
+ 11 2
v n10
s 13
= 12 14
imp 15 7
all 16
imp 17 7
z
s 19
+ 20 2
v n1
* 20 22
s 23
= 21 24
imp 25 7
all 26
imp 27 7
v n2
* 2 24
+ 30 19
= 29 31
imp 32 7
all 33
imp 34 7
imp 35 7
imp 28 36
imp 37 7
v n4
s 39
+ 40 2
* 1 22
s 42
= 41 43
imp 44 7
all 45
imp 46 7
* 2 43
+ 48 39
= 29 49
imp 50 7
all 51
imp 52 7
imp 53 7
imp 47 54
imp 55 7
s 22
+ 57 2
v n6
= 58 59
imp 60 7
all 61
imp 62 7
s 29
+ 64 2
s 11
* 66 39
s 67
= 65 68
imp 69 7
all 70
imp 71 7
* 2 68
+ 73 29
= 0 74
imp 75 7
all 76
imp 77 7
imp 78 7
imp 72 79
imp 80 7
v n20
* 1 82
s 83
= 65 84
imp 85 7
all 86
imp 87 7
v n21
* 2 84
+ 90 29
= 89 91
imp 92 7
all 93
imp 94 7
imp 95 7
imp 88 96
imp 97 7
+ 14 2
= 99 0
imp 100 7
all 101
imp 102 7
= 2 19
imp 103 104
+ 0 2
= 106 13
imp 107 7
all 108
imp 109 7
v n8
+ 111 11
v n13
= 112 113
s 20
+ 115 2
= 116 24
imp 117 7
all 118
imp 119 7
+ 30 20
= 29 121
imp 122 7
all 123
imp 124 7
imp 125 7
imp 120 126
imp 127 7
v n18
= 65 129
imp 130 7
all 131
imp 132 7
* 64 11
s 134
= 58 135
imp 136 7
all 137
imp 138 7
* 2 135
+ 140 22
= 39 141
imp 142 7
all 143
imp 144 7
imp 145 7
imp 139 146
imp 147 7
* 64 22
s 149
+ 150 2
s 64
* 152 11
s 153
= 151 154
imp 155 7
all 156
imp 157 7
* 2 154
+ 159 149
= 39 160
imp 161 7
all 162
imp 163 7
imp 164 7
imp 158 165
imp 166 7
imp 148 167
imp 133 168
all 169
all 170
v n16
s 172
* 173 22
s 174
= 3 175
imp 176 7
all 177
imp 178 7
* 2 175
+ 180 0
= 29 181
imp 182 7
all 183
imp 184 7
imp 185 7
imp 179 186
imp 187 7
imp 188 7
imp 171 189
imp 190 7
imp 191 7
imp 128 192
imp 193 7
imp 194 7
all 195
imp 196 7
imp 197 7
all 198
imp 199 7
= 65 113
imp 201 7
all 202
imp 203 7
imp 204 168
all 205
all 206
v n11
s 208
* 209 22
s 210
= 41 211
imp 212 7
all 213
imp 214 7
* 2 211
+ 216 39
= 29 217
imp 218 7
all 219
imp 220 7
imp 221 7
imp 215 222
imp 223 7
imp 224 7
imp 207 225
imp 226 7
imp 227 7
imp 128 228
imp 229 7
imp 230 7
all 231
imp 232 7
imp 233 7
all 234
imp 235 7
= 65 111
imp 237 7
all 238
imp 239 7
imp 240 168
all 241
all 242
+ 66 2
s 59
* 245 22
s 246
= 244 247
imp 248 7
all 249
imp 250 7
* 2 247
+ 252 11
= 29 253
imp 254 7
all 255
imp 256 7
imp 257 7
imp 251 258
imp 259 7
imp 260 7
imp 243 261
imp 262 7
imp 263 7
imp 128 264
imp 265 7
imp 266 7
all 267
imp 268 7
imp 269 7
all 270
imp 271 7
* 22 2
* 273 39
= 274 29
imp 275 7
imp 272 276
imp 277 7
imp 278 7
imp 236 279
imp 280 7
imp 281 7
imp 200 282
imp 283 7
imp 284 7
imp 114 285
imp 286 7
imp 287 7
all 288
imp 289 7
imp 290 7
all 291
imp 292 7
imp 293 7
all 294
imp 295 7
imp 296 7
all 297
imp 298 7
imp 110 299
imp 300 7
imp 105 301
imp 302 7
= 29 273
imp 304 7
imp 303 305
imp 306 7
imp 307 7
imp 98 308
imp 309 7
imp 310 7
all 311
imp 312 7
imp 313 7
all 314
imp 315 7
+ 29 22
s 317
+ 318 2
s 66
* 320 39
s 321
= 319 322
imp 323 7
all 324
imp 325 7
* 2 322
+ 327 317
= 0 328
imp 329 7
all 330
imp 331 7
imp 332 7
imp 326 333
imp 334 7
imp 335 7
imp 316 336
imp 337 7
imp 338 7
imp 81 339
imp 340 7
imp 341 7
all 342
imp 343 7
imp 344 7
all 345
imp 346 7
imp 63 347
all 348
imp 349 7
imp 56 350
imp 351 7
imp 352 7
imp 38 353
imp 354 7
imp 355 7
all 356
imp 357 7
imp 358 7
all 359
imp 360 7
= 244 43
imp 362 7
all 363
imp 364 7
+ 48 11
= 29 366
imp 367 7
all 368
imp 369 7
imp 370 7
imp 365 371
imp 372 7
* 1 129
s 374
= 65 375
imp 376 7
all 377
imp 378 7
v n19
* 2 375
+ 381 29
= 380 382
imp 383 7
all 384
imp 385 7
imp 386 7
imp 379 387
imp 388 7
imp 389 308
imp 390 7
imp 391 7
all 392
imp 393 7
imp 394 7
all 395
imp 396 7
imp 397 336
imp 398 7
imp 399 7
imp 81 400
imp 401 7
imp 402 7
all 403
imp 404 7
imp 405 7
all 406
imp 407 7
imp 63 408
all 409
imp 410 7
imp 373 411
imp 412 7
imp 413 7
imp 38 414
imp 415 7
imp 416 7
all 417
imp 418 7
imp 419 7
all 420
imp 421 7
* 29 59
+ 2 423
= 22 424
imp 422 425
imp 361 426
imp 18 427
all 428
all 429
all 430
v n9
s 432
+ 433 2
= 434 4
imp 435 7
all 436
imp 437 7
= 22 19
imp 438 439
+ 4 2
= 441 432
imp 442 7
all 443
imp 444 7
+ 13 11
v n12
= 446 447
v n17
= 65 449
imp 450 7
all 451
imp 452 7
imp 453 168
all 454
all 455
v n15
s 457
* 458 22
s 459
= 3 460
imp 461 7
all 462
imp 463 7
* 2 460
+ 465 0
= 29 466
imp 467 7
all 468
imp 469 7
imp 470 7
imp 464 471
imp 472 7
imp 473 7
imp 456 474
imp 475 7
imp 476 7
imp 128 477
imp 478 7
imp 479 7
all 480
imp 481 7
imp 482 7
all 483
imp 484 7
= 65 457
imp 486 7
all 487
imp 488 7
imp 489 168
all 490
all 491
s 113
* 493 22
s 494
= 41 495
imp 496 7
all 497
imp 498 7
* 2 495
+ 500 39
= 29 501
imp 502 7
all 503
imp 504 7
imp 505 7
imp 499 506
imp 507 7
imp 508 7
imp 492 509
imp 510 7
imp 511 7
imp 128 512
imp 513 7
imp 514 7
all 515
imp 516 7
imp 517 7
all 518
imp 519 7
* 273 0
= 521 29
imp 522 7
imp 272 523
imp 524 7
imp 525 7
imp 520 526
imp 527 7
imp 528 7
imp 485 529
imp 530 7
imp 531 7
imp 448 532
imp 533 7
imp 534 7
all 535
imp 536 7
imp 537 7
all 538
imp 539 7
imp 540 7
all 541
imp 542 7
imp 543 7
all 544
imp 545 7
imp 445 546
imp 547 7
imp 440 548
imp 549 7
= 65 208
imp 551 7
all 552
imp 553 7
* 22 447
s 555
+ 556 2
= 557 154
imp 558 7
all 559
imp 560 7
+ 159 555
= 39 562
imp 563 7
all 564
imp 565 7
imp 566 7
imp 561 567
imp 568 7
imp 148 569
imp 554 570
all 571
all 572
* 433 22
s 574
= 244 575
imp 576 7
all 577
imp 578 7
* 2 575
+ 580 11
= 29 581
imp 582 7
all 583
imp 584 7
imp 585 7
imp 579 586
imp 587 7
imp 588 7
imp 573 589
imp 590 7
imp 591 7
imp 128 592
imp 593 7
imp 594 7
all 595
imp 596 7
imp 597 7
all 598
imp 599 7
imp 600 305
imp 601 7
imp 602 7
imp 550 603
imp 604 7
imp 605 7
all 606
imp 607 7
imp 608 7
all 609
imp 610 7
s 433
* 612 22
s 613
= 3 614
imp 615 7
all 616
imp 617 7
* 2 614
+ 619 0
= 29 620
imp 621 7
all 622
imp 623 7
imp 624 7
imp 618 625
imp 626 7
= 58 14
imp 628 7
all 629
imp 630 7
+ 11 13
s 632
+ 633 2
s 447
= 634 635
imp 636 7
all 637
imp 638 7
+ 111 2
s 449
= 640 641
imp 642 7
all 643
imp 644 7
+ 4 39
= 646 173
imp 645 647
+ 641 2
= 649 111
imp 650 7
all 651
imp 652 7
= 39 19
imp 653 654
imp 655 7
imp 648 656
imp 657 7
s 641
+ 659 2
= 660 111
imp 661 7
all 662
imp 663 7
= 11 19
imp 664 665
+ 208 11
s 82
= 667 668
v n25
s 670
= 65 671
imp 672 7
all 673
imp 674 7
imp 675 168
all 676
all 677
v n23
s 679
s 680
* 681 22
s 682
= 3 683
imp 684 7
all 685
imp 686 7
* 2 683
+ 688 0
= 29 689
imp 690 7
all 691
imp 692 7
imp 693 7
imp 687 694
imp 695 7
imp 696 7
imp 678 697
imp 698 7
imp 699 7
imp 128 700
imp 701 7
imp 702 7
all 703
imp 704 7
imp 705 7
all 706
imp 707 7
= 65 172
imp 709 7
all 710
imp 711 7
imp 712 168
all 713
all 714
v n14
s 716
* 717 22
s 718
= 41 719
imp 720 7
all 721
imp 722 7
* 2 719
+ 724 39
= 29 725
imp 726 7
all 727
imp 728 7
imp 729 7
imp 723 730
imp 731 7
imp 732 7
imp 715 733
imp 734 7
imp 735 7
imp 128 736
imp 737 7
imp 738 7
all 739
imp 740 7
imp 741 7
all 742
imp 743 7
* 273 4
= 745 29
imp 746 7
imp 272 747
imp 748 7
imp 749 7
imp 744 750
imp 751 7
imp 752 7
imp 708 753
imp 754 7
imp 755 7
imp 669 756
imp 757 7
imp 758 7
all 759
imp 760 7
imp 761 7
all 762
imp 763 7
imp 764 7
all 765
imp 766 7
imp 767 7
all 768
imp 769 7
imp 645 770
imp 771 7
imp 666 772
imp 773 7
= 3 457
imp 775 7
all 776
imp 777 7
= 29 19
imp 778 779
+ 457 2
= 781 0
imp 782 7
all 783
imp 784 7
+ 129 11
= 786 111
= 3 211
imp 788 7
all 789
imp 790 7
+ 216 0
= 29 792
imp 793 7
all 794
imp 795 7
imp 796 7
imp 791 797
imp 798 7
imp 799 7
imp 207 800
imp 801 7
imp 802 7
imp 128 803
imp 804 7
imp 805 7
all 806
imp 807 7
imp 808 7
all 809
imp 810 7
= 65 679
imp 812 7
all 813
imp 814 7
imp 815 168
all 816
all 817
s 89
* 819 22
s 820
= 41 821
imp 822 7
all 823
imp 824 7
* 2 821
+ 826 39
= 29 827
imp 828 7
all 829
imp 830 7
imp 831 7
imp 825 832
imp 833 7
imp 834 7
imp 818 835
imp 836 7
imp 837 7
imp 128 838
imp 839 7
imp 840 7
all 841
imp 842 7
imp 843 7
all 844
imp 845 7
* 273 59
= 847 29
imp 848 7
imp 272 849
imp 850 7
imp 851 7
imp 846 852
imp 853 7
imp 854 7
imp 811 855
imp 856 7
imp 857 7
imp 787 858
imp 859 7
imp 860 7
all 861
imp 862 7
imp 863 7
all 864
imp 865 7
imp 866 7
all 867
imp 868 7
imp 869 7
all 870
imp 871 7
imp 785 872
imp 873 7
imp 780 874
imp 875 7
= 65 380
imp 877 7
all 878
imp 879 7
* 22 82
s 881
+ 882 2
= 883 154
imp 884 7
all 885
imp 886 7
+ 159 881
= 39 888
imp 889 7
all 890
imp 891 7
imp 892 7
imp 887 893
imp 894 7
imp 148 895
imp 880 896
all 897
all 898
* 641 22
s 900
= 41 901
imp 902 7
all 903
imp 904 7
* 2 901
+ 906 39
= 29 907
imp 908 7
all 909
imp 910 7
imp 911 7
imp 905 912
imp 913 7
imp 914 7
imp 899 915
imp 916 7
imp 917 7
imp 128 918
imp 919 7
imp 920 7
all 921
imp 922 7
imp 923 7
all 924
imp 925 7
s 111
* 927 82
s 928
= 58 929
imp 930 7
all 931
imp 932 7
* 2 929
+ 934 22
= 89 935
imp 936 7
all 937
imp 938 7
imp 939 7
imp 933 940
imp 941 7
* 11 29
* 943 22
* 944 2
= 0 945
imp 946 7
imp 942 947
imp 948 7
imp 949 7
imp 926 950
imp 951 7
imp 952 7
imp 876 953
imp 954 7
imp 955 7
imp 774 956
imp 957 7
imp 958 7
imp 658 959
imp 960 7
imp 961 7
all 962
imp 963 7
imp 964 7
all 965
imp 966 7
imp 967 7
all 968
imp 969 7
imp 970 7
all 971
imp 972 7
imp 973 7
all 974
imp 975 7
imp 639 976
imp 639 7
imp 978 104
imp 979 7
imp 977 980
imp 981 7
imp 982 336
imp 983 7
imp 984 7
imp 81 985
imp 986 7
imp 987 7
all 988
imp 989 7
imp 990 7
all 991
imp 992 7
imp 631 993
all 994
imp 995 7
imp 627 996
imp 997 7
imp 998 7
imp 38 999
imp 1000 7
imp 1001 7
all 1002
imp 1003 7
imp 1004 7
all 1005
imp 1006 7
= 41 614
imp 1008 7
all 1009
imp 1010 7
+ 619 39
= 29 1012
imp 1013 7
all 1014
imp 1015 7
imp 1016 7
imp 1011 1017
imp 1018 7
* 927 129
s 1020
= 58 1021
imp 1022 7
all 1023
imp 1024 7
* 2 1021
+ 1026 22
= 380 1027
imp 1028 7
all 1029
imp 1030 7
imp 1031 7
imp 1025 1032
imp 1033 7
imp 1034 947
imp 1035 7
imp 1036 7
imp 926 1037
imp 1038 7
imp 1039 7
imp 876 1040
imp 1041 7
imp 1042 7
imp 774 1043
imp 1044 7
imp 1045 7
imp 658 1046
imp 1047 7
imp 1048 7
all 1049
imp 1050 7
imp 1051 7
all 1052
imp 1053 7
imp 1054 7
all 1055
imp 1056 7
imp 1057 7
all 1058
imp 1059 7
imp 1060 7
all 1061
imp 1062 7
imp 639 1063
imp 1064 980
imp 1065 7
imp 1066 336
imp 1067 7
imp 1068 7
imp 81 1069
imp 1070 7
imp 1071 7
all 1072
imp 1073 7
imp 1074 7
all 1075
imp 1076 7
imp 631 1077
all 1078
imp 1079 7
imp 1019 1080
imp 1081 7
imp 1082 7
imp 38 1083
imp 1084 7
imp 1085 7
all 1086
imp 1087 7
imp 1088 7
all 1089
imp 1090 7
* 245 11
* 1092 2
+ 22 1093
= 29 1094
imp 1091 1095
imp 1007 1096
imp 611 1097
imp 431 1098
imp 10 1099
all 1100
all 1101
all 1102
all 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
all 1110"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulPositiveColDifferenceLinked.target = (.imp FaulUniformTotalLinked.target (.imp FaulPmColTotalLinked.target (.imp FaulPmColTailLinked.target (.imp FaulPmColValueLinked.target fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformTotalLinked.target (.imp FaulPmColTotalLinked.target (.imp FaulPmColTailLinked.target (.imp FaulPmColValueLinked.target fullTarget)))) := terminalExact ▸ FaulPositiveColDifferenceLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformTotalLinked.target)
    FaulUniformTotalLinked.paProof.2.1 h0 FaulUniformTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulPmColTotalLinked.target)
    FaulPmColTotalLinked.paProof.2.1 h1 FaulPmColTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulPmColTailLinked.target)
    FaulPmColTailLinked.paProof.2.1 h2 FaulPmColTailLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := FaulPmColValueLinked.target)
    FaulPmColValueLinked.paProof.2.1 h3 FaulPmColValueLinked.paProof.2.2
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulPositiveColDifferenceFormal
#print axioms Peanlib.FaulPositiveColDifferenceFormal.fullTargetExact
#print axioms Peanlib.FaulPositiveColDifferenceFormal.fullDerivation
#print axioms Peanlib.FaulPositiveColDifferenceFormal.fullPA
#print axioms Peanlib.FaulPositiveColDifferenceFormal.exportedNegative
