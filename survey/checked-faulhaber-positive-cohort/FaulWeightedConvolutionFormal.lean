import Replay
import FaulWeightedConvolutionLinked
import FaulWeightScaleCellFormal
import FaulWeightLastFormal
import FaulWeightScaleFoldLinked
namespace Peanlib.FaulWeightedConvolutionFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulWeightedConvolutionLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n6
s 0
v n0
+ 1 2
v n7
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
s 10
+ 11 2
v n9
s 13
= 12 14
imp 15 6
all 16
imp 17 6
v n2
s 19
+ 20 2
v n13
* 11 22
s 23
= 21 24
imp 25 6
all 26
imp 27 6
v n14
* 2 24
+ 30 19
= 29 31
imp 32 6
all 33
imp 34 6
imp 35 6
imp 28 36
imp 37 6
v n1
s 39
+ 40 2
v n11
* 11 42
s 43
= 41 44
imp 45 6
all 46
imp 47 6
v n12
* 2 44
+ 50 39
= 49 51
imp 52 6
all 53
imp 54 6
imp 55 6
imp 48 56
imp 57 6
* 39 2
z
= 59 60
s 60
s 62
+ 63 2
* 62 39
s 65
= 64 66
imp 67 6
all 68
imp 69 6
* 2 66
+ 71 62
= 19 72
imp 73 6
all 74
imp 75 6
imp 76 6
imp 70 77
imp 78 6
v n10
s 80
= 21 81
imp 82 6
all 83
imp 84 6
* 20 10
s 86
= 41 87
imp 88 6
all 89
imp 90 6
v n4
* 2 87
+ 93 39
= 92 94
imp 95 6
all 96
imp 97 6
imp 98 6
imp 91 99
imp 100 6
* 20 39
s 102
+ 103 2
s 20
* 105 10
s 106
= 104 107
imp 108 6
all 109
imp 110 6
* 2 107
+ 112 102
= 92 113
imp 114 6
all 115
imp 116 6
imp 117 6
imp 111 118
imp 119 6
imp 101 120
imp 85 121
all 122
all 123
v n5
s 125
+ 126 2
v n8
s 128
s 129
* 130 39
s 131
= 127 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 125
= 19 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 124 146
imp 147 6
imp 148 6
imp 79 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
+ 62 2
= 158 66
imp 159 6
all 160
imp 161 6
+ 71 60
= 19 163
imp 164 6
all 165
imp 166 6
imp 167 6
imp 162 168
imp 169 6
s 92
+ 171 2
* 129 39
s 173
= 172 174
imp 175 6
all 176
imp 177 6
* 2 174
+ 179 92
= 19 180
imp 181 6
all 182
imp 183 6
imp 184 6
imp 178 185
imp 186 6
= 41 13
imp 188 6
all 189
imp 190 6
* 11 92
s 192
= 21 193
imp 194 6
all 195
imp 196 6
* 2 193
+ 198 19
= 125 199
imp 200 6
all 201
imp 202 6
imp 203 6
imp 197 204
imp 205 6
v n23
* 126 207
s 208
= 21 209
imp 210 6
all 211
imp 212 6
v n24
* 2 209
+ 215 19
= 214 216
imp 217 6
all 218
imp 219 6
imp 220 6
imp 213 221
imp 222 6
v n21
= 21 224
imp 225 6
all 226
imp 227 6
imp 228 121
all 229
all 230
v n19
s 232
* 233 39
s 234
= 3 235
imp 236 6
all 237
imp 238 6
* 2 235
+ 240 0
= 19 241
imp 242 6
all 243
imp 244 6
imp 245 6
imp 239 246
imp 247 6
imp 248 6
imp 231 249
imp 250 6
imp 251 6
imp 79 252
imp 253 6
imp 254 6
all 255
imp 256 6
imp 257 6
all 258
imp 259 6
s 22
= 21 261
imp 262 6
all 263
imp 264 6
imp 265 121
all 266
all 267
s 42
s 269
* 270 39
s 271
= 127 272
imp 273 6
all 274
imp 275 6
* 2 272
+ 277 125
= 19 278
imp 279 6
all 280
imp 281 6
imp 282 6
imp 276 283
imp 284 6
imp 285 6
imp 268 286
imp 287 6
imp 288 6
imp 79 289
imp 290 6
imp 291 6
all 292
imp 293 6
imp 294 6
all 295
imp 296 6
= 19 60
= 39 60
imp 298 299
= 158 10
imp 301 6
all 302
imp 303 6
= 41 92
imp 305 6
all 306
imp 307 6
* 10 19
+ 309 2
= 310 92
imp 311 6
imp 308 312
imp 313 6
imp 314 6
all 315
imp 316 6
imp 304 317
imp 318 6
imp 300 319
imp 320 6
v n17
s 322
s 323
+ 324 2
= 325 13
imp 326 6
all 327
imp 328 6
= 2 60
imp 329 330
+ 13 2
= 332 323
imp 333 6
all 334
imp 335 6
+ 49 10
v n20
s 338
= 337 339
v n25
s 341
= 21 342
imp 343 6
all 344
imp 345 6
imp 346 121
all 347
all 348
s 207
s 350
* 351 39
s 352
= 127 353
imp 354 6
all 355
imp 356 6
* 2 353
+ 358 125
= 19 359
imp 360 6
all 361
imp 362 6
imp 363 6
imp 357 364
imp 365 6
imp 366 6
imp 349 367
imp 368 6
imp 369 6
imp 79 370
imp 371 6
imp 372 6
all 373
imp 374 6
imp 375 6
all 376
imp 377 6
= 21 322
imp 379 6
all 380
imp 381 6
imp 382 121
all 383
all 384
v n15
s 386
* 387 39
s 388
= 172 389
imp 390 6
all 391
imp 392 6
* 2 389
+ 394 92
= 19 395
imp 396 6
all 397
imp 398 6
imp 399 6
imp 393 400
imp 401 6
imp 402 6
imp 385 403
imp 404 6
imp 405 6
imp 79 406
imp 407 6
imp 408 6
all 409
imp 410 6
imp 411 6
all 412
imp 413 6
= 21 128
imp 415 6
all 416
imp 417 6
imp 418 121
all 419
all 420
* 1 39
s 422
= 12 423
imp 424 6
all 425
imp 426 6
* 2 423
+ 428 10
= 19 429
imp 430 6
all 431
imp 432 6
imp 433 6
imp 427 434
imp 435 6
imp 436 6
imp 421 437
imp 438 6
imp 439 6
imp 79 440
imp 441 6
imp 442 6
all 443
imp 444 6
imp 445 6
all 446
imp 447 6
* 59 92
= 449 19
imp 450 6
imp 448 451
imp 452 6
imp 453 6
imp 414 454
imp 455 6
imp 456 6
imp 378 457
imp 458 6
imp 459 6
imp 340 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 465 6
all 466
imp 467 6
imp 468 6
all 469
imp 470 6
imp 471 6
all 472
imp 473 6
imp 336 474
imp 475 6
imp 331 476
imp 477 6
= 92 59
imp 479 6
imp 478 480
imp 481 6
imp 482 6
imp 321 483
imp 484 6
imp 485 6
imp 297 486
imp 487 6
imp 488 6
imp 260 489
imp 490 6
imp 491 6
all 492
imp 493 6
imp 494 6
all 495
imp 496 6
imp 497 6
all 498
imp 499 6
imp 500 6
all 501
imp 502 6
* 2 39
= 19 504
imp 505 6
imp 503 506
imp 507 6
imp 508 6
imp 223 509
imp 510 6
imp 511 6
all 512
imp 513 6
imp 514 6
all 515
imp 516 6
+ 19 39
s 518
+ 519 2
s 11
* 521 92
s 522
= 520 523
imp 524 6
all 525
imp 526 6
* 2 523
+ 528 518
= 125 529
imp 530 6
all 531
imp 532 6
imp 533 6
imp 527 534
imp 535 6
imp 536 6
imp 517 537
imp 538 6
imp 539 6
imp 206 540
imp 541 6
imp 542 6
all 543
imp 544 6
imp 545 6
all 546
imp 547 6
imp 191 548
all 549
imp 550 6
imp 187 551
imp 552 6
imp 553 6
imp 170 554
imp 555 6
imp 556 6
all 557
imp 558 6
imp 559 6
all 560
imp 561 6
= 12 174
imp 563 6
all 564
imp 565 6
+ 179 10
= 19 567
imp 568 6
all 569
imp 570 6
imp 571 6
imp 566 572
imp 573 6
* 126 224
s 575
= 21 576
imp 577 6
all 578
imp 579 6
v n22
* 2 576
+ 582 19
= 581 583
imp 584 6
all 585
imp 586 6
imp 587 6
imp 580 588
imp 589 6
imp 590 509
imp 591 6
imp 592 6
all 593
imp 594 6
imp 595 6
all 596
imp 597 6
imp 598 537
imp 599 6
imp 600 6
imp 206 601
imp 602 6
imp 603 6
all 604
imp 605 6
imp 606 6
all 607
imp 608 6
imp 191 609
all 610
imp 611 6
imp 574 612
imp 613 6
imp 614 6
imp 170 615
imp 616 6
imp 617 6
all 618
imp 619 6
imp 620 6
all 621
imp 622 6
+ 92 39
+ 19 2
+ 10 625
= 624 626
imp 627 6
imp 623 628
imp 629 6
imp 630 6
imp 562 631
imp 632 6
imp 633 6
imp 157 634
imp 635 6
imp 636 6
all 637
imp 638 6
imp 639 6
all 640
imp 641 6
imp 642 6
all 643
imp 644 6
imp 645 6
imp 61 646
imp 647 6
imp 58 648
imp 38 649
imp 18 650
all 651
all 652
all 653
* 1 80
s 655
= 127 656
imp 657 6
all 658
imp 659 6
* 2 656
+ 661 125
= 42 662
imp 663 6
all 664
imp 665 6
imp 666 6
imp 660 667
imp 668 6
* 1 128
s 670
= 172 671
imp 672 6
all 673
imp 674 6
* 2 671
+ 676 92
= 13 677
imp 678 6
all 679
imp 680 6
imp 681 6
imp 675 682
imp 683 6
= 21 42
imp 685 6
all 686
imp 687 6
imp 688 121
all 689
all 690
* 14 39
s 692
= 127 693
imp 694 6
all 695
imp 696 6
* 2 693
+ 698 125
= 19 699
imp 700 6
all 701
imp 702 6
imp 703 6
imp 697 704
imp 705 6
imp 706 6
imp 691 707
imp 708 6
imp 709 6
imp 79 710
imp 711 6
imp 712 6
all 713
imp 714 6
imp 715 6
all 716
imp 717 6
= 172 132
imp 719 6
all 720
imp 721 6
+ 137 92
= 19 723
imp 724 6
all 725
imp 726 6
imp 727 6
imp 722 728
imp 729 6
= 41 14
imp 731 6
all 732
imp 733 6
s 4
+ 735 2
= 736 235
imp 737 6
all 738
imp 739 6
+ 240 4
= 19 741
imp 742 6
all 743
imp 744 6
imp 745 6
imp 740 746
imp 747 6
imp 748 6
imp 231 749
imp 750 6
imp 751 6
imp 79 752
imp 753 6
imp 754 6
all 755
imp 756 6
imp 757 6
all 758
imp 759 6
s 49
= 21 761
imp 762 6
all 763
imp 764 6
imp 765 121
all 766
all 767
s 81
* 769 39
s 770
= 3 771
imp 772 6
all 773
imp 774 6
* 2 771
+ 776 0
= 19 777
imp 778 6
all 779
imp 780 6
imp 781 6
imp 775 782
imp 783 6
imp 784 6
imp 768 785
imp 786 6
imp 787 6
imp 79 788
imp 789 6
imp 790 6
all 791
imp 792 6
imp 793 6
all 794
imp 795 6
= 10 60
imp 797 298
= 158 92
imp 799 6
all 800
imp 801 6
= 41 125
imp 803 6
all 804
imp 805 6
* 92 10
+ 807 2
= 808 125
imp 809 6
imp 806 810
imp 811 6
imp 812 6
all 813
imp 814 6
imp 802 815
imp 816 6
imp 798 817
imp 818 6
v n16
s 820
s 821
+ 822 2
= 823 128
imp 824 6
all 825
imp 826 6
imp 827 299
+ 128 2
= 829 821
imp 830 6
all 831
imp 832 6
+ 42 10
= 834 233
s 214
= 21 836
imp 837 6
all 838
imp 839 6
imp 840 121
all 841
all 842
s 581
s 844
* 845 39
s 846
= 127 847
imp 848 6
all 849
imp 850 6
* 2 847
+ 852 125
= 19 853
imp 854 6
all 855
imp 856 6
imp 857 6
imp 851 858
imp 859 6
imp 860 6
imp 843 861
imp 862 6
imp 863 6
imp 79 864
imp 865 6
imp 866 6
all 867
imp 868 6
imp 869 6
all 870
imp 871 6
= 21 820
imp 873 6
all 874
imp 875 6
imp 876 121
all 877
all 878
s 29
* 880 39
s 881
= 172 882
imp 883 6
all 884
imp 885 6
* 2 882
+ 887 92
= 19 888
imp 889 6
all 890
imp 891 6
imp 892 6
imp 886 893
imp 894 6
imp 895 6
imp 879 896
imp 897 6
imp 898 6
imp 79 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 6
all 905
imp 906 6
* 59 125
= 908 19
imp 909 6
imp 448 910
imp 911 6
imp 912 6
imp 907 913
imp 914 6
imp 915 6
imp 872 916
imp 917 6
imp 918 6
imp 835 919
imp 920 6
imp 921 6
all 922
imp 923 6
imp 924 6
all 925
imp 926 6
imp 927 6
all 928
imp 929 6
imp 930 6
all 931
imp 932 6
imp 833 933
imp 934 6
imp 828 935
imp 936 6
* 129 338
s 938
= 41 939
imp 940 6
all 941
imp 942 6
* 2 939
+ 944 39
= 224 945
imp 946 6
all 947
imp 948 6
imp 949 6
imp 943 950
imp 951 6
* 19 39
* 953 2
= 125 954
imp 955 6
imp 952 956
imp 957 6
imp 958 6
imp 937 959
imp 960 6
imp 961 6
imp 819 962
imp 963 6
imp 964 6
imp 796 965
imp 966 6
imp 967 6
imp 760 968
imp 969 6
imp 970 6
all 971
imp 972 6
imp 973 6
all 974
imp 975 6
imp 976 6
all 977
imp 978 6
imp 979 6
all 980
imp 981 6
imp 982 6
all 983
imp 984 6
imp 985 537
imp 986 6
imp 987 6
imp 206 988
imp 989 6
imp 990 6
all 991
imp 992 6
imp 993 6
all 994
imp 995 6
imp 734 996
all 997
imp 998 6
imp 730 999
imp 1000 6
imp 1001 6
imp 170 1002
imp 1003 6
imp 1004 6
all 1005
imp 1006 6
imp 1007 6
all 1008
imp 1009 6
= 12 132
imp 1011 6
all 1012
imp 1013 6
+ 137 10
= 19 1015
imp 1016 6
all 1017
imp 1018 6
imp 1019 6
imp 1014 1020
imp 1021 6
v n18
* 129 1023
s 1024
= 41 1025
imp 1026 6
all 1027
imp 1028 6
* 2 1025
+ 1030 39
= 232 1031
imp 1032 6
all 1033
imp 1034 6
imp 1035 6
imp 1029 1036
imp 1037 6
imp 1038 956
imp 1039 6
imp 1040 6
imp 937 1041
imp 1042 6
imp 1043 6
imp 819 1044
imp 1045 6
imp 1046 6
imp 796 1047
imp 1048 6
imp 1049 6
imp 760 1050
imp 1051 6
imp 1052 6
all 1053
imp 1054 6
imp 1055 6
all 1056
imp 1057 6
imp 1058 6
all 1059
imp 1060 6
imp 1061 6
all 1062
imp 1063 6
imp 1064 6
all 1065
imp 1066 6
imp 1067 537
imp 1068 6
imp 1069 6
imp 206 1070
imp 1071 6
imp 1072 6
all 1073
imp 1074 6
imp 1075 6
all 1076
imp 1077 6
imp 734 1078
all 1079
imp 1080 6
imp 1022 1081
imp 1082 6
imp 1083 6
imp 170 1084
imp 1085 6
imp 1086 6
all 1087
imp 1088 6
imp 1089 6
all 1090
imp 1091 6
* 126 19
+ 2 1093
= 39 1094
imp 1092 1095
imp 1010 1096
imp 718 1097
imp 684 1098
imp 669 1099
imp 654 1100
imp 9 1101
all 1102
all 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
all 1110
all 1111
all 1112"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulWeightedConvolutionLinked.target = (.imp Peanlib.FaulWeightScaleCellFormal.fullTarget (.imp Peanlib.FaulWeightLastFormal.fullTarget (.imp FaulWeightScaleFoldLinked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulWeightScaleCellFormal.fullTarget (.imp Peanlib.FaulWeightLastFormal.fullTarget (.imp FaulWeightScaleFoldLinked.target fullTarget))) := terminalExact ▸ FaulWeightedConvolutionLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulWeightScaleCellFormal.fullTarget)
    Peanlib.FaulWeightScaleCellFormal.fullPA.2.1 h0 Peanlib.FaulWeightScaleCellFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulWeightLastFormal.fullTarget)
    Peanlib.FaulWeightLastFormal.fullPA.2.1 h1 Peanlib.FaulWeightLastFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := FaulWeightScaleFoldLinked.target)
    FaulWeightScaleFoldLinked.paProof.2.1 h2 FaulWeightScaleFoldLinked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulWeightedConvolutionFormal
#print axioms Peanlib.FaulWeightedConvolutionFormal.fullTargetExact
#print axioms Peanlib.FaulWeightedConvolutionFormal.fullDerivation
#print axioms Peanlib.FaulWeightedConvolutionFormal.fullPA
#print axioms Peanlib.FaulWeightedConvolutionFormal.exportedNegative
