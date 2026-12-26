import Replay

namespace SiegelRadixrestrict
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n3
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n4
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n1
s 22
+ 23 2
v n7
s 25
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 12
+ 43 2
v n11
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 4
+ 51 2
v n9
* 43 53
s 54
= 52 55
imp 56 8
all 57
imp 58 8
v n10
* 2 55
+ 61 4
= 60 62
imp 63 8
all 64
imp 65 8
imp 66 8
imp 59 67
imp 68 8
v n2
s 70
+ 71 2
* 43 25
s 73
= 72 74
imp 75 8
all 76
imp 77 8
v n8
* 2 74
+ 80 70
= 79 81
imp 82 8
all 83
imp 84 8
imp 85 8
imp 78 86
imp 87 8
s 43
* 89 25
s 90
= 24 91
imp 92 8
all 93
imp 94 8
* 2 91
+ 96 22
= 79 97
imp 98 8
all 99
imp 100 8
imp 101 8
imp 95 102
imp 103 8
v n12
= 52 105
imp 106 8
all 107
imp 108 8
* 45 22
+ 110 70
= 2 111
imp 112 8
imp 109 113
imp 114 8
imp 104 115
imp 88 116
imp 69 117
imp 50 118
all 119
all 120
all 121
all 122
imp 123 8
imp 42 124
imp 125 8
imp 126 8
imp 21 127
imp 128 8
* 26 4
s 130
= 72 131
imp 132 8
all 133
imp 134 8
* 2 131
+ 136 70
= 12 137
imp 138 8
all 139
imp 140 8
imp 141 8
imp 135 142
imp 143 8
= 44 45
imp 145 8
all 146
imp 147 8
imp 148 118
all 149
all 150
all 151
all 152
imp 153 8
imp 144 154
imp 155 8
imp 156 8
imp 21 157
imp 158 8
imp 144 159
imp 129 160
all 161
all 162
all 163
all 164
all 165
all 166
all 167
all 168"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 8 6
bot
imp 76 77
all 78
imp 79 77
all 80
v n3
+ 82 1
= 83 17
imp 84 77
all 85
imp 86 77
= 25 5
imp 88 77
all 89
imp 90 77
= 83 5
imp 92 77
all 93
imp 94 77
imp 91 95
imp 87 96
all 97
all 98
all 99
+ 39 1
* 39 82
s 102
= 101 103
imp 104 77
all 105
imp 106 77
v n4
* 1 103
+ 109 0
= 108 110
imp 111 77
all 112
imp 113 77
imp 114 77
imp 107 115
imp 116 77
v n7
s 118
s 119
* 120 82
s 121
= 7 122
imp 123 77
all 124
imp 125 77
* 1 122
+ 127 5
= 108 128
imp 129 77
all 130
imp 131 77
imp 132 77
imp 126 133
imp 134 77
s 108
+ 136 1
v n11
s 138
= 137 139
imp 140 77
all 141
imp 142 77
s 82
+ 144 1
v n9
* 136 146
s 147
= 145 148
imp 149 77
all 150
imp 151 77
v n10
* 1 148
+ 154 82
= 153 155
imp 156 77
all 157
imp 158 77
imp 159 77
imp 152 160
imp 161 77
s 17
+ 163 1
* 136 118
s 165
= 164 166
imp 167 77
all 168
imp 169 77
v n8
* 1 166
+ 172 17
= 171 173
imp 174 77
all 175
imp 176 77
imp 177 77
imp 170 178
imp 179 77
s 136
* 181 118
s 182
= 7 183
imp 184 77
all 185
imp 186 77
* 1 183
+ 188 5
= 171 189
imp 190 77
all 191
imp 192 77
imp 193 77
imp 187 194
imp 195 77
v n12
= 145 197
imp 198 77
all 199
imp 200 77
* 138 5
+ 202 17
= 1 203
imp 204 77
imp 201 205
imp 206 77
imp 196 207
imp 180 208
imp 162 209
imp 143 210
all 211
all 212
all 213
all 214
imp 215 77
imp 135 216
imp 217 77
imp 218 77
imp 117 219
imp 220 77
* 119 82
s 222
= 164 223
imp 224 77
all 225
imp 226 77
* 1 223
+ 228 17
= 108 229
imp 230 77
all 231
imp 232 77
imp 233 77
imp 227 234
imp 235 77
= 137 138
imp 237 77
all 238
imp 239 77
imp 240 210
all 241
all 242
all 243
all 244
imp 245 77
imp 236 246
imp 247 77
imp 248 77
imp 117 249
imp 250 77
imp 236 251
imp 221 252
all 253
all 254
all 255
all 256
all 257
all 258
all 259
all 260
hyp
intro 262
mp 117 262 262
mp 236 262 262
v n5
s 266
+ 267 1
s 197
= 268 269
imp 270 77
all 271
imp 272 77
* 267 153
s 274
= 137 275
imp 276 77
all 277
imp 278 77
* 1 275
+ 280 108
= 138 281
imp 282 77
all 283
imp 284 77
imp 285 77
imp 279 286
imp 287 77
* 267 171
s 289
= 145 290
imp 291 77
all 292
imp 293 77
* 1 290
+ 295 82
= 146 296
imp 297 77
all 298
imp 299 77
imp 300 77
imp 294 301
imp 302 77
s 267
* 304 171
s 305
= 7 306
imp 307 77
all 308
imp 309 77
* 1 306
+ 311 5
= 146 312
imp 313 77
all 314
imp 315 77
imp 316 77
imp 310 317
imp 318 77
v n13
= 137 320
imp 321 77
all 322
imp 323 77
* 197 17
+ 325 82
= 1 326
imp 327 77
imp 324 328
imp 329 77
imp 319 330
imp 303 331
imp 288 332
imp 273 333
v n6
s 335
+ 336 1
s 320
= 337 338
imp 339 77
all 340
imp 341 77
* 336 138
s 343
= 268 344
imp 345 77
all 346
imp 347 77
* 1 344
+ 349 266
= 197 350
imp 351 77
all 352
imp 353 77
imp 354 77
imp 348 355
imp 356 77
* 336 146
s 358
= 164 359
imp 360 77
all 361
imp 362 77
* 1 359
+ 364 17
= 153 365
imp 366 77
all 367
imp 368 77
imp 369 77
imp 363 370
imp 371 77
s 336
* 373 146
s 374
= 7 375
imp 376 77
all 377
imp 378 77
* 1 375
+ 380 5
= 153 381
imp 382 77
all 383
imp 384 77
imp 385 77
imp 379 386
imp 387 77
v n14
= 268 389
imp 390 77
all 391
imp 392 77
* 320 5
+ 394 108
= 1 395
imp 396 77
imp 393 397
imp 398 77
imp 388 399
imp 372 400
imp 357 401
imp 342 402
all 403
+ 119 1
s 389
= 405 406
imp 407 77
all 408
imp 409 77
* 119 197
s 411
= 145 412
imp 413 77
all 414
imp 415 77
* 1 412
+ 417 82
= 320 418
imp 419 77
all 420
imp 421 77
imp 422 77
imp 416 423
imp 424 77
* 119 153
s 426
= 164 427
imp 428 77
all 429
imp 430 77
* 1 427
+ 432 17
= 138 433
imp 434 77
all 435
imp 436 77
imp 437 77
imp 431 438
imp 439 77
* 120 153
s 441
= 7 442
imp 443 77
all 444
imp 445 77
* 1 442
+ 447 5
= 138 448
imp 449 77
all 450
imp 451 77
imp 452 77
imp 446 453
imp 454 77
v n15
= 145 456
imp 457 77
all 458
imp 459 77
* 389 5
+ 461 17
= 1 462
imp 463 77
imp 460 464
imp 465 77
imp 455 466
imp 440 467
imp 425 468
imp 410 469
all 470
all 471
s 456
= 137 473
imp 474 77
all 475
imp 476 77
* 136 320
s 478
= 145 479
imp 480 77
all 481
imp 482 77
* 1 479
+ 484 82
= 389 485
imp 486 77
all 487
imp 488 77
imp 489 77
imp 483 490
imp 491 77
* 136 138
s 493
= 164 494
imp 495 77
all 496
imp 497 77
* 1 494
+ 499 17
= 197 500
imp 501 77
all 502
imp 503 77
imp 504 77
imp 498 505
imp 506 77
* 181 138
s 508
= 7 509
imp 510 77
all 511
imp 512 77
* 1 509
+ 514 5
= 197 515
imp 516 77
all 517
imp 518 77
imp 519 77
imp 513 520
imp 521 77
v n16
= 145 523
imp 524 77
all 525
imp 526 77
* 456 5
+ 528 17
= 1 529
imp 530 77
imp 527 531
imp 532 77
imp 522 533
imp 507 534
imp 492 535
imp 477 536
all 537
all 538
all 539
spec 540 82 262
spec 472 17 541
spec 404 5 542
spec 334 1 543
+ 138 1
= 545 139
imp 546 77
all 547
imp 548 77
= 268 197
imp 550 77
all 551
imp 552 77
+ 197 1
= 554 5
imp 555 77
all 556
imp 557 77
= 268 5
imp 559 77
all 560
imp 561 77
imp 558 562
imp 553 563
s 153
= 337 17
imp 566 77
all 567
imp 568 77
= 337 5
imp 570 77
all 571
imp 572 77
imp 91 573
imp 569 574
all 575
spec 99 144 262
spec 576 153 577
spec 564 565 578
mp 240 579 262
spec 80 153 262
mp 549 580 581
mp 143 544 582
mp 162 583 262
mp 180 584 262
mp 196 585 262
intro 586
intro 587
intro 588
intro 589
gen 590
gen 591
gen 592
gen 593
mp 245 265 594
intro 595
mp 248 264 596
intro 597
intro 598
mp 215 262 262
intro 600
intro 601
mp 217 262 602
intro 603
dne 604
mp 215 599 605
intro 606
mp 135 262 262
intro 608
intro 609
mp 217 262 610
intro 611
dne 612
mp 135 607 613
intro 614
mp 218 262 262
intro 616
intro 617
mp 220 262 618
intro 619
dne 620
mp 218 615 621
intro 622
intro 264
intro 624
mp 220 262 625
intro 626
dne 627
mp 117 623 628
intro 629
mp 221 630 262
intro 631
intro 632
gen 633
gen 634
gen 635
gen 636
gen 637
gen 638
gen 639
gen 640
mp 261 263 641
intro 642
+ 108 1
= 644 17
imp 645 77
all 646
imp 647 77
+ 266 1
= 649 82
imp 650 77
all 651
imp 652 77
+ 108 8
= 654 17
spec 651 8 262
+ 266 18
= 657 1
= 1 82
+ 108 5
= 1 660
refl 83
law 662
subst 661 83 17 262 663
refl 17
law 665
subst 659 17 83 664 666
= 657 13
= 1 108
+ 266 17
= 1 670
refl 660
law 672
subst 671 660 82 262 673
refl 82
law 675
subst 669 82 660 674 676
+ 5 108
+ 1 678
+ 660 1
+ 670 5
= 1 681
= 681 1
+ 678 1
+ 17 266
+ 685 5
= 686 1
+ 1 108
+ 5 688
+ 82 8
+ 5 83
= 690 691
all 692
spec 34 5 262
spec 693 1 694
spec 32 108 695
+ 5 644
+ 266 5
+ 17 698
= 699 25
+ 1 266
= 649 701
spec 15 108 262
spec 702 1 703
refl 697
law 705
subst 700 644 688 704 706
+ 685 1
+ 17 649
= 708 709
+ 82 5
+ 711 1
= 712 690
all 713
spec 23 5 262
spec 714 108 715
spec 710 1 716
subst 687 697 689 707 717
subst 687 689 679 696 718
= 681 13
spec 702 5 703
refl 680
law 722
subst 720 660 678 721 723
subst 683 684 679 719 724
subst 682 680 679 725 723
+ 108 13
+ 5 17
+ 266 728
= 729 1
+ 1 660
+ 5 670
= 732 8
refl 731
law 734
subst 733 660 678 721 735
+ 266 8
+ 5 649
= 737 738
+ 335 8
+ 335 1
+ 5 741
= 740 742
all 743
spec 34 108 262
spec 744 1 745
spec 739 5 746
subst 730 731 679 736 747
= 657 649
+ 1 17
= 25 750
spec 15 5 262
spec 751 1 752
refl 654
law 754
subst 749 8 13 753 755
subst 658 727 679 748 756
subst 658 679 680 726 757
subst 668 660 82 677 758
subst 658 83 17 667 759
mp 655 656 760
intro 761
mp 653 262 762
intro 763
gen 764
mp 86 262 765
intro 766
dne 767
mp 648 262 768
intro 769
gen 770
mp 86 262 771
intro 772
dne 773
intro 774
intro 775
gen 776
gen 777
gen 778
mp 100 643 779
intro 780
+ 1 39
s 1
= 782 783
spec 78 39 262
+ 5 39
= 786 1
= 1 6
= 6 1
spec 15 1 262
spec 14 39 790
= 1 786
+ 1 0
s 793
+ 5 0
s 795
= 796 783
add0 1
law 798
refl 794
law 800
subst 797 793 1 799 801
addS 1 0
law 803
subst 787 794 783 802 804
refl 782
law 806
subst 792 782 783 805 807
subst 789 782 101 791 808
refl 783
law 810
subst 788 783 101 809 811
subst 787 101 783 812 791
mp 784 785 813
intro 814
gen 815
mp 81 781 816
intro 817
* 57 783
* 5 783
* 17 820
= 819 821
imp 72 822
all 823
* 47 0
* 1 0
* 5 826
= 825 827
ind 72
* 57 0
= 830 1
= 0 1
* 5 0
* 17 0
= 834 58
= 1 833
mul0 1
law 837
refl 826
law 839
subst 836 826 0 838 840
refl 833
law 842
subst 835 0 826 841 843
= 1 834
mul0 5
law 846
subst 845 833 0 847 843
subst 832 833 827 844 848
mul0 47
law 850
subst 831 0 827 849 851
mp 828 829 852
* 82 17
* 854 6
= 855 1
+ 70 57
* 854 5
+ 858 854
= 859 1
+ 71 57
* 82 57
+ 862 854
= 863 1
+ 47 5
* 17 865
+ 57 17
* 82 867
* 82 1
= 868 869
* 17 6
= 1 871
mulS 5 1
law 873
refl 820
law 875
subst 872 820 865 874 876
refl 866
law 878
subst 870 865 820 877 879
= 1 868
+ 57 1
* 82 882
+ 862 869
= 883 884
* 108 8
* 108 5
* 108 1
+ 887 888
= 886 889
all 890
spec 62 17 262
spec 891 47 892
spec 885 5 893
subst 881 866 861 894 879
subst 864 866 821 880 895
+ 1 854
= 859 897
refl 857
law 899
subst 898 70 71 262 900
subst 860 861 821 896 901
mulS 57 1
law 903
subst 856 857 821 902 904
intro 905
gen 906
mp 824 853 907
gen 908
gen 909
mp 75 818 910
intro 911
+ 82 17
* 913 5
= 914 1
* 1 18
* 5 913
= 917 1
* 1 17
+ 919 52
* 5 82
* 5 17
+ 921 922
= 923 1
+ 58 52
* 82 5
+ 926 922
+ 926 1
= 927 928
spec 54 1 262
spec 53 5 930
refl 925
law 932
subst 929 52 47 931 933
+ 1 922
= 923 935
spec 53 17 930
refl 920
law 938
subst 936 919 58 937 939
subst 924 925 65 934 940
* 5 83
+ 921 47
= 942 943
spec 62 1 262
spec 61 17 945
spec 944 5 946
subst 918 920 65 941 947
* 913 1
* 1 913
= 949 950
spec 54 18 262
spec 951 1 952
subst 915 916 65 948 953
gen 954
gen 955
gen 956
mp 69 912 957
intro 958
+ 5 783
* 17 960
* 17 783
+ 57 962
= 961 963
imp 60 964
all 965
* 5 793
+ 47 833
= 967 968
ind 60
* 17 795
= 971 1
= 57 1
+ 47 0
+ 57 0
= 975 882
refl 974
law 977
subst 976 0 833 848 978
= 1 975
add0 47
law 981
subst 980 974 47 982 978
subst 973 974 968 979 983
= 971 58
refl 967
law 986
subst 985 793 1 799 987
subst 972 47 968 984 988
mp 969 970 989
+ 17 6
* 82 991
= 992 1
* 17 9
s 18
* 82 995
= 996 1
+ 56 17
* 82 18
+ 999 82
= 1000 1
+ 59 17
+ 854 926
+ 1003 82
= 1004 1
+ 58 17
+ 57 1006
+ 926 82
+ 854 1008
+ 854 1
= 1009 1010
* 82 6
= 1 1012
mulS 17 1
law 1014
refl 962
law 1016
subst 1013 962 1006 1015 1017
refl 1007
law 1019
subst 1011 1006 962 1018 1020
+ 1003 1
+ 854 928
= 1022 1023
* 108 82
+ 1025 5
+ 1026 1
+ 1025 8
= 1027 1028
all 1029
spec 23 57 262
spec 1030 58 1031
spec 1024 17 1032
subst 1005 1007 963 1021 1033
+ 1 82
= 1000 1035
refl 998
law 1037
subst 1036 56 59 262 1038
subst 1001 1002 963 1034 1039
mulS 17 8
law 1041
subst 997 998 963 1040 1042
= 992 869
addS 5 1
law 1045
refl 961
law 1047
subst 1044 960 9 1046 1048
subst 993 994 963 1043 1049
intro 1050
gen 1051
mp 966 990 1052
gen 1053
gen 1054
mp 63 959 1055
intro 1056
* 783 5
= 820 1058
imp 53 1059
all 1060
= 826 36
ind 53
= 833 1
* 0 5
= 1 1065
spec 37 1 262
refl 36
law 1068
subst 1066 36 0 1067 1069
subst 1064 0 36 1070 838
mp 1062 1063 1071
= 871 1
= 867 1
+ 52 5
* 6 17
= 1 1076
spec 50 1 262
spec 49 5 1078
refl 1058
law 1080
subst 1077 1058 1075 1079 1081
= 867 750
refl 865
law 1084
subst 1083 47 52 262 1085
subst 1074 1075 1058 1082 1086
subst 1073 865 1058 1087 874
intro 1088
gen 1089
mp 1061 1072 1090
gen 1091
mp 55 1057 1092
intro 1093
* 6 783
+ 820 783
= 1095 1096
imp 49 1097
all 1098
* 783 0
+ 826 0
= 1100 1101
ind 49
* 6 0
= 1104 1
+ 833 0
= 1 1106
add0 826
law 1108
refl 1101
law 1110
subst 1107 1101 826 1109 1111
subst 832 826 1101 1112 841
mul0 783
law 1114
subst 1105 0 1101 1113 1115
mp 1102 1103 1116
* 163 6
= 1118 1
+ 46 6
* 163 5
+ 1121 163
= 1122 1
+ 48 6
+ 57 5
+ 1125 163
= 1126 1
+ 48 5
s 1128
+ 1125 17
s 1130
= 1131 1
+ 865 1
s 1133
+ 867 5
s 1135
= 1136 1
+ 865 783
+ 867 6
+ 1 6
= 1139 1140
refl 1138
law 1142
subst 1141 865 820 877 1143
= 1 1139
addS 865 1
law 1146
subst 1145 1138 1134 1147 1143
subst 1137 1138 1096 1144 1148
= 1131 783
+ 1125 1
+ 882 5
= 1151 1152
+ 854 5
+ 1154 1
+ 1010 5
= 1155 1156
all 1157
spec 29 47 262
spec 1158 1 1159
spec 1153 5 1160
refl 1129
law 1162
subst 1150 1128 1133 1161 1163
subst 1132 1134 1096 1149 1164
addS 48 5
law 1166
subst 1127 1129 1096 1165 1167
+ 1 163
= 1122 1169
refl 1120
law 1171
subst 1170 46 48 262 1172
subst 1123 1124 1096 1168 1173
mulS 6 1
law 1175
subst 1119 1120 1096 1174 1176
intro 1177
gen 1178
mp 1099 1117 1179
gen 1180
mp 51 1094 1181
intro 1182
* 39 783
= 1184 783
imp 44 1185
all 1186
* 39 0
= 1188 0
ind 44
mul0 39
law 1191
mp 1189 1190 1192
* 39 6
= 1194 1
+ 43 39
* 39 5
+ 1197 39
= 1198 1
+ 43 0
s 1200
+ 1197 0
s 1202
= 1203 1
s 43
s 1197
= 1206 783
refl 1205
law 1208
subst 1207 43 1 262 1209
= 1203 783
add0 43
law 1212
refl 1201
law 1214
subst 1211 1200 43 1213 1215
subst 1204 1205 783 1210 1216
addS 43 0
law 1218
subst 1199 1201 783 1217 1219
mulS 39 1
law 1221
subst 1195 1196 783 1220 1222
intro 1223
gen 1224
mp 1187 1193 1225
mp 45 1183 1226
intro 1227
* 5 39
= 1229 1
+ 826 1
+ 833 5
= 1232 1
spec 3 1 262
= 1232 13
refl 1231
law 1236
subst 1235 826 0 838 1237
subst 1233 2 1 1234 1238
mulS 1 0
law 1240
subst 1230 1231 1 1239 1241
gen 1242
mp 42 1228 1243
intro 1244
* 0 783
= 1246 0
imp 37 1247
all 1248
* 0 0
= 1250 0
ind 37
mul0 0
law 1253
mp 1251 1252 1254
* 0 6
= 1256 1
+ 36 0
+ 1065 0
= 1259 1
add0 36
law 1261
subst 1260 36 0 262 1262
mulS 0 1
law 1264
subst 1257 1258 0 1263 1265
intro 1266
gen 1267
mp 1249 1255 1268
mp 38 1245 1269
intro 1270
+ 82 18
= 1272 1
+ 913 5
= 1274 1
+ 728 1
+ 17 82
+ 1277 1
+ 17 83
= 1278 1279
spec 714 17 715
spec 1280 1 1281
= 1274 13
= 83 1035
spec 15 17 262
spec 1284 5 1285
refl 19
law 1287
subst 1283 18 728 1286 1288
subst 1275 1276 31 1282 1289
= 1 1274
+ 913 1
+ 82 25
= 1292 1293
= 680 654
all 1295
spec 23 17 262
spec 1296 5 1297
spec 1294 1 1298
subst 1291 19 20 1299 1288
subst 1273 19 31 1290 1300
gen 1301
gen 1302
gen 1303
mp 35 1271 1304
intro 1305
+ 17 13
+ 711 17
= 1 1308
spec 1296 1 1297
spec 713 5 1310
refl 26
law 1312
subst 1309 26 1307 1311 1313
= 1272 83
refl 20
law 1316
subst 1315 8 13 753 1317
subst 1273 1307 26 1314 1318
subst 1275 20 26 1319 1299
gen 1320
gen 1321
gen 1322
mp 30 1306 1323
intro 1324
+ 18 783
+ 17 960
= 1326 1327
imp 21 1328
all 1329
+ 8 0
+ 5 793
= 1331 1332
ind 21
+ 18 0
= 1335 1
= 18 25
= 1 795
refl 793
law 1339
subst 1338 793 1 799 1340
refl 8
law 1342
subst 1337 1 793 1341 1343
add0 8
law 1345
subst 1336 8 1332 1344 1346
mp 1333 1334 1347
+ 913 6
= 1349 1
s 19
s 1274
= 1352 1
s 20
s 1272
= 1355 1
+ 17 9
+ 82 995
= 1358 83
= 1 991
refl 960
law 1361
subst 1360 960 9 1046 1362
refl 1357
law 1364
subst 1359 9 960 1363 1365
= 1 1358
addS 17 8
law 1368
subst 1367 1357 1354 1369 1365
subst 1356 1357 1327 1366 1370
= 1352 783
refl 1351
law 1373
subst 1372 19 20 262 1374
subst 1353 1354 1327 1371 1375
addS 18 1
law 1377
subst 1350 1351 1327 1376 1378
intro 1379
gen 1380
mp 1330 1348 1381
gen 1382
gen 1383
mp 24 1325 1384
intro 1385
+ 783 5
= 960 1387
imp 14 1388
all 1389
= 793 2
ind 14
= 795 1
+ 0 5
= 1 1394
refl 2
law 1396
subst 1395 2 1 1234 1397
subst 1393 1 2 1398 799
mp 1391 1392 1399
= 991 1
= 995 1
s 13
+ 6 17
= 1 1404
spec 11 1 262
spec 10 5 1406
refl 1387
law 1408
subst 1405 1387 1403 1407 1409
= 995 783
refl 9
law 1412
subst 1411 8 13 262 1413
subst 1402 1403 1387 1410 1414
subst 1401 9 1387 1415 1046
intro 1416
gen 1417
mp 1390 1400 1418
gen 1419
mp 16 1386 1420
intro 1421
+ 6 783
s 960
= 1423 1424
imp 10 1425
all 1426
+ 783 0
= 1428 794
ind 10
+ 6 0
= 1431 1
= 6 783
subst 1433 1 793 1341 811
add0 783
law 1435
subst 1432 783 794 1434 1436
mp 1429 1430 1437
+ 163 6
= 1439 1
s 7
+ 163 5
s 1442
= 1443 1
s 9
s 995
= 1446 783
refl 1445
law 1448
subst 1447 9 960 1363 1449
= 1443 783
refl 1441
law 1452
subst 1451 7 9 262 1453
subst 1444 1445 1424 1450 1454
addS 6 1
law 1456
subst 1440 1441 1424 1455 1457
intro 1458
gen 1459
mp 1427 1438 1460
gen 1461
mp 12 1422 1462
intro 1463
+ 0 783
= 1465 783
imp 3 1466
all 1467
+ 0 0
= 1469 0
ind 3
add0 0
law 1472
mp 1470 1471 1473
+ 0 6
= 1475 1
s 2
s 1394
= 1478 783
refl 1477
law 1480
subst 1479 2 1 262 1481
addS 0 1
law 1483
subst 1476 1477 783 1482 1484
intro 1485
gen 1486
mp 1468 1474 1487
mp 4 1464 1488"
run_cmd PeanisMeta.Checked.install ``target ``certificate `SiegelRadixrestrict.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n0) → False)) → False) → ((n11 = ((n0 * n10) + n9)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n0) → False)) → False) → ((n11 = ((n0 * n10) + n9)) → False)) → False))))))))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n7)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n0)) ∧ (n11 = ((n0 * n10) + n9))))))))))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n0)) ∧ (n11 = ((n0 * n10) + n9))))))))))))))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end SiegelRadixrestrict
