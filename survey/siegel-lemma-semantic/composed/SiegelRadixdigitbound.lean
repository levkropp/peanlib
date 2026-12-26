import Replay

namespace SiegelRadixdigitbound
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n2
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n3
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
v n6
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
v n4
s 42
+ 43 2
v n10
= 44 45
imp 46 8
all 47
imp 48 8
s 12
+ 50 2
v n8
* 43 52
s 53
= 51 54
imp 55 8
all 56
imp 57 8
v n9
* 2 54
+ 60 12
= 59 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 58 66
imp 67 8
s 4
+ 69 2
* 43 25
s 71
= 70 72
imp 73 8
all 74
imp 75 8
v n7
* 2 72
+ 78 4
= 77 79
imp 80 8
all 81
imp 82 8
imp 83 8
imp 76 84
imp 85 8
s 43
* 87 25
s 88
= 24 89
imp 90 8
all 91
imp 92 8
* 2 89
+ 94 22
= 77 95
imp 96 8
all 97
imp 98 8
imp 99 8
imp 93 100
imp 101 8
v n11
= 51 103
imp 104 8
all 105
imp 106 8
* 45 22
+ 108 4
= 2 109
imp 110 8
imp 107 111
imp 112 8
imp 102 113
imp 86 114
imp 68 115
imp 49 116
all 117
all 118
all 119
all 120
imp 121 8
imp 41 122
imp 123 8
imp 124 8
imp 21 125
imp 126 8
= 70 52
imp 128 8
all 129
imp 130 8
* 69 25
s 132
= 24 133
imp 134 8
all 135
imp 136 8
* 2 133
+ 138 22
= 77 139
imp 140 8
all 141
imp 142 8
imp 143 8
imp 137 144
imp 145 8
= 24 59
imp 147 8
all 148
imp 149 8
imp 146 150
imp 131 151
all 152
all 153
imp 127 154
all 155
all 156
all 157
all 158
all 159
all 160
all 161"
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
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 25 5
imp 82 77
all 83
imp 84 77
s 17
+ 86 1
= 87 6
imp 88 77
all 89
imp 90 77
imp 85 91
all 92
all 93
= 1 0
imp 95 77
s 1
= 5 97
imp 98 77
all 99
imp 100 77
imp 96 101
all 102
= 5 1
imp 104 77
= 87 5
imp 106 77
all 107
imp 108 77
imp 105 109
imp 85 110
all 111
all 112
+ 39 1
= 114 6
imp 115 77
all 116
imp 117 77
all 118
v n3
s 120
= 7 121
imp 122 77
all 123
imp 124 77
* 121 1
+ 126 5
= 127 17
imp 128 77
all 129
imp 130 77
imp 131 77
imp 125 132
imp 133 77
imp 134 77
all 135
imp 136 77
all 137
all 138
* 86 120
s 140
= 7 141
imp 142 77
all 143
imp 144 77
* 141 1
+ 146 5
v n4
= 147 148
imp 149 77
all 150
imp 151 77
imp 152 77
imp 145 153
imp 154 77
* 1 141
+ 156 5
= 148 157
imp 158 77
all 159
imp 160 77
imp 161 77
imp 145 162
imp 163 77
imp 155 164
all 165
all 166
all 167
all 168
imp 164 77
all 170
imp 171 77
all 172
all 173
all 174
* 39 17
s 176
= 114 177
imp 178 77
all 179
imp 180 77
* 1 177
+ 182 0
= 120 183
imp 184 77
all 185
imp 186 77
imp 187 77
imp 181 188
imp 189 77
v n6
s 191
* 192 17
s 193
= 7 194
imp 195 77
all 196
imp 197 77
* 1 194
+ 199 5
= 120 200
imp 201 77
all 202
imp 203 77
imp 204 77
imp 198 205
imp 206 77
s 148
+ 208 1
v n10
= 209 210
imp 211 77
all 212
imp 213 77
+ 121 1
v n8
* 208 216
s 217
= 215 218
imp 219 77
all 220
imp 221 77
v n9
* 1 218
+ 224 120
= 223 225
imp 226 77
all 227
imp 228 77
imp 229 77
imp 222 230
imp 231 77
* 208 191
s 233
= 87 234
imp 235 77
all 236
imp 237 77
v n7
* 1 234
+ 240 17
= 239 241
imp 242 77
all 243
imp 244 77
imp 245 77
imp 238 246
imp 247 77
s 208
* 249 191
s 250
= 7 251
imp 252 77
all 253
imp 254 77
* 1 251
+ 256 5
= 239 257
imp 258 77
all 259
imp 260 77
imp 261 77
imp 255 262
imp 263 77
v n11
= 215 265
imp 266 77
all 267
imp 268 77
* 210 5
+ 270 17
= 1 271
imp 272 77
imp 269 273
imp 274 77
imp 264 275
imp 248 276
imp 232 277
imp 214 278
all 279
all 280
all 281
all 282
imp 283 77
imp 207 284
imp 285 77
imp 286 77
imp 190 287
imp 288 77
= 87 216
imp 290 77
all 291
imp 292 77
* 86 191
s 294
= 7 295
imp 296 77
all 297
imp 298 77
* 1 295
+ 300 5
= 239 301
imp 302 77
all 303
imp 304 77
imp 305 77
imp 299 306
imp 307 77
= 7 223
imp 309 77
all 310
imp 311 77
imp 308 312
imp 293 313
all 314
all 315
imp 289 316
all 317
all 318
all 319
all 320
all 321
all 322
all 323
hyp
intro 325
v n5
* 121 327
s 328
= 7 329
imp 330 77
all 331
imp 332 77
* 1 329
+ 334 5
= 191 335
imp 336 77
all 337
imp 338 77
imp 339 77
imp 333 340
imp 341 77
imp 342 77
all 343
imp 308 77
all 345
imp 346 77
= 216 157
imp 348 77
all 349
imp 350 77
imp 351 77
imp 145 352
imp 353 77
imp 354 77
all 355
imp 356 77
all 357
spec 174 148 325
spec 358 120 359
spec 347 5 360
= 87 210
imp 362 77
all 363
imp 364 77
imp 264 77
all 366
* 86 239
s 368
= 7 369
imp 370 77
all 371
imp 372 77
* 1 369
+ 374 5
= 216 375
imp 376 77
all 377
imp 378 77
imp 379 77
imp 373 380
imp 381 77
imp 382 77
all 383
imp 384 77
= 223 157
imp 386 77
all 387
imp 388 77
imp 389 77
imp 145 390
imp 391 77
imp 392 77
all 393
imp 394 77
all 395
spec 174 327 325
spec 396 148 397
spec 385 86 398
s 327
+ 400 1
= 401 265
imp 402 77
all 403
imp 404 77
* 400 223
s 406
= 209 407
imp 408 77
all 409
imp 410 77
* 1 407
+ 412 148
= 210 413
imp 414 77
all 415
imp 416 77
imp 417 77
imp 411 418
imp 419 77
* 400 239
s 421
= 215 422
imp 423 77
all 424
imp 425 77
* 1 422
+ 427 120
= 216 428
imp 429 77
all 430
imp 431 77
imp 432 77
imp 426 433
imp 434 77
s 400
* 436 239
s 437
= 7 438
imp 439 77
all 440
imp 441 77
* 1 438
+ 443 5
= 216 444
imp 445 77
all 446
imp 447 77
imp 448 77
imp 442 449
imp 450 77
v n12
= 209 452
imp 453 77
all 454
imp 455 77
* 265 17
+ 457 120
= 1 458
imp 459 77
imp 456 460
imp 461 77
imp 451 462
imp 435 463
imp 420 464
imp 405 465
+ 192 1
= 467 452
imp 468 77
all 469
imp 470 77
* 192 210
s 472
= 401 473
imp 474 77
all 475
imp 476 77
* 1 473
+ 478 327
= 265 479
imp 480 77
all 481
imp 482 77
imp 483 77
imp 477 484
imp 485 77
* 192 216
s 487
= 87 488
imp 489 77
all 490
imp 491 77
* 1 488
+ 493 17
= 223 494
imp 495 77
all 496
imp 497 77
imp 498 77
imp 492 499
imp 500 77
s 192
* 502 216
s 503
= 7 504
imp 505 77
all 506
imp 507 77
* 1 504
+ 509 5
= 223 510
imp 511 77
all 512
imp 513 77
imp 514 77
imp 508 515
imp 516 77
v n13
= 401 518
imp 519 77
all 520
imp 521 77
* 452 5
+ 523 148
= 1 524
imp 525 77
imp 522 526
imp 527 77
imp 517 528
imp 501 529
imp 486 530
imp 471 531
all 532
s 239
+ 534 1
= 535 518
imp 536 77
all 537
imp 538 77
* 534 265
s 540
= 215 541
imp 542 77
all 543
imp 544 77
* 1 541
+ 546 120
= 452 547
imp 548 77
all 549
imp 550 77
imp 551 77
imp 545 552
imp 553 77
* 534 223
s 555
= 87 556
imp 557 77
all 558
imp 559 77
* 1 556
+ 561 17
= 210 562
imp 563 77
all 564
imp 565 77
imp 566 77
imp 560 567
imp 568 77
s 534
* 570 223
s 571
= 7 572
imp 573 77
all 574
imp 575 77
* 1 572
+ 577 5
= 210 578
imp 579 77
all 580
imp 581 77
imp 582 77
imp 576 583
imp 584 77
v n14
= 215 586
imp 587 77
all 588
imp 589 77
* 518 5
+ 591 17
= 1 592
imp 593 77
imp 590 594
imp 595 77
imp 585 596
imp 569 597
imp 554 598
imp 539 599
all 600
all 601
= 209 586
imp 603 77
all 604
imp 605 77
* 208 452
s 607
= 215 608
imp 609 77
all 610
imp 611 77
* 1 608
+ 613 120
= 518 614
imp 615 77
all 616
imp 617 77
imp 618 77
imp 612 619
imp 620 77
* 208 210
s 622
= 87 623
imp 624 77
all 625
imp 626 77
* 1 623
+ 628 17
= 265 629
imp 630 77
all 631
imp 632 77
imp 633 77
imp 627 634
imp 635 77
* 249 210
s 637
= 7 638
imp 639 77
all 640
imp 641 77
* 1 638
+ 643 5
= 265 644
imp 645 77
all 646
imp 647 77
imp 648 77
imp 642 649
imp 650 77
v n15
= 215 652
imp 653 77
all 654
imp 655 77
* 586 5
+ 657 17
= 1 658
imp 659 77
imp 656 660
imp 661 77
imp 651 662
imp 636 663
imp 621 664
imp 606 665
all 666
all 667
all 668
spec 669 120 325
spec 602 17 670
spec 533 5 671
spec 466 1 672
mp 214 673 325
mp 232 674 325
mp 248 675 325
mp 264 676 325
mp 269 325 325
intro 678
intro 679
mp 274 677 680
intro 681
dne 682
mp 269 325 683
intro 684
gen 685
mp 367 399 686
intro 687
dne 688
mp 365 325 689
intro 690
gen 691
mp 344 361 692
intro 693
dne 694
intro 695
intro 696
gen 697
gen 698
intro 699
mp 283 325 325
intro 701
intro 702
mp 285 325 703
intro 704
dne 705
mp 283 700 706
intro 707
mp 207 325 325
intro 709
intro 710
mp 285 325 711
intro 712
dne 713
mp 207 708 714
intro 715
mp 286 325 325
intro 717
intro 718
mp 288 325 719
intro 720
dne 721
mp 286 716 722
intro 723
mp 190 325 325
intro 725
intro 726
mp 288 325 727
intro 728
dne 729
mp 190 724 730
intro 731
mp 289 732 325
intro 733
gen 734
gen 735
gen 736
gen 737
gen 738
gen 739
gen 740
mp 324 326 741
intro 742
imp 155 77
all 744
* 121 148
s 746
= 7 747
imp 748 77
all 749
imp 750 77
* 747 1
+ 752 5
= 753 17
imp 754 77
all 755
imp 756 77
imp 757 77
imp 751 758
imp 759 77
imp 760 77
all 761
imp 762 77
* 97 5
spec 138 764 325
spec 763 17 765
* 1 747
+ 767 5
= 327 768
imp 769 77
all 770
imp 771 77
imp 772 77
imp 751 773
imp 774 77
imp 775 77
all 776
imp 777 77
spec 776 1 325
= 753 327
imp 780 77
all 781
imp 782 77
imp 783 77
imp 751 784
imp 785 77
imp 786 775
* 86 327
s 788
= 7 789
imp 790 77
all 791
imp 792 77
* 789 1
+ 794 5
= 795 191
imp 796 77
all 797
imp 798 77
imp 799 77
imp 793 800
imp 801 77
* 1 789
+ 803 5
= 191 804
imp 805 77
all 806
imp 807 77
imp 808 77
imp 793 809
imp 810 77
imp 802 811
all 812
= 147 239
imp 814 77
all 815
imp 816 77
imp 817 77
imp 145 818
imp 819 77
= 239 157
imp 821 77
all 822
imp 823 77
imp 824 77
imp 145 825
imp 826 77
imp 820 827
all 828
all 829
spec 168 120 325
spec 830 17 831
spec 813 5 832
spec 787 1 833
mp 155 834 325
mp 164 779 835
intro 836
mp 778 325 837
intro 838
gen 839
mp 745 766 840
intro 841
dne 842
gen 843
gen 844
gen 845
mp 175 743 846
intro 847
mp 145 325 325
intro 849
intro 850
mp 154 325 851
intro 852
dne 853
mp 145 325 854
mp 152 325 325
intro 856
intro 857
mp 154 325 858
intro 859
dne 860
+ 767 17
= 327 862
imp 863 77
all 864
imp 865 77
spec 864 1 325
= 327 1
* 747 5
+ 869 17
+ 1 17
= 870 871
= 752 767
spec 54 141 325
spec 873 1 874
refl 147
law 876
subst 872 146 156 875 877
= 1 870
subst 879 147 148 325 877
subst 868 147 157 878 880
mp 158 867 881
intro 882
mp 866 325 883
intro 884
gen 885
mp 151 861 886
intro 887
dne 888
mp 161 855 889
intro 890
intro 891
gen 892
gen 893
gen 894
gen 895
mp 169 848 896
intro 897
= 127 86
imp 899 77
all 900
imp 901 77
imp 902 77
imp 125 903
imp 904 77
imp 905 77
all 906
imp 907 77
imp 137 908
all 909
= 7 86
imp 911 77
all 912
imp 913 77
* 86 1
+ 915 5
= 916 0
imp 917 77
all 918
imp 919 77
imp 920 77
imp 914 921
imp 922 77
imp 923 77
all 924
imp 925 77
ind 137
+ 46 0
= 928 0
imp 929 77
all 930
imp 931 77
imp 932 77
imp 118 933
imp 934 77
spec 924 0 325
spec 118 1 325
mp 118 325 937
* 97 0
+ 939 0
= 940 0
spec 930 0 325
* 6 0
+ 943 0
= 944 1
mul0 97
law 946
add0 939
law 948
subst 945 939 0 947 949
mp 941 942 950
intro 951
mp 932 938 952
intro 953
mp 935 936 954
intro 955
mp 926 927 956
= 7 208
imp 958 77
all 959
imp 960 77
* 208 1
+ 962 5
= 963 121
imp 964 77
all 965
imp 966 77
imp 967 77
imp 961 968
imp 969 77
imp 970 77
all 971
imp 972 77
mp 131 325 325
intro 974
intro 975
mp 133 325 976
intro 977
dne 978
= 7 400
imp 980 77
all 981
imp 982 77
* 400 1
+ 984 5
= 985 208
imp 986 77
all 987
imp 988 77
imp 989 77
imp 983 990
imp 991 77
imp 992 77
all 993
imp 994 77
= 6 121
imp 996 77
s 86
+ 998 1
= 999 208
imp 1000 77
all 1001
imp 1002 77
+ 962 86
= 1004 121
imp 1005 77
all 1006
imp 1007 77
imp 1008 77
imp 1003 1009
imp 1010 77
spec 993 6 325
= 87 208
imp 1013 77
all 1014
imp 1015 77
= 215 5
imp 1017 77
all 1018
imp 1019 77
= 86 1
imp 1021 77
s 121
+ 1023 1
= 1024 5
imp 1025 77
all 1026
imp 1027 77
imp 1022 1028
imp 1020 1029
spec 112 6 325
spec 1030 121 1031
mp 1016 1032 325
mp 997 1033 325
mp 1003 325 1034
+ 126 6
= 1036 86
spec 1006 1 325
* 208 5
+ 1039 86
= 1040 1
s 127
+ 1039 17
s 1043
= 1044 97
refl 1042
law 1046
subst 1045 127 17 325 1047
addS 126 5
law 1049
subst 1041 1042 86 1048 1050
mp 1037 1038 1051
intro 1052
mp 1008 1035 1053
intro 1054
mp 1011 1012 1055
intro 1056
mp 995 325 1057
intro 1058
= 114 208
imp 1060 77
all 1061
imp 1062 77
+ 962 0
= 1064 121
imp 1065 77
all 1066
imp 1067 77
imp 1068 77
imp 1063 1069
imp 1070 77
spec 993 0 325
spec 118 120 325
mp 1063 325 1073
* 121 97
+ 1075 0
= 1076 86
spec 1066 97 325
* 208 6
+ 1079 0
= 1080 1
+ 126 121
+ 1039 208
= 1083 1
+ 52 1
+ 52 86
= 1085 1086
= 1 208
= 1 86
refl 6
law 1090
subst 1089 6 121 325 1091
refl 121
law 1093
subst 1088 121 6 1092 1094
+ 46 6
refl 1096
law 1097
subst 1087 6 121 1095 1098
subst 1084 1036 86 1051 1099
mulS 121 1
law 1101
add0 1075
law 1103
subst 1081 1075 1082 1102 1104
subst 1081 1082 86 1100 1105
mp 1077 1078 1106
intro 1107
mp 1068 1074 1108
intro 1109
mp 1071 1072 1110
intro 1111
mp 995 325 1112
intro 1113
mp 997 1059 1114
intro 1115
dne 1116
mp 995 325 1117
intro 1118
gen 1119
mp 130 979 1120
intro 1121
dne 1122
intro 1123
mp 125 325 325
intro 1125
intro 1126
mp 133 325 1127
intro 1128
dne 1129
mp 125 1124 1130
mp 973 325 1131
intro 1132
gen 1133
mp 136 325 1134
intro 1135
dne 1136
intro 1137
gen 1138
mp 910 957 1139
gen 1140
mp 139 898 1141
intro 1142
imp 80 118
spec 93 0 325
spec 1144 1 1145
spec 80 1 325
mp 80 1146 1147
gen 1148
mp 119 1143 1149
intro 1150
= 215 17
imp 1152 77
all 1153
imp 1154 77
spec 102 1 325
mp 96 1156 325
= 209 120
imp 1158 77
all 1159
imp 1160 77
spec 1159 1 325
+ 208 5
= 1163 1
+ 120 5
= 1 120
+ 148 17
= 1 1167
refl 1165
law 1169
subst 1168 1165 17 325 1170
refl 17
law 1172
subst 1166 17 1165 1171 1173
+ 148 1
= 1163 1175
= 1 17
refl 5
law 1178
subst 1177 5 97 325 1179
+ 1 120
+ 39 1181
+ 120 97
+ 148 6
= 1 1184
= 1184 1
+ 120 114
+ 39 5
+ 148 1188
= 1189 1
+ 120 1
+ 39 1191
+ 148 5
+ 39 1193
= 1194 114
+ 1 148
= 1175 1196
spec 15 120 325
spec 1197 1 1198
refl 1192
law 1200
subst 1195 1191 1181 1199 1201
+ 148 114
+ 39 1175
= 1203 1204
+ 327 8
+ 327 1
+ 5 1207
= 1206 1208
all 1209
spec 34 120 325
spec 1210 39 1211
spec 1205 1 1212
subst 1190 1192 1182 1202 1213
= 1184 1175
= 6 1
+ 1 39
spec 15 1 325
spec 14 39 1218
+ 5 39
= 1 1220
= 1220 1
+ 1 0
s 1223
+ 5 0
s 1225
= 1226 97
add0 1
law 1228
refl 1224
law 1230
subst 1227 1223 1 1229 1231
addS 1 0
law 1233
subst 1222 1224 97 1232 1234
refl 1217
law 1236
subst 1221 1217 97 1235 1237
subst 1216 1217 114 1219 1238
refl 1183
law 1240
subst 1215 97 114 1239 1241
subst 1186 1187 1182 1214 1242
subst 1185 1183 1182 1243 1241
+ 39 120
+ 1245 1
+ 39 148
+ 1247 5
= 1248 1
+ 1247 1
= 1250 1204
+ 1188 1
+ 39 8
= 1252 1253
all 1254
spec 23 39 325
spec 1255 120 1256
spec 1251 1 1257
subst 1249 1192 1182 1202 1258
= 1163 13
= 208 1
+ 120 39
spec 1197 39 1198
+ 148 39
= 1 1264
= 1264 1
+ 120 0
s 1267
+ 148 0
s 1269
= 1270 97
add0 120
law 1272
refl 1268
law 1274
subst 1271 1267 120 1273 1275
addS 120 0
law 1277
subst 1266 1268 121 1276 1278
refl 1262
law 1280
subst 1265 1262 121 1279 1281
subst 1261 1262 1245 1263 1282
refl 215
law 1284
subst 1260 121 1245 1283 1285
subst 1164 1246 1182 1259 1286
subst 1164 1182 1183 1244 1287
subst 1176 97 5 1180 1288
subst 1164 1165 17 1174 1289
mp 1152 1162 1290
intro 1291
mp 1161 325 1292
intro 1293
gen 1294
mp 100 1157 1295
intro 1296
dne 1297
mp 1155 325 1298
intro 1299
= 17 5
= 120 1
= 120 1191
= 1 5
refl 1
law 1305
subst 1304 1 0 325 1306
= 1 1267
+ 17 0
add0 17
law 1310
refl 1309
law 1312
subst 1308 1309 17 1311 1313
subst 1303 0 1 1307 1314
subst 1302 25 5 325 1315
mp 1301 325 1316
intro 1317
dne 1318
mp 1155 325 1319
intro 1320
mp 96 1300 1321
intro 1322
dne 1323
mp 1155 325 1324
intro 1325
gen 1326
mp 84 325 1327
intro 1328
dne 1329
intro 1330
intro 1331
gen 1332
gen 1333
mp 113 1151 1334
intro 1335
= 97 0
imp 1337 77
= 6 97
imp 1339 77
all 1340
imp 1341 77
imp 1338 1342
imp 102 1343
all 1344
= 0 0
imp 1346 77
= 0 97
imp 1348 77
all 1349
imp 1350 77
imp 1347 1351
ind 102
refl 0
law 1354
mp 1346 325 1355
intro 1356
dne 1357
intro 1358
mp 1352 1353 1359
= 97 97
spec 1340 1 325
refl 97
law 1363
mp 1361 1362 1364
intro 1365
intro 1366
intro 1367
gen 1368
mp 1345 1360 1369
mp 103 1336 1370
intro 1371
= 215 86
imp 1373 77
all 1374
imp 1375 77
spec 1374 1 325
+ 121 5
= 1378 97
= 1 1165
refl 25
law 1381
subst 1380 25 5 325 1382
subst 1177 5 25 1383 1179
= 1378 1
+ 39 871
s 25
s 1165
= 1 1388
= 1388 1
+ 871 39
+ 5 120
+ 1392 39
= 1393 1
+ 39 17
+ 1 1395
+ 5 114
= 1397 1253
spec 34 1 325
spec 33 39 1399
spec 1398 17 1400
+ 17 39
+ 1 1402
+ 5 1262
= 1404 8
= 1191 1181
spec 15 17 325
spec 1406 39 1407
refl 1403
law 1409
subst 1405 1402 1395 1408 1410
+ 1392 1
+ 5 1191
= 1412 1413
spec 23 1 325
spec 22 17 1415
spec 1414 39 1416
subst 1394 1403 1396 1411 1417
subst 1394 1396 1386 1401 1418
s 871
= 1 1393
+ 871 0
s 1422
+ 1392 0
s 1424
= 1425 97
add0 871
law 1427
refl 1423
law 1429
subst 1426 1422 871 1428 1430
addS 871 0
law 1432
subst 1394 1423 1420 1431 1433
refl 1391
law 1435
subst 1421 1391 1420 1434 1436
= 1388 97
spec 1406 1 1407
refl 1387
law 1440
subst 1438 25 871 1439 1441
subst 1390 1420 1391 1437 1442
subst 1390 1391 1386 1419 1443
subst 1389 1387 1386 1444 1441
+ 1395 1
+ 1245 5
= 1447 1
+ 39 25
+ 39 1165
= 1450 114
refl 1449
law 1452
subst 1451 25 871 1439 1453
= 1246 1192
spec 1255 17 1256
spec 1455 1 1456
subst 1448 1449 1386 1454 1457
= 1378 13
= 121 1
= 1 1262
= 1262 1
s 1309
= 1268 97
refl 1463
law 1465
subst 1464 1309 17 1311 1466
addS 17 0
law 1468
subst 1462 1463 86 1467 1469
refl 1402
law 1471
subst 1461 1402 86 1470 1472
subst 1460 1402 1395 1408 1473
refl 87
law 1475
subst 1459 86 1395 1474 1476
subst 1385 1446 1386 1458 1477
subst 1385 1386 1387 1445 1478
subst 1379 25 5 1384 1479
mp 88 1377 1480
intro 1481
mp 1376 325 1482
intro 1483
gen 1484
mp 84 325 1485
intro 1486
dne 1487
intro 1488
gen 1489
gen 1490
mp 94 1372 1491
intro 1492
spec 78 1 325
spec 3 1 325
mp 3 1494 1495
intro 1496
gen 1497
mp 81 1493 1498
intro 1499
* 57 97
* 5 97
* 17 1502
= 1501 1503
imp 72 1504
all 1505
* 47 0
* 1 0
* 5 1508
= 1507 1509
ind 72
* 57 0
= 1512 1
= 0 1
* 5 0
* 17 0
= 1516 58
= 1 1515
mul0 1
law 1519
refl 1508
law 1521
subst 1518 1508 0 1520 1522
refl 1515
law 1524
subst 1517 0 1508 1523 1525
= 1 1516
mul0 5
law 1528
subst 1527 1515 0 1529 1525
subst 1514 1515 1509 1526 1530
mul0 47
law 1532
subst 1513 0 1509 1531 1533
mp 1510 1511 1534
* 120 17
* 1536 6
= 1537 1
+ 70 57
* 1536 5
+ 1540 1536
= 1541 1
+ 71 57
* 120 57
+ 1544 1536
= 1545 1
+ 47 5
* 17 1547
+ 57 17
* 120 1549
* 120 1
= 1550 1551
* 17 6
= 1 1553
mulS 5 1
law 1555
refl 1502
law 1557
subst 1554 1502 1547 1556 1558
refl 1548
law 1560
subst 1552 1547 1502 1559 1561
= 1 1550
+ 57 1
* 120 1564
+ 1544 1551
= 1565 1566
* 148 8
* 148 5
* 148 1
+ 1569 1570
= 1568 1571
all 1572
spec 62 17 325
spec 1573 47 1574
spec 1567 5 1575
subst 1563 1548 1543 1576 1561
subst 1546 1548 1503 1562 1577
+ 1 1536
= 1541 1579
refl 1539
law 1581
subst 1580 70 71 325 1582
subst 1542 1543 1503 1578 1583
mulS 57 1
law 1585
subst 1538 1539 1503 1584 1586
intro 1587
gen 1588
mp 1506 1535 1589
gen 1590
gen 1591
mp 75 1500 1592
intro 1593
+ 120 17
* 1595 5
= 1596 1
* 1 18
* 5 1595
= 1599 1
* 1 17
+ 1601 52
* 5 120
* 5 17
+ 1603 1604
= 1605 1
+ 58 52
* 120 5
+ 1608 1604
+ 1608 1
= 1609 1610
spec 54 1 325
spec 53 5 1612
refl 1607
law 1614
subst 1611 52 47 1613 1615
+ 1 1604
= 1605 1617
spec 53 17 1612
refl 1602
law 1620
subst 1618 1601 58 1619 1621
subst 1606 1607 65 1616 1622
* 5 1191
+ 1603 47
= 1624 1625
spec 62 1 325
spec 61 17 1627
spec 1626 5 1628
subst 1600 1602 65 1623 1629
* 1595 1
* 1 1595
= 1631 1632
spec 54 18 325
spec 1633 1 1634
subst 1597 1598 65 1630 1635
gen 1636
gen 1637
gen 1638
mp 69 1594 1639
intro 1640
+ 5 97
* 17 1642
* 17 97
+ 57 1644
= 1643 1645
imp 60 1646
all 1647
* 5 1223
+ 47 1515
= 1649 1650
ind 60
* 17 1225
= 1653 1
= 57 1
+ 47 0
+ 57 0
= 1657 1564
refl 1656
law 1659
subst 1658 0 1515 1530 1660
= 1 1657
add0 47
law 1663
subst 1662 1656 47 1664 1660
subst 1655 1656 1650 1661 1665
= 1653 58
refl 1649
law 1668
subst 1667 1223 1 1229 1669
subst 1654 47 1650 1666 1670
mp 1651 1652 1671
+ 17 6
* 120 1673
= 1674 1
* 17 9
s 18
* 120 1677
= 1678 1
+ 56 17
* 120 18
+ 1681 120
= 1682 1
+ 59 17
+ 1536 1608
+ 1685 120
= 1686 1
+ 58 17
+ 57 1688
+ 1608 120
+ 1536 1690
+ 1536 1
= 1691 1692
* 120 6
= 1 1694
mulS 17 1
law 1696
refl 1644
law 1698
subst 1695 1644 1688 1697 1699
refl 1689
law 1701
subst 1693 1688 1644 1700 1702
+ 1685 1
+ 1536 1610
= 1704 1705
* 148 120
+ 1707 5
+ 1708 1
+ 1707 8
= 1709 1710
all 1711
spec 23 57 325
spec 1712 58 1713
spec 1706 17 1714
subst 1687 1689 1645 1703 1715
= 1682 1181
refl 1680
law 1718
subst 1717 56 59 325 1719
subst 1683 1684 1645 1716 1720
mulS 17 8
law 1722
subst 1679 1680 1645 1721 1723
= 1674 1551
addS 5 1
law 1726
refl 1643
law 1728
subst 1725 1642 9 1727 1729
subst 1675 1676 1645 1724 1730
intro 1731
gen 1732
mp 1648 1672 1733
gen 1734
gen 1735
mp 63 1641 1736
intro 1737
= 1502 764
imp 53 1739
all 1740
= 1508 36
ind 53
= 1515 1
* 0 5
= 1 1745
spec 37 1 325
refl 36
law 1748
subst 1746 36 0 1747 1749
subst 1744 0 36 1750 1520
mp 1742 1743 1751
= 1553 1
= 1549 1
+ 52 5
* 6 17
= 1 1756
spec 50 1 325
spec 49 5 1758
refl 764
law 1760
subst 1757 764 1755 1759 1761
= 1549 871
refl 1547
law 1764
subst 1763 47 52 325 1765
subst 1754 1755 764 1762 1766
subst 1753 1547 764 1767 1556
intro 1768
gen 1769
mp 1741 1752 1770
gen 1771
mp 55 1738 1772
intro 1773
* 6 97
+ 1502 97
= 1775 1776
imp 49 1777
all 1778
+ 1508 0
= 939 1780
ind 49
= 943 1
+ 1515 0
= 1 1784
add0 1508
law 1786
refl 1780
law 1788
subst 1785 1780 1508 1787 1789
subst 1514 1508 1780 1790 1523
subst 1783 0 1780 1791 947
mp 1781 1782 1792
* 86 6
= 1794 1
* 86 5
+ 1796 86
= 1797 1
+ 48 6
+ 57 5
+ 1800 86
= 1801 1
+ 48 5
s 1803
+ 1800 17
s 1805
= 1806 1
+ 1547 1
s 1808
+ 1549 5
s 1810
= 1811 1
+ 1547 97
+ 1549 6
+ 1 6
= 1814 1815
refl 1813
law 1817
subst 1816 1547 1502 1559 1818
= 1 1814
addS 1547 1
law 1821
subst 1820 1813 1809 1822 1818
subst 1812 1813 1776 1819 1823
= 1806 97
+ 1800 1
+ 1564 5
= 1826 1827
+ 1536 5
+ 1829 1
+ 1692 5
= 1830 1831
all 1832
spec 29 47 325
spec 1833 1 1834
spec 1828 5 1835
refl 1804
law 1837
subst 1825 1803 1808 1836 1838
subst 1807 1809 1776 1824 1839
addS 48 5
law 1841
subst 1802 1804 1776 1840 1842
+ 1 86
= 1797 1844
subst 1845 46 48 325 1098
subst 1798 1799 1776 1843 1846
mulS 6 1
law 1848
subst 1795 1096 1776 1847 1849
intro 1850
gen 1851
mp 1779 1793 1852
gen 1853
mp 51 1774 1854
intro 1855
* 39 97
= 1857 97
imp 44 1858
all 1859
* 39 0
= 1861 0
ind 44
mul0 39
law 1864
mp 1862 1863 1865
* 39 6
= 1867 1
+ 43 39
* 39 5
+ 1870 39
= 1871 1
+ 43 0
s 1873
+ 1870 0
s 1875
= 1876 1
s 43
s 1870
= 1879 97
refl 1878
law 1881
subst 1880 43 1 325 1882
= 1876 97
add0 43
law 1885
refl 1874
law 1887
subst 1884 1873 43 1886 1888
subst 1877 1878 97 1883 1889
addS 43 0
law 1891
subst 1872 1874 97 1890 1892
mulS 39 1
law 1894
subst 1868 1869 97 1893 1895
intro 1896
gen 1897
mp 1860 1866 1898
mp 45 1856 1899
intro 1900
* 5 39
= 1902 1
+ 1508 1
+ 1515 5
= 1905 1
= 1905 13
refl 1904
law 1908
subst 1907 1508 0 1520 1909
subst 1906 2 1 1495 1910
mulS 1 0
law 1912
subst 1903 1904 1 1911 1913
gen 1914
mp 42 1901 1915
intro 1916
* 0 97
= 1918 0
imp 37 1919
all 1920
* 0 0
= 1922 0
ind 37
mul0 0
law 1925
mp 1923 1924 1926
* 0 6
= 1928 1
+ 36 0
+ 1745 0
= 1931 1
add0 36
law 1933
subst 1932 36 0 325 1934
mulS 0 1
law 1936
subst 1929 1930 0 1935 1937
intro 1938
gen 1939
mp 1921 1927 1940
mp 38 1917 1941
intro 1942
+ 120 18
= 1944 1
+ 1595 5
= 1946 1
+ 5 17
+ 1948 1
+ 17 120
+ 1950 1
+ 17 1191
= 1951 1952
+ 1165 1
+ 120 8
= 1954 1955
all 1956
spec 23 5 325
spec 1957 17 1958
spec 1953 1 1959
= 1946 13
spec 1406 5 1407
refl 19
law 1963
subst 1961 18 1948 1962 1964
subst 1947 1949 31 1960 1965
= 1 1946
+ 1595 1
+ 120 25
= 1968 1969
+ 1193 1
+ 148 8
= 1971 1972
all 1973
spec 23 17 325
spec 1974 5 1975
spec 1970 1 1976
subst 1967 19 20 1977 1964
subst 1945 19 31 1966 1978
gen 1979
gen 1980
gen 1981
mp 35 1943 1982
intro 1983
+ 17 13
+ 1165 17
= 1 1986
spec 1974 1 1975
spec 1956 5 1988
refl 26
law 1990
subst 1987 26 1985 1989 1991
= 1944 1191
= 25 871
spec 15 5 325
spec 1994 1 1995
refl 20
law 1997
subst 1993 8 13 1996 1998
subst 1945 1985 26 1992 1999
subst 1947 20 26 2000 1977
gen 2001
gen 2002
gen 2003
mp 30 1984 2004
intro 2005
+ 18 97
+ 17 1642
= 2007 2008
imp 21 2009
all 2010
+ 8 0
+ 5 1223
= 2012 2013
ind 21
+ 18 0
= 2016 1
= 18 25
= 1 1225
refl 1223
law 2020
subst 2019 1223 1 1229 2021
refl 8
law 2023
subst 2018 1 1223 2022 2024
add0 8
law 2026
subst 2017 8 2013 2025 2027
mp 2014 2015 2028
+ 1595 6
= 2030 1
s 19
s 1946
= 2033 1
s 20
s 1944
= 2036 1
+ 17 9
+ 120 1677
= 2039 1191
= 1 1673
refl 1642
law 2042
subst 2041 1642 9 1727 2043
refl 2038
law 2045
subst 2040 9 1642 2044 2046
= 1 2039
addS 17 8
law 2049
subst 2048 2038 2035 2050 2046
subst 2037 2038 2008 2047 2051
= 2033 97
refl 2032
law 2054
subst 2053 19 20 325 2055
subst 2034 2035 2008 2052 2056
addS 18 1
law 2058
subst 2031 2032 2008 2057 2059
intro 2060
gen 2061
mp 2011 2029 2062
gen 2063
gen 2064
mp 24 2006 2065
intro 2066
+ 97 5
= 1642 2068
imp 14 2069
all 2070
= 1223 2
ind 14
= 1225 1
+ 0 5
= 1 2075
refl 2
law 2077
subst 2076 2 1 1495 2078
subst 2074 1 2 2079 1229
mp 2072 2073 2080
= 1673 1
= 1677 1
s 13
+ 6 17
= 1 2085
spec 11 1 325
spec 10 5 2087
refl 2068
law 2089
subst 2086 2068 2084 2088 2090
= 1677 97
refl 9
law 2093
subst 2092 8 13 325 2094
subst 2083 2084 2068 2091 2095
subst 2082 9 2068 2096 1727
intro 2097
gen 2098
mp 2071 2081 2099
gen 2100
mp 16 2067 2101
intro 2102
+ 6 97
s 1642
= 2104 2105
imp 10 2106
all 2107
+ 97 0
= 2109 1224
ind 10
+ 6 0
= 2112 1
subst 1339 1 1223 2022 1364
add0 97
law 2115
subst 2113 97 1224 2114 2116
mp 2110 2111 2117
+ 86 6
= 2119 1
s 7
+ 86 5
s 2122
= 2123 1
s 9
s 1677
= 2126 97
refl 2125
law 2128
subst 2127 9 1642 2044 2129
= 2123 97
refl 2121
law 2132
subst 2131 7 9 325 2133
subst 2124 2125 2105 2130 2134
addS 6 1
law 2136
subst 2120 2121 2105 2135 2137
intro 2138
gen 2139
mp 2108 2118 2140
gen 2141
mp 12 2103 2142
intro 2143
+ 0 97
= 2145 97
imp 3 2146
all 2147
+ 0 0
= 2149 0
ind 3
add0 0
law 2152
mp 2150 2151 2153
+ 0 6
= 2155 1
s 2
s 2075
= 2158 97
refl 2157
law 2160
subst 2159 2 1 325 2161
addS 0 1
law 2163
subst 2156 2157 97 2162 2164
intro 2165
gen 2166
mp 2148 2154 2167
mp 4 2144 2168"
run_cmd PeanisMeta.Checked.install ``target ``certificate `SiegelRadixdigitbound.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n7) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n0) → False)) → False) → ((n10 = ((n0 * n9) + n8)) → False)) → False))))))))) → False)) → False) → False)) → False) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n7) * n5))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n0)) ∧ (n10 = ((n0 * n9) + n8))))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)))))))))))))) :=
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
end SiegelRadixdigitbound
