import Replay
import EisensteinSignSolutionLinked
import EisensteinCubeunitFormal
import EisensteinSignFormal
import EisensteinLinearFormal
import EisensteinCubeGraphLinked
import EisensteinLambdaGraphFormal
import EisensteinSignBaseFormal
namespace Peanlib.EisensteinSignSolutionFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (EisensteinSignSolutionLinked.target))))))
def expectedFullTarget : Form :=
  peanis_table% "v n27
z
+ 0 1
v n26
+ 3 1
= 2 4
v n25
+ 6 1
v n24
+ 8 1
= 7 9
bot
imp 10 11
imp 5 12
imp 13 11
imp 14 11
v n3
* 1 16
s 1
v n2
* 18 19
+ 17 20
v n1
* 1 22
v n0
* 18 24
+ 23 25
+ 21 26
v n30
+ 27 28
* 18 16
* 1 19
+ 30 31
* 18 22
* 1 24
+ 33 34
+ 32 35
v n31
+ 36 37
= 29 38
+ 26 32
+ 40 26
v n28
+ 41 42
+ 35 21
+ 44 35
v n29
+ 45 46
= 43 47
imp 48 11
imp 39 49
imp 50 11
imp 51 11
all 52
imp 53 11
imp 54 11
all 55
imp 56 11
imp 57 11
all 58
imp 59 11
imp 60 11
all 61
imp 62 11
v n38
+ 27 64
v n39
+ 36 66
= 65 67
v n36
+ 41 69
v n37
+ 45 71
= 70 72
imp 73 11
imp 68 74
imp 75 11
imp 76 11
all 77
imp 78 11
imp 79 11
all 80
imp 81 11
imp 82 11
all 83
imp 84 11
imp 85 11
all 86
imp 87 11
imp 88 11
v n34
+ 27 90
v n35
+ 36 92
= 91 93
v n32
+ 41 95
v n33
+ 45 97
= 96 98
imp 99 11
imp 94 100
imp 101 11
imp 102 11
all 103
imp 104 11
imp 105 11
all 106
imp 107 11
imp 108 11
all 109
imp 110 11
imp 111 11
all 112
imp 113 11
imp 114 11
v n7
v n43
* 116 117
v n6
v n42
* 119 120
+ 118 121
v n4
v n41
* 123 124
v n5
v n40
* 126 127
+ 125 128
+ 122 129
* 16 66
* 19 64
+ 131 132
* 24 71
* 22 69
+ 134 135
+ 133 136
+ 130 137
+ 138 1
* 119 117
* 116 120
+ 140 141
* 126 124
* 123 127
+ 143 144
+ 142 145
* 19 66
* 16 64
+ 147 148
* 22 71
* 24 69
+ 150 151
+ 149 152
+ 146 153
+ 154 18
= 139 155
* 116 124
* 119 127
+ 157 158
* 126 117
* 123 120
+ 160 161
+ 159 162
+ 163 129
* 16 71
* 19 69
+ 165 166
* 22 66
* 24 64
+ 168 169
+ 167 170
+ 171 136
+ 164 172
+ 173 1
* 119 124
* 116 127
+ 175 176
* 123 117
* 126 120
+ 178 179
+ 177 180
+ 181 145
* 19 71
* 16 69
+ 183 184
* 24 66
* 22 64
+ 186 187
+ 185 188
+ 189 152
+ 182 190
+ 191 1
= 174 192
imp 193 11
imp 156 194
imp 195 11
imp 196 11
all 197
imp 198 11
imp 199 11
all 200
imp 201 11
imp 202 11
all 203
imp 204 11
imp 205 11
all 206
imp 207 11
imp 208 11
all 209
imp 210 11
imp 211 11
all 212
imp 213 11
imp 214 11
all 215
imp 216 11
imp 217 11
all 218
imp 219 11
v n15
* 221 16
v n14
* 223 19
+ 222 224
v n12
* 226 22
v n13
* 228 24
+ 227 229
+ 225 230
+ 231 1
* 223 16
* 221 19
+ 233 234
* 228 22
* 226 24
+ 236 237
+ 235 238
+ 239 18
= 232 240
* 221 22
* 223 24
+ 242 243
* 228 16
* 226 19
+ 245 246
+ 244 247
+ 248 230
+ 249 1
* 223 22
* 221 24
+ 251 252
* 226 16
* 228 19
+ 254 255
+ 253 256
+ 257 238
+ 258 1
= 250 259
imp 260 11
imp 241 261
imp 262 11
imp 263 11
all 264
imp 265 11
imp 266 11
all 267
imp 268 11
imp 269 11
all 270
imp 271 11
imp 272 11
all 273
imp 274 11
v n11
* 276 16
v n10
* 278 19
+ 277 279
v n8
* 281 22
v n9
* 283 24
+ 282 284
+ 280 285
+ 286 1
* 278 16
* 276 19
+ 288 289
* 283 22
* 281 24
+ 291 292
+ 290 293
+ 294 18
= 287 295
* 276 22
* 278 24
+ 297 298
* 283 16
* 281 19
+ 300 301
+ 299 302
+ 303 285
+ 304 1
* 278 22
* 276 24
+ 306 307
* 281 16
* 283 19
+ 309 310
+ 308 311
+ 312 293
+ 313 1
= 305 314
imp 315 11
imp 296 316
imp 317 11
imp 318 11
all 319
imp 320 11
imp 321 11
all 322
imp 323 11
imp 324 11
all 325
imp 326 11
imp 327 11
all 328
imp 329 11
* 116 16
* 119 19
+ 331 332
* 123 22
* 126 24
+ 334 335
+ 333 336
+ 337 1
* 119 16
* 116 19
+ 339 340
* 126 22
* 123 24
+ 342 343
+ 341 344
+ 345 18
= 338 346
* 116 22
* 119 24
+ 348 349
* 126 16
* 123 19
+ 351 352
+ 350 353
+ 354 336
+ 355 1
* 119 22
* 116 24
+ 357 358
* 123 16
* 126 19
+ 360 361
+ 359 362
+ 363 344
+ 364 1
= 356 365
imp 366 11
imp 347 367
imp 368 11
imp 369 11
all 370
imp 371 11
imp 372 11
all 373
imp 374 11
imp 375 11
all 376
imp 377 11
imp 378 11
all 379
imp 380 11
* 117 117
* 120 120
+ 382 383
* 127 124
* 124 127
+ 385 386
+ 384 387
+ 388 19
* 120 117
* 117 120
+ 390 391
* 124 124
* 127 127
+ 393 394
+ 392 395
+ 396 16
= 389 397
* 117 124
* 120 127
+ 399 400
* 124 117
* 127 120
+ 402 403
+ 401 404
+ 405 387
+ 406 24
* 120 124
* 117 127
+ 408 409
* 127 117
* 124 120
+ 411 412
+ 410 413
+ 414 395
+ 415 22
= 407 416
imp 417 11
imp 398 418
imp 419 11
* 16 117
* 19 120
+ 421 422
* 24 124
* 22 127
+ 424 425
+ 423 426
+ 427 3
* 19 117
* 16 120
+ 429 430
* 22 124
* 24 127
+ 432 433
+ 431 434
+ 435 0
= 428 436
* 16 124
* 19 127
+ 438 439
* 22 117
* 24 120
+ 441 442
+ 440 443
+ 444 426
+ 445 8
* 19 124
* 16 127
+ 447 448
* 24 117
* 22 120
+ 450 451
+ 449 452
+ 453 434
+ 454 6
= 446 455
imp 456 11
imp 437 457
imp 458 11
imp 459 11
imp 420 460
imp 461 11
imp 462 11
all 463
imp 464 11
imp 465 11
all 466
imp 467 11
imp 468 11
all 469
imp 470 11
imp 471 11
all 472
imp 473 11
* 66 66
* 64 64
+ 475 476
* 69 71
* 71 69
+ 478 479
+ 477 480
+ 481 19
* 64 66
* 66 64
+ 483 484
* 71 71
* 69 69
+ 486 487
+ 485 488
+ 489 16
= 482 490
* 66 71
* 64 69
+ 492 493
* 71 66
* 69 64
+ 495 496
+ 494 497
+ 498 480
+ 499 24
* 64 71
* 66 69
+ 501 502
* 69 66
* 71 64
+ 504 505
+ 503 506
+ 507 488
+ 508 22
= 500 509
imp 510 11
imp 491 511
imp 512 11
v n22
+ 137 514
v n23
+ 153 516
= 515 517
v n20
+ 172 519
v n21
+ 190 521
= 520 522
imp 523 11
imp 518 524
imp 525 11
imp 526 11
imp 513 527
imp 528 11
imp 529 11
all 530
imp 531 11
imp 532 11
all 533
imp 534 11
imp 535 11
all 536
imp 537 11
imp 538 11
all 539
imp 540 11
* 92 92
* 90 90
+ 542 543
* 95 97
* 97 95
+ 545 546
+ 544 547
+ 548 19
* 90 92
* 92 90
+ 550 551
* 97 97
* 95 95
+ 553 554
+ 552 555
+ 556 16
= 549 557
* 92 97
* 90 95
+ 559 560
* 97 92
* 95 90
+ 562 563
+ 561 564
+ 565 547
+ 566 24
* 90 97
* 92 95
+ 568 569
* 95 92
* 97 90
+ 571 572
+ 570 573
+ 574 555
+ 575 22
= 567 576
imp 577 11
imp 558 578
imp 579 11
* 16 92
* 19 90
+ 581 582
* 24 97
* 22 95
+ 584 585
+ 583 586
v n18
+ 587 588
* 19 92
* 16 90
+ 590 591
* 22 97
* 24 95
+ 593 594
+ 592 595
v n19
+ 596 597
= 589 598
* 16 97
* 19 95
+ 600 601
* 22 92
* 24 90
+ 603 604
+ 602 605
+ 606 586
v n16
+ 607 608
* 19 97
* 16 95
+ 610 611
* 24 92
* 22 90
+ 613 614
+ 612 615
+ 616 595
v n17
+ 617 618
= 609 619
imp 620 11
imp 599 621
imp 622 11
imp 623 11
imp 580 624
imp 625 11
imp 626 11
all 627
imp 628 11
imp 629 11
all 630
imp 631 11
imp 632 11
all 633
imp 634 11
imp 635 11
all 636
imp 637 11
* 1 66
* 18 64
+ 639 640
* 1 71
* 18 69
+ 642 643
+ 641 644
+ 645 3
* 18 66
* 1 64
+ 647 648
* 18 71
* 1 69
+ 650 651
+ 649 652
+ 653 0
= 646 654
+ 644 649
+ 656 644
+ 657 8
+ 652 641
+ 659 652
+ 660 6
= 658 661
imp 662 11
imp 655 663
imp 664 11
* 1 116
* 1 119
+ 666 667
* 1 126
* 18 123
+ 669 670
+ 668 671
* 672 597
* 18 126
* 1 123
+ 674 675
+ 668 676
* 677 588
+ 673 678
+ 669 675
* 18 119
+ 666 681
+ 680 682
+ 683 676
* 684 618
* 18 116
+ 686 667
+ 680 687
+ 688 671
* 689 608
+ 685 690
+ 679 691
+ 21 35
* 693 221
+ 32 26
* 695 223
+ 694 696
+ 35 32
+ 698 26
* 699 228
+ 26 21
+ 701 35
* 702 226
+ 700 703
+ 697 704
+ 692 705
s 18
s 707
* 708 516
* 1 514
+ 709 710
* 1 521
s 708
s 713
s 714
* 715 519
+ 712 716
+ 711 717
* 276 718
* 1 516
* 708 514
+ 720 721
* 715 521
* 1 519
+ 723 724
+ 722 725
* 278 726
+ 719 727
* 708 521
+ 729 724
* 715 516
+ 731 710
+ 730 732
+ 733 717
* 281 734
* 708 519
+ 712 736
* 715 514
+ 720 738
+ 737 739
+ 740 725
* 283 741
+ 735 742
+ 728 743
+ 706 744
* 677 597
* 672 588
+ 746 747
* 689 618
* 684 608
+ 749 750
+ 748 751
* 695 221
* 693 223
+ 753 754
* 702 228
* 699 226
+ 756 757
+ 755 758
+ 752 759
* 278 718
* 276 726
+ 761 762
* 283 734
* 281 741
+ 764 765
+ 763 766
+ 760 767
= 745 768
* 672 618
* 677 608
+ 770 771
* 689 597
* 684 588
+ 773 774
+ 772 775
+ 776 691
* 693 228
* 695 226
+ 778 779
* 702 221
* 699 223
+ 781 782
+ 780 783
+ 784 704
+ 777 785
* 276 734
* 278 741
+ 787 788
* 283 718
* 281 726
+ 790 791
+ 789 792
+ 793 743
+ 786 794
* 677 618
* 672 608
+ 796 797
* 684 597
* 689 588
+ 799 800
+ 798 801
+ 802 751
* 695 228
* 693 226
+ 804 805
* 699 221
* 702 223
+ 807 808
+ 806 809
+ 810 758
+ 803 811
* 278 734
* 276 741
+ 813 814
* 281 718
* 283 726
+ 816 817
+ 815 818
+ 819 766
+ 812 820
= 795 821
imp 822 11
imp 769 823
imp 824 11
+ 117 1
+ 120 1
= 826 827
+ 124 1
+ 127 1
= 829 830
imp 831 11
imp 828 832
imp 833 11
imp 834 11
v n54
+ 27 836
v n55
+ 36 838
= 837 839
v n52
+ 41 841
v n53
+ 45 843
= 842 844
imp 845 11
imp 840 846
imp 847 11
imp 848 11
all 849
imp 850 11
imp 851 11
all 852
imp 853 11
imp 854 11
all 855
imp 856 11
imp 857 11
all 858
imp 859 11
imp 860 11
+ 27 588
+ 36 597
= 862 863
+ 41 608
+ 45 618
= 865 866
imp 867 11
imp 864 868
imp 869 11
imp 870 11
all 871
imp 872 11
imp 873 11
all 874
imp 875 11
imp 876 11
all 877
imp 878 11
imp 879 11
all 880
imp 881 11
imp 882 11
v n46
+ 27 884
v n47
+ 36 886
= 885 887
v n44
+ 41 889
v n45
+ 45 891
= 890 892
imp 893 11
imp 888 894
imp 895 11
imp 896 11
all 897
imp 898 11
imp 899 11
all 900
imp 901 11
imp 902 11
all 903
imp 904 11
imp 905 11
all 906
imp 907 11
v n59
* 116 909
v n58
* 119 911
+ 910 912
v n57
* 123 914
v n56
* 126 916
+ 915 917
+ 913 918
* 16 516
* 19 514
+ 920 921
* 24 521
* 22 519
+ 923 924
+ 922 925
+ 919 926
+ 927 1
* 119 909
* 116 911
+ 929 930
* 126 914
* 123 916
+ 932 933
+ 931 934
* 19 516
* 16 514
+ 936 937
* 22 521
* 24 519
+ 939 940
+ 938 941
+ 935 942
+ 943 18
= 928 944
* 116 914
* 119 916
+ 946 947
* 126 909
* 123 911
+ 949 950
+ 948 951
+ 952 918
* 16 521
* 19 519
+ 954 955
* 22 516
* 24 514
+ 957 958
+ 956 959
+ 960 925
+ 953 961
+ 962 1
* 119 914
* 116 916
+ 964 965
* 123 909
* 126 911
+ 967 968
+ 966 969
+ 970 934
* 19 521
* 16 519
+ 972 973
* 24 516
* 22 514
+ 975 976
+ 974 977
+ 978 941
+ 971 979
+ 980 1
= 963 981
imp 982 11
imp 945 983
imp 984 11
imp 985 11
all 986
imp 987 11
imp 988 11
all 989
imp 990 11
imp 991 11
all 992
imp 993 11
imp 994 11
all 995
imp 996 11
imp 997 11
all 998
imp 999 11
imp 1000 11
all 1001
imp 1002 11
imp 1003 11
all 1004
imp 1005 11
imp 1006 11
all 1007
imp 1008 11
* 838 838
* 836 836
+ 1010 1011
* 841 843
* 843 841
+ 1013 1014
+ 1012 1015
+ 1016 19
* 836 838
* 838 836
+ 1018 1019
* 843 843
* 841 841
+ 1021 1022
+ 1020 1023
+ 1024 16
= 1017 1025
* 838 843
* 836 841
+ 1027 1028
* 843 838
* 841 836
+ 1030 1031
+ 1029 1032
+ 1033 1015
+ 1034 24
* 836 843
* 838 841
+ 1036 1037
* 841 838
* 843 836
+ 1039 1040
+ 1038 1041
+ 1042 1023
+ 1043 22
= 1035 1044
imp 1045 11
imp 1026 1046
imp 1047 11
* 16 838
* 19 836
+ 1049 1050
* 24 843
* 22 841
+ 1052 1053
+ 1051 1054
+ 1055 64
* 19 838
* 16 836
+ 1057 1058
* 22 843
* 24 841
+ 1060 1061
+ 1059 1062
+ 1063 66
= 1056 1064
* 16 843
* 19 841
+ 1066 1067
* 22 838
* 24 836
+ 1069 1070
+ 1068 1071
+ 1072 1054
+ 1073 69
* 19 843
* 16 841
+ 1075 1076
* 24 838
* 22 836
+ 1078 1079
+ 1077 1080
+ 1081 1062
+ 1082 71
= 1074 1083
imp 1084 11
imp 1065 1085
imp 1086 11
imp 1087 11
imp 1048 1088
imp 1089 11
imp 1090 11
all 1091
imp 1092 11
imp 1093 11
all 1094
imp 1095 11
imp 1096 11
all 1097
imp 1098 11
imp 1099 11
all 1100
imp 1101 11
* 597 597
* 588 588
+ 1103 1104
* 608 618
* 618 608
+ 1106 1107
+ 1105 1108
+ 1109 19
* 588 597
* 597 588
+ 1111 1112
* 618 618
* 608 608
+ 1114 1115
+ 1113 1116
+ 1117 16
= 1110 1118
* 597 618
* 588 608
+ 1120 1121
* 618 597
* 608 588
+ 1123 1124
+ 1122 1125
+ 1126 1108
+ 1127 24
* 588 618
* 597 608
+ 1129 1130
* 608 597
* 618 588
+ 1132 1133
+ 1131 1134
+ 1135 1116
+ 1136 22
= 1128 1137
imp 1138 11
imp 1119 1139
imp 1140 11
* 16 597
* 19 588
+ 1142 1143
* 24 618
* 22 608
+ 1145 1146
+ 1144 1147
+ 1148 278
* 19 597
* 16 588
+ 1150 1151
* 22 618
* 24 608
+ 1153 1154
+ 1152 1155
+ 1156 276
= 1149 1157
* 16 618
* 19 608
+ 1159 1160
* 22 597
* 24 588
+ 1162 1163
+ 1161 1164
+ 1165 1147
+ 1166 281
* 19 618
* 16 608
+ 1168 1169
* 24 597
* 22 588
+ 1171 1172
+ 1170 1173
+ 1174 1155
+ 1175 283
= 1167 1176
imp 1177 11
imp 1158 1178
imp 1179 11
imp 1180 11
imp 1141 1181
imp 1182 11
imp 1183 11
all 1184
imp 1185 11
imp 1186 11
all 1187
imp 1188 11
imp 1189 11
all 1190
imp 1191 11
imp 1192 11
all 1193
imp 1194 11
* 886 886
* 884 884
+ 1196 1197
* 889 891
* 891 889
+ 1199 1200
+ 1198 1201
+ 1202 19
* 884 886
* 886 884
+ 1204 1205
* 891 891
* 889 889
+ 1207 1208
+ 1206 1209
+ 1210 16
= 1203 1211
* 886 891
* 884 889
+ 1213 1214
* 891 886
* 889 884
+ 1216 1217
+ 1215 1218
+ 1219 1201
+ 1220 24
* 884 891
* 886 889
+ 1222 1223
* 889 886
* 891 884
+ 1225 1226
+ 1224 1227
+ 1228 1209
+ 1229 22
= 1221 1230
imp 1231 11
imp 1212 1232
imp 1233 11
* 16 886
* 19 884
+ 1235 1236
* 24 891
* 22 889
+ 1238 1239
+ 1237 1240
+ 1241 119
* 19 886
* 16 884
+ 1243 1244
* 22 891
* 24 889
+ 1246 1247
+ 1245 1248
+ 1249 116
= 1242 1250
* 16 891
* 19 889
+ 1252 1253
* 22 886
* 24 884
+ 1255 1256
+ 1254 1257
+ 1258 1240
+ 1259 123
* 19 891
* 16 889
+ 1261 1262
* 24 886
* 22 884
+ 1264 1265
+ 1263 1266
+ 1267 1248
+ 1268 126
= 1260 1269
imp 1270 11
imp 1251 1271
imp 1272 11
imp 1273 11
imp 1234 1274
imp 1275 11
imp 1276 11
all 1277
imp 1278 11
imp 1279 11
all 1280
imp 1281 11
imp 1282 11
all 1283
imp 1284 11
imp 1285 11
all 1286
imp 1287 11
+ 92 116
+ 1289 294
+ 90 119
+ 1291 286
= 1290 1292
+ 97 126
+ 1294 313
+ 95 123
+ 1296 304
= 1295 1297
imp 1298 11
imp 1293 1299
imp 1300 11
imp 1301 11
imp 1288 1302
imp 1303 11
imp 1304 11
imp 1195 1305
imp 1306 11
imp 1307 11
imp 1102 1308
imp 1309 11
imp 1310 11
imp 275 1311
imp 1312 11
imp 1313 11
imp 1009 1314
imp 1315 11
imp 1316 11
imp 908 1317
imp 1318 11
imp 1319 11
imp 883 1320
imp 1321 11
imp 1322 11
imp 861 1323
imp 1324 11
imp 1325 11
imp 835 1326
imp 1327 11
imp 1328 11
all 1329
imp 1330 11
imp 1331 11
all 1332
imp 1333 11
imp 1334 11
all 1335
imp 1336 11
imp 1337 11
all 1338
imp 1339 11
imp 1340 11
all 1341
imp 1342 11
imp 1343 11
all 1344
imp 1345 11
imp 1346 11
all 1347
imp 1348 11
imp 1349 11
all 1350
imp 1351 11
imp 1352 11
all 1353
imp 1354 11
imp 1355 11
all 1356
imp 1357 11
imp 1358 11
all 1359
imp 1360 11
imp 1361 11
all 1362
imp 1363 11
imp 1364 11
all 1365
imp 1366 11
imp 1367 11
all 1368
imp 1369 11
imp 1370 11
all 1371
imp 1372 11
imp 1373 11
all 1374
imp 1375 11
imp 825 1376
imp 665 1377
imp 638 1378
imp 541 1379
imp 474 1380
imp 381 1381
imp 330 1382
imp 275 1383
imp 220 1384
imp 115 1385
imp 89 1386
imp 63 1387
imp 15 1388
all 1389
all 1390
all 1391
all 1392
all 1393
all 1394
all 1395
all 1396
all 1397
all 1398
all 1399
all 1400
all 1401
all 1402
all 1403
all 1404
all 1405
all 1406
all 1407
all 1408
all 1409
all 1410
all 1411
all 1412
all 1413
all 1414
all 1415
all 1416
all 1417
all 1418
all 1419
all 1420
all 1421
all 1422
all 1423
all 1424
all 1425
all 1426
all 1427
all 1428"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinSignSolutionLinked.target = (.imp Peanlib.EisensteinCubeunitFormal.fullTarget (.imp Peanlib.EisensteinSignFormal.fullTarget (.imp Peanlib.EisensteinLinearFormal.fullTarget (.imp EisensteinCubeGraphLinked.target (.imp Peanlib.EisensteinLambdaGraphFormal.fullTarget (.imp Peanlib.EisensteinSignBaseFormal.fullTarget fullTarget)))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.EisensteinCubeunitFormal.fullTarget (.imp Peanlib.EisensteinSignFormal.fullTarget (.imp Peanlib.EisensteinLinearFormal.fullTarget (.imp EisensteinCubeGraphLinked.target (.imp Peanlib.EisensteinLambdaGraphFormal.fullTarget (.imp Peanlib.EisensteinSignBaseFormal.fullTarget fullTarget)))))) := terminalExact ▸ EisensteinSignSolutionLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.EisensteinCubeunitFormal.fullTarget)
    Peanlib.EisensteinCubeunitFormal.fullPA.2.1 h0 Peanlib.EisensteinCubeunitFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.EisensteinSignFormal.fullTarget)
    Peanlib.EisensteinSignFormal.fullPA.2.1 h1 Peanlib.EisensteinSignFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.EisensteinLinearFormal.fullTarget)
    Peanlib.EisensteinLinearFormal.fullPA.2.1 h2 Peanlib.EisensteinLinearFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := EisensteinCubeGraphLinked.target)
    EisensteinCubeGraphLinked.paProof.2.1 h3 EisensteinCubeGraphLinked.paProof.2.2
  have h5 := Derives.app (m := .pa) (a := Peanlib.EisensteinLambdaGraphFormal.fullTarget)
    Peanlib.EisensteinLambdaGraphFormal.fullPA.2.1 h4 Peanlib.EisensteinLambdaGraphFormal.fullDerivation
  have h6 := Derives.app (m := .pa) (a := Peanlib.EisensteinSignBaseFormal.fullTarget)
    Peanlib.EisensteinSignBaseFormal.fullPA.2.1 h5 Peanlib.EisensteinSignBaseFormal.fullDerivation
  exact h6
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinSignSolutionFormal

#print axioms Peanlib.EisensteinSignSolutionFormal.fullTargetExact
#print axioms Peanlib.EisensteinSignSolutionFormal.fullDerivation
#print axioms Peanlib.EisensteinSignSolutionFormal.fullPA
#print axioms Peanlib.EisensteinSignSolutionFormal.exportedNegative
