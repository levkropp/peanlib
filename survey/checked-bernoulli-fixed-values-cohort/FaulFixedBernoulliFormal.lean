import Replay
import FaulFixedBernoulliLinked
import FaulUniformBundleTotalFormal
import FaulUniformConvProjectLinked
import FaulFixedRowBalance1Formal
import FaulFixedRowBalance2Formal
import FaulFixedRowBalance3Formal
import FaulFixedRowBalance4Formal
import FaulFixedRowBalance5Formal
import FaulFixedSolve0Linked
import FaulFixedSolve1Linked
import FaulFixedSolve2Linked
import FaulFixedSolve3Linked
import FaulFixedSolve4Linked
namespace Peanlib.FaulFixedBernoulliFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulFixedBernoulliLinked.target))))))))))))
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
z
s 4
s 5
s 6
s 7
s 8
= 3 9
bot
imp 10 11
all 12
imp 13 11
v n2
s 15
+ 16 2
v n6
* 1 18
s 19
= 17 20
imp 21 11
all 22
imp 23 11
v n7
* 2 20
+ 26 15
= 25 27
imp 28 11
all 29
imp 30 11
imp 31 11
imp 24 32
imp 33 11
v n1
s 35
+ 36 2
v n4
* 1 38
s 39
= 37 40
imp 41 11
all 42
imp 43 11
v n5
* 2 40
+ 46 35
= 45 47
imp 48 11
all 49
imp 50 11
imp 51 11
imp 44 52
imp 53 11
* 35 2
= 55 4
+ 6 2
* 5 35
s 58
= 57 59
imp 60 11
all 61
imp 62 11
* 2 59
+ 64 5
= 15 65
imp 66 11
all 67
imp 68 11
imp 69 11
imp 63 70
imp 71 11
v n10
s 73
= 17 74
imp 75 11
all 76
imp 77 11
* 16 0
s 79
= 37 80
imp 81 11
all 82
imp 83 11
* 2 80
+ 85 35
= 38 86
imp 87 11
all 88
imp 89 11
imp 90 11
imp 84 91
imp 92 11
* 16 35
s 94
+ 95 2
s 16
* 97 0
s 98
= 96 99
imp 100 11
all 101
imp 102 11
* 2 99
+ 104 94
= 38 105
imp 106 11
all 107
imp 108 11
imp 109 11
imp 103 110
imp 111 11
imp 93 112
imp 78 113
all 114
all 115
s 45
+ 117 2
v n8
s 119
s 120
* 121 35
s 122
= 118 123
imp 124 11
all 125
imp 126 11
* 2 123
+ 128 45
= 15 129
imp 130 11
all 131
imp 132 11
imp 133 11
imp 127 134
imp 135 11
imp 136 11
imp 116 137
imp 138 11
imp 139 11
imp 72 140
imp 141 11
imp 142 11
all 143
imp 144 11
imp 145 11
all 146
imp 147 11
+ 5 2
= 149 59
imp 150 11
all 151
imp 152 11
+ 64 4
= 15 154
imp 155 11
all 156
imp 157 11
imp 158 11
imp 153 159
imp 160 11
s 38
+ 162 2
* 120 35
s 164
= 163 165
imp 166 11
all 167
imp 168 11
* 2 165
+ 170 38
= 15 171
imp 172 11
all 173
imp 174 11
imp 175 11
imp 169 176
imp 177 11
v n9
= 37 179
imp 180 11
all 181
imp 182 11
= 17 40
imp 184 11
all 185
imp 186 11
+ 46 15
= 45 188
imp 189 11
all 190
imp 191 11
imp 192 11
imp 187 193
imp 194 11
v n16
* 117 196
s 197
= 17 198
imp 199 11
all 200
imp 201 11
v n17
* 2 198
+ 204 15
= 203 205
imp 206 11
all 207
imp 208 11
imp 209 11
imp 202 210
imp 211 11
v n21
= 17 213
imp 214 11
all 215
imp 216 11
imp 217 113
all 218
all 219
s 18
+ 221 2
v n19
s 223
* 224 35
s 225
= 222 226
imp 227 11
all 228
imp 229 11
* 2 226
+ 231 18
= 15 232
imp 233 11
all 234
imp 235 11
imp 236 11
imp 230 237
imp 238 11
imp 239 11
imp 220 240
imp 241 11
imp 242 11
imp 72 243
imp 244 11
imp 245 11
all 246
imp 247 11
imp 248 11
all 249
imp 250 11
v n13
s 252
= 17 253
imp 254 11
all 255
imp 256 11
imp 257 113
all 258
all 259
v n11
s 261
s 262
* 263 35
s 264
= 118 265
imp 266 11
all 267
imp 268 11
* 2 265
+ 270 45
= 15 271
imp 272 11
all 273
imp 274 11
imp 275 11
imp 269 276
imp 277 11
imp 278 11
imp 260 279
imp 280 11
imp 281 11
imp 72 282
imp 283 11
imp 284 11
all 285
imp 286 11
imp 287 11
all 288
imp 289 11
= 15 4
= 35 4
imp 291 292
= 149 0
imp 294 11
all 295
imp 296 11
= 37 38
imp 298 11
all 299
imp 300 11
* 0 15
+ 302 2
= 303 38
imp 304 11
imp 301 305
imp 306 11
imp 307 11
all 308
imp 309 11
imp 297 310
imp 311 11
imp 293 312
imp 313 11
s 203
s 315
+ 316 2
= 317 179
imp 318 11
all 319
imp 320 11
= 2 4
imp 321 322
+ 179 2
= 324 315
imp 325 11
all 326
imp 327 11
v n12
+ 329 0
v n20
s 331
= 330 332
v n25
s 334
= 17 335
imp 336 11
all 337
imp 338 11
imp 339 113
all 340
all 341
v n23
s 343
s 344
* 345 35
s 346
= 118 347
imp 348 11
all 349
imp 350 11
* 2 347
+ 352 45
= 15 353
imp 354 11
all 355
imp 356 11
imp 357 11
imp 351 358
imp 359 11
imp 360 11
imp 342 361
imp 362 11
imp 363 11
imp 72 364
imp 365 11
imp 366 11
all 367
imp 368 11
imp 369 11
all 370
imp 371 11
= 17 203
imp 373 11
all 374
imp 375 11
imp 376 113
all 377
all 378
v n15
s 380
* 381 35
s 382
= 163 383
imp 384 11
all 385
imp 386 11
* 2 383
+ 388 38
= 15 389
imp 390 11
all 391
imp 392 11
imp 393 11
imp 387 394
imp 395 11
imp 396 11
imp 379 397
imp 398 11
imp 399 11
imp 72 400
imp 401 11
imp 402 11
all 403
imp 404 11
imp 405 11
all 406
imp 407 11
= 17 119
imp 409 11
all 410
imp 411 11
imp 412 113
all 413
all 414
* 221 35
s 416
= 3 417
imp 418 11
all 419
imp 420 11
* 2 417
+ 422 0
= 15 423
imp 424 11
all 425
imp 426 11
imp 427 11
imp 421 428
imp 429 11
imp 430 11
imp 415 431
imp 432 11
imp 433 11
imp 72 434
imp 435 11
imp 436 11
all 437
imp 438 11
imp 439 11
all 440
imp 441 11
* 55 38
= 443 15
imp 444 11
imp 442 445
imp 446 11
imp 447 11
imp 408 448
imp 449 11
imp 450 11
imp 372 451
imp 452 11
imp 453 11
imp 333 454
imp 455 11
imp 456 11
all 457
imp 458 11
imp 459 11
all 460
imp 461 11
imp 462 11
all 463
imp 464 11
imp 465 11
all 466
imp 467 11
imp 328 468
imp 469 11
imp 323 470
imp 471 11
= 38 55
imp 473 11
imp 472 474
imp 475 11
imp 476 11
imp 314 477
imp 478 11
imp 479 11
imp 290 480
imp 481 11
imp 482 11
imp 251 483
imp 484 11
imp 485 11
all 486
imp 487 11
imp 488 11
all 489
imp 490 11
imp 491 11
all 492
imp 493 11
imp 494 11
all 495
imp 496 11
* 2 35
= 15 498
imp 499 11
imp 497 500
imp 501 11
imp 502 11
imp 212 503
imp 504 11
imp 505 11
all 506
imp 507 11
imp 508 11
all 509
imp 510 11
+ 15 35
s 512
+ 513 2
s 1
* 515 38
s 516
= 514 517
imp 518 11
all 519
imp 520 11
* 2 517
+ 522 512
= 45 523
imp 524 11
all 525
imp 526 11
imp 527 11
imp 521 528
imp 529 11
imp 530 11
imp 511 531
imp 532 11
imp 533 11
imp 195 534
imp 535 11
imp 536 11
all 537
imp 538 11
imp 539 11
all 540
imp 541 11
imp 183 542
all 543
imp 544 11
imp 178 545
imp 546 11
imp 547 11
imp 161 548
imp 549 11
imp 550 11
all 551
imp 552 11
imp 553 11
all 554
imp 555 11
= 3 165
imp 557 11
all 558
imp 559 11
+ 170 0
= 15 561
imp 562 11
all 563
imp 564 11
imp 565 11
imp 560 566
imp 567 11
v n14
* 117 569
s 570
= 17 571
imp 572 11
all 573
imp 574 11
* 2 571
+ 576 15
= 380 577
imp 578 11
all 579
imp 580 11
imp 581 11
imp 575 582
imp 583 11
imp 584 503
imp 585 11
imp 586 11
all 587
imp 588 11
imp 589 11
all 590
imp 591 11
imp 592 531
imp 593 11
imp 594 11
imp 195 595
imp 596 11
imp 597 11
all 598
imp 599 11
imp 600 11
all 601
imp 602 11
imp 183 603
all 604
imp 605 11
imp 568 606
imp 607 11
imp 608 11
imp 161 609
imp 610 11
imp 611 11
all 612
imp 613 11
imp 614 11
all 615
imp 616 11
+ 38 35
+ 15 2
+ 0 619
= 618 620
imp 621 11
imp 617 622
imp 623 11
imp 624 11
imp 556 625
imp 626 11
imp 627 11
imp 148 628
imp 629 11
imp 630 11
all 631
imp 632 11
imp 633 11
all 634
imp 635 11
imp 636 11
all 637
imp 638 11
imp 639 11
imp 56 640
imp 641 11
imp 54 642
imp 34 643
imp 14 644
all 645
all 646
all 647
= 17 9
imp 649 11
all 650
imp 651 11
* 16 223
s 653
= 37 654
imp 655 11
all 656
imp 657 11
* 2 654
+ 659 35
= 331 660
imp 661 11
all 662
imp 663 11
imp 664 11
imp 658 665
imp 666 11
imp 652 113
all 668
all 669
s 25
+ 671 2
s 9
* 673 35
s 674
= 672 675
imp 676 11
all 677
imp 678 11
* 2 675
+ 680 25
= 15 681
imp 682 11
all 683
imp 684 11
imp 685 11
imp 679 686
imp 687 11
imp 688 11
imp 670 689
imp 690 11
imp 691 11
imp 72 692
imp 693 11
imp 694 11
all 695
imp 696 11
imp 697 11
all 698
imp 699 11
= 17 262
imp 701 11
all 702
imp 703 11
imp 704 113
all 705
all 706
s 179
s 708
* 709 35
s 710
= 222 711
imp 712 11
all 713
imp 714 11
* 2 711
+ 716 18
= 15 717
imp 718 11
all 719
imp 720 11
imp 721 11
imp 715 722
imp 723 11
imp 724 11
imp 707 725
imp 726 11
imp 727 11
imp 72 728
imp 729 11
imp 730 11
all 731
imp 732 11
imp 733 11
all 734
imp 735 11
= 0 4
imp 737 291
= 149 38
imp 739 11
all 740
imp 741 11
= 37 45
imp 743 11
all 744
imp 745 11
* 38 0
+ 747 2
= 748 45
imp 749 11
imp 746 750
imp 751 11
imp 752 11
all 753
imp 754 11
imp 742 755
imp 756 11
imp 738 757
imp 758 11
= 672 25
imp 760 11
all 761
imp 762 11
imp 763 292
+ 25 2
= 765 25
imp 766 11
all 767
imp 768 11
+ 73 0
= 770 73
= 17 380
imp 772 11
all 773
imp 774 11
imp 775 113
all 776
all 777
* 253 35
s 779
= 118 780
imp 781 11
all 782
imp 783 11
* 2 780
+ 785 45
= 15 786
imp 787 11
all 788
imp 789 11
imp 790 11
imp 784 791
imp 792 11
imp 793 11
imp 778 794
imp 795 11
imp 796 11
imp 72 797
imp 798 11
imp 799 11
all 800
imp 801 11
imp 802 11
all 803
imp 804 11
= 163 780
imp 806 11
all 807
imp 808 11
+ 785 38
= 15 810
imp 811 11
all 812
imp 813 11
imp 814 11
imp 809 815
imp 816 11
imp 817 11
imp 778 818
imp 819 11
imp 820 11
imp 72 821
imp 822 11
imp 823 11
all 824
imp 825 11
imp 826 11
all 827
imp 828 11
* 55 45
= 830 15
imp 831 11
imp 442 832
imp 833 11
imp 834 11
imp 829 835
imp 836 11
imp 837 11
imp 805 838
imp 839 11
imp 840 11
imp 771 841
imp 842 11
imp 843 11
all 844
imp 845 11
imp 846 11
all 847
imp 848 11
imp 849 11
all 850
imp 851 11
imp 852 11
all 853
imp 854 11
imp 769 855
imp 856 11
imp 764 857
imp 858 11
* 671 73
s 860
= 37 861
imp 862 11
all 863
imp 864 11
* 2 861
+ 866 35
= 261 867
imp 868 11
all 869
imp 870 11
imp 871 11
imp 865 872
imp 873 11
* 15 35
* 875 2
= 45 876
imp 877 11
imp 874 878
imp 879 11
imp 880 11
imp 859 881
imp 882 11
imp 883 11
imp 759 884
imp 885 11
imp 886 11
imp 736 887
imp 888 11
imp 889 11
imp 700 890
imp 891 11
imp 892 11
all 893
imp 894 11
imp 895 11
all 896
imp 897 11
imp 898 11
all 899
imp 900 11
imp 901 11
all 902
imp 903 11
imp 904 11
all 905
imp 906 11
imp 667 907
imp 652 908
all 909
all 910
* 16 203
s 912
= 37 913
imp 914 11
all 915
imp 916 11
v n18
* 2 913
+ 919 35
= 918 920
imp 921 11
all 922
imp 923 11
imp 924 11
imp 917 925
imp 926 11
* 671 119
s 928
= 37 929
imp 930 11
all 931
imp 932 11
* 2 929
+ 934 35
= 179 935
imp 936 11
all 937
imp 938 11
imp 939 11
imp 933 940
imp 941 11
imp 942 878
imp 943 11
imp 944 11
imp 859 945
imp 946 11
imp 947 11
imp 759 948
imp 949 11
imp 950 11
imp 736 951
imp 952 11
imp 953 11
imp 700 954
imp 955 11
imp 956 11
all 957
imp 958 11
imp 959 11
all 960
imp 961 11
imp 962 11
all 963
imp 964 11
imp 965 11
all 966
imp 967 11
imp 968 11
all 969
imp 970 11
imp 927 971
imp 652 972
all 973
all 974
s 213
+ 976 2
= 977 675
imp 978 11
all 979
imp 980 11
+ 680 213
= 15 982
imp 983 11
all 984
imp 985 11
imp 986 11
imp 981 987
imp 988 11
imp 989 11
imp 670 990
imp 991 11
imp 992 11
imp 72 993
imp 994 11
imp 995 11
all 996
imp 997 11
imp 998 11
all 999
imp 1000 11
+ 0 2
= 1002 9
imp 1003 11
all 1004
imp 1005 11
* 117 35
s 1007
= 163 1008
imp 1009 11
all 1010
imp 1011 11
* 2 1008
+ 1013 38
= 15 1014
imp 1015 11
all 1016
imp 1017 11
imp 1018 11
imp 1012 1019
imp 1020 11
= 37 18
imp 1022 11
all 1023
imp 1024 11
v n27
* 117 1026
s 1027
= 17 1028
imp 1029 11
all 1030
imp 1031 11
v n28
* 2 1028
+ 1034 15
= 1033 1035
imp 1036 11
all 1037
imp 1038 11
imp 1039 11
imp 1032 1040
imp 1041 11
+ 74 2
= 1043 45
imp 1044 11
all 1045
imp 1046 11
imp 1047 322
+ 45 2
= 1049 73
imp 1050 11
all 1051
imp 1052 11
+ 119 0
= 1054 252
= 17 918
imp 1056 11
all 1057
imp 1058 11
imp 1059 113
all 1060
all 1061
s 196
* 1063 35
s 1064
= 118 1065
imp 1066 11
all 1067
imp 1068 11
* 2 1065
+ 1070 45
= 15 1071
imp 1072 11
all 1073
imp 1074 11
imp 1075 11
imp 1069 1076
imp 1077 11
imp 1078 11
imp 1062 1079
imp 1080 11
imp 1081 11
imp 72 1082
imp 1083 11
imp 1084 11
all 1085
imp 1086 11
imp 1087 11
all 1088
imp 1089 11
= 17 252
imp 1091 11
all 1092
imp 1093 11
imp 1094 113
all 1095
all 1096
* 262 35
s 1098
= 163 1099
imp 1100 11
all 1101
imp 1102 11
* 2 1099
+ 1104 38
= 15 1105
imp 1106 11
all 1107
imp 1108 11
imp 1109 11
imp 1103 1110
imp 1111 11
imp 1112 11
imp 1097 1113
imp 1114 11
imp 1115 11
imp 72 1116
imp 1117 11
imp 1118 11
all 1119
imp 1120 11
imp 1121 11
all 1122
imp 1123 11
imp 1124 448
imp 1125 11
imp 1126 11
imp 1090 1127
imp 1128 11
imp 1129 11
imp 1055 1130
imp 1131 11
imp 1132 11
all 1133
imp 1134 11
imp 1135 11
all 1136
imp 1137 11
imp 1138 11
all 1139
imp 1140 11
imp 1141 11
all 1142
imp 1143 11
imp 1053 1144
imp 1145 11
imp 1048 1146
imp 1147 11
= 15 55
imp 1149 11
imp 1148 1150
imp 1151 11
imp 1152 11
imp 1042 1153
imp 1154 11
imp 1155 11
all 1156
imp 1157 11
imp 1158 11
all 1159
imp 1160 11
imp 1161 531
imp 1162 11
imp 1163 11
imp 195 1164
imp 1165 11
imp 1166 11
all 1167
imp 1168 11
imp 1169 11
all 1170
imp 1171 11
imp 1025 1172
all 1173
imp 1174 11
imp 1021 1175
imp 1176 11
imp 1177 11
imp 161 1178
imp 1179 11
imp 1180 11
all 1181
imp 1182 11
imp 1183 11
all 1184
imp 1185 11
= 3 1008
imp 1187 11
all 1188
imp 1189 11
+ 1013 0
= 15 1191
imp 1192 11
all 1193
imp 1194 11
imp 1195 11
imp 1190 1196
imp 1197 11
* 117 334
s 1199
= 17 1200
imp 1201 11
all 1202
imp 1203 11
v n26
* 2 1200
+ 1206 15
= 1205 1207
imp 1208 11
all 1209
imp 1210 11
imp 1211 11
imp 1204 1212
imp 1213 11
imp 1214 1153
imp 1215 11
imp 1216 11
all 1217
imp 1218 11
imp 1219 11
all 1220
imp 1221 11
imp 1222 531
imp 1223 11
imp 1224 11
imp 195 1225
imp 1226 11
imp 1227 11
all 1228
imp 1229 11
imp 1230 11
all 1231
imp 1232 11
imp 1025 1233
all 1234
imp 1235 11
imp 1198 1236
imp 1237 11
imp 1238 11
imp 161 1239
imp 1240 11
imp 1241 11
all 1242
imp 1243 11
imp 1244 11
all 1245
imp 1246 11
* 15 213
+ 2 1248
= 35 1249
imp 1247 1250
imp 1186 1251
imp 1006 1252
all 1253
all 1254
all 1255
imp 1256 11
imp 1001 1257
imp 1258 11
imp 1259 11
imp 975 1260
imp 1261 11
imp 1262 11
imp 911 1263
imp 1264 11
imp 1265 11
imp 648 1266
imp 1267 11
imp 1268 11
all 1269
imp 1270 11
imp 1271 11
all 1272
imp 1273 11
imp 1274 11
all 1275
imp 1276 11
imp 1277 11
all 1278
imp 1279 11
* 5 252
s 1281
= 1043 1282
imp 1283 11
all 1284
imp 1285 11
* 2 1282
+ 1287 73
= 569 1288
imp 1289 11
all 1290
imp 1291 11
imp 1292 11
imp 1286 1293
imp 1294 11
+ 708 2
* 6 252
s 1297
= 1296 1298
imp 1299 11
all 1300
imp 1301 11
* 2 1298
+ 1303 179
= 569 1304
imp 1305 11
all 1306
imp 1307 11
imp 1308 11
imp 1302 1309
imp 1310 11
+ 120 2
* 7 252
s 1313
= 1312 1314
imp 1315 11
all 1316
imp 1317 11
* 2 1314
+ 1319 119
= 569 1320
imp 1321 11
all 1322
imp 1323 11
imp 1324 11
imp 1318 1325
imp 1326 11
* 8 252
s 1328
= 672 1329
imp 1330 11
all 1331
imp 1332 11
* 2 1329
+ 1334 25
= 569 1335
imp 1336 11
all 1337
imp 1338 11
imp 1339 11
imp 1333 1340
imp 1341 11
* 9 252
s 1343
= 222 1344
imp 1345 11
all 1346
imp 1347 11
* 2 1344
+ 1349 18
= 569 1350
imp 1351 11
all 1352
imp 1353 11
imp 1354 11
imp 1348 1355
imp 1356 11
* 5 261
s 1358
= 118 1359
imp 1360 11
all 1361
imp 1362 11
* 2 1359
+ 1364 45
= 329 1365
imp 1366 11
all 1367
imp 1368 11
imp 1369 11
imp 1363 1370
imp 1371 11
* 6 261
s 1373
= 163 1374
imp 1375 11
all 1376
imp 1377 11
* 2 1374
+ 1379 38
= 329 1380
imp 1381 11
all 1382
imp 1383 11
imp 1384 11
imp 1378 1385
imp 1386 11
* 7 261
s 1388
= 3 1389
imp 1390 11
all 1391
imp 1392 11
* 2 1389
+ 1394 0
= 329 1395
imp 1396 11
all 1397
imp 1398 11
imp 1399 11
imp 1393 1400
imp 1401 11
* 8 261
s 1403
= 17 1404
imp 1405 11
all 1406
imp 1407 11
* 2 1404
+ 1409 15
= 329 1410
imp 1411 11
all 1412
imp 1413 11
imp 1414 11
imp 1408 1415
imp 1416 11
* 9 261
s 1418
= 37 1419
imp 1420 11
all 1421
imp 1422 11
* 2 1419
+ 1424 35
= 329 1425
imp 1426 11
all 1427
imp 1428 11
imp 1429 11
imp 1423 1430
imp 1431 11
+ 38 569
= 179 1433
* 6 119
* 6 0
+ 1436 569
= 1435 1437
* 673 25
* 673 15
+ 1440 569
= 1439 1441
= 18 35
s 673
s 1444
s 1445
s 1446
s 1447
s 1448
s 1449
s 1450
s 1451
s 1452
s 1453
s 1454
s 1455
s 1456
s 1457
s 1458
s 1459
s 1460
s 1461
s 1462
s 1463
s 1464
s 1465
s 1466
* 1467 45
+ 1468 569
* 1467 2
= 1469 1470
imp 1471 11
imp 1443 1472
imp 1473 11
imp 1474 11
imp 1442 1475
imp 1476 11
imp 1477 11
imp 1438 1478
imp 1479 11
imp 1480 11
imp 1434 1481
imp 1482 11
imp 1483 11
imp 1432 1484
imp 1485 11
imp 1486 11
imp 1417 1487
imp 1488 11
imp 1489 11
imp 1402 1490
imp 1491 11
imp 1492 11
imp 1387 1493
imp 1494 11
imp 1495 11
imp 1372 1496
imp 1497 11
imp 1498 11
imp 1357 1499
imp 1500 11
imp 1501 11
imp 1342 1502
imp 1503 11
imp 1504 11
imp 1327 1505
imp 1506 11
imp 1507 11
imp 1311 1508
imp 1509 11
imp 1510 11
imp 1295 1511
imp 1512 11
imp 1513 11
imp 1280 1514
imp 1515 11
imp 1516 11
all 1517
imp 1518 11
imp 1519 11
all 1520
imp 1521 11
imp 1522 11
all 1523
imp 1524 11
imp 1525 11
all 1526
imp 1527 11
imp 1528 11
all 1529
imp 1530 11
imp 1531 11
all 1532
imp 1533 11
imp 1534 11
all 1535
imp 1536 11
imp 1537 11
all 1538
imp 1539 11
imp 1540 11
all 1541
imp 1542 11
imp 1543 11
all 1544
imp 1545 11
imp 1546 11
all 1547
imp 1548 11
imp 1549 11
all 1550
imp 1551 11
imp 1552 11
all 1553
imp 1554 11
imp 1555 11
all 1556
imp 1557 11
imp 1558 11
all 1559
imp 1560 11"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedBernoulliLinked.target = (.imp Peanlib.FaulUniformBundleTotalFormal.fullTarget (.imp FaulUniformConvProjectLinked.target (.imp Peanlib.FaulFixedRowBalance1Formal.fullTarget (.imp Peanlib.FaulFixedRowBalance2Formal.fullTarget (.imp Peanlib.FaulFixedRowBalance3Formal.fullTarget (.imp Peanlib.FaulFixedRowBalance4Formal.fullTarget (.imp Peanlib.FaulFixedRowBalance5Formal.fullTarget (.imp FaulFixedSolve0Linked.target (.imp FaulFixedSolve1Linked.target (.imp FaulFixedSolve2Linked.target (.imp FaulFixedSolve3Linked.target (.imp FaulFixedSolve4Linked.target fullTarget)))))))))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulUniformBundleTotalFormal.fullTarget (.imp FaulUniformConvProjectLinked.target (.imp Peanlib.FaulFixedRowBalance1Formal.fullTarget (.imp Peanlib.FaulFixedRowBalance2Formal.fullTarget (.imp Peanlib.FaulFixedRowBalance3Formal.fullTarget (.imp Peanlib.FaulFixedRowBalance4Formal.fullTarget (.imp Peanlib.FaulFixedRowBalance5Formal.fullTarget (.imp FaulFixedSolve0Linked.target (.imp FaulFixedSolve1Linked.target (.imp FaulFixedSolve2Linked.target (.imp FaulFixedSolve3Linked.target (.imp FaulFixedSolve4Linked.target fullTarget)))))))))))) := terminalExact ▸ FaulFixedBernoulliLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulUniformBundleTotalFormal.fullTarget)
    Peanlib.FaulUniformBundleTotalFormal.fullPA.2.1 h0 Peanlib.FaulUniformBundleTotalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := FaulUniformConvProjectLinked.target)
    FaulUniformConvProjectLinked.paProof.2.1 h1 FaulUniformConvProjectLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulFixedRowBalance1Formal.fullTarget)
    Peanlib.FaulFixedRowBalance1Formal.fullPA.2.1 h2 Peanlib.FaulFixedRowBalance1Formal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulFixedRowBalance2Formal.fullTarget)
    Peanlib.FaulFixedRowBalance2Formal.fullPA.2.1 h3 Peanlib.FaulFixedRowBalance2Formal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := Peanlib.FaulFixedRowBalance3Formal.fullTarget)
    Peanlib.FaulFixedRowBalance3Formal.fullPA.2.1 h4 Peanlib.FaulFixedRowBalance3Formal.fullDerivation
  have h6 := Derives.app (m := .pa) (a := Peanlib.FaulFixedRowBalance4Formal.fullTarget)
    Peanlib.FaulFixedRowBalance4Formal.fullPA.2.1 h5 Peanlib.FaulFixedRowBalance4Formal.fullDerivation
  have h7 := Derives.app (m := .pa) (a := Peanlib.FaulFixedRowBalance5Formal.fullTarget)
    Peanlib.FaulFixedRowBalance5Formal.fullPA.2.1 h6 Peanlib.FaulFixedRowBalance5Formal.fullDerivation
  have h8 := Derives.app (m := .pa) (a := FaulFixedSolve0Linked.target)
    FaulFixedSolve0Linked.paProof.2.1 h7 FaulFixedSolve0Linked.paProof.2.2
  have h9 := Derives.app (m := .pa) (a := FaulFixedSolve1Linked.target)
    FaulFixedSolve1Linked.paProof.2.1 h8 FaulFixedSolve1Linked.paProof.2.2
  have h10 := Derives.app (m := .pa) (a := FaulFixedSolve2Linked.target)
    FaulFixedSolve2Linked.paProof.2.1 h9 FaulFixedSolve2Linked.paProof.2.2
  have h11 := Derives.app (m := .pa) (a := FaulFixedSolve3Linked.target)
    FaulFixedSolve3Linked.paProof.2.1 h10 FaulFixedSolve3Linked.paProof.2.2
  have h12 := Derives.app (m := .pa) (a := FaulFixedSolve4Linked.target)
    FaulFixedSolve4Linked.paProof.2.1 h11 FaulFixedSolve4Linked.paProof.2.2
  exact h12
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulFixedBernoulliFormal
#print axioms Peanlib.FaulFixedBernoulliFormal.fullTargetExact
#print axioms Peanlib.FaulFixedBernoulliFormal.fullDerivation
#print axioms Peanlib.FaulFixedBernoulliFormal.fullPA
#print axioms Peanlib.FaulFixedBernoulliFormal.exportedNegative
