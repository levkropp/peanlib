import Replay
import FaulFullLinked
import FaulSignedUniformTotalFormal
import FaulDiscreteDifferenceFormal
import FaulPolynomialTelescopeFormal
import FaulPolyTotalFormal
import FaulPowersTotalLinked
namespace Peanlib.FaulFullFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulFullLinked.target)))))
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n17
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n2
s 11
+ 12 2
v n6
* 1 14
s 15
= 13 16
imp 17 7
all 18
imp 19 7
v n7
* 2 16
+ 22 11
= 21 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 20 28
imp 29 7
v n1
s 31
+ 32 2
v n4
* 1 34
s 35
= 33 36
imp 37 7
all 38
imp 39 7
v n5
* 2 36
+ 42 31
= 41 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 40 48
imp 49 7
* 31 2
z
= 51 52
s 52
s 54
+ 55 2
* 54 31
s 57
= 56 58
imp 59 7
all 60
imp 61 7
* 2 58
+ 63 54
= 11 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
v n10
s 72
= 13 73
imp 74 7
all 75
imp 76 7
* 12 0
s 78
= 33 79
imp 80 7
all 81
imp 82 7
* 2 79
+ 84 31
= 34 85
imp 86 7
all 87
imp 88 7
imp 89 7
imp 83 90
imp 91 7
* 12 31
s 93
+ 94 2
s 12
* 96 0
s 97
= 95 98
imp 99 7
all 100
imp 101 7
* 2 98
+ 103 93
= 34 104
imp 105 7
all 106
imp 107 7
imp 108 7
imp 102 109
imp 110 7
imp 92 111
imp 77 112
all 113
all 114
s 41
+ 116 2
v n8
s 118
s 119
* 120 31
s 121
= 117 122
imp 123 7
all 124
imp 125 7
* 2 122
+ 127 41
= 11 128
imp 129 7
all 130
imp 131 7
imp 132 7
imp 126 133
imp 134 7
imp 135 7
imp 115 136
imp 137 7
imp 138 7
imp 71 139
imp 140 7
imp 141 7
all 142
imp 143 7
imp 144 7
all 145
imp 146 7
+ 54 2
= 148 58
imp 149 7
all 150
imp 151 7
+ 63 52
= 11 153
imp 154 7
all 155
imp 156 7
imp 157 7
imp 152 158
imp 159 7
s 34
+ 161 2
* 119 31
s 163
= 162 164
imp 165 7
all 166
imp 167 7
* 2 164
+ 169 34
= 11 170
imp 171 7
all 172
imp 173 7
imp 174 7
imp 168 175
imp 176 7
v n9
= 33 178
imp 179 7
all 180
imp 181 7
= 13 36
imp 183 7
all 184
imp 185 7
+ 42 11
= 41 187
imp 188 7
all 189
imp 190 7
imp 191 7
imp 186 192
imp 193 7
v n16
* 116 195
s 196
= 13 197
imp 198 7
all 199
imp 200 7
* 2 197
+ 202 11
= 4 203
imp 204 7
all 205
imp 206 7
imp 207 7
imp 201 208
imp 209 7
v n21
= 13 211
imp 212 7
all 213
imp 214 7
imp 215 112
all 216
all 217
s 14
+ 219 2
v n19
s 221
* 222 31
s 223
= 220 224
imp 225 7
all 226
imp 227 7
* 2 224
+ 229 14
= 11 230
imp 231 7
all 232
imp 233 7
imp 234 7
imp 228 235
imp 236 7
imp 237 7
imp 218 238
imp 239 7
imp 240 7
imp 71 241
imp 242 7
imp 243 7
all 244
imp 245 7
imp 246 7
all 247
imp 248 7
v n13
s 250
= 13 251
imp 252 7
all 253
imp 254 7
imp 255 112
all 256
all 257
v n11
s 259
s 260
* 261 31
s 262
= 117 263
imp 264 7
all 265
imp 266 7
* 2 263
+ 268 41
= 11 269
imp 270 7
all 271
imp 272 7
imp 273 7
imp 267 274
imp 275 7
imp 276 7
imp 258 277
imp 278 7
imp 279 7
imp 71 280
imp 281 7
imp 282 7
all 283
imp 284 7
imp 285 7
all 286
imp 287 7
= 11 52
= 31 52
imp 289 290
= 148 0
imp 292 7
all 293
imp 294 7
= 33 34
imp 296 7
all 297
imp 298 7
* 0 11
+ 300 2
= 301 34
imp 302 7
imp 299 303
imp 304 7
imp 305 7
all 306
imp 307 7
imp 295 308
imp 309 7
imp 291 310
imp 311 7
s 5
+ 313 2
= 314 178
imp 315 7
all 316
imp 317 7
= 2 52
imp 318 319
+ 178 2
= 321 5
imp 322 7
all 323
imp 324 7
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 13 332
imp 333 7
all 334
imp 335 7
imp 336 112
all 337
all 338
v n23
s 340
s 341
* 342 31
s 343
= 117 344
imp 345 7
all 346
imp 347 7
* 2 344
+ 349 41
= 11 350
imp 351 7
all 352
imp 353 7
imp 354 7
imp 348 355
imp 356 7
imp 357 7
imp 339 358
imp 359 7
imp 360 7
imp 71 361
imp 362 7
imp 363 7
all 364
imp 365 7
imp 366 7
all 367
imp 368 7
= 13 4
imp 370 7
all 371
imp 372 7
imp 373 112
all 374
all 375
v n15
s 377
* 378 31
s 379
= 162 380
imp 381 7
all 382
imp 383 7
* 2 380
+ 385 34
= 11 386
imp 387 7
all 388
imp 389 7
imp 390 7
imp 384 391
imp 392 7
imp 393 7
imp 376 394
imp 395 7
imp 396 7
imp 71 397
imp 398 7
imp 399 7
all 400
imp 401 7
imp 402 7
all 403
imp 404 7
= 13 118
imp 406 7
all 407
imp 408 7
imp 409 112
all 410
all 411
* 219 31
s 413
= 3 414
imp 415 7
all 416
imp 417 7
* 2 414
+ 419 0
= 11 420
imp 421 7
all 422
imp 423 7
imp 424 7
imp 418 425
imp 426 7
imp 427 7
imp 412 428
imp 429 7
imp 430 7
imp 71 431
imp 432 7
imp 433 7
all 434
imp 435 7
imp 436 7
all 437
imp 438 7
* 51 34
= 440 11
imp 441 7
imp 439 442
imp 443 7
imp 444 7
imp 405 445
imp 446 7
imp 447 7
imp 369 448
imp 449 7
imp 450 7
imp 330 451
imp 452 7
imp 453 7
all 454
imp 455 7
imp 456 7
all 457
imp 458 7
imp 459 7
all 460
imp 461 7
imp 462 7
all 463
imp 464 7
imp 325 465
imp 466 7
imp 320 467
imp 468 7
= 34 51
imp 470 7
imp 469 471
imp 472 7
imp 473 7
imp 312 474
imp 475 7
imp 476 7
imp 288 477
imp 478 7
imp 479 7
imp 249 480
imp 481 7
imp 482 7
all 483
imp 484 7
imp 485 7
all 486
imp 487 7
imp 488 7
all 489
imp 490 7
imp 491 7
all 492
imp 493 7
* 2 31
= 11 495
imp 496 7
imp 494 497
imp 498 7
imp 499 7
imp 210 500
imp 501 7
imp 502 7
all 503
imp 504 7
imp 505 7
all 506
imp 507 7
+ 11 31
s 509
+ 510 2
s 1
* 512 34
s 513
= 511 514
imp 515 7
all 516
imp 517 7
* 2 514
+ 519 509
= 41 520
imp 521 7
all 522
imp 523 7
imp 524 7
imp 518 525
imp 526 7
imp 527 7
imp 508 528
imp 529 7
imp 530 7
imp 194 531
imp 532 7
imp 533 7
all 534
imp 535 7
imp 536 7
all 537
imp 538 7
imp 182 539
all 540
imp 541 7
imp 177 542
imp 543 7
imp 544 7
imp 160 545
imp 546 7
imp 547 7
all 548
imp 549 7
imp 550 7
all 551
imp 552 7
= 3 164
imp 554 7
all 555
imp 556 7
+ 169 0
= 11 558
imp 559 7
all 560
imp 561 7
imp 562 7
imp 557 563
imp 564 7
v n14
* 116 566
s 567
= 13 568
imp 569 7
all 570
imp 571 7
* 2 568
+ 573 11
= 377 574
imp 575 7
all 576
imp 577 7
imp 578 7
imp 572 579
imp 580 7
imp 581 500
imp 582 7
imp 583 7
all 584
imp 585 7
imp 586 7
all 587
imp 588 7
imp 589 528
imp 590 7
imp 591 7
imp 194 592
imp 593 7
imp 594 7
all 595
imp 596 7
imp 597 7
all 598
imp 599 7
imp 182 600
all 601
imp 602 7
imp 565 603
imp 604 7
imp 605 7
imp 160 606
imp 607 7
imp 608 7
all 609
imp 610 7
imp 611 7
all 612
imp 613 7
+ 34 31
+ 11 2
+ 0 616
= 615 617
imp 618 7
imp 614 619
imp 620 7
imp 621 7
imp 553 622
imp 623 7
imp 624 7
imp 147 625
imp 626 7
imp 627 7
all 628
imp 629 7
imp 630 7
all 631
imp 632 7
imp 633 7
all 634
imp 635 7
imp 636 7
imp 53 637
imp 638 7
imp 50 639
imp 30 640
imp 10 641
all 642
all 643
all 644
s 195
= 13 646
imp 647 7
all 648
imp 649 7
* 12 178
s 651
= 33 652
imp 653 7
all 654
imp 655 7
* 2 652
+ 657 31
= 72 658
imp 659 7
all 660
imp 661 7
imp 662 7
imp 656 663
imp 664 7
s 21
+ 666 2
= 667 344
imp 668 7
all 669
imp 670 7
+ 349 21
= 11 672
imp 673 7
all 674
imp 675 7
imp 676 7
imp 671 677
imp 678 7
imp 679 7
imp 339 680
imp 681 7
imp 682 7
imp 71 683
imp 684 7
imp 685 7
all 686
imp 687 7
imp 688 7
all 689
imp 690 7
= 13 260
imp 692 7
all 693
imp 694 7
imp 695 112
all 696
all 697
s 178
s 699
* 700 31
s 701
= 220 702
imp 703 7
all 704
imp 705 7
* 2 702
+ 707 14
= 11 708
imp 709 7
all 710
imp 711 7
imp 712 7
imp 706 713
imp 714 7
imp 715 7
imp 698 716
imp 717 7
imp 718 7
imp 71 719
imp 720 7
imp 721 7
all 722
imp 723 7
imp 724 7
all 725
imp 726 7
= 0 52
imp 728 289
= 148 34
imp 730 7
all 731
imp 732 7
= 33 41
imp 734 7
all 735
imp 736 7
* 34 0
+ 738 2
= 739 41
imp 740 7
imp 737 741
imp 742 7
imp 743 7
all 744
imp 745 7
imp 733 746
imp 747 7
imp 729 748
imp 749 7
= 667 21
imp 751 7
all 752
imp 753 7
imp 754 290
+ 21 2
= 756 21
imp 757 7
all 758
imp 759 7
+ 72 0
= 761 72
= 13 377
imp 763 7
all 764
imp 765 7
imp 766 112
all 767
all 768
* 251 31
s 770
= 117 771
imp 772 7
all 773
imp 774 7
* 2 771
+ 776 41
= 11 777
imp 778 7
all 779
imp 780 7
imp 781 7
imp 775 782
imp 783 7
imp 784 7
imp 769 785
imp 786 7
imp 787 7
imp 71 788
imp 789 7
imp 790 7
all 791
imp 792 7
imp 793 7
all 794
imp 795 7
= 162 771
imp 797 7
all 798
imp 799 7
+ 776 34
= 11 801
imp 802 7
all 803
imp 804 7
imp 805 7
imp 800 806
imp 807 7
imp 808 7
imp 769 809
imp 810 7
imp 811 7
imp 71 812
imp 813 7
imp 814 7
all 815
imp 816 7
imp 817 7
all 818
imp 819 7
* 51 41
= 821 11
imp 822 7
imp 439 823
imp 824 7
imp 825 7
imp 820 826
imp 827 7
imp 828 7
imp 796 829
imp 830 7
imp 831 7
imp 762 832
imp 833 7
imp 834 7
all 835
imp 836 7
imp 837 7
all 838
imp 839 7
imp 840 7
all 841
imp 842 7
imp 843 7
all 844
imp 845 7
imp 760 846
imp 847 7
imp 755 848
imp 849 7
* 666 72
s 851
= 33 852
imp 853 7
all 854
imp 855 7
* 2 852
+ 857 31
= 259 858
imp 859 7
all 860
imp 861 7
imp 862 7
imp 856 863
imp 864 7
* 11 31
* 866 2
= 41 867
imp 868 7
imp 865 869
imp 870 7
imp 871 7
imp 850 872
imp 873 7
imp 874 7
imp 750 875
imp 876 7
imp 877 7
imp 727 878
imp 879 7
imp 880 7
imp 691 881
imp 882 7
imp 883 7
all 884
imp 885 7
imp 886 7
all 887
imp 888 7
imp 889 7
all 890
imp 891 7
imp 892 7
all 893
imp 894 7
imp 895 7
all 896
imp 897 7
imp 665 898
imp 650 899
all 900
all 901
* 12 21
s 903
= 33 904
imp 905 7
all 906
imp 907 7
* 2 904
+ 909 31
= 118 910
imp 911 7
all 912
imp 913 7
imp 914 7
imp 908 915
imp 916 7
* 666 118
s 918
= 33 919
imp 920 7
all 921
imp 922 7
* 2 919
+ 924 31
= 178 925
imp 926 7
all 927
imp 928 7
imp 929 7
imp 923 930
imp 931 7
imp 932 869
imp 933 7
imp 934 7
imp 850 935
imp 936 7
imp 937 7
imp 750 938
imp 939 7
imp 940 7
imp 727 941
imp 942 7
imp 943 7
imp 691 944
imp 945 7
imp 946 7
all 947
imp 948 7
imp 949 7
all 950
imp 951 7
imp 952 7
all 953
imp 954 7
imp 955 7
all 956
imp 957 7
imp 958 7
all 959
imp 960 7
imp 917 961
imp 650 962
all 963
all 964
v n18
s 966
= 13 967
imp 968 7
all 969
imp 970 7
imp 971 112
all 972
all 973
+ 378 2
s 646
* 976 31
s 977
= 975 978
imp 979 7
all 980
imp 981 7
* 2 978
+ 983 377
= 11 984
imp 985 7
all 986
imp 987 7
imp 988 7
imp 982 989
imp 990 7
imp 991 7
imp 974 992
imp 993 7
imp 994 7
imp 71 995
imp 996 7
imp 997 7
all 998
imp 999 7
imp 1000 7
all 1001
imp 1002 7
+ 0 2
= 1004 5
imp 1005 7
all 1006
imp 1007 7
* 116 31
s 1009
= 162 1010
imp 1011 7
all 1012
imp 1013 7
* 2 1010
+ 1015 34
= 11 1016
imp 1017 7
all 1018
imp 1019 7
imp 1020 7
imp 1014 1021
imp 1022 7
= 33 14
imp 1024 7
all 1025
imp 1026 7
* 116 4
s 1028
= 13 1029
imp 1030 7
all 1031
imp 1032 7
* 2 1029
+ 1034 11
= 966 1035
imp 1036 7
all 1037
imp 1038 7
imp 1039 7
imp 1033 1040
imp 1041 7
+ 73 2
= 1043 41
imp 1044 7
all 1045
imp 1046 7
imp 1047 319
+ 41 2
= 1049 72
imp 1050 7
all 1051
imp 1052 7
+ 118 0
= 1054 250
= 13 966
imp 1056 7
all 1057
imp 1058 7
imp 1059 112
all 1060
all 1061
* 646 31
s 1063
= 117 1064
imp 1065 7
all 1066
imp 1067 7
* 2 1064
+ 1069 41
= 11 1070
imp 1071 7
all 1072
imp 1073 7
imp 1074 7
imp 1068 1075
imp 1076 7
imp 1077 7
imp 1062 1078
imp 1079 7
imp 1080 7
imp 71 1081
imp 1082 7
imp 1083 7
all 1084
imp 1085 7
imp 1086 7
all 1087
imp 1088 7
= 13 250
imp 1090 7
all 1091
imp 1092 7
imp 1093 112
all 1094
all 1095
* 260 31
s 1097
= 162 1098
imp 1099 7
all 1100
imp 1101 7
* 2 1098
+ 1103 34
= 11 1104
imp 1105 7
all 1106
imp 1107 7
imp 1108 7
imp 1102 1109
imp 1110 7
imp 1111 7
imp 1096 1112
imp 1113 7
imp 1114 7
imp 71 1115
imp 1116 7
imp 1117 7
all 1118
imp 1119 7
imp 1120 7
all 1121
imp 1122 7
imp 1123 445
imp 1124 7
imp 1125 7
imp 1089 1126
imp 1127 7
imp 1128 7
imp 1055 1129
imp 1130 7
imp 1131 7
all 1132
imp 1133 7
imp 1134 7
all 1135
imp 1136 7
imp 1137 7
all 1138
imp 1139 7
imp 1140 7
all 1141
imp 1142 7
imp 1053 1143
imp 1144 7
imp 1048 1145
imp 1146 7
= 11 51
imp 1148 7
imp 1147 1149
imp 1150 7
imp 1151 7
imp 1042 1152
imp 1153 7
imp 1154 7
all 1155
imp 1156 7
imp 1157 7
all 1158
imp 1159 7
imp 1160 528
imp 1161 7
imp 1162 7
imp 194 1163
imp 1164 7
imp 1165 7
all 1166
imp 1167 7
imp 1168 7
all 1169
imp 1170 7
imp 1027 1171
all 1172
imp 1173 7
imp 1023 1174
imp 1175 7
imp 1176 7
imp 160 1177
imp 1178 7
imp 1179 7
all 1180
imp 1181 7
imp 1182 7
all 1183
imp 1184 7
= 3 1010
imp 1186 7
all 1187
imp 1188 7
+ 1015 0
= 11 1190
imp 1191 7
all 1192
imp 1193 7
imp 1194 7
imp 1189 1195
imp 1196 7
* 116 377
s 1198
= 13 1199
imp 1200 7
all 1201
imp 1202 7
* 2 1199
+ 1204 11
= 195 1205
imp 1206 7
all 1207
imp 1208 7
imp 1209 7
imp 1203 1210
imp 1211 7
imp 1212 1152
imp 1213 7
imp 1214 7
all 1215
imp 1216 7
imp 1217 7
all 1218
imp 1219 7
imp 1220 528
imp 1221 7
imp 1222 7
imp 194 1223
imp 1224 7
imp 1225 7
all 1226
imp 1227 7
imp 1228 7
all 1229
imp 1230 7
imp 1027 1231
all 1232
imp 1233 7
imp 1197 1234
imp 1235 7
imp 1236 7
imp 160 1237
imp 1238 7
imp 1239 7
all 1240
imp 1241 7
imp 1242 7
all 1243
imp 1244 7
* 11 377
+ 2 1246
= 31 1247
imp 1245 1248
imp 1185 1249
imp 1008 1250
all 1251
all 1252
all 1253
imp 1254 7
imp 1003 1255
imp 1256 7
imp 1257 7
imp 965 1258
imp 1259 7
imp 1260 7
imp 902 1261
imp 1262 7
imp 1263 7
imp 645 1264
imp 1265 7
imp 1266 7
all 1267
imp 1268 7
imp 1269 7
all 1270
imp 1271 7
imp 1272 7
all 1273
imp 1274 7
imp 1275 7
all 1276
imp 1277 7
s 326
= 13 1279
imp 1280 7
all 1281
imp 1282 7
* 161 21
s 1284
= 13 1285
imp 1286 7
all 1287
imp 1288 7
* 2 1285
+ 1290 11
= 118 1291
imp 1292 7
all 1293
imp 1294 7
imp 1295 7
imp 1289 1296
imp 1297 7
* 161 41
s 1299
= 33 1300
imp 1301 7
all 1302
imp 1303 7
* 2 1300
+ 1305 31
= 14 1306
imp 1307 7
all 1308
imp 1309 7
imp 1310 7
imp 1304 1311
imp 1312 7
+ 2 2
= 34 1314
imp 1315 7
all 1316
imp 1317 7
= 11 31
imp 1318 1319
imp 1318 7
= 11 2
imp 1321 1322
imp 1323 7
imp 1320 1324
imp 1325 7
imp 1326 7
imp 1313 1327
imp 1328 7
imp 1329 7
imp 1298 1330
imp 1331 7
imp 1332 7
all 1333
imp 1334 7
imp 1335 7
all 1336
imp 1337 7
imp 665 1338
imp 1283 1339
all 1340
all 1341
= 13 1300
imp 1343 7
all 1344
imp 1345 7
+ 1305 11
= 14 1347
imp 1348 7
all 1349
imp 1350 7
imp 1351 7
imp 1346 1352
imp 1353 7
= 33 1285
imp 1355 7
all 1356
imp 1357 7
+ 1290 31
= 118 1359
imp 1360 7
all 1361
imp 1362 7
imp 1363 7
imp 1358 1364
imp 1365 7
imp 1366 1327
imp 1367 7
imp 1368 7
imp 1354 1369
imp 1370 7
imp 1371 7
all 1372
imp 1373 7
imp 1374 7
all 1375
imp 1376 7
imp 917 1377
imp 1283 1378
all 1379
all 1380
= 1004 251
imp 1382 7
all 1383
imp 1384 7
= 11 54
+ 2 259
= 31 1387
imp 1386 1388
imp 1386 7
= 31 2
imp 1390 1391
imp 1392 7
imp 1389 1393
imp 1394 7
imp 1245 1395
imp 1185 1396
imp 1385 1397
all 1398
all 1399
all 1400
imp 1401 7
imp 1381 1402
imp 1403 7
imp 1404 7
imp 1342 1405
imp 1406 7
imp 1407 7
imp 1278 1408
imp 1409 7
imp 1410 7
all 1411
imp 1412 7
imp 1413 7
all 1414
imp 1415 7
imp 1416 7
all 1417
imp 1418 7
imp 1419 7
all 1420
imp 1421 7
s 1279
* 1423 31
s 1424
= 117 1425
imp 1426 7
all 1427
imp 1428 7
* 2 1425
+ 1430 41
= 11 1431
imp 1432 7
all 1433
imp 1434 7
imp 1435 7
imp 1429 1436
imp 1437 7
= 33 251
imp 1439 7
all 1440
imp 1441 7
= 756 222
imp 1443 7
all 1444
imp 1445 7
+ 14 0
= 1447 967
imp 1446 1448
+ 222 2
= 1450 21
imp 1451 7
all 1452
imp 1453 7
imp 1454 728
imp 1455 7
imp 1449 1456
imp 1457 7
* 666 195
s 1459
= 3 1460
imp 1461 7
all 1462
imp 1463 7
* 2 1460
+ 1465 0
= 4 1466
imp 1467 7
all 1468
imp 1469 7
imp 1470 7
imp 1464 1471
imp 1472 7
s 222
+ 1474 2
= 1475 21
imp 1476 7
all 1477
imp 1478 7
imp 1479 290
v n22
s 1481
= 761 1482
v n27
s 1484
= 13 1485
imp 1486 7
all 1487
imp 1488 7
imp 1489 112
all 1490
all 1491
s 332
* 1493 31
s 1494
= 117 1495
imp 1496 7
all 1497
imp 1498 7
* 2 1495
+ 1500 41
= 11 1501
imp 1502 7
all 1503
imp 1504 7
imp 1505 7
imp 1499 1506
imp 1507 7
imp 1508 7
imp 1492 1509
imp 1510 7
imp 1511 7
imp 71 1512
imp 1513 7
imp 1514 7
all 1515
imp 1516 7
imp 1517 7
all 1518
imp 1519 7
imp 1520 829
imp 1521 7
imp 1522 7
imp 1483 1523
imp 1524 7
imp 1525 7
all 1526
imp 1527 7
imp 1528 7
all 1529
imp 1530 7
imp 1531 7
all 1532
imp 1533 7
imp 1534 7
all 1535
imp 1536 7
imp 1446 1537
imp 1538 7
imp 1480 1539
imp 1540 7
* 31 4
s 1542
+ 1543 2
= 1544 98
imp 1545 7
all 1546
imp 1547 7
+ 103 1542
= 34 1549
imp 1550 7
all 1551
imp 1552 7
imp 1553 7
imp 1548 1554
imp 1555 7
imp 92 1556
imp 409 1557
all 1558
all 1559
imp 1560 428
imp 1561 7
imp 1562 7
imp 71 1563
imp 1564 7
imp 1565 7
all 1566
imp 1567 7
imp 1568 7
all 1569
imp 1570 7
= 34 867
imp 1572 7
imp 1571 1573
imp 1574 7
imp 1575 7
imp 1541 1576
imp 1577 7
imp 1578 7
imp 1473 1579
imp 1580 7
imp 1581 7
imp 1458 1582
imp 1583 7
imp 1584 7
all 1585
imp 1586 7
imp 1587 7
all 1588
imp 1589 7
imp 1590 7
all 1591
imp 1592 7
imp 1593 7
all 1594
imp 1595 7
imp 1596 528
imp 1597 7
imp 1598 7
imp 194 1599
imp 1600 7
imp 1601 7
all 1602
imp 1603 7
imp 1604 7
all 1605
imp 1606 7
imp 1442 1607
all 1608
imp 1609 7
imp 1438 1610
imp 1611 7
imp 1612 7
imp 160 1613
imp 1614 7
imp 1615 7
all 1616
imp 1617 7
imp 1618 7
all 1619
imp 1620 7
= 162 1425
imp 1622 7
all 1623
imp 1624 7
+ 1430 34
= 11 1626
imp 1627 7
all 1628
imp 1629 7
imp 1630 7
imp 1625 1631
imp 1632 7
* 666 566
s 1634
= 3 1635
imp 1636 7
all 1637
imp 1638 7
* 2 1635
+ 1640 0
= 377 1641
imp 1642 7
all 1643
imp 1644 7
imp 1645 7
imp 1639 1646
imp 1647 7
imp 1648 1579
imp 1649 7
imp 1650 7
imp 1458 1651
imp 1652 7
imp 1653 7
all 1654
imp 1655 7
imp 1656 7
all 1657
imp 1658 7
imp 1659 7
all 1660
imp 1661 7
imp 1662 7
all 1663
imp 1664 7
imp 1665 528
imp 1666 7
imp 1667 7
imp 194 1668
imp 1669 7
imp 1670 7
all 1671
imp 1672 7
imp 1673 7
all 1674
imp 1675 7
imp 1442 1676
all 1677
imp 1678 7
imp 1633 1679
imp 1680 7
imp 1681 7
imp 160 1682
imp 1683 7
imp 1684 7
all 1685
imp 1686 7
imp 1687 7
all 1688
imp 1689 7
= 33 21
imp 1691 7
all 1692
imp 1693 7
= 13 221
imp 1695 7
all 1696
imp 1697 7
* 31 21
s 1699
+ 1700 2
= 1701 98
imp 1702 7
all 1703
imp 1704 7
+ 103 1699
= 34 1706
imp 1707 7
all 1708
imp 1709 7
imp 1710 7
imp 1705 1711
imp 1712 7
imp 92 1713
imp 1698 1714
all 1715
all 1716
* 5 31
s 1718
= 3 1719
imp 1720 7
all 1721
imp 1722 7
* 2 1719
+ 1724 0
= 11 1725
imp 1726 7
all 1727
imp 1728 7
imp 1729 7
imp 1723 1730
imp 1731 7
imp 1732 7
imp 1717 1733
imp 1734 7
imp 1735 7
imp 71 1736
imp 1737 7
imp 1738 7
all 1739
imp 1740 7
imp 1741 7
all 1742
imp 1743 7
imp 1744 528
imp 1745 7
imp 1746 7
imp 194 1747
imp 1748 7
imp 1749 7
all 1750
imp 1751 7
imp 1752 7
all 1753
imp 1754 7
imp 1694 1755
all 1756
imp 1757 7
imp 427 1758
imp 1759 7
imp 1760 7
imp 160 1761
imp 1762 7
imp 1763 7
all 1764
imp 1765 7
imp 1766 7
all 1767
imp 1768 7
* 699 118
* 1770 2
+ 31 1771
= 11 1772
imp 1773 7
imp 1769 1774
imp 1775 7
imp 1776 7
imp 1690 1777
imp 1778 7
imp 1779 7
imp 1621 1780
imp 1781 7
imp 1782 7
all 1783
imp 1784 7
imp 1785 7
all 1786
imp 1787 7
imp 1788 7
all 1789
imp 1790 7
all 1791
imp 1792 7
imp 1422 1793
imp 1794 7
imp 1795 7
all 1796
imp 1797 7
imp 1798 7
all 1799
imp 1800 7
imp 1801 7
all 1802
imp 1803 7
imp 1804 7
all 1805
imp 1806 7
imp 1807 7
all 1808
imp 1809 7
all 1810"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFullLinked.target = (.imp Peanlib.FaulSignedUniformTotalFormal.fullTarget (.imp Peanlib.FaulDiscreteDifferenceFormal.fullTarget (.imp Peanlib.FaulPolynomialTelescopeFormal.fullTarget (.imp Peanlib.FaulPolyTotalFormal.fullTarget (.imp FaulPowersTotalLinked.target fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulSignedUniformTotalFormal.fullTarget (.imp Peanlib.FaulDiscreteDifferenceFormal.fullTarget (.imp Peanlib.FaulPolynomialTelescopeFormal.fullTarget (.imp Peanlib.FaulPolyTotalFormal.fullTarget (.imp FaulPowersTotalLinked.target fullTarget))))) := terminalExact ▸ FaulFullLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulSignedUniformTotalFormal.fullTarget)
    Peanlib.FaulSignedUniformTotalFormal.fullPA.2.1 h0 Peanlib.FaulSignedUniformTotalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulDiscreteDifferenceFormal.fullTarget)
    Peanlib.FaulDiscreteDifferenceFormal.fullPA.2.1 h1 Peanlib.FaulDiscreteDifferenceFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulPolynomialTelescopeFormal.fullTarget)
    Peanlib.FaulPolynomialTelescopeFormal.fullPA.2.1 h2 Peanlib.FaulPolynomialTelescopeFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulPolyTotalFormal.fullTarget)
    Peanlib.FaulPolyTotalFormal.fullPA.2.1 h3 Peanlib.FaulPolyTotalFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := FaulPowersTotalLinked.target)
    FaulPowersTotalLinked.paProof.2.1 h4 FaulPowersTotalLinked.paProof.2.2
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulFullFormal
#print axioms Peanlib.FaulFullFormal.fullTargetExact
#print axioms Peanlib.FaulFullFormal.fullDerivation
#print axioms Peanlib.FaulFullFormal.fullPA
#print axioms Peanlib.FaulFullFormal.exportedNegative
