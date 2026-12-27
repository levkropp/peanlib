import Replay
import FaulCompleteDoubleSignLinked
import BernFinalFormal
import FaulDoubleSignTotalFormal
namespace Peanlib.FaulCompleteDoubleSignFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulCompleteDoubleSignLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n10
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
= 13 5
imp 72 7
all 73
imp 74 7
* 12 0
s 76
= 33 77
imp 78 7
all 79
imp 80 7
* 2 77
+ 82 31
= 34 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
* 12 31
s 91
+ 92 2
s 12
* 94 0
s 95
= 93 96
imp 97 7
all 98
imp 99 7
* 2 96
+ 101 91
= 34 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
imp 90 109
imp 75 110
all 111
all 112
s 41
+ 114 2
v n8
s 116
s 117
* 118 31
s 119
= 115 120
imp 121 7
all 122
imp 123 7
* 2 120
+ 125 41
= 11 126
imp 127 7
all 128
imp 129 7
imp 130 7
imp 124 131
imp 132 7
imp 133 7
imp 113 134
imp 135 7
imp 136 7
imp 71 137
imp 138 7
imp 139 7
all 140
imp 141 7
imp 142 7
all 143
imp 144 7
+ 54 2
= 146 58
imp 147 7
all 148
imp 149 7
+ 63 52
= 11 151
imp 152 7
all 153
imp 154 7
imp 155 7
imp 150 156
imp 157 7
s 34
+ 159 2
* 117 31
s 161
= 160 162
imp 163 7
all 164
imp 165 7
* 2 162
+ 167 34
= 11 168
imp 169 7
all 170
imp 171 7
imp 172 7
imp 166 173
imp 174 7
v n9
= 33 176
imp 177 7
all 178
imp 179 7
= 13 36
imp 181 7
all 182
imp 183 7
+ 42 11
= 41 185
imp 186 7
all 187
imp 188 7
imp 189 7
imp 184 190
imp 191 7
v n16
* 114 193
s 194
= 13 195
imp 196 7
all 197
imp 198 7
v n17
* 2 195
+ 201 11
= 200 202
imp 203 7
all 204
imp 205 7
imp 206 7
imp 199 207
imp 208 7
v n21
= 13 210
imp 211 7
all 212
imp 213 7
imp 214 110
all 215
all 216
s 14
+ 218 2
v n19
s 220
* 221 31
s 222
= 219 223
imp 224 7
all 225
imp 226 7
* 2 223
+ 228 14
= 11 229
imp 230 7
all 231
imp 232 7
imp 233 7
imp 227 234
imp 235 7
imp 236 7
imp 217 237
imp 238 7
imp 239 7
imp 71 240
imp 241 7
imp 242 7
all 243
imp 244 7
imp 245 7
all 246
imp 247 7
v n13
s 249
= 13 250
imp 251 7
all 252
imp 253 7
imp 254 110
all 255
all 256
v n11
s 258
s 259
* 260 31
s 261
= 115 262
imp 263 7
all 264
imp 265 7
* 2 262
+ 267 41
= 11 268
imp 269 7
all 270
imp 271 7
imp 272 7
imp 266 273
imp 274 7
imp 275 7
imp 257 276
imp 277 7
imp 278 7
imp 71 279
imp 280 7
imp 281 7
all 282
imp 283 7
imp 284 7
all 285
imp 286 7
= 11 52
= 31 52
imp 288 289
= 146 0
imp 291 7
all 292
imp 293 7
= 33 34
imp 295 7
all 296
imp 297 7
* 0 11
+ 299 2
= 300 34
imp 301 7
imp 298 302
imp 303 7
imp 304 7
all 305
imp 306 7
imp 294 307
imp 308 7
imp 290 309
imp 310 7
s 200
s 312
+ 313 2
= 314 176
imp 315 7
all 316
imp 317 7
= 2 52
imp 318 319
+ 176 2
= 321 312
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
imp 336 110
all 337
all 338
v n23
s 340
s 341
* 342 31
s 343
= 115 344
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
= 13 200
imp 370 7
all 371
imp 372 7
imp 373 110
all 374
all 375
v n15
s 377
* 378 31
s 379
= 160 380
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
= 13 116
imp 406 7
all 407
imp 408 7
imp 409 110
all 410
all 411
* 218 31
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
imp 311 474
imp 475 7
imp 476 7
imp 287 477
imp 478 7
imp 479 7
imp 248 480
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
imp 209 500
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
imp 192 531
imp 532 7
imp 533 7
all 534
imp 535 7
imp 536 7
all 537
imp 538 7
imp 180 539
all 540
imp 541 7
imp 175 542
imp 543 7
imp 544 7
imp 158 545
imp 546 7
imp 547 7
all 548
imp 549 7
imp 550 7
all 551
imp 552 7
= 3 162
imp 554 7
all 555
imp 556 7
+ 167 0
= 11 558
imp 559 7
all 560
imp 561 7
imp 562 7
imp 557 563
imp 564 7
v n14
* 114 566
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
imp 192 592
imp 593 7
imp 594 7
all 595
imp 596 7
imp 597 7
all 598
imp 599 7
imp 180 600
all 601
imp 602 7
imp 565 603
imp 604 7
imp 605 7
imp 158 606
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
imp 145 625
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
s 21
* 646 0
s 647
= 219 648
imp 649 7
all 650
imp 651 7
* 2 648
+ 653 14
= 34 654
imp 655 7
all 656
imp 657 7
imp 658 7
imp 652 659
imp 660 7
* 646 31
s 662
= 115 663
imp 664 7
all 665
imp 666 7
* 2 663
+ 668 41
= 11 669
imp 670 7
all 671
imp 672 7
imp 673 7
imp 667 674
imp 675 7
imp 676 7
imp 661 677
imp 678 7
imp 679 7
imp 645 680
imp 681 7
imp 682 7
all 683
imp 684 7
imp 685 7
all 686
imp 687 7
imp 688 7
all 689
imp 690 7
imp 691 7
all 692
imp 693 7
imp 694 7
all 695
imp 696 7
imp 697 7
all 698
imp 699 7
all 700
s 326
= 3 702
imp 703 7
all 704
imp 705 7
imp 706 641
all 707
all 708
all 709
+ 117 2
s 176
* 712 0
s 713
= 711 714
imp 715 7
all 716
imp 717 7
* 2 714
+ 719 116
= 34 720
imp 721 7
all 722
imp 723 7
imp 724 7
imp 718 725
imp 726 7
+ 646 2
* 712 31
s 729
= 728 730
imp 731 7
all 732
imp 733 7
* 2 730
+ 735 21
= 11 736
imp 737 7
all 738
imp 739 7
imp 740 7
imp 734 741
imp 742 7
imp 743 7
imp 727 744
imp 745 7
imp 746 7
imp 710 747
imp 748 7
imp 749 7
all 750
imp 751 7
imp 752 7
all 753
imp 754 7
imp 755 7
all 756
imp 757 7
imp 758 7
all 759
imp 760 7
= 219 714
imp 762 7
all 763
imp 764 7
+ 719 14
= 34 766
imp 767 7
all 768
imp 769 7
imp 770 7
imp 765 771
imp 772 7
= 115 730
imp 774 7
all 775
imp 776 7
+ 735 41
= 11 778
imp 779 7
all 780
imp 781 7
imp 782 7
imp 777 783
imp 784 7
imp 785 7
imp 773 786
imp 787 7
imp 788 7
imp 710 789
imp 790 7
imp 791 7
all 792
imp 793 7
imp 794 7
all 795
imp 796 7
imp 797 7
all 798
imp 799 7
imp 800 7
all 801
imp 802 7
= 0 31
= 11 2
imp 805 7
imp 804 806
imp 807 7
imp 803 808
imp 761 809
all 810
all 811
all 812
all 813
all 814
= 3 646
imp 816 7
all 817
imp 818 7
* 1 4
s 820
= 13 821
imp 822 7
all 823
imp 824 7
* 2 821
+ 826 11
= 258 827
imp 828 7
all 829
imp 830 7
imp 831 7
imp 825 832
imp 833 7
* 1 116
s 835
= 33 836
imp 837 7
all 838
imp 839 7
* 2 836
+ 841 31
= 176 842
imp 843 7
all 844
imp 845 7
imp 846 7
imp 840 847
imp 848 7
* 114 328
s 850
= 13 851
imp 852 7
all 853
imp 854 7
* 2 851
+ 856 11
= 210 857
imp 858 7
all 859
imp 860 7
imp 861 7
imp 855 862
imp 863 7
imp 864 500
imp 865 7
imp 866 7
all 867
imp 868 7
imp 869 7
all 870
imp 871 7
imp 872 528
imp 873 7
imp 874 7
imp 192 875
imp 876 7
imp 877 7
all 878
imp 879 7
imp 880 7
all 881
imp 882 7
imp 180 883
all 884
imp 885 7
imp 175 886
imp 887 7
imp 888 7
imp 158 889
imp 890 7
imp 891 7
all 892
imp 893 7
imp 894 7
all 895
imp 896 7
v n18
* 114 898
s 899
= 13 900
imp 901 7
all 902
imp 903 7
* 2 900
+ 905 11
= 220 906
imp 907 7
all 908
imp 909 7
imp 910 7
imp 904 911
imp 912 7
imp 913 500
imp 914 7
imp 915 7
all 916
imp 917 7
imp 918 7
all 919
imp 920 7
imp 921 528
imp 922 7
imp 923 7
imp 192 924
imp 925 7
imp 926 7
all 927
imp 928 7
imp 929 7
all 930
imp 931 7
imp 180 932
all 933
imp 934 7
imp 565 935
imp 936 7
imp 937 7
imp 158 938
imp 939 7
imp 940 7
all 941
imp 942 7
imp 943 7
all 944
imp 945 7
imp 946 619
imp 947 7
imp 948 7
imp 897 949
imp 950 7
imp 951 7
imp 145 952
imp 953 7
imp 954 7
all 955
imp 956 7
imp 957 7
all 958
imp 959 7
imp 960 7
all 961
imp 962 7
imp 963 7
imp 53 964
imp 965 7
imp 849 966
imp 834 967
imp 819 968
all 969
all 970
all 971
+ 0 2
= 973 34
imp 974 7
all 975
imp 976 7
* 1 21
s 978
= 13 979
imp 980 7
all 981
imp 982 7
* 2 979
+ 984 11
= 116 985
imp 986 7
all 987
imp 988 7
imp 989 7
imp 983 990
imp 991 7
* 1 41
s 993
= 33 994
imp 995 7
all 996
imp 997 7
* 2 994
+ 999 31
= 14 1000
imp 1001 7
all 1002
imp 1003 7
imp 1004 7
imp 998 1005
imp 1006 7
imp 1007 694
imp 992 1008
imp 977 1009
imp 972 1010
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
= 33 11
imp 1020 7
all 1021
imp 1022 7
+ 14 41
= 1024 21
= 13 326
imp 1026 7
all 1027
imp 1028 7
imp 1029 110
all 1030
all 1031
* 5 31
s 1033
= 728 1034
imp 1035 7
all 1036
imp 1037 7
* 2 1034
+ 1039 21
= 11 1040
imp 1041 7
all 1042
imp 1043 7
imp 1044 7
imp 1038 1045
imp 1046 7
imp 1047 7
imp 1032 1048
imp 1049 7
imp 1050 7
imp 71 1051
imp 1052 7
imp 1053 7
all 1054
imp 1055 7
imp 1056 7
all 1057
imp 1058 7
= 13 259
imp 1060 7
all 1061
imp 1062 7
imp 1063 110
all 1064
all 1065
s 712
* 1067 31
s 1068
= 219 1069
imp 1070 7
all 1071
imp 1072 7
* 2 1069
+ 1074 14
= 11 1075
imp 1076 7
all 1077
imp 1078 7
imp 1079 7
imp 1073 1080
imp 1081 7
imp 1082 7
imp 1066 1083
imp 1084 7
imp 1085 7
imp 71 1086
imp 1087 7
imp 1088 7
all 1089
imp 1090 7
imp 1091 7
all 1092
imp 1093 7
= 711 21
imp 1095 7
all 1096
imp 1097 7
imp 1098 288
+ 21 2
= 1100 116
imp 1101 7
all 1102
imp 1103 7
+ 4 0
= 1105 258
= 13 193
imp 1107 7
all 1108
imp 1109 7
imp 1110 110
all 1111
all 1112
s 566
* 1114 31
s 1115
= 115 1116
imp 1117 7
all 1118
imp 1119 7
* 2 1116
+ 1121 41
= 11 1122
imp 1123 7
all 1124
imp 1125 7
imp 1126 7
imp 1120 1127
imp 1128 7
imp 1129 7
imp 1113 1130
imp 1131 7
imp 1132 7
imp 71 1133
imp 1134 7
imp 1135 7
all 1136
imp 1137 7
imp 1138 7
all 1139
imp 1140 7
= 13 377
imp 1142 7
all 1143
imp 1144 7
imp 1145 110
all 1146
all 1147
* 250 31
s 1149
= 160 1150
imp 1151 7
all 1152
imp 1153 7
* 2 1150
+ 1155 34
= 11 1156
imp 1157 7
all 1158
imp 1159 7
imp 1160 7
imp 1154 1161
imp 1162 7
imp 1163 7
imp 1148 1164
imp 1165 7
imp 1166 7
imp 71 1167
imp 1168 7
imp 1169 7
all 1170
imp 1171 7
imp 1172 7
all 1173
imp 1174 7
* 51 14
= 1176 11
imp 1177 7
imp 439 1178
imp 1179 7
imp 1180 7
imp 1175 1181
imp 1182 7
imp 1183 7
imp 1141 1184
imp 1185 7
imp 1186 7
imp 1106 1187
imp 1188 7
imp 1189 7
all 1190
imp 1191 7
imp 1192 7
all 1193
imp 1194 7
imp 1195 7
all 1196
imp 1197 7
imp 1198 7
all 1199
imp 1200 7
imp 1104 1201
imp 1202 7
imp 1099 1203
imp 1204 7
+ 118 2
= 1206 21
imp 1207 7
all 1208
imp 1209 7
imp 1210 289
= 1100 117
imp 1212 7
all 1213
imp 1214 7
= 1105 259
s 193
= 13 1217
imp 1218 7
all 1219
imp 1220 7
imp 1221 110
all 1222
all 1223
s 1114
* 1225 31
s 1226
= 115 1227
imp 1228 7
all 1229
imp 1230 7
* 2 1227
+ 1232 41
= 11 1233
imp 1234 7
all 1235
imp 1236 7
imp 1237 7
imp 1231 1238
imp 1239 7
imp 1240 7
imp 1224 1241
imp 1242 7
imp 1243 7
imp 71 1244
imp 1245 7
imp 1246 7
all 1247
imp 1248 7
imp 1249 7
all 1250
imp 1251 7
* 51 41
= 1253 11
imp 1254 7
imp 439 1255
imp 1256 7
imp 1257 7
imp 1175 1258
imp 1259 7
imp 1260 7
imp 1252 1261
imp 1262 7
imp 1263 7
imp 1216 1264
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
imp 1215 1278
imp 1279 7
imp 1211 1280
imp 1281 7
= 219 1116
imp 1283 7
all 1284
imp 1285 7
+ 1121 14
= 11 1287
imp 1288 7
all 1289
imp 1290 7
imp 1291 7
imp 1286 1292
imp 1293 7
imp 1294 7
imp 1113 1295
imp 1296 7
imp 1297 7
imp 71 1298
imp 1299 7
imp 1300 7
all 1301
imp 1302 7
imp 1303 7
all 1304
imp 1305 7
= 13 378
imp 1307 7
all 1308
imp 1309 7
imp 1310 110
all 1311
all 1312
s 250
* 1314 31
s 1315
= 115 1316
imp 1317 7
all 1318
imp 1319 7
* 2 1316
+ 1321 41
= 11 1322
imp 1323 7
all 1324
imp 1325 7
imp 1326 7
imp 1320 1327
imp 1328 7
imp 1329 7
imp 1313 1330
imp 1331 7
imp 1332 7
imp 71 1333
imp 1334 7
imp 1335 7
all 1336
imp 1337 7
imp 1338 7
all 1339
imp 1340 7
s 702
+ 1342 2
= 1343 258
imp 1344 7
all 1345
imp 1346 7
imp 1347 319
+ 258 2
= 1349 702
imp 1350 7
all 1351
imp 1352 7
+ 566 0
= 1354 378
= 13 329
imp 1356 7
all 1357
imp 1358 7
imp 1359 110
all 1360
all 1361
s 898
s 1363
* 1364 31
s 1365
= 115 1366
imp 1367 7
all 1368
imp 1369 7
* 2 1366
+ 1371 41
= 11 1372
imp 1373 7
all 1374
imp 1375 7
imp 1376 7
imp 1370 1377
imp 1378 7
imp 1379 7
imp 1362 1380
imp 1381 7
imp 1382 7
imp 71 1383
imp 1384 7
imp 1385 7
all 1386
imp 1387 7
imp 1388 7
all 1389
imp 1390 7
= 13 220
imp 1392 7
all 1393
imp 1394 7
imp 1395 110
all 1396
all 1397
* 312 31
s 1399
= 160 1400
imp 1401 7
all 1402
imp 1403 7
* 2 1400
+ 1405 34
= 11 1406
imp 1407 7
all 1408
imp 1409 7
imp 1410 7
imp 1404 1411
imp 1412 7
imp 1413 7
imp 1398 1414
imp 1415 7
imp 1416 7
imp 71 1417
imp 1418 7
imp 1419 7
all 1420
imp 1421 7
imp 1422 7
all 1423
imp 1424 7
imp 1425 445
imp 1426 7
imp 1427 7
imp 1391 1428
imp 1429 7
imp 1430 7
imp 1355 1431
imp 1432 7
imp 1433 7
all 1434
imp 1435 7
imp 1436 7
all 1437
imp 1438 7
imp 1439 7
all 1440
imp 1441 7
imp 1442 7
all 1443
imp 1444 7
imp 1353 1445
imp 1446 7
imp 1348 1447
imp 1448 7
imp 1449 471
imp 1450 7
imp 1451 7
imp 311 1452
imp 1453 7
imp 1454 7
imp 1341 1455
imp 1456 7
imp 1457 7
imp 1306 1458
imp 1459 7
imp 1460 7
all 1461
imp 1462 7
imp 1463 7
all 1464
imp 1465 7
imp 1466 7
all 1467
imp 1468 7
imp 1469 7
all 1470
imp 1471 7
* 2 0
* 34 31
= 1473 1474
* 114 31
* 646 11
= 1476 1477
imp 1478 7
imp 1475 1479
imp 1480 7
imp 1481 7
imp 1472 1482
imp 1483 7
imp 1484 7
imp 1282 1485
imp 1486 7
imp 1487 7
imp 1205 1488
imp 1489 7
imp 1490 7
imp 1094 1491
imp 1492 7
imp 1493 7
imp 1059 1494
imp 1495 7
imp 1496 7
imp 1025 1497
imp 1498 7
imp 1499 7
all 1500
imp 1501 7
imp 1502 7
all 1503
imp 1504 7
imp 1505 7
all 1506
imp 1507 7
imp 1508 7
all 1509
imp 1510 7
imp 1511 7
all 1512
imp 1513 7
imp 1514 7
all 1515
imp 1516 7
imp 1023 1517
all 1518
all 1519
imp 1520 7
imp 1019 1521
imp 1522 7
imp 1523 7
imp 815 1524
imp 1525 7
imp 1526 7
imp 701 1527
imp 1528 7
= 3 210
imp 1530 7
all 1531
imp 1532 7
imp 1533 641
all 1534
all 1535
all 1536
= 13 328
imp 1538 7
all 1539
imp 1540 7
* 12 200
s 1542
= 33 1543
imp 1544 7
all 1545
imp 1546 7
* 2 1543
+ 1548 31
= 898 1549
imp 1550 7
all 1551
imp 1552 7
imp 1553 7
imp 1547 1554
imp 1555 7
v n29
= 13 1557
imp 1558 7
all 1559
imp 1560 7
imp 1561 110
all 1562
all 1563
v n27
s 1565
* 1566 31
s 1567
= 728 1568
imp 1569 7
all 1570
imp 1571 7
* 2 1568
+ 1573 21
= 11 1574
imp 1575 7
all 1576
imp 1577 7
imp 1578 7
imp 1572 1579
imp 1580 7
imp 1581 7
imp 1564 1582
imp 1583 7
imp 1584 7
imp 71 1585
imp 1586 7
imp 1587 7
all 1588
imp 1589 7
imp 1590 7
all 1591
imp 1592 7
= 0 52
imp 1594 288
= 146 34
imp 1596 7
all 1597
imp 1598 7
= 33 41
imp 1600 7
all 1601
imp 1602 7
* 34 0
+ 1604 2
= 1605 41
imp 1606 7
imp 1603 1607
imp 1608 7
imp 1609 7
all 1610
imp 1611 7
imp 1599 1612
imp 1613 7
imp 1595 1614
imp 1615 7
= 728 21
imp 1617 7
all 1618
imp 1619 7
imp 1620 289
= 1100 21
imp 1622 7
all 1623
imp 1624 7
= 1105 4
= 115 1150
imp 1627 7
all 1628
imp 1629 7
+ 1155 41
= 11 1631
imp 1632 7
all 1633
imp 1634 7
imp 1635 7
imp 1630 1636
imp 1637 7
imp 1638 7
imp 1148 1639
imp 1640 7
imp 1641 7
imp 71 1642
imp 1643 7
imp 1644 7
all 1645
imp 1646 7
imp 1647 7
all 1648
imp 1649 7
imp 1650 1261
imp 1651 7
imp 1652 7
imp 1626 1653
imp 1654 7
imp 1655 7
all 1656
imp 1657 7
imp 1658 7
all 1659
imp 1660 7
imp 1661 7
all 1662
imp 1663 7
imp 1664 7
all 1665
imp 1666 7
imp 1625 1667
imp 1668 7
imp 1621 1669
imp 1670 7
* 646 4
s 1672
= 33 1673
imp 1674 7
all 1675
imp 1676 7
* 2 1673
+ 1678 31
= 258 1679
imp 1680 7
all 1681
imp 1682 7
imp 1683 7
imp 1677 1684
imp 1685 7
* 11 31
* 1687 2
= 41 1688
imp 1689 7
imp 1686 1690
imp 1691 7
imp 1692 7
imp 1671 1693
imp 1694 7
imp 1695 7
imp 1616 1696
imp 1697 7
imp 1698 7
imp 1094 1699
imp 1700 7
imp 1701 7
imp 1593 1702
imp 1703 7
imp 1704 7
all 1705
imp 1706 7
imp 1707 7
all 1708
imp 1709 7
imp 1710 7
all 1711
imp 1712 7
imp 1713 7
all 1714
imp 1715 7
imp 1716 7
all 1717
imp 1718 7
imp 1556 1719
imp 1541 1720
all 1721
all 1722
* 12 377
s 1724
= 33 1725
imp 1726 7
all 1727
imp 1728 7
* 2 1725
+ 1730 31
= 193 1731
imp 1732 7
all 1733
imp 1734 7
imp 1735 7
imp 1729 1736
imp 1737 7
* 646 116
s 1739
= 33 1740
imp 1741 7
all 1742
imp 1743 7
* 2 1740
+ 1745 31
= 176 1746
imp 1747 7
all 1748
imp 1749 7
imp 1750 7
imp 1744 1751
imp 1752 7
imp 1753 1690
imp 1754 7
imp 1755 7
imp 1671 1756
imp 1757 7
imp 1758 7
imp 1616 1759
imp 1760 7
imp 1761 7
imp 1094 1762
imp 1763 7
imp 1764 7
imp 1593 1765
imp 1766 7
imp 1767 7
all 1768
imp 1769 7
imp 1770 7
all 1771
imp 1772 7
imp 1773 7
all 1774
imp 1775 7
imp 1776 7
all 1777
imp 1778 7
imp 1779 7
all 1780
imp 1781 7
imp 1738 1782
imp 1541 1783
all 1784
all 1785
v n22
= 13 1787
imp 1788 7
all 1789
imp 1790 7
imp 1791 110
all 1792
all 1793
+ 221 2
* 329 31
s 1796
= 1795 1797
imp 1798 7
all 1799
imp 1800 7
* 2 1797
+ 1802 220
= 11 1803
imp 1804 7
all 1805
imp 1806 7
imp 1807 7
imp 1801 1808
imp 1809 7
imp 1810 7
imp 1794 1811
imp 1812 7
imp 1813 7
imp 71 1814
imp 1815 7
imp 1816 7
all 1817
imp 1818 7
imp 1819 7
all 1820
imp 1821 7
= 973 210
imp 1823 7
all 1824
imp 1825 7
s 1476
= 160 1827
imp 1828 7
all 1829
imp 1830 7
* 2 1827
+ 1832 34
= 11 1833
imp 1834 7
all 1835
imp 1836 7
imp 1837 7
imp 1831 1838
imp 1839 7
= 33 14
imp 1841 7
all 1842
imp 1843 7
* 114 331
s 1845
= 13 1846
imp 1847 7
all 1848
imp 1849 7
v n26
* 2 1846
+ 1852 11
= 1851 1853
imp 1854 7
all 1855
imp 1856 7
imp 1857 7
imp 1850 1858
imp 1859 7
+ 5 2
= 1861 41
imp 1862 7
all 1863
imp 1864 7
imp 1865 319
+ 41 2
= 1867 4
imp 1868 7
all 1869
imp 1870 7
+ 116 0
= 1872 249
= 13 898
imp 1874 7
all 1875
imp 1876 7
imp 1877 110
all 1878
all 1879
* 1217 31
s 1881
= 115 1882
imp 1883 7
all 1884
imp 1885 7
* 2 1882
+ 1887 41
= 11 1888
imp 1889 7
all 1890
imp 1891 7
imp 1892 7
imp 1886 1893
imp 1894 7
imp 1895 7
imp 1880 1896
imp 1897 7
imp 1898 7
imp 71 1899
imp 1900 7
imp 1901 7
all 1902
imp 1903 7
imp 1904 7
all 1905
imp 1906 7
= 13 249
imp 1908 7
all 1909
imp 1910 7
imp 1911 110
all 1912
all 1913
* 259 31
s 1915
= 160 1916
imp 1917 7
all 1918
imp 1919 7
* 2 1916
+ 1921 34
= 11 1922
imp 1923 7
all 1924
imp 1925 7
imp 1926 7
imp 1920 1927
imp 1928 7
imp 1929 7
imp 1914 1930
imp 1931 7
imp 1932 7
imp 71 1933
imp 1934 7
imp 1935 7
all 1936
imp 1937 7
imp 1938 7
all 1939
imp 1940 7
imp 1941 445
imp 1942 7
imp 1943 7
imp 1907 1944
imp 1945 7
imp 1946 7
imp 1873 1947
imp 1948 7
imp 1949 7
all 1950
imp 1951 7
imp 1952 7
all 1953
imp 1954 7
imp 1955 7
all 1956
imp 1957 7
imp 1958 7
all 1959
imp 1960 7
imp 1871 1961
imp 1962 7
imp 1866 1963
imp 1964 7
= 11 51
imp 1966 7
imp 1965 1967
imp 1968 7
imp 1969 7
imp 1860 1970
imp 1971 7
imp 1972 7
all 1973
imp 1974 7
imp 1975 7
all 1976
imp 1977 7
imp 1978 528
imp 1979 7
imp 1980 7
imp 192 1981
imp 1982 7
imp 1983 7
all 1984
imp 1985 7
imp 1986 7
all 1987
imp 1988 7
imp 1844 1989
all 1990
imp 1991 7
imp 1840 1992
imp 1993 7
imp 1994 7
imp 158 1995
imp 1996 7
imp 1997 7
all 1998
imp 1999 7
imp 2000 7
all 2001
imp 2002 7
= 3 1827
imp 2004 7
all 2005
imp 2006 7
+ 1832 0
= 11 2008
imp 2009 7
all 2010
imp 2011 7
imp 2012 7
imp 2007 2013
imp 2014 7
* 114 340
s 2016
= 13 2017
imp 2018 7
all 2019
imp 2020 7
v n24
* 2 2017
+ 2023 11
= 2022 2024
imp 2025 7
all 2026
imp 2027 7
imp 2028 7
imp 2021 2029
imp 2030 7
imp 2031 1970
imp 2032 7
imp 2033 7
all 2034
imp 2035 7
imp 2036 7
all 2037
imp 2038 7
imp 2039 528
imp 2040 7
imp 2041 7
imp 192 2042
imp 2043 7
imp 2044 7
all 2045
imp 2046 7
imp 2047 7
all 2048
imp 2049 7
imp 1844 2050
all 2051
imp 2052 7
imp 2015 2053
imp 2054 7
imp 2055 7
imp 158 2056
imp 2057 7
imp 2058 7
all 2059
imp 2060 7
imp 2061 7
all 2062
imp 2063 7
* 11 220
+ 2 2065
= 31 2066
imp 2064 2067
imp 2003 2068
imp 1826 2069
all 2070
all 2071
all 2072
imp 2073 7
imp 1822 2074
imp 2075 7
imp 2076 7
imp 1786 2077
imp 2078 7
imp 2079 7
imp 1723 2080
imp 2081 7
imp 2082 7
imp 1537 2083
imp 2084 7
imp 2085 7
all 2086
imp 2087 7
imp 2088 7
all 2089
imp 2090 7
imp 2091 7
all 2092
imp 2093 7
imp 2094 7
all 2095
imp 2096 7
* 12 176
s 2098
= 33 2099
imp 2100 7
all 2101
imp 2102 7
* 2 2099
+ 2104 31
= 4 2105
imp 2106 7
all 2107
imp 2108 7
imp 2109 7
imp 2103 2110
imp 2111 7
* 159 377
s 2113
= 13 2114
imp 2115 7
all 2116
imp 2117 7
* 2 2114
+ 2119 11
= 193 2120
imp 2121 7
all 2122
imp 2123 7
imp 2124 7
imp 2118 2125
imp 2126 7
* 159 249
s 2128
= 33 2129
imp 2130 7
all 2131
imp 2132 7
* 2 2129
+ 2134 31
= 566 2135
imp 2136 7
all 2137
imp 2138 7
imp 2139 7
imp 2133 2140
imp 2141 7
+ 2 2
= 34 2143
imp 2144 7
all 2145
imp 2146 7
= 11 31
imp 2147 2148
imp 2147 7
imp 2150 805
imp 2151 7
imp 2149 2152
imp 2153 7
imp 2154 7
imp 2142 2155
imp 2156 7
imp 2157 7
imp 2127 2158
imp 2159 7
imp 2160 7
all 2161
imp 2162 7
imp 2163 7
all 2164
imp 2165 7
imp 2112 2166
imp 1110 2167
all 2168
all 2169
* 12 21
s 2171
= 33 2172
imp 2173 7
all 2174
imp 2175 7
* 2 2172
+ 2177 31
= 116 2178
imp 2179 7
all 2180
imp 2181 7
imp 2182 7
imp 2176 2183
imp 2184 7
= 13 2129
imp 2186 7
all 2187
imp 2188 7
+ 2134 11
= 566 2190
imp 2191 7
all 2192
imp 2193 7
imp 2194 7
imp 2189 2195
imp 2196 7
= 33 2114
imp 2198 7
all 2199
imp 2200 7
+ 2119 31
= 193 2202
imp 2203 7
all 2204
imp 2205 7
imp 2206 7
imp 2201 2207
imp 2208 7
imp 2209 2155
imp 2210 7
imp 2211 7
imp 2197 2212
imp 2213 7
imp 2214 7
all 2215
imp 2216 7
imp 2217 7
all 2218
imp 2219 7
imp 2185 2220
imp 1110 2221
all 2222
all 2223
* 12 41
s 2225
= 33 2226
imp 2227 7
all 2228
imp 2229 7
* 2 2226
+ 2231 31
= 14 2232
imp 2233 7
all 2234
imp 2235 7
imp 2236 7
imp 2230 2237
imp 2238 7
* 159 258
s 2240
= 13 2241
imp 2242 7
all 2243
imp 2244 7
* 2 2241
+ 2246 11
= 326 2247
imp 2248 7
all 2249
imp 2250 7
imp 2251 7
imp 2245 2252
imp 2253 7
* 159 176
s 2255
= 33 2256
imp 2257 7
all 2258
imp 2259 7
* 2 2256
+ 2261 31
= 4 2262
imp 2263 7
all 2264
imp 2265 7
imp 2266 7
imp 2260 2267
imp 2268 7
imp 2269 2155
imp 2270 7
imp 2271 7
imp 2254 2272
imp 2273 7
imp 2274 7
all 2275
imp 2276 7
imp 2277 7
all 2278
imp 2279 7
imp 2239 2280
imp 1110 2281
all 2282
all 2283
= 13 2256
imp 2285 7
all 2286
imp 2287 7
+ 2261 11
= 4 2289
imp 2290 7
all 2291
imp 2292 7
imp 2293 7
imp 2288 2294
imp 2295 7
= 33 2241
imp 2297 7
all 2298
imp 2299 7
+ 2246 31
= 326 2301
imp 2302 7
all 2303
imp 2304 7
imp 2305 7
imp 2300 2306
imp 2307 7
imp 2308 2155
imp 2309 7
imp 2310 7
imp 2296 2311
imp 2312 7
imp 2313 7
all 2314
imp 2315 7
imp 2316 7
all 2317
imp 2318 7
imp 90 2319
imp 1110 2320
all 2321
all 2322
= 115 220
imp 2324 7
all 2325
imp 2326 7
= 160 195
imp 2328 7
all 2329
imp 2330 7
+ 201 34
= 200 2332
imp 2333 7
all 2334
imp 2335 7
imp 2336 7
imp 2331 2337
imp 2338 7
= 3 568
imp 2340 7
all 2341
imp 2342 7
+ 573 0
= 377 2344
imp 2345 7
all 2346
imp 2347 7
imp 2348 7
imp 2343 2349
imp 2350 7
* 114 116
s 2352
= 13 2353
imp 2354 7
all 2355
imp 2356 7
* 2 2353
+ 2358 11
= 176 2359
imp 2360 7
all 2361
imp 2362 7
imp 2363 7
imp 2357 2364
imp 2365 7
* 114 14
s 2367
= 33 2368
imp 2369 7
all 2370
imp 2371 7
* 2 2368
+ 2373 31
= 21 2374
imp 2375 7
all 2376
imp 2377 7
imp 2378 7
imp 2372 2379
imp 2380 7
= 31 0
= 2 11
imp 2383 7
imp 2382 2384
imp 2385 7
imp 2381 2386
imp 2366 2387
imp 2351 2388
imp 2339 2389
imp 2327 2390
all 2391
all 2392
all 2393
all 2394
all 2395
imp 2396 7
imp 2323 2397
imp 2398 7
imp 2399 7
imp 2284 2400
imp 2401 7
imp 2402 7
imp 2224 2403
imp 2404 7
imp 2405 7
imp 2170 2406
imp 2407 7
imp 2408 7
imp 2097 2409
imp 2410 7
imp 2411 7
all 2412
imp 2413 7
imp 2414 7
all 2415
imp 2416 7
imp 2417 7
all 2418
imp 2419 7
imp 2420 7
all 2421
imp 2422 7
imp 2423 7
all 2424
imp 2425 7
imp 2426 7
all 2427
imp 2428 7
imp 2429 7
all 2430
imp 2431 7
imp 2432 7
all 2433
imp 2434 7
imp 2435 7
all 2436
imp 2437 7
imp 2438 7
all 2439
imp 2440 7
imp 2441 7
all 2442
imp 2443 7
imp 2444 7
all 2445
imp 2446 7
imp 2447 7
all 2448
imp 2449 7
all 2450
imp 2451 7
imp 1529 2452
imp 2453 7"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulCompleteDoubleSignLinked.target = (.imp Peanlib.BernFinalFormal.fullTarget (.imp Peanlib.FaulDoubleSignTotalFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.BernFinalFormal.fullTarget (.imp Peanlib.FaulDoubleSignTotalFormal.fullTarget fullTarget)) := terminalExact ▸ FaulCompleteDoubleSignLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.BernFinalFormal.fullTarget)
    Peanlib.BernFinalFormal.fullPA.2.1 h0 Peanlib.BernFinalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulDoubleSignTotalFormal.fullTarget)
    Peanlib.FaulDoubleSignTotalFormal.fullPA.2.1 h1 Peanlib.FaulDoubleSignTotalFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulCompleteDoubleSignFormal
#print axioms Peanlib.FaulCompleteDoubleSignFormal.fullTargetExact
#print axioms Peanlib.FaulCompleteDoubleSignFormal.fullDerivation
#print axioms Peanlib.FaulCompleteDoubleSignFormal.fullPA
#print axioms Peanlib.FaulCompleteDoubleSignFormal.exportedNegative
