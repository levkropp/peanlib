import Replay
import BernFinalFormal
import FaulSignedUniformTotalFormal
import FaulNatChooseSymmOfEqAddLinked
import BernPolySelectorLinked
import BernPolyMaskTotalLinked
import BernPolyCoeffTerminalLinked
namespace Peanlib.BernPolyCoefficientFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail BernPolyCoeffTerminalLinked.target)))))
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
= 3 312
imp 1530 7
all 1531
imp 1532 7
imp 1533 641
all 1534
all 1535
all 1536
* 12 176
s 1538
= 33 1539
imp 1540 7
all 1541
imp 1542 7
* 2 1539
+ 1544 31
= 4 1545
imp 1546 7
all 1547
imp 1548 7
imp 1549 7
imp 1543 1550
imp 1551 7
= 728 344
imp 1553 7
all 1554
imp 1555 7
+ 349 21
= 11 1557
imp 1558 7
all 1559
imp 1560 7
imp 1561 7
imp 1556 1562
imp 1563 7
imp 1564 7
imp 339 1565
imp 1566 7
imp 1567 7
imp 71 1568
imp 1569 7
imp 1570 7
all 1571
imp 1572 7
imp 1573 7
all 1574
imp 1575 7
= 0 52
imp 1577 288
= 146 34
imp 1579 7
all 1580
imp 1581 7
= 33 41
imp 1583 7
all 1584
imp 1585 7
* 34 0
+ 1587 2
= 1588 41
imp 1589 7
imp 1586 1590
imp 1591 7
imp 1592 7
all 1593
imp 1594 7
imp 1582 1595
imp 1596 7
imp 1578 1597
imp 1598 7
= 728 21
imp 1600 7
all 1601
imp 1602 7
imp 1603 289
= 1100 21
imp 1605 7
all 1606
imp 1607 7
= 1105 4
= 115 1150
imp 1610 7
all 1611
imp 1612 7
+ 1155 41
= 11 1614
imp 1615 7
all 1616
imp 1617 7
imp 1618 7
imp 1613 1619
imp 1620 7
imp 1621 7
imp 1148 1622
imp 1623 7
imp 1624 7
imp 71 1625
imp 1626 7
imp 1627 7
all 1628
imp 1629 7
imp 1630 7
all 1631
imp 1632 7
imp 1633 1261
imp 1634 7
imp 1635 7
imp 1609 1636
imp 1637 7
imp 1638 7
all 1639
imp 1640 7
imp 1641 7
all 1642
imp 1643 7
imp 1644 7
all 1645
imp 1646 7
imp 1647 7
all 1648
imp 1649 7
imp 1608 1650
imp 1651 7
imp 1604 1652
imp 1653 7
* 646 4
s 1655
= 33 1656
imp 1657 7
all 1658
imp 1659 7
* 2 1656
+ 1661 31
= 258 1662
imp 1663 7
all 1664
imp 1665 7
imp 1666 7
imp 1660 1667
imp 1668 7
* 11 31
* 1670 2
= 41 1671
imp 1672 7
imp 1669 1673
imp 1674 7
imp 1675 7
imp 1654 1676
imp 1677 7
imp 1678 7
imp 1599 1679
imp 1680 7
imp 1681 7
imp 1094 1682
imp 1683 7
imp 1684 7
imp 1576 1685
imp 1686 7
imp 1687 7
all 1688
imp 1689 7
imp 1690 7
all 1691
imp 1692 7
imp 1693 7
all 1694
imp 1695 7
imp 1696 7
all 1697
imp 1698 7
imp 1699 7
all 1700
imp 1701 7
imp 1552 1702
imp 1221 1703
all 1704
all 1705
* 12 21
s 1707
= 33 1708
imp 1709 7
all 1710
imp 1711 7
* 2 1708
+ 1713 31
= 116 1714
imp 1715 7
all 1716
imp 1717 7
imp 1718 7
imp 1712 1719
imp 1720 7
* 646 116
s 1722
= 33 1723
imp 1724 7
all 1725
imp 1726 7
* 2 1723
+ 1728 31
= 176 1729
imp 1730 7
all 1731
imp 1732 7
imp 1733 7
imp 1727 1734
imp 1735 7
imp 1736 1673
imp 1737 7
imp 1738 7
imp 1654 1739
imp 1740 7
imp 1741 7
imp 1599 1742
imp 1743 7
imp 1744 7
imp 1094 1745
imp 1746 7
imp 1747 7
imp 1576 1748
imp 1749 7
imp 1750 7
all 1751
imp 1752 7
imp 1753 7
all 1754
imp 1755 7
imp 1756 7
all 1757
imp 1758 7
imp 1759 7
all 1760
imp 1761 7
imp 1762 7
all 1763
imp 1764 7
imp 1721 1765
imp 1221 1766
all 1767
all 1768
= 13 1363
imp 1770 7
all 1771
imp 1772 7
imp 1773 110
all 1774
all 1775
+ 378 2
s 1217
* 1778 31
s 1779
= 1777 1780
imp 1781 7
all 1782
imp 1783 7
* 2 1780
+ 1785 377
= 11 1786
imp 1787 7
all 1788
imp 1789 7
imp 1790 7
imp 1784 1791
imp 1792 7
imp 1793 7
imp 1776 1794
imp 1795 7
imp 1796 7
imp 71 1797
imp 1798 7
imp 1799 7
all 1800
imp 1801 7
imp 1802 7
all 1803
imp 1804 7
= 973 312
imp 1806 7
all 1807
imp 1808 7
s 1476
= 160 1810
imp 1811 7
all 1812
imp 1813 7
* 2 1810
+ 1815 34
= 11 1816
imp 1817 7
all 1818
imp 1819 7
imp 1820 7
imp 1814 1821
imp 1822 7
= 33 14
imp 1824 7
all 1825
imp 1826 7
* 114 200
s 1828
= 13 1829
imp 1830 7
all 1831
imp 1832 7
* 2 1829
+ 1834 11
= 898 1835
imp 1836 7
all 1837
imp 1838 7
imp 1839 7
imp 1833 1840
imp 1841 7
+ 5 2
= 1843 41
imp 1844 7
all 1845
imp 1846 7
imp 1847 319
+ 41 2
= 1849 4
imp 1850 7
all 1851
imp 1852 7
+ 116 0
= 1854 249
= 13 898
imp 1856 7
all 1857
imp 1858 7
imp 1859 110
all 1860
all 1861
* 1217 31
s 1863
= 115 1864
imp 1865 7
all 1866
imp 1867 7
* 2 1864
+ 1869 41
= 11 1870
imp 1871 7
all 1872
imp 1873 7
imp 1874 7
imp 1868 1875
imp 1876 7
imp 1877 7
imp 1862 1878
imp 1879 7
imp 1880 7
imp 71 1881
imp 1882 7
imp 1883 7
all 1884
imp 1885 7
imp 1886 7
all 1887
imp 1888 7
= 13 249
imp 1890 7
all 1891
imp 1892 7
imp 1893 110
all 1894
all 1895
* 259 31
s 1897
= 160 1898
imp 1899 7
all 1900
imp 1901 7
* 2 1898
+ 1903 34
= 11 1904
imp 1905 7
all 1906
imp 1907 7
imp 1908 7
imp 1902 1909
imp 1910 7
imp 1911 7
imp 1896 1912
imp 1913 7
imp 1914 7
imp 71 1915
imp 1916 7
imp 1917 7
all 1918
imp 1919 7
imp 1920 7
all 1921
imp 1922 7
imp 1923 445
imp 1924 7
imp 1925 7
imp 1889 1926
imp 1927 7
imp 1928 7
imp 1855 1929
imp 1930 7
imp 1931 7
all 1932
imp 1933 7
imp 1934 7
all 1935
imp 1936 7
imp 1937 7
all 1938
imp 1939 7
imp 1940 7
all 1941
imp 1942 7
imp 1853 1943
imp 1944 7
imp 1848 1945
imp 1946 7
= 11 51
imp 1948 7
imp 1947 1949
imp 1950 7
imp 1951 7
imp 1842 1952
imp 1953 7
imp 1954 7
all 1955
imp 1956 7
imp 1957 7
all 1958
imp 1959 7
imp 1960 528
imp 1961 7
imp 1962 7
imp 192 1963
imp 1964 7
imp 1965 7
all 1966
imp 1967 7
imp 1968 7
all 1969
imp 1970 7
imp 1827 1971
all 1972
imp 1973 7
imp 1823 1974
imp 1975 7
imp 1976 7
imp 158 1977
imp 1978 7
imp 1979 7
all 1980
imp 1981 7
imp 1982 7
all 1983
imp 1984 7
= 3 1810
imp 1986 7
all 1987
imp 1988 7
+ 1815 0
= 11 1990
imp 1991 7
all 1992
imp 1993 7
imp 1994 7
imp 1989 1995
imp 1996 7
* 114 377
s 1998
= 13 1999
imp 2000 7
all 2001
imp 2002 7
* 2 1999
+ 2004 11
= 193 2005
imp 2006 7
all 2007
imp 2008 7
imp 2009 7
imp 2003 2010
imp 2011 7
imp 2012 1952
imp 2013 7
imp 2014 7
all 2015
imp 2016 7
imp 2017 7
all 2018
imp 2019 7
imp 2020 528
imp 2021 7
imp 2022 7
imp 192 2023
imp 2024 7
imp 2025 7
all 2026
imp 2027 7
imp 2028 7
all 2029
imp 2030 7
imp 1827 2031
all 2032
imp 2033 7
imp 1997 2034
imp 2035 7
imp 2036 7
imp 158 2037
imp 2038 7
imp 2039 7
all 2040
imp 2041 7
imp 2042 7
all 2043
imp 2044 7
* 11 377
+ 2 2046
= 31 2047
imp 2045 2048
imp 1985 2049
imp 1809 2050
all 2051
all 2052
all 2053
imp 2054 7
imp 1805 2055
imp 2056 7
imp 2057 7
imp 1769 2058
imp 2059 7
imp 2060 7
imp 1706 2061
imp 2062 7
imp 2063 7
imp 1537 2064
imp 2065 7
imp 2066 7
all 2067
imp 2068 7
imp 2069 7
all 2070
imp 2071 7
imp 2072 7
all 2073
imp 2074 7
imp 2075 7
all 2076
imp 2077 7
= 13 702
imp 2079 7
all 2080
imp 2081 7
* 159 21
s 2083
= 13 2084
imp 2085 7
all 2086
imp 2087 7
* 2 2084
+ 2089 11
= 116 2090
imp 2091 7
all 2092
imp 2093 7
imp 2094 7
imp 2088 2095
imp 2096 7
* 159 41
s 2098
= 33 2099
imp 2100 7
all 2101
imp 2102 7
* 2 2099
+ 2104 31
= 14 2105
imp 2106 7
all 2107
imp 2108 7
imp 2109 7
imp 2103 2110
imp 2111 7
+ 2 2
= 34 2113
imp 2114 7
all 2115
imp 2116 7
= 11 31
imp 2117 2118
imp 2117 7
imp 2120 805
imp 2121 7
imp 2119 2122
imp 2123 7
imp 2124 7
imp 2112 2125
imp 2126 7
imp 2127 7
imp 2097 2128
imp 2129 7
imp 2130 7
all 2131
imp 2132 7
imp 2133 7
all 2134
imp 2135 7
imp 1552 2136
imp 2082 2137
all 2138
all 2139
= 13 2099
imp 2141 7
all 2142
imp 2143 7
+ 2104 11
= 14 2145
imp 2146 7
all 2147
imp 2148 7
imp 2149 7
imp 2144 2150
imp 2151 7
= 33 2084
imp 2153 7
all 2154
imp 2155 7
+ 2089 31
= 116 2157
imp 2158 7
all 2159
imp 2160 7
imp 2161 7
imp 2156 2162
imp 2163 7
imp 2164 2125
imp 2165 7
imp 2166 7
imp 2152 2167
imp 2168 7
imp 2169 7
all 2170
imp 2171 7
imp 2172 7
all 2173
imp 2174 7
imp 1721 2175
imp 2082 2176
all 2177
all 2178
= 973 250
imp 2180 7
all 2181
imp 2182 7
= 11 54
+ 2 258
= 31 2185
imp 2184 2186
imp 2184 7
= 31 2
imp 2188 2189
imp 2190 7
imp 2187 2191
imp 2192 7
imp 2045 2193
imp 1985 2194
imp 2183 2195
all 2196
all 2197
all 2198
imp 2199 7
imp 2179 2200
imp 2201 7
imp 2202 7
imp 2140 2203
imp 2204 7
imp 2205 7
imp 2078 2206
imp 2207 7
imp 2208 7
all 2209
imp 2210 7
imp 2211 7
all 2212
imp 2213 7
imp 2214 7
all 2215
imp 2216 7
imp 2217 7
all 2218
imp 2219 7
+ 14 2
= 2221 326
imp 2222 7
all 2223
imp 2224 7
+ 41 34
= 2226 258
imp 2225 2227
+ 702 2
= 2229 14
imp 2230 7
all 2231
imp 2232 7
= 34 259
imp 2233 2234
imp 2235 7
imp 2228 2236
imp 2237 7
* 646 258
s 2239
= 13 2240
imp 2241 7
all 2242
imp 2243 7
* 2 2240
+ 2245 11
= 326 2246
imp 2247 7
all 2248
imp 2249 7
imp 2250 7
imp 2244 2251
imp 2252 7
+ 1114 2
= 2254 21
imp 2255 7
all 2256
imp 2257 7
imp 2258 319
= 1100 566
imp 2260 7
all 2261
imp 2262 7
= 1105 200
v n22
= 13 2265
imp 2266 7
all 2267
imp 2268 7
imp 2269 110
all 2270
all 2271
* 329 31
s 2273
= 115 2274
imp 2275 7
all 2276
imp 2277 7
* 2 2274
+ 2279 41
= 11 2280
imp 2281 7
all 2282
imp 2283 7
imp 2284 7
imp 2278 2285
imp 2286 7
imp 2287 7
imp 2272 2288
imp 2289 7
imp 2290 7
imp 71 2291
imp 2292 7
imp 2293 7
all 2294
imp 2295 7
imp 2296 7
all 2297
imp 2298 7
imp 1175 445
imp 2300 7
imp 2301 7
imp 2299 2302
imp 2303 7
imp 2304 7
imp 2264 2305
imp 2306 7
imp 2307 7
all 2308
imp 2309 7
imp 2310 7
all 2311
imp 2312 7
imp 2313 7
all 2314
imp 2315 7
imp 2316 7
all 2317
imp 2318 7
imp 2263 2319
imp 2320 7
imp 2259 2321
imp 2322 7
= 41 51
imp 2324 7
imp 2323 2325
imp 2326 7
imp 2327 7
imp 2253 2328
imp 2329 7
imp 2330 7
all 2331
imp 2332 7
imp 2333 7
all 2334
imp 2335 7
* 646 176
s 2337
= 13 2338
imp 2339 7
all 2340
imp 2341 7
* 2 2338
+ 2343 11
= 4 2344
imp 2345 7
all 2346
imp 2347 7
imp 2348 7
imp 2342 2349
imp 2350 7
imp 2323 471
imp 2352 7
imp 2353 7
imp 2351 2354
imp 2355 7
imp 2356 7
all 2357
imp 2358 7
imp 2359 7
all 2360
imp 2361 7
= 160 1227
imp 2363 7
all 2364
imp 2365 7
+ 1232 34
= 11 2367
imp 2368 7
all 2369
imp 2370 7
imp 2371 7
imp 2366 2372
imp 2373 7
= 33 378
imp 2375 7
all 2376
imp 2377 7
= 11 176
+ 221 2
= 2380 41
imp 2381 7
all 2382
imp 2383 7
imp 2384 319
= 1849 220
imp 2386 7
all 2387
imp 2388 7
= 1854 2265
v n27
= 13 2391
imp 2392 7
all 2393
imp 2394 7
imp 2395 110
all 2396
all 2397
* 332 31
s 2399
= 115 2400
imp 2401 7
all 2402
imp 2403 7
* 2 2400
+ 2405 41
= 11 2406
imp 2407 7
all 2408
imp 2409 7
imp 2410 7
imp 2404 2411
imp 2412 7
imp 2413 7
imp 2398 2414
imp 2415 7
imp 2416 7
imp 71 2417
imp 2418 7
imp 2419 7
all 2420
imp 2421 7
imp 2422 7
all 2423
imp 2424 7
imp 2425 1926
imp 2426 7
imp 2427 7
imp 2390 2428
imp 2429 7
imp 2430 7
all 2431
imp 2432 7
imp 2433 7
all 2434
imp 2435 7
imp 2436 7
all 2437
imp 2438 7
imp 2439 7
all 2440
imp 2441 7
imp 2389 2442
imp 2443 7
imp 2385 2444
imp 2445 7
imp 2446 1949
imp 2447 7
imp 2448 7
imp 209 2449
imp 2450 7
imp 2451 7
all 2452
imp 2453 7
imp 2454 7
all 2455
imp 2456 7
imp 2379 2457
imp 2379 7
imp 2459 319
imp 2460 7
imp 2458 2461
imp 2462 7
imp 2463 528
imp 2464 7
imp 2465 7
imp 192 2466
imp 2467 7
imp 2468 7
all 2469
imp 2470 7
imp 2471 7
all 2472
imp 2473 7
imp 2378 2474
all 2475
imp 2476 7
imp 2374 2477
imp 2478 7
imp 2479 7
imp 158 2480
imp 2481 7
imp 2482 7
all 2483
imp 2484 7
imp 2485 7
all 2486
imp 2487 7
= 3 1227
imp 2489 7
all 2490
imp 2491 7
+ 1232 0
= 11 2493
imp 2494 7
all 2495
imp 2496 7
imp 2497 7
imp 2492 2498
imp 2499 7
imp 581 2449
imp 2501 7
imp 2502 7
all 2503
imp 2504 7
imp 2505 7
all 2506
imp 2507 7
imp 2379 2508
imp 2509 2461
imp 2510 7
imp 2511 528
imp 2512 7
imp 2513 7
imp 192 2514
imp 2515 7
imp 2516 7
all 2517
imp 2518 7
imp 2519 7
all 2520
imp 2521 7
imp 2378 2522
all 2523
imp 2524 7
imp 2500 2525
imp 2526 7
imp 2527 7
imp 158 2528
imp 2529 7
imp 2530 7
all 2531
imp 2532 7
imp 2533 7
all 2534
imp 2535 7
= 31 0
= 2 11
= 2254 116
imp 2539 7
all 2540
imp 2541 7
imp 2542 289
+ 116 2
= 2544 566
imp 2545 7
all 2546
imp 2547 7
+ 258 0
= 2549 200
= 160 1116
imp 2551 7
all 2552
imp 2553 7
+ 1121 34
= 11 2555
imp 2556 7
all 2557
imp 2558 7
imp 2559 7
imp 2554 2560
imp 2561 7
imp 2562 7
imp 1113 2563
imp 2564 7
imp 2565 7
imp 71 2566
imp 2567 7
imp 2568 7
all 2569
imp 2570 7
imp 2571 7
all 2572
imp 2573 7
imp 2574 1258
imp 2575 7
imp 2576 7
imp 2299 2577
imp 2578 7
imp 2579 7
imp 2550 2580
imp 2581 7
imp 2582 7
all 2583
imp 2584 7
imp 2585 7
all 2586
imp 2587 7
imp 2588 7
all 2589
imp 2590 7
imp 2591 7
all 2592
imp 2593 7
imp 2548 2594
imp 2595 7
imp 2543 2596
imp 2597 7
imp 2189 7
imp 2323 2599
imp 2600 7
imp 2601 7
imp 2598 2602
imp 2603 7
imp 2604 7
all 2605
imp 2606 7
imp 2607 7
all 2608
imp 2609 7
imp 2610 7
imp 2538 2611
imp 2612 7
imp 2613 7
imp 2537 2614
imp 2615 7
imp 2225 2616
imp 319 7
imp 289 2618
imp 2619 7
imp 2233 2620
imp 2621 7
imp 2617 2622
imp 2623 7
imp 2624 7
imp 2536 2625
imp 2626 7
imp 2627 7
imp 2488 2628
imp 2629 7
imp 2630 7
imp 2362 2631
imp 2632 7
imp 2633 7
imp 2336 2634
imp 2635 7
imp 2636 7
imp 2238 2637
imp 2638 7
imp 2639 7
all 2640
imp 2641 7
imp 2642 7
all 2643
imp 2644 7
imp 2645 7
all 2646
imp 2647 7
imp 2648 7
all 2649
imp 2650 7
imp 2651 7
all 2652
imp 2653 7
all 2654
imp 2655 7
imp 2220 2656
imp 2657 7
imp 2658 7
all 2659
imp 2660 7
imp 2661 7
all 2662
imp 2663 7
imp 2664 7
all 2665
imp 2666 7
imp 2667 7
all 2668
imp 2669 7
imp 2670 7
all 2671
imp 2672 7
all 2673
imp 2674 7
imp 1529 2675
imp 2676 7"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernPolyCoeffTerminalLinked.target = (.imp Peanlib.BernFinalFormal.fullTarget (.imp Peanlib.FaulSignedUniformTotalFormal.fullTarget (.imp FaulNatChooseSymmOfEqAddLinked.target (.imp BernPolySelectorLinked.target (.imp BernPolyMaskTotalLinked.target fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.BernFinalFormal.fullTarget (.imp Peanlib.FaulSignedUniformTotalFormal.fullTarget (.imp FaulNatChooseSymmOfEqAddLinked.target (.imp BernPolySelectorLinked.target (.imp BernPolyMaskTotalLinked.target fullTarget))))) := terminalExact ▸ BernPolyCoeffTerminalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.BernFinalFormal.fullTarget) Peanlib.BernFinalFormal.fullPA.2.1 h0 Peanlib.BernFinalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulSignedUniformTotalFormal.fullTarget) Peanlib.FaulSignedUniformTotalFormal.fullPA.2.1 h1 Peanlib.FaulSignedUniformTotalFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := FaulNatChooseSymmOfEqAddLinked.target) FaulNatChooseSymmOfEqAddLinked.paProof.2.1 h2 FaulNatChooseSymmOfEqAddLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := BernPolySelectorLinked.target) BernPolySelectorLinked.paProof.2.1 h3 BernPolySelectorLinked.paProof.2.2
  have h5 := Derives.app (m := .pa) (a := BernPolyMaskTotalLinked.target) BernPolyMaskTotalLinked.paProof.2.1 h4 BernPolyMaskTotalLinked.paProof.2.2
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by intro a ha; cases ha))
end Peanlib.BernPolyCoefficientFormal
#print axioms Peanlib.BernPolyCoefficientFormal.fullTargetExact
#print axioms Peanlib.BernPolyCoefficientFormal.fullDerivation
#print axioms Peanlib.BernPolyCoefficientFormal.fullPA
#print axioms Peanlib.BernPolyCoefficientFormal.exportedNegative
