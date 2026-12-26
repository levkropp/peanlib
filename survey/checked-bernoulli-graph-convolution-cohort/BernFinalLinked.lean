import Replay

namespace BernFinalLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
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
imp 1520 1529
imp 1019 1530
imp 815 1531
imp 701 1532"
noncomputable def certificate : Peanis.Proof :=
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
imp 701 701
s 326
= 3 703
imp 704 7
all 705
imp 706 7
imp 707 641
all 708
all 709
all 710
+ 117 2
s 176
* 713 0
s 714
= 712 715
imp 716 7
all 717
imp 718 7
* 2 715
+ 720 116
= 34 721
imp 722 7
all 723
imp 724 7
imp 725 7
imp 719 726
imp 727 7
+ 646 2
* 713 31
s 730
= 729 731
imp 732 7
all 733
imp 734 7
* 2 731
+ 736 21
= 11 737
imp 738 7
all 739
imp 740 7
imp 741 7
imp 735 742
imp 743 7
imp 744 7
imp 728 745
imp 746 7
imp 747 7
imp 711 748
imp 749 7
imp 750 7
all 751
imp 752 7
imp 753 7
all 754
imp 755 7
imp 756 7
all 757
imp 758 7
imp 759 7
all 760
imp 761 7
= 219 715
imp 763 7
all 764
imp 765 7
+ 720 14
= 34 767
imp 768 7
all 769
imp 770 7
imp 771 7
imp 766 772
imp 773 7
= 115 731
imp 775 7
all 776
imp 777 7
+ 736 41
= 11 779
imp 780 7
all 781
imp 782 7
imp 783 7
imp 778 784
imp 785 7
imp 786 7
imp 774 787
imp 788 7
imp 789 7
imp 711 790
imp 791 7
imp 792 7
all 793
imp 794 7
imp 795 7
all 796
imp 797 7
imp 798 7
all 799
imp 800 7
imp 801 7
all 802
imp 803 7
= 0 31
= 11 2
imp 806 7
imp 805 807
imp 808 7
imp 804 809
imp 762 810
all 811
all 812
all 813
all 814
all 815
imp 816 816
= 3 646
imp 818 7
all 819
imp 820 7
* 1 4
s 822
= 13 823
imp 824 7
all 825
imp 826 7
* 2 823
+ 828 11
= 258 829
imp 830 7
all 831
imp 832 7
imp 833 7
imp 827 834
imp 835 7
* 1 116
s 837
= 33 838
imp 839 7
all 840
imp 841 7
* 2 838
+ 843 31
= 176 844
imp 845 7
all 846
imp 847 7
imp 848 7
imp 842 849
imp 850 7
* 114 328
s 852
= 13 853
imp 854 7
all 855
imp 856 7
* 2 853
+ 858 11
= 210 859
imp 860 7
all 861
imp 862 7
imp 863 7
imp 857 864
imp 865 7
imp 866 500
imp 867 7
imp 868 7
all 869
imp 870 7
imp 871 7
all 872
imp 873 7
imp 874 528
imp 875 7
imp 876 7
imp 192 877
imp 878 7
imp 879 7
all 880
imp 881 7
imp 882 7
all 883
imp 884 7
imp 180 885
all 886
imp 887 7
imp 175 888
imp 889 7
imp 890 7
imp 158 891
imp 892 7
imp 893 7
all 894
imp 895 7
imp 896 7
all 897
imp 898 7
v n18
* 114 900
s 901
= 13 902
imp 903 7
all 904
imp 905 7
* 2 902
+ 907 11
= 220 908
imp 909 7
all 910
imp 911 7
imp 912 7
imp 906 913
imp 914 7
imp 915 500
imp 916 7
imp 917 7
all 918
imp 919 7
imp 920 7
all 921
imp 922 7
imp 923 528
imp 924 7
imp 925 7
imp 192 926
imp 927 7
imp 928 7
all 929
imp 930 7
imp 931 7
all 932
imp 933 7
imp 180 934
all 935
imp 936 7
imp 565 937
imp 938 7
imp 939 7
imp 158 940
imp 941 7
imp 942 7
all 943
imp 944 7
imp 945 7
all 946
imp 947 7
imp 948 619
imp 949 7
imp 950 7
imp 899 951
imp 952 7
imp 953 7
imp 145 954
imp 955 7
imp 956 7
all 957
imp 958 7
imp 959 7
all 960
imp 961 7
imp 962 7
all 963
imp 964 7
imp 965 7
imp 53 966
imp 967 7
imp 851 968
imp 836 969
imp 821 970
all 971
all 972
all 973
+ 0 2
= 975 34
imp 976 7
all 977
imp 978 7
* 1 21
s 980
= 13 981
imp 982 7
all 983
imp 984 7
* 2 981
+ 986 11
= 116 987
imp 988 7
all 989
imp 990 7
imp 991 7
imp 985 992
imp 993 7
* 1 41
s 995
= 33 996
imp 997 7
all 998
imp 999 7
* 2 996
+ 1001 31
= 14 1002
imp 1003 7
all 1004
imp 1005 7
imp 1006 7
imp 1000 1007
imp 1008 7
imp 1009 694
imp 994 1010
imp 979 1011
imp 974 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
all 1020
imp 1021 1021
= 33 11
imp 1023 7
all 1024
imp 1025 7
+ 14 41
= 1027 21
= 13 326
imp 1029 7
all 1030
imp 1031 7
imp 1032 110
all 1033
all 1034
* 5 31
s 1036
= 729 1037
imp 1038 7
all 1039
imp 1040 7
* 2 1037
+ 1042 21
= 11 1043
imp 1044 7
all 1045
imp 1046 7
imp 1047 7
imp 1041 1048
imp 1049 7
imp 1050 7
imp 1035 1051
imp 1052 7
imp 1053 7
imp 71 1054
imp 1055 7
imp 1056 7
all 1057
imp 1058 7
imp 1059 7
all 1060
imp 1061 7
= 13 259
imp 1063 7
all 1064
imp 1065 7
imp 1066 110
all 1067
all 1068
s 713
* 1070 31
s 1071
= 219 1072
imp 1073 7
all 1074
imp 1075 7
* 2 1072
+ 1077 14
= 11 1078
imp 1079 7
all 1080
imp 1081 7
imp 1082 7
imp 1076 1083
imp 1084 7
imp 1085 7
imp 1069 1086
imp 1087 7
imp 1088 7
imp 71 1089
imp 1090 7
imp 1091 7
all 1092
imp 1093 7
imp 1094 7
all 1095
imp 1096 7
= 712 21
imp 1098 7
all 1099
imp 1100 7
imp 1101 288
+ 21 2
= 1103 116
imp 1104 7
all 1105
imp 1106 7
+ 4 0
= 1108 258
= 13 193
imp 1110 7
all 1111
imp 1112 7
imp 1113 110
all 1114
all 1115
s 566
* 1117 31
s 1118
= 115 1119
imp 1120 7
all 1121
imp 1122 7
* 2 1119
+ 1124 41
= 11 1125
imp 1126 7
all 1127
imp 1128 7
imp 1129 7
imp 1123 1130
imp 1131 7
imp 1132 7
imp 1116 1133
imp 1134 7
imp 1135 7
imp 71 1136
imp 1137 7
imp 1138 7
all 1139
imp 1140 7
imp 1141 7
all 1142
imp 1143 7
= 13 377
imp 1145 7
all 1146
imp 1147 7
imp 1148 110
all 1149
all 1150
* 250 31
s 1152
= 160 1153
imp 1154 7
all 1155
imp 1156 7
* 2 1153
+ 1158 34
= 11 1159
imp 1160 7
all 1161
imp 1162 7
imp 1163 7
imp 1157 1164
imp 1165 7
imp 1166 7
imp 1151 1167
imp 1168 7
imp 1169 7
imp 71 1170
imp 1171 7
imp 1172 7
all 1173
imp 1174 7
imp 1175 7
all 1176
imp 1177 7
* 51 14
= 1179 11
imp 1180 7
imp 439 1181
imp 1182 7
imp 1183 7
imp 1178 1184
imp 1185 7
imp 1186 7
imp 1144 1187
imp 1188 7
imp 1189 7
imp 1109 1190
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
imp 1201 7
all 1202
imp 1203 7
imp 1107 1204
imp 1205 7
imp 1102 1206
imp 1207 7
+ 118 2
= 1209 21
imp 1210 7
all 1211
imp 1212 7
imp 1213 289
= 1103 117
imp 1215 7
all 1216
imp 1217 7
= 1108 259
s 193
= 13 1220
imp 1221 7
all 1222
imp 1223 7
imp 1224 110
all 1225
all 1226
s 1117
* 1228 31
s 1229
= 115 1230
imp 1231 7
all 1232
imp 1233 7
* 2 1230
+ 1235 41
= 11 1236
imp 1237 7
all 1238
imp 1239 7
imp 1240 7
imp 1234 1241
imp 1242 7
imp 1243 7
imp 1227 1244
imp 1245 7
imp 1246 7
imp 71 1247
imp 1248 7
imp 1249 7
all 1250
imp 1251 7
imp 1252 7
all 1253
imp 1254 7
* 51 41
= 1256 11
imp 1257 7
imp 439 1258
imp 1259 7
imp 1260 7
imp 1178 1261
imp 1262 7
imp 1263 7
imp 1255 1264
imp 1265 7
imp 1266 7
imp 1219 1267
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
imp 1278 7
all 1279
imp 1280 7
imp 1218 1281
imp 1282 7
imp 1214 1283
imp 1284 7
= 219 1119
imp 1286 7
all 1287
imp 1288 7
+ 1124 14
= 11 1290
imp 1291 7
all 1292
imp 1293 7
imp 1294 7
imp 1289 1295
imp 1296 7
imp 1297 7
imp 1116 1298
imp 1299 7
imp 1300 7
imp 71 1301
imp 1302 7
imp 1303 7
all 1304
imp 1305 7
imp 1306 7
all 1307
imp 1308 7
= 13 378
imp 1310 7
all 1311
imp 1312 7
imp 1313 110
all 1314
all 1315
s 250
* 1317 31
s 1318
= 115 1319
imp 1320 7
all 1321
imp 1322 7
* 2 1319
+ 1324 41
= 11 1325
imp 1326 7
all 1327
imp 1328 7
imp 1329 7
imp 1323 1330
imp 1331 7
imp 1332 7
imp 1316 1333
imp 1334 7
imp 1335 7
imp 71 1336
imp 1337 7
imp 1338 7
all 1339
imp 1340 7
imp 1341 7
all 1342
imp 1343 7
s 703
+ 1345 2
= 1346 258
imp 1347 7
all 1348
imp 1349 7
imp 1350 319
+ 258 2
= 1352 703
imp 1353 7
all 1354
imp 1355 7
+ 566 0
= 1357 378
= 13 329
imp 1359 7
all 1360
imp 1361 7
imp 1362 110
all 1363
all 1364
s 900
s 1366
* 1367 31
s 1368
= 115 1369
imp 1370 7
all 1371
imp 1372 7
* 2 1369
+ 1374 41
= 11 1375
imp 1376 7
all 1377
imp 1378 7
imp 1379 7
imp 1373 1380
imp 1381 7
imp 1382 7
imp 1365 1383
imp 1384 7
imp 1385 7
imp 71 1386
imp 1387 7
imp 1388 7
all 1389
imp 1390 7
imp 1391 7
all 1392
imp 1393 7
= 13 220
imp 1395 7
all 1396
imp 1397 7
imp 1398 110
all 1399
all 1400
* 312 31
s 1402
= 160 1403
imp 1404 7
all 1405
imp 1406 7
* 2 1403
+ 1408 34
= 11 1409
imp 1410 7
all 1411
imp 1412 7
imp 1413 7
imp 1407 1414
imp 1415 7
imp 1416 7
imp 1401 1417
imp 1418 7
imp 1419 7
imp 71 1420
imp 1421 7
imp 1422 7
all 1423
imp 1424 7
imp 1425 7
all 1426
imp 1427 7
imp 1428 445
imp 1429 7
imp 1430 7
imp 1394 1431
imp 1432 7
imp 1433 7
imp 1358 1434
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
imp 1445 7
all 1446
imp 1447 7
imp 1356 1448
imp 1449 7
imp 1351 1450
imp 1451 7
imp 1452 471
imp 1453 7
imp 1454 7
imp 311 1455
imp 1456 7
imp 1457 7
imp 1344 1458
imp 1459 7
imp 1460 7
imp 1309 1461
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
imp 1472 7
all 1473
imp 1474 7
* 2 0
* 34 31
= 1476 1477
* 114 31
* 646 11
= 1479 1480
imp 1481 7
imp 1478 1482
imp 1483 7
imp 1484 7
imp 1475 1485
imp 1486 7
imp 1487 7
imp 1285 1488
imp 1489 7
imp 1490 7
imp 1208 1491
imp 1492 7
imp 1493 7
imp 1097 1494
imp 1495 7
imp 1496 7
imp 1062 1497
imp 1498 7
imp 1499 7
imp 1028 1500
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
imp 1517 7
all 1518
imp 1519 7
imp 1026 1520
all 1521
all 1522
imp 1523 1523
imp 1523 7
imp 1021 1525
imp 1526 7
imp 1527 7
imp 816 1528
imp 1529 7
hyp
mp 701 1531 1531
mp 701 1531 1532
mp 816 1531 1531
mp 816 1531 1534
mp 1021 1531 1531
mp 1021 1531 1536
mp 1523 1531 1531
mp 1523 1537 1538
intro 1539
mp 1527 1535 1540
intro 1541
mp 1530 1533 1542
intro 1543
intro 1544
intro 1545
intro 1546
intro 1547
intro 1548
intro 1531
mp 1524 1549 1550
intro 1551
mp 1022 1552 1550
intro 1553
mp 817 1554 1550
intro 1555
mp 702 1556 1550"
run_cmd PeanisMeta.Checked.install ``target ``certificate `BernFinalLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
end BernFinalLinked
