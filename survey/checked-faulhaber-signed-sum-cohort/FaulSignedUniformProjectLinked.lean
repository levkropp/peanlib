import Replay

namespace FaulSignedUniformProjectLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n17
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
v n8
s 117
s 118
* 119 30
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 40
= 10 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 114 135
imp 136 6
imp 137 6
imp 70 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 53 2
= 147 57
imp 148 6
all 149
imp 150 6
+ 62 51
= 10 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 158 6
s 33
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 33
= 10 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
v n9
= 32 177
imp 178 6
all 179
imp 180 6
= 12 35
imp 182 6
all 183
imp 184 6
+ 41 10
= 40 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
v n16
* 115 194
s 195
= 12 196
imp 197 6
all 198
imp 199 6
* 2 196
+ 201 10
= 4 202
imp 203 6
all 204
imp 205 6
imp 206 6
imp 200 207
imp 208 6
v n21
= 12 210
imp 211 6
all 212
imp 213 6
imp 214 111
all 215
all 216
s 13
+ 218 2
v n19
s 220
* 221 30
s 222
= 219 223
imp 224 6
all 225
imp 226 6
* 2 223
+ 228 13
= 10 229
imp 230 6
all 231
imp 232 6
imp 233 6
imp 227 234
imp 235 6
imp 236 6
imp 217 237
imp 238 6
imp 239 6
imp 70 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
v n13
s 249
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 147 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 4
s 312
+ 313 2
= 314 177
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 177 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 4
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 161 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 117
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 218 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 248 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 209 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 193 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 181 539
all 540
imp 541 6
imp 176 542
imp 543 6
imp 544 6
imp 159 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 163
imp 554 6
all 555
imp 556 6
+ 168 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 193 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 181 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 159 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 146 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
imp 636 6
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
= 12 194
imp 646 6
all 647
imp 648 6
* 11 177
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 71 657
imp 658 6
all 659
imp 660 6
imp 661 6
imp 655 662
imp 663 6
= 12 331
imp 665 6
all 666
imp 667 6
imp 668 111
all 669
all 670
s 20
+ 672 2
* 341 30
s 674
= 673 675
imp 676 6
all 677
imp 678 6
* 2 675
+ 680 20
= 10 681
imp 682 6
all 683
imp 684 6
imp 685 6
imp 679 686
imp 687 6
imp 688 6
imp 671 689
imp 690 6
imp 691 6
imp 70 692
imp 693 6
imp 694 6
all 695
imp 696 6
imp 697 6
all 698
imp 699 6
= 12 259
imp 701 6
all 702
imp 703 6
imp 704 111
all 705
all 706
s 177
s 708
* 709 30
s 710
= 219 711
imp 712 6
all 713
imp 714 6
* 2 711
+ 716 13
= 10 717
imp 718 6
all 719
imp 720 6
imp 721 6
imp 715 722
imp 723 6
imp 724 6
imp 707 725
imp 726 6
imp 727 6
imp 70 728
imp 729 6
imp 730 6
all 731
imp 732 6
imp 733 6
all 734
imp 735 6
= 0 51
imp 737 288
= 147 33
imp 739 6
all 740
imp 741 6
= 32 40
imp 743 6
all 744
imp 745 6
* 33 0
+ 747 2
= 748 40
imp 749 6
imp 746 750
imp 751 6
imp 752 6
all 753
imp 754 6
imp 742 755
imp 756 6
imp 738 757
imp 758 6
= 673 20
imp 760 6
all 761
imp 762 6
imp 763 289
+ 20 2
= 765 20
imp 766 6
all 767
imp 768 6
+ 71 0
= 770 71
= 12 377
imp 772 6
all 773
imp 774 6
imp 775 111
all 776
all 777
* 250 30
s 779
= 116 780
imp 781 6
all 782
imp 783 6
* 2 780
+ 785 40
= 10 786
imp 787 6
all 788
imp 789 6
imp 790 6
imp 784 791
imp 792 6
imp 793 6
imp 778 794
imp 795 6
imp 796 6
imp 70 797
imp 798 6
imp 799 6
all 800
imp 801 6
imp 802 6
all 803
imp 804 6
= 161 780
imp 806 6
all 807
imp 808 6
+ 785 33
= 10 810
imp 811 6
all 812
imp 813 6
imp 814 6
imp 809 815
imp 816 6
imp 817 6
imp 778 818
imp 819 6
imp 820 6
imp 70 821
imp 822 6
imp 823 6
all 824
imp 825 6
imp 826 6
all 827
imp 828 6
* 50 40
= 830 10
imp 831 6
imp 439 832
imp 833 6
imp 834 6
imp 829 835
imp 836 6
imp 837 6
imp 805 838
imp 839 6
imp 840 6
imp 771 841
imp 842 6
imp 843 6
all 844
imp 845 6
imp 846 6
all 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 769 855
imp 856 6
imp 764 857
imp 858 6
* 672 71
s 860
= 32 861
imp 862 6
all 863
imp 864 6
* 2 861
+ 866 30
= 258 867
imp 868 6
all 869
imp 870 6
imp 871 6
imp 865 872
imp 873 6
* 10 30
* 875 2
= 40 876
imp 877 6
imp 874 878
imp 879 6
imp 880 6
imp 859 881
imp 882 6
imp 883 6
imp 759 884
imp 885 6
imp 886 6
imp 736 887
imp 888 6
imp 889 6
imp 700 890
imp 891 6
imp 892 6
all 893
imp 894 6
imp 895 6
all 896
imp 897 6
imp 898 6
all 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 6
all 905
imp 906 6
imp 664 907
imp 649 908
all 909
all 910
* 11 20
s 912
= 32 913
imp 914 6
all 915
imp 916 6
* 2 913
+ 918 30
= 117 919
imp 920 6
all 921
imp 922 6
imp 923 6
imp 917 924
imp 925 6
* 672 117
s 927
= 32 928
imp 929 6
all 930
imp 931 6
* 2 928
+ 933 30
= 177 934
imp 935 6
all 936
imp 937 6
imp 938 6
imp 932 939
imp 940 6
imp 941 878
imp 942 6
imp 943 6
imp 859 944
imp 945 6
imp 946 6
imp 759 947
imp 948 6
imp 949 6
imp 736 950
imp 951 6
imp 952 6
imp 700 953
imp 954 6
imp 955 6
all 956
imp 957 6
imp 958 6
all 959
imp 960 6
imp 961 6
all 962
imp 963 6
imp 964 6
all 965
imp 966 6
imp 967 6
all 968
imp 969 6
imp 926 970
imp 649 971
all 972
all 973
v n18
= 12 975
imp 976 6
all 977
imp 978 6
imp 979 111
all 980
all 981
+ 378 2
s 194
* 984 30
s 985
= 983 986
imp 987 6
all 988
imp 989 6
* 2 986
+ 991 377
= 10 992
imp 993 6
all 994
imp 995 6
imp 996 6
imp 990 997
imp 998 6
imp 999 6
imp 982 1000
imp 1001 6
imp 1002 6
imp 70 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
all 1009
imp 1010 6
+ 0 2
= 1012 4
imp 1013 6
all 1014
imp 1015 6
* 115 30
s 1017
= 161 1018
imp 1019 6
all 1020
imp 1021 6
* 2 1018
+ 1023 33
= 10 1024
imp 1025 6
all 1026
imp 1027 6
imp 1028 6
imp 1022 1029
imp 1030 6
= 32 13
imp 1032 6
all 1033
imp 1034 6
* 115 4
s 1036
= 12 1037
imp 1038 6
all 1039
imp 1040 6
* 2 1037
+ 1042 10
= 975 1043
imp 1044 6
all 1045
imp 1046 6
imp 1047 6
imp 1041 1048
imp 1049 6
+ 72 2
= 1051 40
imp 1052 6
all 1053
imp 1054 6
imp 1055 319
+ 40 2
= 1057 71
imp 1058 6
all 1059
imp 1060 6
+ 117 0
= 1062 249
= 116 986
imp 1064 6
all 1065
imp 1066 6
+ 991 40
= 10 1068
imp 1069 6
all 1070
imp 1071 6
imp 1072 6
imp 1067 1073
imp 1074 6
imp 1075 6
imp 982 1076
imp 1077 6
imp 1078 6
imp 70 1079
imp 1080 6
imp 1081 6
all 1082
imp 1083 6
imp 1084 6
all 1085
imp 1086 6
= 12 249
imp 1088 6
all 1089
imp 1090 6
imp 1091 111
all 1092
all 1093
* 259 30
s 1095
= 161 1096
imp 1097 6
all 1098
imp 1099 6
* 2 1096
+ 1101 33
= 10 1102
imp 1103 6
all 1104
imp 1105 6
imp 1106 6
imp 1100 1107
imp 1108 6
imp 1109 6
imp 1094 1110
imp 1111 6
imp 1112 6
imp 70 1113
imp 1114 6
imp 1115 6
all 1116
imp 1117 6
imp 1118 6
all 1119
imp 1120 6
imp 1121 445
imp 1122 6
imp 1123 6
imp 1087 1124
imp 1125 6
imp 1126 6
imp 1063 1127
imp 1128 6
imp 1129 6
all 1130
imp 1131 6
imp 1132 6
all 1133
imp 1134 6
imp 1135 6
all 1136
imp 1137 6
imp 1138 6
all 1139
imp 1140 6
imp 1061 1141
imp 1142 6
imp 1056 1143
imp 1144 6
= 10 50
imp 1146 6
imp 1145 1147
imp 1148 6
imp 1149 6
imp 1050 1150
imp 1151 6
imp 1152 6
all 1153
imp 1154 6
imp 1155 6
all 1156
imp 1157 6
imp 1158 528
imp 1159 6
imp 1160 6
imp 193 1161
imp 1162 6
imp 1163 6
all 1164
imp 1165 6
imp 1166 6
all 1167
imp 1168 6
imp 1035 1169
all 1170
imp 1171 6
imp 1031 1172
imp 1173 6
imp 1174 6
imp 159 1175
imp 1176 6
imp 1177 6
all 1178
imp 1179 6
imp 1180 6
all 1181
imp 1182 6
= 3 1018
imp 1184 6
all 1185
imp 1186 6
+ 1023 0
= 10 1188
imp 1189 6
all 1190
imp 1191 6
imp 1192 6
imp 1187 1193
imp 1194 6
* 115 377
s 1196
= 12 1197
imp 1198 6
all 1199
imp 1200 6
* 2 1197
+ 1202 10
= 194 1203
imp 1204 6
all 1205
imp 1206 6
imp 1207 6
imp 1201 1208
imp 1209 6
imp 1210 1150
imp 1211 6
imp 1212 6
all 1213
imp 1214 6
imp 1215 6
all 1216
imp 1217 6
imp 1218 528
imp 1219 6
imp 1220 6
imp 193 1221
imp 1222 6
imp 1223 6
all 1224
imp 1225 6
imp 1226 6
all 1227
imp 1228 6
imp 1035 1229
all 1230
imp 1231 6
imp 1195 1232
imp 1233 6
imp 1234 6
imp 159 1235
imp 1236 6
imp 1237 6
all 1238
imp 1239 6
imp 1240 6
all 1241
imp 1242 6
* 10 377
+ 2 1244
= 30 1245
imp 1243 1246
imp 1183 1247
imp 1016 1248
all 1249
all 1250
all 1251
imp 1252 6
imp 1011 1253
imp 1254 6
imp 1255 6
imp 974 1256
imp 1257 6
imp 1258 6
imp 911 1259
imp 1260 6
imp 1261 6
imp 645 1262
imp 1263 6
imp 1264 6
all 1265
imp 1266 6
imp 1267 6
all 1268
imp 1269 6
imp 1270 6
all 1271
imp 1272 6
imp 1273 6
all 1274
imp 1275 6
= 12 326
imp 1277 6
all 1278
imp 1279 6
* 160 20
s 1281
= 12 1282
imp 1283 6
all 1284
imp 1285 6
* 2 1282
+ 1287 10
= 117 1288
imp 1289 6
all 1290
imp 1291 6
imp 1292 6
imp 1286 1293
imp 1294 6
* 160 40
s 1296
= 32 1297
imp 1298 6
all 1299
imp 1300 6
* 2 1297
+ 1302 30
= 13 1303
imp 1304 6
all 1305
imp 1306 6
imp 1307 6
imp 1301 1308
imp 1309 6
+ 2 2
= 33 1311
imp 1312 6
all 1313
imp 1314 6
= 10 30
imp 1315 1316
imp 1315 6
= 10 2
imp 1318 1319
imp 1320 6
imp 1317 1321
imp 1322 6
imp 1323 6
imp 1310 1324
imp 1325 6
imp 1326 6
imp 1295 1327
imp 1328 6
imp 1329 6
all 1330
imp 1331 6
imp 1332 6
all 1333
imp 1334 6
imp 664 1335
imp 1280 1336
all 1337
all 1338
= 12 1297
imp 1340 6
all 1341
imp 1342 6
+ 1302 10
= 13 1344
imp 1345 6
all 1346
imp 1347 6
imp 1348 6
imp 1343 1349
imp 1350 6
= 32 1282
imp 1352 6
all 1353
imp 1354 6
+ 1287 30
= 117 1356
imp 1357 6
all 1358
imp 1359 6
imp 1360 6
imp 1355 1361
imp 1362 6
imp 1363 1324
imp 1364 6
imp 1365 6
imp 1351 1366
imp 1367 6
imp 1368 6
all 1369
imp 1370 6
imp 1371 6
all 1372
imp 1373 6
imp 926 1374
imp 1280 1375
all 1376
all 1377
= 1012 249
imp 1379 6
all 1380
imp 1381 6
= 10 53
+ 2 258
= 30 1384
imp 1383 1385
imp 1383 6
= 30 2
imp 1387 1388
imp 1389 6
imp 1386 1390
imp 1391 6
imp 1243 1392
imp 1183 1393
imp 1382 1394
all 1395
all 1396
all 1397
imp 1398 6
imp 1378 1399
imp 1400 6
imp 1401 6
imp 1339 1402
imp 1403 6
imp 1404 6
imp 1276 1405
imp 1406 6
imp 1407 6
all 1408
imp 1409 6
imp 1410 6
all 1411
imp 1412 6
imp 1413 6
all 1414
imp 1415 6
imp 1416 6
all 1417
imp 1418 6
= 1012 177
imp 1420 6
all 1421
imp 1422 6
* 115 249
s 1424
= 12 1425
imp 1426 6
all 1427
imp 1428 6
* 2 1425
+ 1430 10
= 566 1431
imp 1432 6
all 1433
imp 1434 6
imp 1435 6
imp 1429 1436
imp 1437 6
imp 1438 1150
imp 1439 6
imp 1440 6
all 1441
imp 1442 6
imp 1443 6
all 1444
imp 1445 6
imp 1446 528
imp 1447 6
imp 1448 6
imp 193 1449
imp 1450 6
imp 1451 6
all 1452
imp 1453 6
imp 1454 6
all 1455
imp 1456 6
imp 1035 1457
all 1458
imp 1459 6
imp 1031 1460
imp 1461 6
imp 1462 6
imp 159 1463
imp 1464 6
imp 1465 6
all 1466
imp 1467 6
imp 1468 6
all 1469
imp 1470 6
* 115 258
s 1472
= 12 1473
imp 1474 6
all 1475
imp 1476 6
* 2 1473
+ 1478 10
= 326 1479
imp 1480 6
all 1481
imp 1482 6
imp 1483 6
imp 1477 1484
imp 1485 6
imp 1486 1150
imp 1487 6
imp 1488 6
all 1489
imp 1490 6
imp 1491 6
all 1492
imp 1493 6
imp 1494 528
imp 1495 6
imp 1496 6
imp 193 1497
imp 1498 6
imp 1499 6
all 1500
imp 1501 6
imp 1502 6
all 1503
imp 1504 6
imp 1035 1505
all 1506
imp 1507 6
imp 1195 1508
imp 1509 6
imp 1510 6
imp 159 1511
imp 1512 6
imp 1513 6
all 1514
imp 1515 6
imp 1516 6
all 1517
imp 1518 6
+ 2 20
= 30 1520
imp 1383 1521
imp 1522 1390
imp 1523 6
imp 1519 1524
imp 1471 1525
imp 1423 1526
all 1527
all 1528
all 1529
imp 1419 1530
all 1531
all 1532
all 1533
all 1534
all 1535
all 1536"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n17
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
v n8
s 117
s 118
* 119 30
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 40
= 10 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 114 135
imp 136 6
imp 137 6
imp 70 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 53 2
= 147 57
imp 148 6
all 149
imp 150 6
+ 62 51
= 10 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 158 6
s 33
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 33
= 10 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
v n9
= 32 177
imp 178 6
all 179
imp 180 6
= 12 35
imp 182 6
all 183
imp 184 6
+ 41 10
= 40 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
v n16
* 115 194
s 195
= 12 196
imp 197 6
all 198
imp 199 6
* 2 196
+ 201 10
= 4 202
imp 203 6
all 204
imp 205 6
imp 206 6
imp 200 207
imp 208 6
v n21
= 12 210
imp 211 6
all 212
imp 213 6
imp 214 111
all 215
all 216
s 13
+ 218 2
v n19
s 220
* 221 30
s 222
= 219 223
imp 224 6
all 225
imp 226 6
* 2 223
+ 228 13
= 10 229
imp 230 6
all 231
imp 232 6
imp 233 6
imp 227 234
imp 235 6
imp 236 6
imp 217 237
imp 238 6
imp 239 6
imp 70 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
v n13
s 249
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 147 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 4
s 312
+ 313 2
= 314 177
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 177 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 4
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 161 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 117
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 218 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 248 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 209 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 193 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 181 539
all 540
imp 541 6
imp 176 542
imp 543 6
imp 544 6
imp 159 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 163
imp 554 6
all 555
imp 556 6
+ 168 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 193 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 181 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 159 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 146 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
imp 636 6
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
= 12 194
imp 646 6
all 647
imp 648 6
* 11 177
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 71 657
imp 658 6
all 659
imp 660 6
imp 661 6
imp 655 662
imp 663 6
= 12 331
imp 665 6
all 666
imp 667 6
imp 668 111
all 669
all 670
s 20
+ 672 2
* 341 30
s 674
= 673 675
imp 676 6
all 677
imp 678 6
* 2 675
+ 680 20
= 10 681
imp 682 6
all 683
imp 684 6
imp 685 6
imp 679 686
imp 687 6
imp 688 6
imp 671 689
imp 690 6
imp 691 6
imp 70 692
imp 693 6
imp 694 6
all 695
imp 696 6
imp 697 6
all 698
imp 699 6
= 12 259
imp 701 6
all 702
imp 703 6
imp 704 111
all 705
all 706
s 177
s 708
* 709 30
s 710
= 219 711
imp 712 6
all 713
imp 714 6
* 2 711
+ 716 13
= 10 717
imp 718 6
all 719
imp 720 6
imp 721 6
imp 715 722
imp 723 6
imp 724 6
imp 707 725
imp 726 6
imp 727 6
imp 70 728
imp 729 6
imp 730 6
all 731
imp 732 6
imp 733 6
all 734
imp 735 6
= 0 51
imp 737 288
= 147 33
imp 739 6
all 740
imp 741 6
= 32 40
imp 743 6
all 744
imp 745 6
* 33 0
+ 747 2
= 748 40
imp 749 6
imp 746 750
imp 751 6
imp 752 6
all 753
imp 754 6
imp 742 755
imp 756 6
imp 738 757
imp 758 6
= 673 20
imp 760 6
all 761
imp 762 6
imp 763 289
+ 20 2
= 765 20
imp 766 6
all 767
imp 768 6
+ 71 0
= 770 71
= 12 377
imp 772 6
all 773
imp 774 6
imp 775 111
all 776
all 777
* 250 30
s 779
= 116 780
imp 781 6
all 782
imp 783 6
* 2 780
+ 785 40
= 10 786
imp 787 6
all 788
imp 789 6
imp 790 6
imp 784 791
imp 792 6
imp 793 6
imp 778 794
imp 795 6
imp 796 6
imp 70 797
imp 798 6
imp 799 6
all 800
imp 801 6
imp 802 6
all 803
imp 804 6
= 161 780
imp 806 6
all 807
imp 808 6
+ 785 33
= 10 810
imp 811 6
all 812
imp 813 6
imp 814 6
imp 809 815
imp 816 6
imp 817 6
imp 778 818
imp 819 6
imp 820 6
imp 70 821
imp 822 6
imp 823 6
all 824
imp 825 6
imp 826 6
all 827
imp 828 6
* 50 40
= 830 10
imp 831 6
imp 439 832
imp 833 6
imp 834 6
imp 829 835
imp 836 6
imp 837 6
imp 805 838
imp 839 6
imp 840 6
imp 771 841
imp 842 6
imp 843 6
all 844
imp 845 6
imp 846 6
all 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 769 855
imp 856 6
imp 764 857
imp 858 6
* 672 71
s 860
= 32 861
imp 862 6
all 863
imp 864 6
* 2 861
+ 866 30
= 258 867
imp 868 6
all 869
imp 870 6
imp 871 6
imp 865 872
imp 873 6
* 10 30
* 875 2
= 40 876
imp 877 6
imp 874 878
imp 879 6
imp 880 6
imp 859 881
imp 882 6
imp 883 6
imp 759 884
imp 885 6
imp 886 6
imp 736 887
imp 888 6
imp 889 6
imp 700 890
imp 891 6
imp 892 6
all 893
imp 894 6
imp 895 6
all 896
imp 897 6
imp 898 6
all 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 6
all 905
imp 906 6
imp 664 907
imp 649 908
all 909
all 910
* 11 20
s 912
= 32 913
imp 914 6
all 915
imp 916 6
* 2 913
+ 918 30
= 117 919
imp 920 6
all 921
imp 922 6
imp 923 6
imp 917 924
imp 925 6
* 672 117
s 927
= 32 928
imp 929 6
all 930
imp 931 6
* 2 928
+ 933 30
= 177 934
imp 935 6
all 936
imp 937 6
imp 938 6
imp 932 939
imp 940 6
imp 941 878
imp 942 6
imp 943 6
imp 859 944
imp 945 6
imp 946 6
imp 759 947
imp 948 6
imp 949 6
imp 736 950
imp 951 6
imp 952 6
imp 700 953
imp 954 6
imp 955 6
all 956
imp 957 6
imp 958 6
all 959
imp 960 6
imp 961 6
all 962
imp 963 6
imp 964 6
all 965
imp 966 6
imp 967 6
all 968
imp 969 6
imp 926 970
imp 649 971
all 972
all 973
v n18
= 12 975
imp 976 6
all 977
imp 978 6
imp 979 111
all 980
all 981
+ 378 2
s 194
* 984 30
s 985
= 983 986
imp 987 6
all 988
imp 989 6
* 2 986
+ 991 377
= 10 992
imp 993 6
all 994
imp 995 6
imp 996 6
imp 990 997
imp 998 6
imp 999 6
imp 982 1000
imp 1001 6
imp 1002 6
imp 70 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
all 1009
imp 1010 6
+ 0 2
= 1012 4
imp 1013 6
all 1014
imp 1015 6
* 115 30
s 1017
= 161 1018
imp 1019 6
all 1020
imp 1021 6
* 2 1018
+ 1023 33
= 10 1024
imp 1025 6
all 1026
imp 1027 6
imp 1028 6
imp 1022 1029
imp 1030 6
= 32 13
imp 1032 6
all 1033
imp 1034 6
* 115 4
s 1036
= 12 1037
imp 1038 6
all 1039
imp 1040 6
* 2 1037
+ 1042 10
= 975 1043
imp 1044 6
all 1045
imp 1046 6
imp 1047 6
imp 1041 1048
imp 1049 6
+ 72 2
= 1051 40
imp 1052 6
all 1053
imp 1054 6
imp 1055 319
+ 40 2
= 1057 71
imp 1058 6
all 1059
imp 1060 6
+ 117 0
= 1062 249
= 116 986
imp 1064 6
all 1065
imp 1066 6
+ 991 40
= 10 1068
imp 1069 6
all 1070
imp 1071 6
imp 1072 6
imp 1067 1073
imp 1074 6
imp 1075 6
imp 982 1076
imp 1077 6
imp 1078 6
imp 70 1079
imp 1080 6
imp 1081 6
all 1082
imp 1083 6
imp 1084 6
all 1085
imp 1086 6
= 12 249
imp 1088 6
all 1089
imp 1090 6
imp 1091 111
all 1092
all 1093
* 259 30
s 1095
= 161 1096
imp 1097 6
all 1098
imp 1099 6
* 2 1096
+ 1101 33
= 10 1102
imp 1103 6
all 1104
imp 1105 6
imp 1106 6
imp 1100 1107
imp 1108 6
imp 1109 6
imp 1094 1110
imp 1111 6
imp 1112 6
imp 70 1113
imp 1114 6
imp 1115 6
all 1116
imp 1117 6
imp 1118 6
all 1119
imp 1120 6
imp 1121 445
imp 1122 6
imp 1123 6
imp 1087 1124
imp 1125 6
imp 1126 6
imp 1063 1127
imp 1128 6
imp 1129 6
all 1130
imp 1131 6
imp 1132 6
all 1133
imp 1134 6
imp 1135 6
all 1136
imp 1137 6
imp 1138 6
all 1139
imp 1140 6
imp 1061 1141
imp 1142 6
imp 1056 1143
imp 1144 6
= 10 50
imp 1146 6
imp 1145 1147
imp 1148 6
imp 1149 6
imp 1050 1150
imp 1151 6
imp 1152 6
all 1153
imp 1154 6
imp 1155 6
all 1156
imp 1157 6
imp 1158 528
imp 1159 6
imp 1160 6
imp 193 1161
imp 1162 6
imp 1163 6
all 1164
imp 1165 6
imp 1166 6
all 1167
imp 1168 6
imp 1035 1169
all 1170
imp 1171 6
imp 1031 1172
imp 1173 6
imp 1174 6
imp 159 1175
imp 1176 6
imp 1177 6
all 1178
imp 1179 6
imp 1180 6
all 1181
imp 1182 6
= 3 1018
imp 1184 6
all 1185
imp 1186 6
+ 1023 0
= 10 1188
imp 1189 6
all 1190
imp 1191 6
imp 1192 6
imp 1187 1193
imp 1194 6
* 115 377
s 1196
= 12 1197
imp 1198 6
all 1199
imp 1200 6
* 2 1197
+ 1202 10
= 194 1203
imp 1204 6
all 1205
imp 1206 6
imp 1207 6
imp 1201 1208
imp 1209 6
imp 1210 1150
imp 1211 6
imp 1212 6
all 1213
imp 1214 6
imp 1215 6
all 1216
imp 1217 6
imp 1218 528
imp 1219 6
imp 1220 6
imp 193 1221
imp 1222 6
imp 1223 6
all 1224
imp 1225 6
imp 1226 6
all 1227
imp 1228 6
imp 1035 1229
all 1230
imp 1231 6
imp 1195 1232
imp 1233 6
imp 1234 6
imp 159 1235
imp 1236 6
imp 1237 6
all 1238
imp 1239 6
imp 1240 6
all 1241
imp 1242 6
* 10 377
+ 2 1244
= 30 1245
imp 1243 1246
imp 1183 1247
imp 1016 1248
all 1249
all 1250
all 1251
imp 1252 6
imp 1011 1253
imp 1254 6
imp 1255 6
imp 974 1256
imp 1257 6
imp 1258 6
imp 911 1259
imp 1260 6
imp 1261 6
imp 645 1262
imp 1263 6
imp 1264 6
all 1265
imp 1266 6
imp 1267 6
all 1268
imp 1269 6
imp 1270 6
all 1271
imp 1272 6
imp 1273 6
all 1274
imp 1275 6
= 12 326
imp 1277 6
all 1278
imp 1279 6
* 160 20
s 1281
= 12 1282
imp 1283 6
all 1284
imp 1285 6
* 2 1282
+ 1287 10
= 117 1288
imp 1289 6
all 1290
imp 1291 6
imp 1292 6
imp 1286 1293
imp 1294 6
* 160 40
s 1296
= 32 1297
imp 1298 6
all 1299
imp 1300 6
* 2 1297
+ 1302 30
= 13 1303
imp 1304 6
all 1305
imp 1306 6
imp 1307 6
imp 1301 1308
imp 1309 6
+ 2 2
= 33 1311
imp 1312 6
all 1313
imp 1314 6
= 10 30
imp 1315 1316
imp 1315 6
= 10 2
imp 1318 1319
imp 1320 6
imp 1317 1321
imp 1322 6
imp 1323 6
imp 1310 1324
imp 1325 6
imp 1326 6
imp 1295 1327
imp 1328 6
imp 1329 6
all 1330
imp 1331 6
imp 1332 6
all 1333
imp 1334 6
imp 664 1335
imp 1280 1336
all 1337
all 1338
= 12 1297
imp 1340 6
all 1341
imp 1342 6
+ 1302 10
= 13 1344
imp 1345 6
all 1346
imp 1347 6
imp 1348 6
imp 1343 1349
imp 1350 6
= 32 1282
imp 1352 6
all 1353
imp 1354 6
+ 1287 30
= 117 1356
imp 1357 6
all 1358
imp 1359 6
imp 1360 6
imp 1355 1361
imp 1362 6
imp 1363 1324
imp 1364 6
imp 1365 6
imp 1351 1366
imp 1367 6
imp 1368 6
all 1369
imp 1370 6
imp 1371 6
all 1372
imp 1373 6
imp 926 1374
imp 1280 1375
all 1376
all 1377
= 1012 249
imp 1379 6
all 1380
imp 1381 6
= 10 53
+ 2 258
= 30 1384
imp 1383 1385
imp 1383 6
= 30 2
imp 1387 1388
imp 1389 6
imp 1386 1390
imp 1391 6
imp 1243 1392
imp 1183 1393
imp 1382 1394
all 1395
all 1396
all 1397
imp 1398 6
imp 1378 1399
imp 1400 6
imp 1401 6
imp 1339 1402
imp 1403 6
imp 1404 6
imp 1276 1405
imp 1406 6
imp 1407 6
all 1408
imp 1409 6
imp 1410 6
all 1411
imp 1412 6
imp 1413 6
all 1414
imp 1415 6
imp 1416 6
all 1417
hyp
= 1012 71
imp 1420 6
all 1421
imp 1422 6
imp 581 1150
imp 1424 6
imp 1425 6
all 1426
imp 1427 6
imp 1428 6
all 1429
imp 1430 6
imp 1431 528
imp 1432 6
imp 1433 6
imp 193 1434
imp 1435 6
imp 1436 6
all 1437
imp 1438 6
imp 1439 6
all 1440
imp 1441 6
imp 1035 1442
all 1443
imp 1444 6
imp 1031 1445
imp 1446 6
imp 1447 6
imp 159 1448
imp 1449 6
imp 1450 6
all 1451
imp 1452 6
imp 1453 6
all 1454
imp 1455 6
* 115 326
s 1457
= 12 1458
imp 1459 6
all 1460
imp 1461 6
* 2 1458
+ 1463 10
= 249 1464
imp 1465 6
all 1466
imp 1467 6
imp 1468 6
imp 1462 1469
imp 1470 6
imp 1471 1150
imp 1472 6
imp 1473 6
all 1474
imp 1475 6
imp 1476 6
all 1477
imp 1478 6
imp 1479 528
imp 1480 6
imp 1481 6
imp 193 1482
imp 1483 6
imp 1484 6
all 1485
imp 1486 6
imp 1487 6
all 1488
imp 1489 6
imp 1035 1490
all 1491
imp 1492 6
imp 1195 1493
imp 1494 6
imp 1495 6
imp 159 1496
imp 1497 6
imp 1498 6
all 1499
imp 1500 6
imp 1501 6
all 1502
imp 1503 6
+ 2 117
= 30 1505
imp 1383 1506
imp 1507 1390
imp 1508 6
imp 1504 1509
imp 1456 1510
imp 1423 1511
all 1512
all 1513
all 1514
= 1012 258
imp 1516 6
all 1517
imp 1518 6
imp 1031 1232
imp 1520 6
imp 1521 6
imp 159 1522
imp 1523 6
imp 1524 6
all 1525
imp 1526 6
imp 1527 6
all 1528
imp 1529 6
* 115 249
s 1531
= 12 1532
imp 1533 6
all 1534
imp 1535 6
* 2 1532
+ 1537 10
= 566 1538
imp 1539 6
all 1540
imp 1541 6
imp 1542 6
imp 1536 1543
imp 1544 6
imp 1545 1150
imp 1546 6
imp 1547 6
all 1548
imp 1549 6
imp 1550 6
all 1551
imp 1552 6
imp 1553 528
imp 1554 6
imp 1555 6
imp 193 1556
imp 1557 6
imp 1558 6
all 1559
imp 1560 6
imp 1561 6
all 1562
imp 1563 6
imp 1035 1564
all 1565
imp 1566 6
imp 1195 1567
imp 1568 6
imp 1569 6
imp 159 1570
imp 1571 6
imp 1572 6
all 1573
imp 1574 6
imp 1575 6
all 1576
imp 1577 6
+ 2 177
= 30 1579
imp 1383 1580
imp 1581 1390
imp 1582 6
imp 1578 1583
imp 1530 1584
imp 1519 1585
all 1586
all 1587
all 1588
= 1012 326
imp 1590 6
all 1591
imp 1592 6
imp 209 1150
imp 1594 6
imp 1595 6
all 1596
imp 1597 6
imp 1598 6
all 1599
imp 1600 6
imp 1601 528
imp 1602 6
imp 1603 6
imp 193 1604
imp 1605 6
imp 1606 6
all 1607
imp 1608 6
imp 1609 6
all 1610
imp 1611 6
imp 1035 1612
all 1613
imp 1614 6
imp 1031 1615
imp 1616 6
imp 1617 6
imp 159 1618
imp 1619 6
imp 1620 6
all 1621
imp 1622 6
imp 1623 6
all 1624
imp 1625 6
imp 1195 1445
imp 1627 6
imp 1628 6
imp 159 1629
imp 1630 6
imp 1631 6
all 1632
imp 1633 6
imp 1634 6
all 1635
imp 1636 6
+ 2 71
= 30 1638
imp 1383 1639
imp 1640 1390
imp 1641 6
imp 1637 1642
imp 1626 1643
imp 1593 1644
all 1645
all 1646
all 1647
intro 1419
mp 1398 1419 1419
intro 1650
intro 1651
mp 1400 1419 1652
intro 1653
dne 1654
mp 1398 1649 1655
intro 1656
mp 1378 1419 1419
intro 1658
intro 1659
mp 1400 1419 1660
intro 1661
dne 1662
mp 1378 1657 1663
intro 1664
mp 1401 1419 1419
intro 1666
intro 1667
mp 1403 1419 1668
intro 1669
dne 1670
mp 1401 1665 1671
intro 1672
mp 1339 1419 1419
intro 1674
intro 1675
mp 1403 1419 1676
intro 1677
dne 1678
mp 1339 1673 1679
intro 1680
mp 1404 1419 1419
intro 1682
intro 1683
mp 1406 1419 1684
intro 1685
dne 1686
mp 1404 1681 1687
intro 1688
mp 1276 1419 1419
intro 1690
intro 1691
mp 1406 1419 1692
intro 1693
dne 1694
mp 1276 1689 1695
intro 1696
mp 1407 1697 1419
mp 1398 1419 1698
intro 1699
gen 1700
mp 1409 1419 1701
intro 1702
dne 1703
mp 1648 1419 1704
intro 1705
gen 1706
mp 1412 1419 1707
intro 1708
dne 1709
mp 1589 1419 1710
intro 1711
gen 1712
mp 1415 1419 1713
intro 1714
dne 1715
mp 1515 1419 1716
intro 1717
gen 1718
mp 1418 1419 1719
intro 1720
dne 1721
intro 1722
gen 1723
gen 1724
gen 1725
gen 1726
gen 1727
gen 1728"
run_cmd PeanisMeta.Checked.install ``target ``certificate `FaulSignedUniformProjectLinked.verified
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
end FaulSignedUniformProjectLinked
