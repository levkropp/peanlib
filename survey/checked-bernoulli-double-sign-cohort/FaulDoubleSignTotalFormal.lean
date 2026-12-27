import Replay
import FaulDoubleSignTotalLinked
import FaulUniformBundleTotalFormal
import FaulSwapTotalLinked
import FaulDoubleSignCellsFormal
namespace Peanlib.FaulDoubleSignTotalFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulDoubleSignTotalLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n21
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
v n17
* 2 196
+ 202 10
= 201 203
imp 204 6
all 205
imp 206 6
imp 207 6
imp 200 208
imp 209 6
= 12 4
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
s 201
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
= 12 201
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
imp 210 500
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
= 12 328
imp 646 6
all 647
imp 648 6
* 11 201
s 650
= 32 651
imp 652 6
all 653
imp 654 6
v n18
* 2 651
+ 657 30
= 656 658
imp 659 6
all 660
imp 661 6
imp 662 6
imp 655 663
imp 664 6
v n29
= 12 666
imp 667 6
all 668
imp 669 6
imp 670 111
all 671
all 672
s 20
+ 674 2
v n27
s 676
* 677 30
s 678
= 675 679
imp 680 6
all 681
imp 682 6
* 2 679
+ 684 20
= 10 685
imp 686 6
all 687
imp 688 6
imp 689 6
imp 683 690
imp 691 6
imp 692 6
imp 673 693
imp 694 6
imp 695 6
imp 70 696
imp 697 6
imp 698 6
all 699
imp 700 6
imp 701 6
all 702
imp 703 6
= 12 259
imp 705 6
all 706
imp 707 6
imp 708 111
all 709
all 710
s 177
s 712
* 713 30
s 714
= 219 715
imp 716 6
all 717
imp 718 6
* 2 715
+ 720 13
= 10 721
imp 722 6
all 723
imp 724 6
imp 725 6
imp 719 726
imp 727 6
imp 728 6
imp 711 729
imp 730 6
imp 731 6
imp 70 732
imp 733 6
imp 734 6
all 735
imp 736 6
imp 737 6
all 738
imp 739 6
= 0 51
imp 741 288
= 147 33
imp 743 6
all 744
imp 745 6
= 32 40
imp 747 6
all 748
imp 749 6
* 33 0
+ 751 2
= 752 40
imp 753 6
imp 750 754
imp 755 6
imp 756 6
all 757
imp 758 6
imp 746 759
imp 760 6
imp 742 761
imp 762 6
= 675 20
imp 764 6
all 765
imp 766 6
imp 767 289
+ 20 2
= 769 20
imp 770 6
all 771
imp 772 6
+ 71 0
= 774 71
= 12 377
imp 776 6
all 777
imp 778 6
imp 779 111
all 780
all 781
* 250 30
s 783
= 116 784
imp 785 6
all 786
imp 787 6
* 2 784
+ 789 40
= 10 790
imp 791 6
all 792
imp 793 6
imp 794 6
imp 788 795
imp 796 6
imp 797 6
imp 782 798
imp 799 6
imp 800 6
imp 70 801
imp 802 6
imp 803 6
all 804
imp 805 6
imp 806 6
all 807
imp 808 6
= 161 784
imp 810 6
all 811
imp 812 6
+ 789 33
= 10 814
imp 815 6
all 816
imp 817 6
imp 818 6
imp 813 819
imp 820 6
imp 821 6
imp 782 822
imp 823 6
imp 824 6
imp 70 825
imp 826 6
imp 827 6
all 828
imp 829 6
imp 830 6
all 831
imp 832 6
* 50 40
= 834 10
imp 835 6
imp 439 836
imp 837 6
imp 838 6
imp 833 839
imp 840 6
imp 841 6
imp 809 842
imp 843 6
imp 844 6
imp 775 845
imp 846 6
imp 847 6
all 848
imp 849 6
imp 850 6
all 851
imp 852 6
imp 853 6
all 854
imp 855 6
imp 856 6
all 857
imp 858 6
imp 773 859
imp 860 6
imp 768 861
imp 862 6
* 674 71
s 864
= 32 865
imp 866 6
all 867
imp 868 6
* 2 865
+ 870 30
= 258 871
imp 872 6
all 873
imp 874 6
imp 875 6
imp 869 876
imp 877 6
* 10 30
* 879 2
= 40 880
imp 881 6
imp 878 882
imp 883 6
imp 884 6
imp 863 885
imp 886 6
imp 887 6
imp 763 888
imp 889 6
imp 890 6
imp 740 891
imp 892 6
imp 893 6
imp 704 894
imp 895 6
imp 896 6
all 897
imp 898 6
imp 899 6
all 900
imp 901 6
imp 902 6
all 903
imp 904 6
imp 905 6
all 906
imp 907 6
imp 908 6
all 909
imp 910 6
imp 665 911
imp 649 912
all 913
all 914
* 11 377
s 916
= 32 917
imp 918 6
all 919
imp 920 6
* 2 917
+ 922 30
= 194 923
imp 924 6
all 925
imp 926 6
imp 927 6
imp 921 928
imp 929 6
* 674 117
s 931
= 32 932
imp 933 6
all 934
imp 935 6
* 2 932
+ 937 30
= 177 938
imp 939 6
all 940
imp 941 6
imp 942 6
imp 936 943
imp 944 6
imp 945 882
imp 946 6
imp 947 6
imp 863 948
imp 949 6
imp 950 6
imp 763 951
imp 952 6
imp 953 6
imp 740 954
imp 955 6
imp 956 6
imp 704 957
imp 958 6
imp 959 6
all 960
imp 961 6
imp 962 6
all 963
imp 964 6
imp 965 6
all 966
imp 967 6
imp 968 6
all 969
imp 970 6
imp 971 6
all 972
imp 973 6
imp 930 974
imp 649 975
all 976
all 977
v n22
= 12 979
imp 980 6
all 981
imp 982 6
imp 983 111
all 984
all 985
+ 221 2
* 329 30
s 988
= 987 989
imp 990 6
all 991
imp 992 6
* 2 989
+ 994 220
= 10 995
imp 996 6
all 997
imp 998 6
imp 999 6
imp 993 1000
imp 1001 6
imp 1002 6
imp 986 1003
imp 1004 6
imp 1005 6
imp 70 1006
imp 1007 6
imp 1008 6
all 1009
imp 1010 6
imp 1011 6
all 1012
imp 1013 6
+ 0 2
= 1015 4
imp 1016 6
all 1017
imp 1018 6
* 115 30
s 1020
= 161 1021
imp 1022 6
all 1023
imp 1024 6
* 2 1021
+ 1026 33
= 10 1027
imp 1028 6
all 1029
imp 1030 6
imp 1031 6
imp 1025 1032
imp 1033 6
= 32 13
imp 1035 6
all 1036
imp 1037 6
* 115 331
s 1039
= 12 1040
imp 1041 6
all 1042
imp 1043 6
v n26
* 2 1040
+ 1046 10
= 1045 1047
imp 1048 6
all 1049
imp 1050 6
imp 1051 6
imp 1044 1052
imp 1053 6
+ 72 2
= 1055 40
imp 1056 6
all 1057
imp 1058 6
imp 1059 319
+ 40 2
= 1061 71
imp 1062 6
all 1063
imp 1064 6
+ 117 0
= 1066 249
= 12 656
imp 1068 6
all 1069
imp 1070 6
imp 1071 111
all 1072
all 1073
s 194
* 1075 30
s 1076
= 116 1077
imp 1078 6
all 1079
imp 1080 6
* 2 1077
+ 1082 40
= 10 1083
imp 1084 6
all 1085
imp 1086 6
imp 1087 6
imp 1081 1088
imp 1089 6
imp 1090 6
imp 1074 1091
imp 1092 6
imp 1093 6
imp 70 1094
imp 1095 6
imp 1096 6
all 1097
imp 1098 6
imp 1099 6
all 1100
imp 1101 6
= 12 249
imp 1103 6
all 1104
imp 1105 6
imp 1106 111
all 1107
all 1108
* 259 30
s 1110
= 161 1111
imp 1112 6
all 1113
imp 1114 6
* 2 1111
+ 1116 33
= 10 1117
imp 1118 6
all 1119
imp 1120 6
imp 1121 6
imp 1115 1122
imp 1123 6
imp 1124 6
imp 1109 1125
imp 1126 6
imp 1127 6
imp 70 1128
imp 1129 6
imp 1130 6
all 1131
imp 1132 6
imp 1133 6
all 1134
imp 1135 6
imp 1136 445
imp 1137 6
imp 1138 6
imp 1102 1139
imp 1140 6
imp 1141 6
imp 1067 1142
imp 1143 6
imp 1144 6
all 1145
imp 1146 6
imp 1147 6
all 1148
imp 1149 6
imp 1150 6
all 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1065 1156
imp 1157 6
imp 1060 1158
imp 1159 6
= 10 50
imp 1161 6
imp 1160 1162
imp 1163 6
imp 1164 6
imp 1054 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1170 6
all 1171
imp 1172 6
imp 1173 528
imp 1174 6
imp 1175 6
imp 193 1176
imp 1177 6
imp 1178 6
all 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
imp 1038 1184
all 1185
imp 1186 6
imp 1034 1187
imp 1188 6
imp 1189 6
imp 159 1190
imp 1191 6
imp 1192 6
all 1193
imp 1194 6
imp 1195 6
all 1196
imp 1197 6
= 3 1021
imp 1199 6
all 1200
imp 1201 6
+ 1026 0
= 10 1203
imp 1204 6
all 1205
imp 1206 6
imp 1207 6
imp 1202 1208
imp 1209 6
* 115 340
s 1211
= 12 1212
imp 1213 6
all 1214
imp 1215 6
v n24
* 2 1212
+ 1218 10
= 1217 1219
imp 1220 6
all 1221
imp 1222 6
imp 1223 6
imp 1216 1224
imp 1225 6
imp 1226 1165
imp 1227 6
imp 1228 6
all 1229
imp 1230 6
imp 1231 6
all 1232
imp 1233 6
imp 1234 528
imp 1235 6
imp 1236 6
imp 193 1237
imp 1238 6
imp 1239 6
all 1240
imp 1241 6
imp 1242 6
all 1243
imp 1244 6
imp 1038 1245
all 1246
imp 1247 6
imp 1210 1248
imp 1249 6
imp 1250 6
imp 159 1251
imp 1252 6
imp 1253 6
all 1254
imp 1255 6
imp 1256 6
all 1257
imp 1258 6
* 10 220
+ 2 1260
= 30 1261
imp 1259 1262
imp 1198 1263
imp 1019 1264
all 1265
all 1266
all 1267
imp 1268 6
imp 1014 1269
imp 1270 6
imp 1271 6
imp 978 1272
imp 1273 6
imp 1274 6
imp 915 1275
imp 1276 6
imp 1277 6
imp 645 1278
imp 1279 6
imp 1280 6
all 1281
imp 1282 6
imp 1283 6
all 1284
imp 1285 6
imp 1286 6
all 1287
imp 1288 6
imp 1289 6
all 1290
imp 1291 6
= 12 194
imp 1293 6
all 1294
imp 1295 6
* 11 177
s 1297
= 32 1298
imp 1299 6
all 1300
imp 1301 6
* 2 1298
+ 1303 30
= 71 1304
imp 1305 6
all 1306
imp 1307 6
imp 1308 6
imp 1302 1309
imp 1310 6
* 160 377
s 1312
= 12 1313
imp 1314 6
all 1315
imp 1316 6
* 2 1313
+ 1318 10
= 194 1319
imp 1320 6
all 1321
imp 1322 6
imp 1323 6
imp 1317 1324
imp 1325 6
* 160 249
s 1327
= 32 1328
imp 1329 6
all 1330
imp 1331 6
* 2 1328
+ 1333 30
= 566 1334
imp 1335 6
all 1336
imp 1337 6
imp 1338 6
imp 1332 1339
imp 1340 6
+ 2 2
= 33 1342
imp 1343 6
all 1344
imp 1345 6
= 10 30
imp 1346 1347
imp 1346 6
= 10 2
imp 1349 1350
imp 1351 6
imp 1348 1352
imp 1353 6
imp 1354 6
imp 1341 1355
imp 1356 6
imp 1357 6
imp 1326 1358
imp 1359 6
imp 1360 6
all 1361
imp 1362 6
imp 1363 6
all 1364
imp 1365 6
imp 1311 1366
imp 1296 1367
all 1368
all 1369
* 11 20
s 1371
= 32 1372
imp 1373 6
all 1374
imp 1375 6
* 2 1372
+ 1377 30
= 117 1378
imp 1379 6
all 1380
imp 1381 6
imp 1382 6
imp 1376 1383
imp 1384 6
= 12 1328
imp 1386 6
all 1387
imp 1388 6
+ 1333 10
= 566 1390
imp 1391 6
all 1392
imp 1393 6
imp 1394 6
imp 1389 1395
imp 1396 6
= 32 1313
imp 1398 6
all 1399
imp 1400 6
+ 1318 30
= 194 1402
imp 1403 6
all 1404
imp 1405 6
imp 1406 6
imp 1401 1407
imp 1408 6
imp 1409 1355
imp 1410 6
imp 1411 6
imp 1397 1412
imp 1413 6
imp 1414 6
all 1415
imp 1416 6
imp 1417 6
all 1418
imp 1419 6
imp 1385 1420
imp 1296 1421
all 1422
all 1423
* 11 40
s 1425
= 32 1426
imp 1427 6
all 1428
imp 1429 6
* 2 1426
+ 1431 30
= 13 1432
imp 1433 6
all 1434
imp 1435 6
imp 1436 6
imp 1430 1437
imp 1438 6
* 160 258
s 1440
= 12 1441
imp 1442 6
all 1443
imp 1444 6
* 2 1441
+ 1446 10
= 326 1447
imp 1448 6
all 1449
imp 1450 6
imp 1451 6
imp 1445 1452
imp 1453 6
* 160 177
s 1455
= 32 1456
imp 1457 6
all 1458
imp 1459 6
* 2 1456
+ 1461 30
= 71 1462
imp 1463 6
all 1464
imp 1465 6
imp 1466 6
imp 1460 1467
imp 1468 6
imp 1469 1355
imp 1470 6
imp 1471 6
imp 1454 1472
imp 1473 6
imp 1474 6
all 1475
imp 1476 6
imp 1477 6
all 1478
imp 1479 6
imp 1439 1480
imp 1296 1481
all 1482
all 1483
= 12 1456
imp 1485 6
all 1486
imp 1487 6
+ 1461 10
= 71 1489
imp 1490 6
all 1491
imp 1492 6
imp 1493 6
imp 1488 1494
imp 1495 6
= 32 1441
imp 1497 6
all 1498
imp 1499 6
+ 1446 30
= 326 1501
imp 1502 6
all 1503
imp 1504 6
imp 1505 6
imp 1500 1506
imp 1507 6
imp 1508 1355
imp 1509 6
imp 1510 6
imp 1496 1511
imp 1512 6
imp 1513 6
all 1514
imp 1515 6
imp 1516 6
all 1517
imp 1518 6
imp 91 1519
imp 1296 1520
all 1521
all 1522
= 116 220
imp 1524 6
all 1525
imp 1526 6
= 161 196
imp 1528 6
all 1529
imp 1530 6
+ 202 33
= 201 1532
imp 1533 6
all 1534
imp 1535 6
imp 1536 6
imp 1531 1537
imp 1538 6
= 3 568
imp 1540 6
all 1541
imp 1542 6
+ 573 0
= 377 1544
imp 1545 6
all 1546
imp 1547 6
imp 1548 6
imp 1543 1549
imp 1550 6
* 115 117
s 1552
= 12 1553
imp 1554 6
all 1555
imp 1556 6
* 2 1553
+ 1558 10
= 177 1559
imp 1560 6
all 1561
imp 1562 6
imp 1563 6
imp 1557 1564
imp 1565 6
* 115 13
s 1567
= 32 1568
imp 1569 6
all 1570
imp 1571 6
* 2 1568
+ 1573 30
= 20 1574
imp 1575 6
all 1576
imp 1577 6
imp 1578 6
imp 1572 1579
imp 1580 6
= 30 0
= 2 10
imp 1583 6
imp 1582 1584
imp 1585 6
imp 1581 1586
imp 1566 1587
imp 1551 1588
imp 1539 1589
imp 1527 1590
all 1591
all 1592
all 1593
all 1594
all 1595
imp 1596 6
imp 1523 1597
imp 1598 6
imp 1599 6
imp 1484 1600
imp 1601 6
imp 1602 6
imp 1424 1603
imp 1604 6
imp 1605 6
imp 1370 1606
imp 1607 6
imp 1608 6
imp 1292 1609
imp 1610 6
imp 1611 6
all 1612
imp 1613 6
imp 1614 6
all 1615
imp 1616 6
imp 1617 6
all 1618
imp 1619 6
imp 1620 6
all 1621
imp 1622 6
imp 1623 6
all 1624
imp 1625 6
imp 1626 6
all 1627
imp 1628 6
imp 1629 6
all 1630
imp 1631 6
imp 1632 6
all 1633
imp 1634 6
imp 1635 6
all 1636
imp 1637 6
imp 1638 6
all 1639
imp 1640 6
imp 1641 6
all 1642
imp 1643 6
imp 1644 6
all 1645
imp 1646 6
imp 1647 6
all 1648
imp 1649 6
all 1650"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulDoubleSignTotalLinked.target = (.imp Peanlib.FaulUniformBundleTotalFormal.fullTarget (.imp FaulSwapTotalLinked.target (.imp Peanlib.FaulDoubleSignCellsFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulUniformBundleTotalFormal.fullTarget (.imp FaulSwapTotalLinked.target (.imp Peanlib.FaulDoubleSignCellsFormal.fullTarget fullTarget))) := terminalExact ▸ FaulDoubleSignTotalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulUniformBundleTotalFormal.fullTarget)
    Peanlib.FaulUniformBundleTotalFormal.fullPA.2.1 h0 Peanlib.FaulUniformBundleTotalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := FaulSwapTotalLinked.target)
    FaulSwapTotalLinked.paProof.2.1 h1 FaulSwapTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulDoubleSignCellsFormal.fullTarget)
    Peanlib.FaulDoubleSignCellsFormal.fullPA.2.1 h2 Peanlib.FaulDoubleSignCellsFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulDoubleSignTotalFormal
#print axioms Peanlib.FaulDoubleSignTotalFormal.fullTargetExact
#print axioms Peanlib.FaulDoubleSignTotalFormal.fullDerivation
#print axioms Peanlib.FaulDoubleSignTotalFormal.fullPA
#print axioms Peanlib.FaulDoubleSignTotalFormal.exportedNegative
