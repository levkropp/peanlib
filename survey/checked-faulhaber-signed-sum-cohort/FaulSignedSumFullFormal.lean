import Replay
import FaulSignedSumFullLinked
import FaulSignedUniformTotalFormal
import FaulUniformTotalLinked
import FaulSignedUniformProjectLinked
namespace Peanlib.FaulSignedSumFullFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulSignedSumFullLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n19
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
v n21
= 12 211
imp 212 6
all 213
imp 214 6
imp 215 111
all 216
all 217
s 13
+ 219 2
s 4
* 221 30
s 222
= 220 223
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
imp 218 237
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
* 219 30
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
v n18
= 12 646
imp 647 6
all 648
imp 649 6
* 11 177
s 651
= 32 652
imp 653 6
all 654
imp 655 6
* 2 652
+ 657 30
= 71 658
imp 659 6
all 660
imp 661 6
imp 662 6
imp 656 663
imp 664 6
v n27
= 12 666
imp 667 6
all 668
imp 669 6
imp 670 111
all 671
all 672
s 20
+ 674 2
* 332 30
s 676
= 675 677
imp 678 6
all 679
imp 680 6
* 2 677
+ 682 20
= 10 683
imp 684 6
all 685
imp 686 6
imp 687 6
imp 681 688
imp 689 6
imp 690 6
imp 673 691
imp 692 6
imp 693 6
imp 70 694
imp 695 6
imp 696 6
all 697
imp 698 6
imp 699 6
all 700
imp 701 6
= 12 259
imp 703 6
all 704
imp 705 6
imp 706 111
all 707
all 708
s 177
s 710
* 711 30
s 712
= 220 713
imp 714 6
all 715
imp 716 6
* 2 713
+ 718 13
= 10 719
imp 720 6
all 721
imp 722 6
imp 723 6
imp 717 724
imp 725 6
imp 726 6
imp 709 727
imp 728 6
imp 729 6
imp 70 730
imp 731 6
imp 732 6
all 733
imp 734 6
imp 735 6
all 736
imp 737 6
= 0 51
imp 739 288
= 147 33
imp 741 6
all 742
imp 743 6
= 32 40
imp 745 6
all 746
imp 747 6
* 33 0
+ 749 2
= 750 40
imp 751 6
imp 748 752
imp 753 6
imp 754 6
all 755
imp 756 6
imp 744 757
imp 758 6
imp 740 759
imp 760 6
= 675 20
imp 762 6
all 763
imp 764 6
imp 765 289
+ 20 2
= 767 20
imp 768 6
all 769
imp 770 6
+ 71 0
= 772 71
= 12 377
imp 774 6
all 775
imp 776 6
imp 777 111
all 778
all 779
* 250 30
s 781
= 116 782
imp 783 6
all 784
imp 785 6
* 2 782
+ 787 40
= 10 788
imp 789 6
all 790
imp 791 6
imp 792 6
imp 786 793
imp 794 6
imp 795 6
imp 780 796
imp 797 6
imp 798 6
imp 70 799
imp 800 6
imp 801 6
all 802
imp 803 6
imp 804 6
all 805
imp 806 6
= 161 782
imp 808 6
all 809
imp 810 6
+ 787 33
= 10 812
imp 813 6
all 814
imp 815 6
imp 816 6
imp 811 817
imp 818 6
imp 819 6
imp 780 820
imp 821 6
imp 822 6
imp 70 823
imp 824 6
imp 825 6
all 826
imp 827 6
imp 828 6
all 829
imp 830 6
* 50 40
= 832 10
imp 833 6
imp 439 834
imp 835 6
imp 836 6
imp 831 837
imp 838 6
imp 839 6
imp 807 840
imp 841 6
imp 842 6
imp 773 843
imp 844 6
imp 845 6
all 846
imp 847 6
imp 848 6
all 849
imp 850 6
imp 851 6
all 852
imp 853 6
imp 854 6
all 855
imp 856 6
imp 771 857
imp 858 6
imp 766 859
imp 860 6
* 674 71
s 862
= 32 863
imp 864 6
all 865
imp 866 6
* 2 863
+ 868 30
= 258 869
imp 870 6
all 871
imp 872 6
imp 873 6
imp 867 874
imp 875 6
* 10 30
* 877 2
= 40 878
imp 879 6
imp 876 880
imp 881 6
imp 882 6
imp 861 883
imp 884 6
imp 885 6
imp 761 886
imp 887 6
imp 888 6
imp 738 889
imp 890 6
imp 891 6
imp 702 892
imp 893 6
imp 894 6
all 895
imp 896 6
imp 897 6
all 898
imp 899 6
imp 900 6
all 901
imp 902 6
imp 903 6
all 904
imp 905 6
imp 906 6
all 907
imp 908 6
imp 665 909
imp 650 910
all 911
all 912
* 11 20
s 914
= 32 915
imp 916 6
all 917
imp 918 6
* 2 915
+ 920 30
= 117 921
imp 922 6
all 923
imp 924 6
imp 925 6
imp 919 926
imp 927 6
* 674 117
s 929
= 32 930
imp 931 6
all 932
imp 933 6
* 2 930
+ 935 30
= 177 936
imp 937 6
all 938
imp 939 6
imp 940 6
imp 934 941
imp 942 6
imp 943 880
imp 944 6
imp 945 6
imp 861 946
imp 947 6
imp 948 6
imp 761 949
imp 950 6
imp 951 6
imp 738 952
imp 953 6
imp 954 6
imp 702 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 960 6
all 961
imp 962 6
imp 963 6
all 964
imp 965 6
imp 966 6
all 967
imp 968 6
imp 969 6
all 970
imp 971 6
imp 928 972
imp 650 973
all 974
all 975
= 12 328
imp 977 6
all 978
imp 979 6
imp 980 111
all 981
all 982
+ 312 2
s 646
* 985 30
s 986
= 984 987
imp 988 6
all 989
imp 990 6
* 2 987
+ 992 201
= 10 993
imp 994 6
all 995
imp 996 6
imp 997 6
imp 991 998
imp 999 6
imp 1000 6
imp 983 1001
imp 1002 6
imp 1003 6
imp 70 1004
imp 1005 6
imp 1006 6
all 1007
imp 1008 6
imp 1009 6
all 1010
imp 1011 6
+ 0 2
= 1013 4
imp 1014 6
all 1015
imp 1016 6
* 115 30
s 1018
= 161 1019
imp 1020 6
all 1021
imp 1022 6
* 2 1019
+ 1024 33
= 10 1025
imp 1026 6
all 1027
imp 1028 6
imp 1029 6
imp 1023 1030
imp 1031 6
= 32 13
imp 1033 6
all 1034
imp 1035 6
* 115 201
s 1037
= 12 1038
imp 1039 6
all 1040
imp 1041 6
* 2 1038
+ 1043 10
= 646 1044
imp 1045 6
all 1046
imp 1047 6
imp 1048 6
imp 1042 1049
imp 1050 6
+ 72 2
= 1052 40
imp 1053 6
all 1054
imp 1055 6
imp 1056 319
+ 40 2
= 1058 71
imp 1059 6
all 1060
imp 1061 6
+ 117 0
= 1063 249
imp 650 111
all 1065
all 1066
s 194
* 1068 30
s 1069
= 116 1070
imp 1071 6
all 1072
imp 1073 6
* 2 1070
+ 1075 40
= 10 1076
imp 1077 6
all 1078
imp 1079 6
imp 1080 6
imp 1074 1081
imp 1082 6
imp 1083 6
imp 1067 1084
imp 1085 6
imp 1086 6
imp 70 1087
imp 1088 6
imp 1089 6
all 1090
imp 1091 6
imp 1092 6
all 1093
imp 1094 6
= 12 249
imp 1096 6
all 1097
imp 1098 6
imp 1099 111
all 1100
all 1101
* 259 30
s 1103
= 161 1104
imp 1105 6
all 1106
imp 1107 6
* 2 1104
+ 1109 33
= 10 1110
imp 1111 6
all 1112
imp 1113 6
imp 1114 6
imp 1108 1115
imp 1116 6
imp 1117 6
imp 1102 1118
imp 1119 6
imp 1120 6
imp 70 1121
imp 1122 6
imp 1123 6
all 1124
imp 1125 6
imp 1126 6
all 1127
imp 1128 6
imp 1129 445
imp 1130 6
imp 1131 6
imp 1095 1132
imp 1133 6
imp 1134 6
imp 1064 1135
imp 1136 6
imp 1137 6
all 1138
imp 1139 6
imp 1140 6
all 1141
imp 1142 6
imp 1143 6
all 1144
imp 1145 6
imp 1146 6
all 1147
imp 1148 6
imp 1062 1149
imp 1150 6
imp 1057 1151
imp 1152 6
= 10 50
imp 1154 6
imp 1153 1155
imp 1156 6
imp 1157 6
imp 1051 1158
imp 1159 6
imp 1160 6
all 1161
imp 1162 6
imp 1163 6
all 1164
imp 1165 6
imp 1166 528
imp 1167 6
imp 1168 6
imp 193 1169
imp 1170 6
imp 1171 6
all 1172
imp 1173 6
imp 1174 6
all 1175
imp 1176 6
imp 1036 1177
all 1178
imp 1179 6
imp 1032 1180
imp 1181 6
imp 1182 6
imp 159 1183
imp 1184 6
imp 1185 6
all 1186
imp 1187 6
imp 1188 6
all 1189
imp 1190 6
= 3 1019
imp 1192 6
all 1193
imp 1194 6
+ 1024 0
= 10 1196
imp 1197 6
all 1198
imp 1199 6
imp 1200 6
imp 1195 1201
imp 1202 6
* 115 377
s 1204
= 12 1205
imp 1206 6
all 1207
imp 1208 6
* 2 1205
+ 1210 10
= 194 1211
imp 1212 6
all 1213
imp 1214 6
imp 1215 6
imp 1209 1216
imp 1217 6
imp 1218 1158
imp 1219 6
imp 1220 6
all 1221
imp 1222 6
imp 1223 6
all 1224
imp 1225 6
imp 1226 528
imp 1227 6
imp 1228 6
imp 193 1229
imp 1230 6
imp 1231 6
all 1232
imp 1233 6
imp 1234 6
all 1235
imp 1236 6
imp 1036 1237
all 1238
imp 1239 6
imp 1203 1240
imp 1241 6
imp 1242 6
imp 159 1243
imp 1244 6
imp 1245 6
all 1246
imp 1247 6
imp 1248 6
all 1249
imp 1250 6
* 10 201
+ 2 1252
= 30 1253
imp 1251 1254
imp 1191 1255
imp 1017 1256
all 1257
all 1258
all 1259
imp 1260 6
imp 1012 1261
imp 1262 6
imp 1263 6
imp 976 1264
imp 1265 6
imp 1266 6
imp 913 1267
imp 1268 6
imp 1269 6
imp 645 1270
imp 1271 6
imp 1272 6
all 1273
imp 1274 6
imp 1275 6
all 1276
imp 1277 6
imp 1278 6
all 1279
imp 1280 6
imp 1281 6
all 1282
imp 1283 6
= 12 566
imp 1285 6
all 1286
imp 1287 6
* 11 258
s 1289
= 32 1290
imp 1291 6
all 1292
imp 1293 6
* 2 1290
+ 1295 30
= 326 1296
imp 1297 6
all 1298
imp 1299 6
imp 1300 6
imp 1294 1301
imp 1302 6
* 160 20
s 1304
= 12 1305
imp 1306 6
all 1307
imp 1308 6
* 2 1305
+ 1310 10
= 117 1311
imp 1312 6
all 1313
imp 1314 6
imp 1315 6
imp 1309 1316
imp 1317 6
* 160 40
s 1319
= 32 1320
imp 1321 6
all 1322
imp 1323 6
* 2 1320
+ 1325 30
= 13 1326
imp 1327 6
all 1328
imp 1329 6
imp 1330 6
imp 1324 1331
imp 1332 6
+ 2 2
= 33 1334
imp 1335 6
all 1336
imp 1337 6
= 10 30
imp 1338 1339
imp 1338 6
= 10 2
imp 1341 1342
imp 1343 6
imp 1340 1344
imp 1345 6
imp 1346 6
imp 1333 1347
imp 1348 6
imp 1349 6
imp 1318 1350
imp 1351 6
imp 1352 6
all 1353
imp 1354 6
imp 1355 6
all 1356
imp 1357 6
imp 1303 1358
imp 1288 1359
all 1360
all 1361
= 12 1320
imp 1363 6
all 1364
imp 1365 6
+ 1325 10
= 13 1367
imp 1368 6
all 1369
imp 1370 6
imp 1371 6
imp 1366 1372
imp 1373 6
= 32 1305
imp 1375 6
all 1376
imp 1377 6
+ 1310 30
= 117 1379
imp 1380 6
all 1381
imp 1382 6
imp 1383 6
imp 1378 1384
imp 1385 6
imp 1386 1347
imp 1387 6
imp 1388 6
imp 1374 1389
imp 1390 6
imp 1391 6
all 1392
imp 1393 6
imp 1394 6
all 1395
imp 1396 6
imp 665 1397
imp 1288 1398
all 1399
all 1400
= 1013 377
imp 1402 6
all 1403
imp 1404 6
* 115 4
s 1406
= 12 1407
imp 1408 6
all 1409
imp 1410 6
* 2 1407
+ 1412 10
= 328 1413
imp 1414 6
all 1415
imp 1416 6
imp 1417 6
imp 1411 1418
imp 1419 6
imp 1420 1158
imp 1421 6
imp 1422 6
all 1423
imp 1424 6
imp 1425 6
all 1426
imp 1427 6
imp 1428 528
imp 1429 6
imp 1430 6
imp 193 1431
imp 1432 6
imp 1433 6
all 1434
imp 1435 6
imp 1436 6
all 1437
imp 1438 6
imp 1036 1439
all 1440
imp 1441 6
imp 1032 1442
imp 1443 6
imp 1444 6
imp 159 1445
imp 1446 6
imp 1447 6
all 1448
imp 1449 6
imp 1450 6
all 1451
imp 1452 6
imp 1203 1180
imp 1454 6
imp 1455 6
imp 159 1456
imp 1457 6
imp 1458 6
all 1459
imp 1460 6
imp 1461 6
all 1462
imp 1463 6
= 10 53
+ 2 249
= 30 1466
imp 1465 1467
imp 1465 6
= 30 2
imp 1469 1470
imp 1471 6
imp 1468 1472
imp 1473 6
imp 1464 1474
imp 1453 1475
imp 1405 1476
all 1477
all 1478
all 1479
imp 1480 6
imp 1401 1481
imp 1482 6
imp 1483 6
imp 1362 1484
imp 1485 6
imp 1486 6
imp 1284 1487
imp 1488 6
imp 1489 6
all 1490
imp 1491 6
imp 1492 6
all 1493
imp 1494 6
imp 1495 6
all 1496
imp 1497 6
imp 1498 6
all 1499
imp 1500 6
* 72 30
s 1502
= 161 1503
imp 1504 6
all 1505
imp 1506 6
* 2 1503
+ 1508 33
= 10 1509
imp 1510 6
all 1511
imp 1512 6
imp 1513 6
imp 1507 1514
imp 1515 6
= 32 258
imp 1517 6
all 1518
imp 1519 6
* 115 326
s 1521
= 12 1522
imp 1523 6
all 1524
imp 1525 6
* 2 1522
+ 1527 10
= 249 1528
imp 1529 6
all 1530
imp 1531 6
imp 1532 6
imp 1526 1533
imp 1534 6
+ 378 2
= 1536 40
imp 1537 6
all 1538
imp 1539 6
imp 1540 319
= 1058 377
imp 1542 6
all 1543
imp 1544 6
= 1063 646
= 12 340
imp 1547 6
all 1548
imp 1549 6
imp 1550 111
all 1551
all 1552
s 211
* 1554 30
s 1555
= 116 1556
imp 1557 6
all 1558
imp 1559 6
* 2 1556
+ 1561 40
= 10 1562
imp 1563 6
all 1564
imp 1565 6
imp 1566 6
imp 1560 1567
imp 1568 6
imp 1569 6
imp 1553 1570
imp 1571 6
imp 1572 6
imp 70 1573
imp 1574 6
imp 1575 6
all 1576
imp 1577 6
imp 1578 6
all 1579
imp 1580 6
imp 1581 1132
imp 1582 6
imp 1583 6
imp 1546 1584
imp 1585 6
imp 1586 6
all 1587
imp 1588 6
imp 1589 6
all 1590
imp 1591 6
imp 1592 6
all 1593
imp 1594 6
imp 1595 6
all 1596
imp 1597 6
imp 1545 1598
imp 1599 6
imp 1541 1600
imp 1601 6
imp 1602 1155
imp 1603 6
imp 1604 6
imp 1535 1605
imp 1606 6
imp 1607 6
all 1608
imp 1609 6
imp 1610 6
all 1611
imp 1612 6
imp 1613 528
imp 1614 6
imp 1615 6
imp 193 1616
imp 1617 6
imp 1618 6
all 1619
imp 1620 6
imp 1621 6
all 1622
imp 1623 6
imp 1520 1624
all 1625
imp 1626 6
imp 1516 1627
imp 1628 6
imp 1629 6
imp 159 1630
imp 1631 6
imp 1632 6
all 1633
imp 1634 6
imp 1635 6
all 1636
imp 1637 6
= 3 1503
imp 1639 6
all 1640
imp 1641 6
+ 1508 0
= 10 1643
imp 1644 6
all 1645
imp 1646 6
imp 1647 6
imp 1642 1648
imp 1649 6
* 115 71
s 1651
= 12 1652
imp 1653 6
all 1654
imp 1655 6
* 2 1652
+ 1657 10
= 258 1658
imp 1659 6
all 1660
imp 1661 6
imp 1662 6
imp 1656 1663
imp 1664 6
imp 1665 1605
imp 1666 6
imp 1667 6
all 1668
imp 1669 6
imp 1670 6
all 1671
imp 1672 6
imp 1673 528
imp 1674 6
imp 1675 6
imp 193 1676
imp 1677 6
imp 1678 6
all 1679
imp 1680 6
imp 1681 6
all 1682
imp 1683 6
imp 1520 1684
all 1685
imp 1686 6
imp 1650 1687
imp 1688 6
imp 1689 6
imp 159 1690
imp 1691 6
imp 1692 6
all 1693
imp 1694 6
imp 1695 6
all 1696
imp 1697 6
= 20 53
+ 2 13
= 30 1700
imp 1699 1701
imp 1699 6
imp 1703 1470
imp 1704 6
imp 1702 1705
imp 1706 6
imp 1707 6
imp 1698 1708
imp 1709 6
imp 1710 6
imp 1638 1711
imp 1712 6
imp 1713 6
imp 1501 1714
imp 1715 6
imp 1716 6
all 1717
imp 1718 6
imp 1719 6
all 1720
imp 1721 6
imp 1722 6
all 1723
imp 1724 6
imp 1725 6
all 1726
imp 1727 6
imp 1728 6
all 1729
imp 1730 6
imp 1731 6
all 1732
imp 1733 6
imp 1734 6
all 1735
imp 1736 6
all 1737"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulSignedSumFullLinked.target = (.imp Peanlib.FaulSignedUniformTotalFormal.fullTarget (.imp FaulUniformTotalLinked.target (.imp FaulSignedUniformProjectLinked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulSignedUniformTotalFormal.fullTarget (.imp FaulUniformTotalLinked.target (.imp FaulSignedUniformProjectLinked.target fullTarget))) := terminalExact ▸ FaulSignedSumFullLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulSignedUniformTotalFormal.fullTarget)
    Peanlib.FaulSignedUniformTotalFormal.fullPA.2.1 h0 Peanlib.FaulSignedUniformTotalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := FaulUniformTotalLinked.target)
    FaulUniformTotalLinked.paProof.2.1 h1 FaulUniformTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulSignedUniformProjectLinked.target)
    FaulSignedUniformProjectLinked.paProof.2.1 h2 FaulSignedUniformProjectLinked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulSignedSumFullFormal
#print axioms Peanlib.FaulSignedSumFullFormal.fullTargetExact
#print axioms Peanlib.FaulSignedSumFullFormal.fullDerivation
#print axioms Peanlib.FaulSignedSumFullFormal.fullPA
#print axioms Peanlib.FaulSignedSumFullFormal.exportedNegative
