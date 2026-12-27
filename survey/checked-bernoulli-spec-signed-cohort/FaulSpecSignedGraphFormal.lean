import Replay
import FaulSpecSignedGraphLinked
import FaulSignedUniformTotalFormal
import FaulUniformTotalLinked
import FaulSignedUniformProjectLinked
import FaulSpecCoefficientsFormal
namespace Peanlib.FaulSpecSignedGraphFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulSpecSignedGraphLinked.target))))
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n19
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
v n17
* 2 197
+ 203 11
= 202 204
imp 205 7
all 206
imp 207 7
imp 208 7
imp 201 209
imp 210 7
v n21
= 13 212
imp 213 7
all 214
imp 215 7
imp 216 112
all 217
all 218
s 14
+ 220 2
* 5 31
s 222
= 221 223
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
imp 219 237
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
imp 254 112
all 255
all 256
v n11
s 258
s 259
* 260 31
s 261
= 117 262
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
= 148 0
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
s 202
s 312
+ 313 2
= 314 178
imp 315 7
all 316
imp 317 7
= 2 52
imp 318 319
+ 178 2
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
= 13 202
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
* 220 31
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
imp 211 500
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
v n18
s 646
= 13 647
imp 648 7
all 649
imp 650 7
* 12 178
s 652
= 33 653
imp 654 7
all 655
imp 656 7
* 2 653
+ 658 31
= 72 659
imp 660 7
all 661
imp 662 7
imp 663 7
imp 657 664
imp 665 7
v n27
s 667
= 13 668
imp 669 7
all 670
imp 671 7
imp 672 112
all 673
all 674
s 21
+ 676 2
s 332
* 678 31
s 679
= 677 680
imp 681 7
all 682
imp 683 7
* 2 680
+ 685 21
= 11 686
imp 687 7
all 688
imp 689 7
imp 690 7
imp 684 691
imp 692 7
imp 693 7
imp 675 694
imp 695 7
imp 696 7
imp 71 697
imp 698 7
imp 699 7
all 700
imp 701 7
imp 702 7
all 703
imp 704 7
= 13 259
imp 706 7
all 707
imp 708 7
imp 709 112
all 710
all 711
s 178
s 713
* 714 31
s 715
= 221 716
imp 717 7
all 718
imp 719 7
* 2 716
+ 721 14
= 11 722
imp 723 7
all 724
imp 725 7
imp 726 7
imp 720 727
imp 728 7
imp 729 7
imp 712 730
imp 731 7
imp 732 7
imp 71 733
imp 734 7
imp 735 7
all 736
imp 737 7
imp 738 7
all 739
imp 740 7
= 0 52
imp 742 288
= 148 34
imp 744 7
all 745
imp 746 7
= 33 41
imp 748 7
all 749
imp 750 7
* 34 0
+ 752 2
= 753 41
imp 754 7
imp 751 755
imp 756 7
imp 757 7
all 758
imp 759 7
imp 747 760
imp 761 7
imp 743 762
imp 763 7
= 677 21
imp 765 7
all 766
imp 767 7
imp 768 289
+ 21 2
= 770 21
imp 771 7
all 772
imp 773 7
+ 72 0
= 775 72
= 13 377
imp 777 7
all 778
imp 779 7
imp 780 112
all 781
all 782
* 250 31
s 784
= 117 785
imp 786 7
all 787
imp 788 7
* 2 785
+ 790 41
= 11 791
imp 792 7
all 793
imp 794 7
imp 795 7
imp 789 796
imp 797 7
imp 798 7
imp 783 799
imp 800 7
imp 801 7
imp 71 802
imp 803 7
imp 804 7
all 805
imp 806 7
imp 807 7
all 808
imp 809 7
= 162 785
imp 811 7
all 812
imp 813 7
+ 790 34
= 11 815
imp 816 7
all 817
imp 818 7
imp 819 7
imp 814 820
imp 821 7
imp 822 7
imp 783 823
imp 824 7
imp 825 7
imp 71 826
imp 827 7
imp 828 7
all 829
imp 830 7
imp 831 7
all 832
imp 833 7
* 51 41
= 835 11
imp 836 7
imp 439 837
imp 838 7
imp 839 7
imp 834 840
imp 841 7
imp 842 7
imp 810 843
imp 844 7
imp 845 7
imp 776 846
imp 847 7
imp 848 7
all 849
imp 850 7
imp 851 7
all 852
imp 853 7
imp 854 7
all 855
imp 856 7
imp 857 7
all 858
imp 859 7
imp 774 860
imp 861 7
imp 769 862
imp 863 7
* 676 72
s 865
= 33 866
imp 867 7
all 868
imp 869 7
* 2 866
+ 871 31
= 258 872
imp 873 7
all 874
imp 875 7
imp 876 7
imp 870 877
imp 878 7
* 11 31
* 880 2
= 41 881
imp 882 7
imp 879 883
imp 884 7
imp 885 7
imp 864 886
imp 887 7
imp 888 7
imp 764 889
imp 890 7
imp 891 7
imp 741 892
imp 893 7
imp 894 7
imp 705 895
imp 896 7
imp 897 7
all 898
imp 899 7
imp 900 7
all 901
imp 902 7
imp 903 7
all 904
imp 905 7
imp 906 7
all 907
imp 908 7
imp 909 7
all 910
imp 911 7
imp 666 912
imp 651 913
all 914
all 915
* 12 21
s 917
= 33 918
imp 919 7
all 920
imp 921 7
* 2 918
+ 923 31
= 118 924
imp 925 7
all 926
imp 927 7
imp 928 7
imp 922 929
imp 930 7
* 676 118
s 932
= 33 933
imp 934 7
all 935
imp 936 7
* 2 933
+ 938 31
= 178 939
imp 940 7
all 941
imp 942 7
imp 943 7
imp 937 944
imp 945 7
imp 946 883
imp 947 7
imp 948 7
imp 864 949
imp 950 7
imp 951 7
imp 764 952
imp 953 7
imp 954 7
imp 741 955
imp 956 7
imp 957 7
imp 705 958
imp 959 7
imp 960 7
all 961
imp 962 7
imp 963 7
all 964
imp 965 7
imp 966 7
all 967
imp 968 7
imp 969 7
all 970
imp 971 7
imp 972 7
all 973
imp 974 7
imp 931 975
imp 651 976
all 977
all 978
= 13 329
imp 980 7
all 981
imp 982 7
imp 983 112
all 984
all 985
+ 312 2
s 647
* 988 31
s 989
= 987 990
imp 991 7
all 992
imp 993 7
* 2 990
+ 995 202
= 11 996
imp 997 7
all 998
imp 999 7
imp 1000 7
imp 994 1001
imp 1002 7
imp 1003 7
imp 986 1004
imp 1005 7
imp 1006 7
imp 71 1007
imp 1008 7
imp 1009 7
all 1010
imp 1011 7
imp 1012 7
all 1013
imp 1014 7
+ 0 2
= 1016 5
imp 1017 7
all 1018
imp 1019 7
* 116 31
s 1021
= 162 1022
imp 1023 7
all 1024
imp 1025 7
* 2 1022
+ 1027 34
= 11 1028
imp 1029 7
all 1030
imp 1031 7
imp 1032 7
imp 1026 1033
imp 1034 7
= 33 14
imp 1036 7
all 1037
imp 1038 7
* 116 202
s 1040
= 13 1041
imp 1042 7
all 1043
imp 1044 7
* 2 1041
+ 1046 11
= 646 1047
imp 1048 7
all 1049
imp 1050 7
imp 1051 7
imp 1045 1052
imp 1053 7
+ 73 2
= 1055 41
imp 1056 7
all 1057
imp 1058 7
imp 1059 319
+ 41 2
= 1061 72
imp 1062 7
all 1063
imp 1064 7
+ 118 0
= 1066 249
= 13 646
imp 1068 7
all 1069
imp 1070 7
imp 1071 112
all 1072
all 1073
s 195
* 1075 31
s 1076
= 117 1077
imp 1078 7
all 1079
imp 1080 7
* 2 1077
+ 1082 41
= 11 1083
imp 1084 7
all 1085
imp 1086 7
imp 1087 7
imp 1081 1088
imp 1089 7
imp 1090 7
imp 1074 1091
imp 1092 7
imp 1093 7
imp 71 1094
imp 1095 7
imp 1096 7
all 1097
imp 1098 7
imp 1099 7
all 1100
imp 1101 7
= 13 249
imp 1103 7
all 1104
imp 1105 7
imp 1106 112
all 1107
all 1108
* 259 31
s 1110
= 162 1111
imp 1112 7
all 1113
imp 1114 7
* 2 1111
+ 1116 34
= 11 1117
imp 1118 7
all 1119
imp 1120 7
imp 1121 7
imp 1115 1122
imp 1123 7
imp 1124 7
imp 1109 1125
imp 1126 7
imp 1127 7
imp 71 1128
imp 1129 7
imp 1130 7
all 1131
imp 1132 7
imp 1133 7
all 1134
imp 1135 7
imp 1136 445
imp 1137 7
imp 1138 7
imp 1102 1139
imp 1140 7
imp 1141 7
imp 1067 1142
imp 1143 7
imp 1144 7
all 1145
imp 1146 7
imp 1147 7
all 1148
imp 1149 7
imp 1150 7
all 1151
imp 1152 7
imp 1153 7
all 1154
imp 1155 7
imp 1065 1156
imp 1157 7
imp 1060 1158
imp 1159 7
= 11 51
imp 1161 7
imp 1160 1162
imp 1163 7
imp 1164 7
imp 1054 1165
imp 1166 7
imp 1167 7
all 1168
imp 1169 7
imp 1170 7
all 1171
imp 1172 7
imp 1173 528
imp 1174 7
imp 1175 7
imp 194 1176
imp 1177 7
imp 1178 7
all 1179
imp 1180 7
imp 1181 7
all 1182
imp 1183 7
imp 1039 1184
all 1185
imp 1186 7
imp 1035 1187
imp 1188 7
imp 1189 7
imp 160 1190
imp 1191 7
imp 1192 7
all 1193
imp 1194 7
imp 1195 7
all 1196
imp 1197 7
= 3 1022
imp 1199 7
all 1200
imp 1201 7
+ 1027 0
= 11 1203
imp 1204 7
all 1205
imp 1206 7
imp 1207 7
imp 1202 1208
imp 1209 7
* 116 377
s 1211
= 13 1212
imp 1213 7
all 1214
imp 1215 7
* 2 1212
+ 1217 11
= 195 1218
imp 1219 7
all 1220
imp 1221 7
imp 1222 7
imp 1216 1223
imp 1224 7
imp 1225 1165
imp 1226 7
imp 1227 7
all 1228
imp 1229 7
imp 1230 7
all 1231
imp 1232 7
imp 1233 528
imp 1234 7
imp 1235 7
imp 194 1236
imp 1237 7
imp 1238 7
all 1239
imp 1240 7
imp 1241 7
all 1242
imp 1243 7
imp 1039 1244
all 1245
imp 1246 7
imp 1210 1247
imp 1248 7
imp 1249 7
imp 160 1250
imp 1251 7
imp 1252 7
all 1253
imp 1254 7
imp 1255 7
all 1256
imp 1257 7
* 11 202
+ 2 1259
= 31 1260
imp 1258 1261
imp 1198 1262
imp 1020 1263
all 1264
all 1265
all 1266
imp 1267 7
imp 1015 1268
imp 1269 7
imp 1270 7
imp 979 1271
imp 1272 7
imp 1273 7
imp 916 1274
imp 1275 7
imp 1276 7
imp 645 1277
imp 1278 7
imp 1279 7
all 1280
imp 1281 7
imp 1282 7
all 1283
imp 1284 7
imp 1285 7
all 1286
imp 1287 7
imp 1288 7
all 1289
imp 1290 7
s 566
= 13 1292
imp 1293 7
all 1294
imp 1295 7
* 12 258
s 1297
= 33 1298
imp 1299 7
all 1300
imp 1301 7
* 2 1298
+ 1303 31
= 326 1304
imp 1305 7
all 1306
imp 1307 7
imp 1308 7
imp 1302 1309
imp 1310 7
* 161 21
s 1312
= 13 1313
imp 1314 7
all 1315
imp 1316 7
* 2 1313
+ 1318 11
= 118 1319
imp 1320 7
all 1321
imp 1322 7
imp 1323 7
imp 1317 1324
imp 1325 7
* 161 41
s 1327
= 33 1328
imp 1329 7
all 1330
imp 1331 7
* 2 1328
+ 1333 31
= 14 1334
imp 1335 7
all 1336
imp 1337 7
imp 1338 7
imp 1332 1339
imp 1340 7
+ 2 2
= 34 1342
imp 1343 7
all 1344
imp 1345 7
= 11 31
imp 1346 1347
imp 1346 7
= 11 2
imp 1349 1350
imp 1351 7
imp 1348 1352
imp 1353 7
imp 1354 7
imp 1341 1355
imp 1356 7
imp 1357 7
imp 1326 1358
imp 1359 7
imp 1360 7
all 1361
imp 1362 7
imp 1363 7
all 1364
imp 1365 7
imp 1311 1366
imp 1296 1367
all 1368
all 1369
= 13 1328
imp 1371 7
all 1372
imp 1373 7
+ 1333 11
= 14 1375
imp 1376 7
all 1377
imp 1378 7
imp 1379 7
imp 1374 1380
imp 1381 7
= 33 1313
imp 1383 7
all 1384
imp 1385 7
+ 1318 31
= 118 1387
imp 1388 7
all 1389
imp 1390 7
imp 1391 7
imp 1386 1392
imp 1393 7
imp 1394 1355
imp 1395 7
imp 1396 7
imp 1382 1397
imp 1398 7
imp 1399 7
all 1400
imp 1401 7
imp 1402 7
all 1403
imp 1404 7
imp 666 1405
imp 1296 1406
all 1407
all 1408
= 1016 378
imp 1410 7
all 1411
imp 1412 7
* 116 4
s 1414
= 13 1415
imp 1416 7
all 1417
imp 1418 7
* 2 1415
+ 1420 11
= 328 1421
imp 1422 7
all 1423
imp 1424 7
imp 1425 7
imp 1419 1426
imp 1427 7
imp 1428 1165
imp 1429 7
imp 1430 7
all 1431
imp 1432 7
imp 1433 7
all 1434
imp 1435 7
imp 1436 528
imp 1437 7
imp 1438 7
imp 194 1439
imp 1440 7
imp 1441 7
all 1442
imp 1443 7
imp 1444 7
all 1445
imp 1446 7
imp 1039 1447
all 1448
imp 1449 7
imp 1035 1450
imp 1451 7
imp 1452 7
imp 160 1453
imp 1454 7
imp 1455 7
all 1456
imp 1457 7
imp 1458 7
all 1459
imp 1460 7
imp 1210 1187
imp 1462 7
imp 1463 7
imp 160 1464
imp 1465 7
imp 1466 7
all 1467
imp 1468 7
imp 1469 7
all 1470
imp 1471 7
= 11 54
+ 2 249
= 31 1474
imp 1473 1475
imp 1473 7
= 31 2
imp 1477 1478
imp 1479 7
imp 1476 1480
imp 1481 7
imp 1472 1482
imp 1461 1483
imp 1413 1484
all 1485
all 1486
all 1487
imp 1488 7
imp 1409 1489
imp 1490 7
imp 1491 7
imp 1370 1492
imp 1493 7
imp 1494 7
imp 1291 1495
imp 1496 7
imp 1497 7
all 1498
imp 1499 7
imp 1500 7
all 1501
imp 1502 7
imp 1503 7
all 1504
imp 1505 7
imp 1506 7
all 1507
imp 1508 7
s 73
* 1510 31
s 1511
= 162 1512
imp 1513 7
all 1514
imp 1515 7
* 2 1512
+ 1517 34
= 11 1518
imp 1519 7
all 1520
imp 1521 7
imp 1522 7
imp 1516 1523
imp 1524 7
= 33 259
imp 1526 7
all 1527
imp 1528 7
* 116 326
s 1530
= 13 1531
imp 1532 7
all 1533
imp 1534 7
* 2 1531
+ 1536 11
= 249 1537
imp 1538 7
all 1539
imp 1540 7
imp 1541 7
imp 1535 1542
imp 1543 7
s 378
+ 1545 2
= 1546 41
imp 1547 7
all 1548
imp 1549 7
imp 1550 319
= 1061 378
imp 1552 7
all 1553
imp 1554 7
= 1066 647
= 13 341
imp 1557 7
all 1558
imp 1559 7
imp 1560 112
all 1561
all 1562
s 212
s 1564
* 1565 31
s 1566
= 117 1567
imp 1568 7
all 1569
imp 1570 7
* 2 1567
+ 1572 41
= 11 1573
imp 1574 7
all 1575
imp 1576 7
imp 1577 7
imp 1571 1578
imp 1579 7
imp 1580 7
imp 1563 1581
imp 1582 7
imp 1583 7
imp 71 1584
imp 1585 7
imp 1586 7
all 1587
imp 1588 7
imp 1589 7
all 1590
imp 1591 7
imp 1592 1139
imp 1593 7
imp 1594 7
imp 1556 1595
imp 1596 7
imp 1597 7
all 1598
imp 1599 7
imp 1600 7
all 1601
imp 1602 7
imp 1603 7
all 1604
imp 1605 7
imp 1606 7
all 1607
imp 1608 7
imp 1555 1609
imp 1610 7
imp 1551 1611
imp 1612 7
imp 1613 1162
imp 1614 7
imp 1615 7
imp 1544 1616
imp 1617 7
imp 1618 7
all 1619
imp 1620 7
imp 1621 7
all 1622
imp 1623 7
imp 1624 528
imp 1625 7
imp 1626 7
imp 194 1627
imp 1628 7
imp 1629 7
all 1630
imp 1631 7
imp 1632 7
all 1633
imp 1634 7
imp 1529 1635
all 1636
imp 1637 7
imp 1525 1638
imp 1639 7
imp 1640 7
imp 160 1641
imp 1642 7
imp 1643 7
all 1644
imp 1645 7
imp 1646 7
all 1647
imp 1648 7
= 3 1512
imp 1650 7
all 1651
imp 1652 7
+ 1517 0
= 11 1654
imp 1655 7
all 1656
imp 1657 7
imp 1658 7
imp 1653 1659
imp 1660 7
* 116 72
s 1662
= 13 1663
imp 1664 7
all 1665
imp 1666 7
* 2 1663
+ 1668 11
= 258 1669
imp 1670 7
all 1671
imp 1672 7
imp 1673 7
imp 1667 1674
imp 1675 7
imp 1676 1616
imp 1677 7
imp 1678 7
all 1679
imp 1680 7
imp 1681 7
all 1682
imp 1683 7
imp 1684 528
imp 1685 7
imp 1686 7
imp 194 1687
imp 1688 7
imp 1689 7
all 1690
imp 1691 7
imp 1692 7
all 1693
imp 1694 7
imp 1529 1695
all 1696
imp 1697 7
imp 1661 1698
imp 1699 7
imp 1700 7
imp 160 1701
imp 1702 7
imp 1703 7
all 1704
imp 1705 7
imp 1706 7
all 1707
imp 1708 7
= 676 54
+ 2 14
= 31 1711
imp 1710 1712
imp 1710 7
imp 1714 1478
imp 1715 7
imp 1713 1716
imp 1717 7
+ 31 2
= 1719 178
imp 1720 7
all 1721
imp 1722 7
= 1061 249
imp 1724 7
all 1725
imp 1726 7
+ 34 0
= 1728 326
imp 1727 1729
+ 249 2
= 1731 41
imp 1732 7
all 1733
imp 1734 7
imp 1735 742
imp 1736 7
imp 1730 1737
imp 1738 7
+ 250 2
= 1740 41
imp 1741 7
all 1742
imp 1743 7
imp 1744 288
= 1066 195
= 117 223
imp 1747 7
all 1748
imp 1749 7
+ 228 41
= 11 1751
imp 1752 7
all 1753
imp 1754 7
imp 1755 7
imp 1750 1756
imp 1757 7
imp 1758 7
imp 219 1759
imp 1760 7
imp 1761 7
imp 71 1762
imp 1763 7
imp 1764 7
all 1765
imp 1766 7
imp 1767 7
all 1768
imp 1769 7
* 51 14
= 1771 11
imp 1772 7
imp 439 1773
imp 1774 7
imp 1775 7
imp 1136 1776
imp 1777 7
imp 1778 7
imp 1770 1779
imp 1780 7
imp 1781 7
imp 1746 1782
imp 1783 7
imp 1784 7
all 1785
imp 1786 7
imp 1787 7
all 1788
imp 1789 7
imp 1790 7
all 1791
imp 1792 7
imp 1793 7
all 1794
imp 1795 7
imp 1727 1796
imp 1797 7
imp 1745 1798
imp 1799 7
= 1740 34
imp 1801 7
all 1802
imp 1803 7
imp 1804 289
+ 34 2
= 1806 249
imp 1807 7
all 1808
imp 1809 7
+ 21 0
= 1811 195
= 13 326
imp 1813 7
all 1814
imp 1815 7
imp 1816 112
all 1817
all 1818
* 73 31
s 1820
= 162 1821
imp 1822 7
all 1823
imp 1824 7
* 2 1821
+ 1826 34
= 11 1827
imp 1828 7
all 1829
imp 1830 7
imp 1831 7
imp 1825 1832
imp 1833 7
imp 1834 7
imp 1819 1835
imp 1836 7
imp 1837 7
imp 71 1838
imp 1839 7
imp 1840 7
all 1841
imp 1842 7
imp 1843 7
all 1844
imp 1845 7
imp 1846 840
imp 1847 7
imp 1848 7
imp 1770 1849
imp 1850 7
imp 1851 7
imp 1812 1852
imp 1853 7
imp 1854 7
all 1855
imp 1856 7
imp 1857 7
all 1858
imp 1859 7
imp 1860 7
all 1861
imp 1862 7
imp 1863 7
all 1864
imp 1865 7
imp 1810 1866
imp 1867 7
imp 1805 1868
imp 1869 7
s 250
+ 1871 2
= 1872 41
imp 1873 7
all 1874
imp 1875 7
imp 1876 319
= 1061 250
imp 1878 7
all 1879
imp 1880 7
= 1066 1075
= 13 1564
imp 1883 7
all 1884
imp 1885 7
imp 1886 112
all 1887
all 1888
s 5
* 1890 31
s 1891
= 117 1892
imp 1893 7
all 1894
imp 1895 7
* 2 1892
+ 1897 41
= 11 1898
imp 1899 7
all 1900
imp 1901 7
imp 1902 7
imp 1896 1903
imp 1904 7
imp 1905 7
imp 1889 1906
imp 1907 7
imp 1908 7
imp 71 1909
imp 1910 7
imp 1911 7
all 1912
imp 1913 7
imp 1914 7
all 1915
imp 1916 7
imp 1917 1139
imp 1918 7
imp 1919 7
imp 1882 1920
imp 1921 7
imp 1922 7
all 1923
imp 1924 7
imp 1925 7
all 1926
imp 1927 7
imp 1928 7
all 1929
imp 1930 7
imp 1931 7
all 1932
imp 1933 7
imp 1881 1934
imp 1935 7
imp 1877 1936
imp 1937 7
* 1 2
s 326
* 1940 31
= 1939 1941
imp 1942 7
imp 1938 1943
imp 1944 7
imp 1945 7
imp 1870 1946
imp 1947 7
imp 1948 7
imp 1800 1949
imp 1950 7
imp 1951 7
imp 1739 1952
imp 1953 7
imp 1954 7
all 1955
imp 1956 7
imp 1957 7
all 1958
imp 1959 7
imp 1960 7
all 1961
imp 1962 7
imp 1963 7
all 1964
imp 1965 7
imp 1723 1966
all 1967
imp 1968 7
imp 1718 1969
imp 1970 7
imp 1971 7
imp 1709 1972
imp 1973 7
imp 1974 7
imp 1649 1975
imp 1976 7
imp 1977 7
imp 1509 1978
imp 1979 7
imp 1980 7
all 1981
imp 1982 7
imp 1983 7
all 1984
imp 1985 7
imp 1986 7
all 1987
imp 1988 7
imp 1989 7
all 1990
imp 1991 7
imp 1992 7
all 1993
imp 1994 7
imp 1995 7
all 1996
imp 1997 7
imp 1998 7
all 1999
imp 2000 7
all 2001"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulSpecSignedGraphLinked.target = (.imp Peanlib.FaulSignedUniformTotalFormal.fullTarget (.imp FaulUniformTotalLinked.target (.imp FaulSignedUniformProjectLinked.target (.imp Peanlib.FaulSpecCoefficientsFormal.fullTarget fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulSignedUniformTotalFormal.fullTarget (.imp FaulUniformTotalLinked.target (.imp FaulSignedUniformProjectLinked.target (.imp Peanlib.FaulSpecCoefficientsFormal.fullTarget fullTarget)))) := terminalExact ▸ FaulSpecSignedGraphLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulSignedUniformTotalFormal.fullTarget)
    Peanlib.FaulSignedUniformTotalFormal.fullPA.2.1 h0 Peanlib.FaulSignedUniformTotalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := FaulUniformTotalLinked.target)
    FaulUniformTotalLinked.paProof.2.1 h1 FaulUniformTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulSignedUniformProjectLinked.target)
    FaulSignedUniformProjectLinked.paProof.2.1 h2 FaulSignedUniformProjectLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulSpecCoefficientsFormal.fullTarget)
    Peanlib.FaulSpecCoefficientsFormal.fullPA.2.1 h3 Peanlib.FaulSpecCoefficientsFormal.fullDerivation
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulSpecSignedGraphFormal
#print axioms Peanlib.FaulSpecSignedGraphFormal.fullTargetExact
#print axioms Peanlib.FaulSpecSignedGraphFormal.fullDerivation
#print axioms Peanlib.FaulSpecSignedGraphFormal.fullPA
#print axioms Peanlib.FaulSpecSignedGraphFormal.exportedNegative
