import Replay
import FaulPositiveFullLinked
import FaulUniformBundleTotalFormal
import FaulPolyTotalFormal
import FaulPositivePowersTotalLinked
import FaulPositiveTelescopeFormal
import FaulPositiveDiscreteDifferenceFormal
import FaulUniformConvProjectLinked
namespace Peanlib.FaulPositiveFullFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulPositiveFullLinked.target))))))
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n13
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
v n19
s 222
* 223 31
s 224
= 221 225
imp 226 7
all 227
imp 228 7
* 2 225
+ 230 14
= 11 231
imp 232 7
all 233
imp 234 7
imp 235 7
imp 229 236
imp 237 7
imp 238 7
imp 219 239
imp 240 7
imp 241 7
imp 71 242
imp 243 7
imp 244 7
all 245
imp 246 7
imp 247 7
all 248
imp 249 7
= 13 5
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
imp 250 480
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
s 326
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
s 212
= 13 666
imp 667 7
all 668
imp 669 7
imp 670 112
all 671
all 672
s 21
+ 674 2
s 223
* 676 31
s 677
= 675 678
imp 679 7
all 680
imp 681 7
* 2 678
+ 683 21
= 11 684
imp 685 7
all 686
imp 687 7
imp 688 7
imp 682 689
imp 690 7
imp 691 7
imp 673 692
imp 693 7
imp 694 7
imp 71 695
imp 696 7
imp 697 7
all 698
imp 699 7
imp 700 7
all 701
imp 702 7
= 13 259
imp 704 7
all 705
imp 706 7
imp 707 112
all 708
all 709
s 178
s 711
* 712 31
s 713
= 221 714
imp 715 7
all 716
imp 717 7
* 2 714
+ 719 14
= 11 720
imp 721 7
all 722
imp 723 7
imp 724 7
imp 718 725
imp 726 7
imp 727 7
imp 710 728
imp 729 7
imp 730 7
imp 71 731
imp 732 7
imp 733 7
all 734
imp 735 7
imp 736 7
all 737
imp 738 7
= 0 52
imp 740 288
= 148 34
imp 742 7
all 743
imp 744 7
= 33 41
imp 746 7
all 747
imp 748 7
* 34 0
+ 750 2
= 751 41
imp 752 7
imp 749 753
imp 754 7
imp 755 7
all 756
imp 757 7
imp 745 758
imp 759 7
imp 741 760
imp 761 7
= 675 21
imp 763 7
all 764
imp 765 7
imp 766 289
+ 21 2
= 768 21
imp 769 7
all 770
imp 771 7
+ 72 0
= 773 72
= 13 377
imp 775 7
all 776
imp 777 7
imp 778 112
all 779
all 780
* 5 31
s 782
= 117 783
imp 784 7
all 785
imp 786 7
* 2 783
+ 788 41
= 11 789
imp 790 7
all 791
imp 792 7
imp 793 7
imp 787 794
imp 795 7
imp 796 7
imp 781 797
imp 798 7
imp 799 7
imp 71 800
imp 801 7
imp 802 7
all 803
imp 804 7
imp 805 7
all 806
imp 807 7
= 162 783
imp 809 7
all 810
imp 811 7
+ 788 34
= 11 813
imp 814 7
all 815
imp 816 7
imp 817 7
imp 812 818
imp 819 7
imp 820 7
imp 781 821
imp 822 7
imp 823 7
imp 71 824
imp 825 7
imp 826 7
all 827
imp 828 7
imp 829 7
all 830
imp 831 7
* 51 41
= 833 11
imp 834 7
imp 439 835
imp 836 7
imp 837 7
imp 832 838
imp 839 7
imp 840 7
imp 808 841
imp 842 7
imp 843 7
imp 774 844
imp 845 7
imp 846 7
all 847
imp 848 7
imp 849 7
all 850
imp 851 7
imp 852 7
all 853
imp 854 7
imp 855 7
all 856
imp 857 7
imp 772 858
imp 859 7
imp 767 860
imp 861 7
* 674 72
s 863
= 33 864
imp 865 7
all 866
imp 867 7
* 2 864
+ 869 31
= 258 870
imp 871 7
all 872
imp 873 7
imp 874 7
imp 868 875
imp 876 7
* 11 31
* 878 2
= 41 879
imp 880 7
imp 877 881
imp 882 7
imp 883 7
imp 862 884
imp 885 7
imp 886 7
imp 762 887
imp 888 7
imp 889 7
imp 739 890
imp 891 7
imp 892 7
imp 703 893
imp 894 7
imp 895 7
all 896
imp 897 7
imp 898 7
all 899
imp 900 7
imp 901 7
all 902
imp 903 7
imp 904 7
all 905
imp 906 7
imp 907 7
all 908
imp 909 7
imp 665 910
imp 650 911
all 912
all 913
* 12 21
s 915
= 33 916
imp 917 7
all 918
imp 919 7
* 2 916
+ 921 31
= 118 922
imp 923 7
all 924
imp 925 7
imp 926 7
imp 920 927
imp 928 7
* 674 118
s 930
= 33 931
imp 932 7
all 933
imp 934 7
* 2 931
+ 936 31
= 178 937
imp 938 7
all 939
imp 940 7
imp 941 7
imp 935 942
imp 943 7
imp 944 881
imp 945 7
imp 946 7
imp 862 947
imp 948 7
imp 949 7
imp 762 950
imp 951 7
imp 952 7
imp 739 953
imp 954 7
imp 955 7
imp 703 956
imp 957 7
imp 958 7
all 959
imp 960 7
imp 961 7
all 962
imp 963 7
imp 964 7
all 965
imp 966 7
imp 967 7
all 968
imp 969 7
imp 970 7
all 971
imp 972 7
imp 929 973
imp 650 974
all 975
all 976
s 566
= 13 978
imp 979 7
all 980
imp 981 7
imp 982 112
all 983
all 984
+ 259 2
s 646
* 987 31
s 988
= 986 989
imp 990 7
all 991
imp 992 7
* 2 989
+ 994 258
= 11 995
imp 996 7
all 997
imp 998 7
imp 999 7
imp 993 1000
imp 1001 7
imp 1002 7
imp 985 1003
imp 1004 7
imp 1005 7
imp 71 1006
imp 1007 7
imp 1008 7
all 1009
imp 1010 7
imp 1011 7
all 1012
imp 1013 7
+ 0 2
= 1015 5
imp 1016 7
all 1017
imp 1018 7
* 116 31
s 1020
= 162 1021
imp 1022 7
all 1023
imp 1024 7
* 2 1021
+ 1026 34
= 11 1027
imp 1028 7
all 1029
imp 1030 7
imp 1031 7
imp 1025 1032
imp 1033 7
= 33 14
imp 1035 7
all 1036
imp 1037 7
* 116 202
s 1039
= 13 1040
imp 1041 7
all 1042
imp 1043 7
v n18
* 2 1040
+ 1046 11
= 1045 1047
imp 1048 7
all 1049
imp 1050 7
imp 1051 7
imp 1044 1052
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
= 1066 4
= 13 1045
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
= 13 4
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
imp 1038 1184
all 1185
imp 1186 7
imp 1034 1187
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
= 3 1021
imp 1199 7
all 1200
imp 1201 7
+ 1026 0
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
imp 1038 1244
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
* 11 258
+ 2 1259
= 31 1260
imp 1258 1261
imp 1198 1262
imp 1019 1263
all 1264
all 1265
all 1266
imp 1267 7
imp 1014 1268
imp 1269 7
imp 1270 7
imp 977 1271
imp 1272 7
imp 1273 7
imp 914 1274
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
= 117 989
imp 1292 7
all 1293
imp 1294 7
+ 994 41
= 11 1296
imp 1297 7
all 1298
imp 1299 7
imp 1300 7
imp 1295 1301
imp 1302 7
= 33 5
imp 1304 7
all 1305
imp 1306 7
= 768 223
imp 1308 7
all 1309
imp 1310 7
+ 14 0
s 1045
= 1312 1313
imp 1311 1314
+ 223 2
= 1316 21
imp 1317 7
all 1318
imp 1319 7
imp 1320 740
imp 1321 7
imp 1315 1322
imp 1323 7
* 674 195
s 1325
= 3 1326
imp 1327 7
all 1328
imp 1329 7
* 2 1326
+ 1331 0
= 202 1332
imp 1333 7
all 1334
imp 1335 7
imp 1336 7
imp 1330 1337
imp 1338 7
+ 676 2
= 1340 21
imp 1341 7
all 1342
imp 1343 7
imp 1344 289
v n22
s 1346
= 773 1347
v n27
s 1349
= 13 1350
imp 1351 7
all 1352
imp 1353 7
imp 1354 112
all 1355
all 1356
s 332
* 1358 31
s 1359
= 117 1360
imp 1361 7
all 1362
imp 1363 7
* 2 1360
+ 1365 41
= 11 1366
imp 1367 7
all 1368
imp 1369 7
imp 1370 7
imp 1364 1371
imp 1372 7
imp 1373 7
imp 1357 1374
imp 1375 7
imp 1376 7
imp 71 1377
imp 1378 7
imp 1379 7
all 1380
imp 1381 7
imp 1382 7
all 1383
imp 1384 7
imp 1385 841
imp 1386 7
imp 1387 7
imp 1348 1388
imp 1389 7
imp 1390 7
all 1391
imp 1392 7
imp 1393 7
all 1394
imp 1395 7
imp 1396 7
all 1397
imp 1398 7
imp 1399 7
all 1400
imp 1401 7
imp 1311 1402
imp 1403 7
imp 1345 1404
imp 1405 7
* 31 202
s 1407
+ 1408 2
= 1409 98
imp 1410 7
all 1411
imp 1412 7
+ 103 1407
= 34 1414
imp 1415 7
all 1416
imp 1417 7
imp 1418 7
imp 1413 1419
imp 1420 7
imp 92 1421
imp 409 1422
all 1423
all 1424
imp 1425 428
imp 1426 7
imp 1427 7
imp 71 1428
imp 1429 7
imp 1430 7
all 1431
imp 1432 7
imp 1433 7
all 1434
imp 1435 7
= 34 879
imp 1437 7
imp 1436 1438
imp 1439 7
imp 1440 7
imp 1406 1441
imp 1442 7
imp 1443 7
imp 1339 1444
imp 1445 7
imp 1446 7
imp 1324 1447
imp 1448 7
imp 1449 7
all 1450
imp 1451 7
imp 1452 7
all 1453
imp 1454 7
imp 1455 7
all 1456
imp 1457 7
imp 1458 7
all 1459
imp 1460 7
imp 1461 528
imp 1462 7
imp 1463 7
imp 194 1464
imp 1465 7
imp 1466 7
all 1467
imp 1468 7
imp 1469 7
all 1470
imp 1471 7
imp 1307 1472
all 1473
imp 1474 7
imp 1303 1475
imp 1476 7
imp 1477 7
imp 160 1478
imp 1479 7
imp 1480 7
all 1481
imp 1482 7
imp 1483 7
all 1484
imp 1485 7
= 162 989
imp 1487 7
all 1488
imp 1489 7
+ 994 34
= 11 1491
imp 1492 7
all 1493
imp 1494 7
imp 1495 7
imp 1490 1496
imp 1497 7
* 674 566
s 1499
= 3 1500
imp 1501 7
all 1502
imp 1503 7
* 2 1500
+ 1505 0
= 377 1506
imp 1507 7
all 1508
imp 1509 7
imp 1510 7
imp 1504 1511
imp 1512 7
imp 1513 1444
imp 1514 7
imp 1515 7
imp 1324 1516
imp 1517 7
imp 1518 7
all 1519
imp 1520 7
imp 1521 7
all 1522
imp 1523 7
imp 1524 7
all 1525
imp 1526 7
imp 1527 7
all 1528
imp 1529 7
imp 1530 528
imp 1531 7
imp 1532 7
imp 194 1533
imp 1534 7
imp 1535 7
all 1536
imp 1537 7
imp 1538 7
all 1539
imp 1540 7
imp 1307 1541
all 1542
imp 1543 7
imp 1498 1544
imp 1545 7
imp 1546 7
imp 160 1547
imp 1548 7
imp 1549 7
all 1550
imp 1551 7
imp 1552 7
all 1553
imp 1554 7
= 33 21
imp 1556 7
all 1557
imp 1558 7
= 13 222
imp 1560 7
all 1561
imp 1562 7
* 31 674
s 1564
+ 1565 2
= 1566 98
imp 1567 7
all 1568
imp 1569 7
+ 103 1564
= 34 1571
imp 1572 7
all 1573
imp 1574 7
imp 1575 7
imp 1570 1576
imp 1577 7
imp 92 1578
imp 1563 1579
all 1580
all 1581
* 312 31
s 1583
= 3 1584
imp 1585 7
all 1586
imp 1587 7
* 2 1584
+ 1589 0
= 11 1590
imp 1591 7
all 1592
imp 1593 7
imp 1594 7
imp 1588 1595
imp 1596 7
imp 1597 7
imp 1582 1598
imp 1599 7
imp 1600 7
imp 71 1601
imp 1602 7
imp 1603 7
all 1604
imp 1605 7
imp 1606 7
all 1607
imp 1608 7
imp 1609 528
imp 1610 7
imp 1611 7
imp 194 1612
imp 1613 7
imp 1614 7
all 1615
imp 1616 7
imp 1617 7
all 1618
imp 1619 7
imp 1559 1620
all 1621
imp 1622 7
imp 427 1623
imp 1624 7
imp 1625 7
imp 160 1626
imp 1627 7
imp 1628 7
all 1629
imp 1630 7
imp 1631 7
all 1632
imp 1633 7
* 711 118
* 1635 2
+ 31 1636
= 11 1637
imp 1638 7
imp 1634 1639
imp 1640 7
imp 1641 7
imp 1555 1642
imp 1643 7
imp 1644 7
imp 1486 1645
imp 1646 7
imp 1647 7
all 1648
imp 1649 7
imp 1650 7
all 1651
imp 1652 7
imp 1653 7
all 1654
imp 1655 7
all 1656
imp 1657 7
imp 1291 1658
imp 1659 7
imp 1660 7
all 1661
imp 1662 7
imp 1663 7
all 1664
imp 1665 7
imp 1666 7
all 1667
imp 1668 7
imp 1669 7
all 1670
imp 1671 7
imp 1672 7
all 1673
imp 1674 7
all 1675"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulPositiveFullLinked.target = (.imp Peanlib.FaulUniformBundleTotalFormal.fullTarget (.imp Peanlib.FaulPolyTotalFormal.fullTarget (.imp FaulPositivePowersTotalLinked.target (.imp Peanlib.FaulPositiveTelescopeFormal.fullTarget (.imp Peanlib.FaulPositiveDiscreteDifferenceFormal.fullTarget (.imp FaulUniformConvProjectLinked.target fullTarget)))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulUniformBundleTotalFormal.fullTarget (.imp Peanlib.FaulPolyTotalFormal.fullTarget (.imp FaulPositivePowersTotalLinked.target (.imp Peanlib.FaulPositiveTelescopeFormal.fullTarget (.imp Peanlib.FaulPositiveDiscreteDifferenceFormal.fullTarget (.imp FaulUniformConvProjectLinked.target fullTarget)))))) := terminalExact ▸ FaulPositiveFullLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulUniformBundleTotalFormal.fullTarget)
    Peanlib.FaulUniformBundleTotalFormal.fullPA.2.1 h0 Peanlib.FaulUniformBundleTotalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulPolyTotalFormal.fullTarget)
    Peanlib.FaulPolyTotalFormal.fullPA.2.1 h1 Peanlib.FaulPolyTotalFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := FaulPositivePowersTotalLinked.target)
    FaulPositivePowersTotalLinked.paProof.2.1 h2 FaulPositivePowersTotalLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulPositiveTelescopeFormal.fullTarget)
    Peanlib.FaulPositiveTelescopeFormal.fullPA.2.1 h3 Peanlib.FaulPositiveTelescopeFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := Peanlib.FaulPositiveDiscreteDifferenceFormal.fullTarget)
    Peanlib.FaulPositiveDiscreteDifferenceFormal.fullPA.2.1 h4 Peanlib.FaulPositiveDiscreteDifferenceFormal.fullDerivation
  have h6 := Derives.app (m := .pa) (a := FaulUniformConvProjectLinked.target)
    FaulUniformConvProjectLinked.paProof.2.1 h5 FaulUniformConvProjectLinked.paProof.2.2
  exact h6
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulPositiveFullFormal
#print axioms Peanlib.FaulPositiveFullFormal.fullTargetExact
#print axioms Peanlib.FaulPositiveFullFormal.fullDerivation
#print axioms Peanlib.FaulPositiveFullFormal.fullPA
#print axioms Peanlib.FaulPositiveFullFormal.exportedNegative
