import Replay
import FaulSpecPositiveGraphLinked
import FaulUniformBundleTotalFormal
import FaulUniformTotalLinked
import FaulUniformConvProjectLinked
import FaulSpecCoefficientsFormal
namespace Peanlib.FaulSpecPositiveGraphFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulSpecPositiveGraphLinked.target))))
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n15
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
v n13
s 251
= 13 252
imp 253 7
all 254
imp 255 7
imp 256 112
all 257
all 258
v n11
s 260
s 261
* 262 31
s 263
= 117 264
imp 265 7
all 266
imp 267 7
* 2 264
+ 269 41
= 11 270
imp 271 7
all 272
imp 273 7
imp 274 7
imp 268 275
imp 276 7
imp 277 7
imp 259 278
imp 279 7
imp 280 7
imp 71 281
imp 282 7
imp 283 7
all 284
imp 285 7
imp 286 7
all 287
imp 288 7
= 11 52
= 31 52
imp 290 291
= 148 0
imp 293 7
all 294
imp 295 7
= 33 34
imp 297 7
all 298
imp 299 7
* 0 11
+ 301 2
= 302 34
imp 303 7
imp 300 304
imp 305 7
imp 306 7
all 307
imp 308 7
imp 296 309
imp 310 7
imp 292 311
imp 312 7
s 202
s 314
+ 315 2
= 316 178
imp 317 7
all 318
imp 319 7
= 2 52
imp 320 321
+ 178 2
= 323 314
imp 324 7
all 325
imp 326 7
v n12
+ 328 0
v n20
s 330
= 329 331
v n25
s 333
= 13 334
imp 335 7
all 336
imp 337 7
imp 338 112
all 339
all 340
v n23
s 342
s 343
* 344 31
s 345
= 117 346
imp 347 7
all 348
imp 349 7
* 2 346
+ 351 41
= 11 352
imp 353 7
all 354
imp 355 7
imp 356 7
imp 350 357
imp 358 7
imp 359 7
imp 341 360
imp 361 7
imp 362 7
imp 71 363
imp 364 7
imp 365 7
all 366
imp 367 7
imp 368 7
all 369
imp 370 7
= 13 202
imp 372 7
all 373
imp 374 7
imp 375 112
all 376
all 377
* 5 31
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
imp 378 394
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
imp 371 448
imp 449 7
imp 450 7
imp 332 451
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
imp 327 465
imp 466 7
imp 322 467
imp 468 7
= 34 51
imp 470 7
imp 469 471
imp 472 7
imp 473 7
imp 313 474
imp 475 7
imp 476 7
imp 289 477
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
= 4 574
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
s 566
= 13 646
imp 647 7
all 648
imp 649 7
* 12 260
s 651
= 33 652
imp 653 7
all 654
imp 655 7
* 2 652
+ 657 31
= 328 658
imp 659 7
all 660
imp 661 7
imp 662 7
imp 656 663
imp 664 7
= 13 343
imp 666 7
all 667
imp 668 7
imp 669 112
all 670
all 671
s 21
+ 673 2
s 212
s 675
* 676 31
s 677
= 674 678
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
imp 672 692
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
= 13 261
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
imp 740 290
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
= 674 21
imp 763 7
all 764
imp 765 7
imp 766 291
+ 21 2
= 768 21
imp 769 7
all 770
imp 771 7
+ 72 0
= 773 72
= 13 4
imp 775 7
all 776
imp 777 7
imp 778 112
all 779
all 780
* 252 31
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
* 673 72
s 863
= 33 864
imp 865 7
all 866
imp 867 7
* 2 864
+ 869 31
= 260 870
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
* 12 178
s 915
= 33 916
imp 917 7
all 918
imp 919 7
* 2 916
+ 921 31
= 72 922
imp 923 7
all 924
imp 925 7
imp 926 7
imp 920 927
imp 928 7
* 673 118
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
s 195
= 13 978
imp 979 7
all 980
imp 981 7
imp 982 112
all 983
all 984
+ 252 2
s 646
* 987 31
s 988
= 986 989
imp 990 7
all 991
imp 992 7
* 2 989
+ 994 251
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
* 116 222
s 1039
= 13 1040
imp 1041 7
all 1042
imp 1043 7
* 2 1040
+ 1045 11
= 330 1046
imp 1047 7
all 1048
imp 1049 7
imp 1050 7
imp 1044 1051
imp 1052 7
+ 73 2
= 1054 41
imp 1055 7
all 1056
imp 1057 7
imp 1058 321
+ 41 2
= 1060 72
imp 1061 7
all 1062
imp 1063 7
+ 118 0
= 1065 251
v n18
= 13 1067
imp 1068 7
all 1069
imp 1070 7
imp 1071 112
all 1072
all 1073
* 978 31
s 1075
= 117 1076
imp 1077 7
all 1078
imp 1079 7
* 2 1076
+ 1081 41
= 11 1082
imp 1083 7
all 1084
imp 1085 7
imp 1086 7
imp 1080 1087
imp 1088 7
imp 1089 7
imp 1074 1090
imp 1091 7
imp 1092 7
imp 71 1093
imp 1094 7
imp 1095 7
all 1096
imp 1097 7
imp 1098 7
all 1099
imp 1100 7
= 13 251
imp 1102 7
all 1103
imp 1104 7
imp 1105 112
all 1106
all 1107
* 261 31
s 1109
= 162 1110
imp 1111 7
all 1112
imp 1113 7
* 2 1110
+ 1115 34
= 11 1116
imp 1117 7
all 1118
imp 1119 7
imp 1120 7
imp 1114 1121
imp 1122 7
imp 1123 7
imp 1108 1124
imp 1125 7
imp 1126 7
imp 71 1127
imp 1128 7
imp 1129 7
all 1130
imp 1131 7
imp 1132 7
all 1133
imp 1134 7
imp 1135 445
imp 1136 7
imp 1137 7
imp 1101 1138
imp 1139 7
imp 1140 7
imp 1066 1141
imp 1142 7
imp 1143 7
all 1144
imp 1145 7
imp 1146 7
all 1147
imp 1148 7
imp 1149 7
all 1150
imp 1151 7
imp 1152 7
all 1153
imp 1154 7
imp 1064 1155
imp 1156 7
imp 1059 1157
imp 1158 7
= 11 51
imp 1160 7
imp 1159 1161
imp 1162 7
imp 1163 7
imp 1053 1164
imp 1165 7
imp 1166 7
all 1167
imp 1168 7
imp 1169 7
all 1170
imp 1171 7
imp 1172 528
imp 1173 7
imp 1174 7
imp 194 1175
imp 1176 7
imp 1177 7
all 1178
imp 1179 7
imp 1180 7
all 1181
imp 1182 7
imp 1038 1183
all 1184
imp 1185 7
imp 1034 1186
imp 1187 7
imp 1188 7
imp 160 1189
imp 1190 7
imp 1191 7
all 1192
imp 1193 7
imp 1194 7
all 1195
imp 1196 7
= 3 1021
imp 1198 7
all 1199
imp 1200 7
+ 1026 0
= 11 1202
imp 1203 7
all 1204
imp 1205 7
imp 1206 7
imp 1201 1207
imp 1208 7
* 116 202
s 1210
= 13 1211
imp 1212 7
all 1213
imp 1214 7
* 2 1211
+ 1216 11
= 1067 1217
imp 1218 7
all 1219
imp 1220 7
imp 1221 7
imp 1215 1222
imp 1223 7
imp 1224 1164
imp 1225 7
imp 1226 7
all 1227
imp 1228 7
imp 1229 7
all 1230
imp 1231 7
imp 1232 528
imp 1233 7
imp 1234 7
imp 194 1235
imp 1236 7
imp 1237 7
all 1238
imp 1239 7
imp 1240 7
all 1241
imp 1242 7
imp 1038 1243
all 1244
imp 1245 7
imp 1209 1246
imp 1247 7
imp 1248 7
imp 160 1249
imp 1250 7
imp 1251 7
all 1252
imp 1253 7
imp 1254 7
all 1255
imp 1256 7
* 11 251
+ 2 1258
= 31 1259
imp 1257 1260
imp 1197 1261
imp 1019 1262
all 1263
all 1264
all 1265
imp 1266 7
imp 1014 1267
imp 1268 7
imp 1269 7
imp 977 1270
imp 1271 7
imp 1272 7
imp 914 1273
imp 1274 7
imp 1275 7
imp 645 1276
imp 1277 7
imp 1278 7
all 1279
imp 1280 7
imp 1281 7
all 1282
imp 1283 7
imp 1284 7
all 1285
imp 1286 7
imp 1287 7
all 1288
imp 1289 7
s 73
* 1291 31
s 1292
= 162 1293
imp 1294 7
all 1295
imp 1296 7
* 2 1293
+ 1298 34
= 11 1299
imp 1300 7
all 1301
imp 1302 7
imp 1303 7
imp 1297 1304
imp 1305 7
= 33 261
imp 1307 7
all 1308
imp 1309 7
* 116 328
s 1311
= 13 1312
imp 1313 7
all 1314
imp 1315 7
* 2 1312
+ 1317 11
= 251 1318
imp 1319 7
all 1320
imp 1321 7
imp 1322 7
imp 1316 1323
imp 1324 7
s 5
+ 1326 2
= 1327 41
imp 1328 7
all 1329
imp 1330 7
imp 1331 321
= 1060 5
imp 1333 7
all 1334
imp 1335 7
s 1067
= 1065 1337
= 117 678
imp 1339 7
all 1340
imp 1341 7
+ 683 41
= 11 1343
imp 1344 7
all 1345
imp 1346 7
imp 1347 7
imp 1342 1348
imp 1349 7
imp 1350 7
imp 672 1351
imp 1352 7
imp 1353 7
imp 71 1354
imp 1355 7
imp 1356 7
all 1357
imp 1358 7
imp 1359 7
all 1360
imp 1361 7
imp 1362 1138
imp 1363 7
imp 1364 7
imp 1338 1365
imp 1366 7
imp 1367 7
all 1368
imp 1369 7
imp 1370 7
all 1371
imp 1372 7
imp 1373 7
all 1374
imp 1375 7
imp 1376 7
all 1377
imp 1378 7
imp 1336 1379
imp 1380 7
imp 1332 1381
imp 1382 7
imp 1383 1161
imp 1384 7
imp 1385 7
imp 1325 1386
imp 1387 7
imp 1388 7
all 1389
imp 1390 7
imp 1391 7
all 1392
imp 1393 7
imp 1394 528
imp 1395 7
imp 1396 7
imp 194 1397
imp 1398 7
imp 1399 7
all 1400
imp 1401 7
imp 1402 7
all 1403
imp 1404 7
imp 1310 1405
all 1406
imp 1407 7
imp 1306 1408
imp 1409 7
imp 1410 7
imp 160 1411
imp 1412 7
imp 1413 7
all 1414
imp 1415 7
imp 1416 7
all 1417
imp 1418 7
= 3 1293
imp 1420 7
all 1421
imp 1422 7
+ 1298 0
= 11 1424
imp 1425 7
all 1426
imp 1427 7
imp 1428 7
imp 1423 1429
imp 1430 7
* 116 72
s 1432
= 13 1433
imp 1434 7
all 1435
imp 1436 7
* 2 1433
+ 1438 11
= 260 1439
imp 1440 7
all 1441
imp 1442 7
imp 1443 7
imp 1437 1444
imp 1445 7
imp 1446 1386
imp 1447 7
imp 1448 7
all 1449
imp 1450 7
imp 1451 7
all 1452
imp 1453 7
imp 1454 528
imp 1455 7
imp 1456 7
imp 194 1457
imp 1458 7
imp 1459 7
all 1460
imp 1461 7
imp 1462 7
all 1463
imp 1464 7
imp 1310 1465
all 1466
imp 1467 7
imp 1431 1468
imp 1469 7
imp 1470 7
imp 160 1471
imp 1472 7
imp 1473 7
all 1474
imp 1475 7
imp 1476 7
all 1477
imp 1478 7
* 673 14
+ 2 1480
= 31 1481
+ 31 2
= 1483 178
imp 1484 7
all 1485
imp 1486 7
= 1060 251
imp 1488 7
all 1489
imp 1490 7
+ 34 0
= 1492 328
imp 1491 1493
+ 251 2
= 1495 41
imp 1496 7
all 1497
imp 1498 7
imp 1499 740
imp 1500 7
imp 1494 1501
imp 1502 7
= 986 41
imp 1504 7
all 1505
imp 1506 7
imp 1507 290
= 1065 195
= 117 225
imp 1510 7
all 1511
imp 1512 7
+ 230 41
= 11 1514
imp 1515 7
all 1516
imp 1517 7
imp 1518 7
imp 1513 1519
imp 1520 7
imp 1521 7
imp 219 1522
imp 1523 7
imp 1524 7
imp 71 1525
imp 1526 7
imp 1527 7
all 1528
imp 1529 7
imp 1530 7
all 1531
imp 1532 7
* 51 14
= 1534 11
imp 1535 7
imp 439 1536
imp 1537 7
imp 1538 7
imp 1135 1539
imp 1540 7
imp 1541 7
imp 1533 1542
imp 1543 7
imp 1544 7
imp 1509 1545
imp 1546 7
imp 1547 7
all 1548
imp 1549 7
imp 1550 7
all 1551
imp 1552 7
imp 1553 7
all 1554
imp 1555 7
imp 1556 7
all 1557
imp 1558 7
imp 1491 1559
imp 1560 7
imp 1508 1561
imp 1562 7
= 986 34
imp 1564 7
all 1565
imp 1566 7
imp 1567 291
+ 34 2
= 1569 251
imp 1570 7
all 1571
imp 1572 7
+ 21 0
= 1574 195
= 13 328
imp 1576 7
all 1577
imp 1578 7
imp 1579 112
all 1580
all 1581
* 73 31
s 1583
= 162 1584
imp 1585 7
all 1586
imp 1587 7
* 2 1584
+ 1589 34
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
imp 1609 838
imp 1610 7
imp 1611 7
imp 1533 1612
imp 1613 7
imp 1614 7
imp 1575 1615
imp 1616 7
imp 1617 7
all 1618
imp 1619 7
imp 1620 7
all 1621
imp 1622 7
imp 1623 7
all 1624
imp 1625 7
imp 1626 7
all 1627
imp 1628 7
imp 1573 1629
imp 1630 7
imp 1568 1631
imp 1632 7
s 252
+ 1634 2
= 1635 41
imp 1636 7
all 1637
imp 1638 7
imp 1639 321
= 1060 252
imp 1641 7
all 1642
imp 1643 7
= 1065 978
= 13 675
imp 1646 7
all 1647
imp 1648 7
imp 1649 112
all 1650
all 1651
s 223
* 1653 31
s 1654
= 117 1655
imp 1656 7
all 1657
imp 1658 7
* 2 1655
+ 1660 41
= 11 1661
imp 1662 7
all 1663
imp 1664 7
imp 1665 7
imp 1659 1666
imp 1667 7
imp 1668 7
imp 1652 1669
imp 1670 7
imp 1671 7
imp 71 1672
imp 1673 7
imp 1674 7
all 1675
imp 1676 7
imp 1677 7
all 1678
imp 1679 7
imp 1680 1138
imp 1681 7
imp 1682 7
imp 1645 1683
imp 1684 7
imp 1685 7
all 1686
imp 1687 7
imp 1688 7
all 1689
imp 1690 7
imp 1691 7
all 1692
imp 1693 7
imp 1694 7
all 1695
imp 1696 7
imp 1644 1697
imp 1698 7
imp 1640 1699
imp 1700 7
* 1 2
s 328
* 1703 31
= 1702 1704
imp 1705 7
imp 1701 1706
imp 1707 7
imp 1708 7
imp 1633 1709
imp 1710 7
imp 1711 7
imp 1563 1712
imp 1713 7
imp 1714 7
imp 1503 1715
imp 1716 7
imp 1717 7
all 1718
imp 1719 7
imp 1720 7
all 1721
imp 1722 7
imp 1723 7
all 1724
imp 1725 7
imp 1726 7
all 1727
imp 1728 7
imp 1487 1729
all 1730
imp 1731 7
imp 1482 1732
imp 1733 7
imp 1734 7
imp 1479 1735
imp 1736 7
imp 1737 7
imp 1419 1738
imp 1739 7
imp 1740 7
imp 1290 1741
imp 1742 7
imp 1743 7
all 1744
imp 1745 7
imp 1746 7
all 1747
imp 1748 7
imp 1749 7
all 1750
imp 1751 7
imp 1752 7
all 1753
imp 1754 7
imp 1755 7
all 1756
imp 1757 7
imp 1758 7
all 1759
imp 1760 7
imp 1761 7
all 1762
imp 1763 7
all 1764"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulSpecPositiveGraphLinked.target = (.imp Peanlib.FaulUniformBundleTotalFormal.fullTarget (.imp FaulUniformTotalLinked.target (.imp FaulUniformConvProjectLinked.target (.imp Peanlib.FaulSpecCoefficientsFormal.fullTarget fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulUniformBundleTotalFormal.fullTarget (.imp FaulUniformTotalLinked.target (.imp FaulUniformConvProjectLinked.target (.imp Peanlib.FaulSpecCoefficientsFormal.fullTarget fullTarget)))) := terminalExact ▸ FaulSpecPositiveGraphLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulUniformBundleTotalFormal.fullTarget)
    Peanlib.FaulUniformBundleTotalFormal.fullPA.2.1 h0 Peanlib.FaulUniformBundleTotalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := FaulUniformTotalLinked.target)
    FaulUniformTotalLinked.paProof.2.1 h1 FaulUniformTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulUniformConvProjectLinked.target)
    FaulUniformConvProjectLinked.paProof.2.1 h2 FaulUniformConvProjectLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulSpecCoefficientsFormal.fullTarget)
    Peanlib.FaulSpecCoefficientsFormal.fullPA.2.1 h3 Peanlib.FaulSpecCoefficientsFormal.fullDerivation
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulSpecPositiveGraphFormal
#print axioms Peanlib.FaulSpecPositiveGraphFormal.fullTargetExact
#print axioms Peanlib.FaulSpecPositiveGraphFormal.fullDerivation
#print axioms Peanlib.FaulSpecPositiveGraphFormal.fullPA
#print axioms Peanlib.FaulSpecPositiveGraphFormal.exportedNegative
