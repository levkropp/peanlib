import Replay
import FaulOddConventionUniformLinked
import FaulOddUniformTotalFormal
import FaulSwapTotalLinked
import FaulSignedConvolutionFormal
import FaulUniformConvProjectLinked
import FaulOddConventionFormal
namespace Peanlib.FaulOddConventionUniformFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulOddConventionUniformLinked.target)))))
def expectedFullTarget : Form :=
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
* 11 249
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 566 657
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
* 11 258
s 912
= 32 913
imp 914 6
all 915
imp 916 6
* 2 913
+ 918 30
= 326 919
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
* 115 210
s 1036
= 12 1037
imp 1038 6
all 1039
imp 1040 6
v n22
* 2 1037
+ 1043 10
= 1042 1044
imp 1045 6
all 1046
imp 1047 6
imp 1048 6
imp 1041 1049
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
= 116 986
imp 1065 6
all 1066
imp 1067 6
+ 991 40
= 10 1069
imp 1070 6
all 1071
imp 1072 6
imp 1073 6
imp 1068 1074
imp 1075 6
imp 1076 6
imp 982 1077
imp 1078 6
imp 1079 6
imp 70 1080
imp 1081 6
imp 1082 6
all 1083
imp 1084 6
imp 1085 6
all 1086
imp 1087 6
= 12 249
imp 1089 6
all 1090
imp 1091 6
imp 1092 111
all 1093
all 1094
* 259 30
s 1096
= 161 1097
imp 1098 6
all 1099
imp 1100 6
* 2 1097
+ 1102 33
= 10 1103
imp 1104 6
all 1105
imp 1106 6
imp 1107 6
imp 1101 1108
imp 1109 6
imp 1110 6
imp 1095 1111
imp 1112 6
imp 1113 6
imp 70 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 445
imp 1123 6
imp 1124 6
imp 1088 1125
imp 1126 6
imp 1127 6
imp 1064 1128
imp 1129 6
imp 1130 6
all 1131
imp 1132 6
imp 1133 6
all 1134
imp 1135 6
imp 1136 6
all 1137
imp 1138 6
imp 1139 6
all 1140
imp 1141 6
imp 1062 1142
imp 1143 6
imp 1057 1144
imp 1145 6
= 10 50
imp 1147 6
imp 1146 1148
imp 1149 6
imp 1150 6
imp 1051 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1156 6
all 1157
imp 1158 6
imp 1159 528
imp 1160 6
imp 1161 6
imp 193 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1035 1170
all 1171
imp 1172 6
imp 1031 1173
imp 1174 6
imp 1175 6
imp 159 1176
imp 1177 6
imp 1178 6
all 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
= 3 1018
imp 1185 6
all 1186
imp 1187 6
+ 1023 0
= 10 1189
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
imp 1188 1194
imp 1195 6
* 115 220
s 1197
= 12 1198
imp 1199 6
all 1200
imp 1201 6
* 2 1198
+ 1203 10
= 328 1204
imp 1205 6
all 1206
imp 1207 6
imp 1208 6
imp 1202 1209
imp 1210 6
imp 1211 1151
imp 1212 6
imp 1213 6
all 1214
imp 1215 6
imp 1216 6
all 1217
imp 1218 6
imp 1219 528
imp 1220 6
imp 1221 6
imp 193 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
imp 1227 6
all 1228
imp 1229 6
imp 1035 1230
all 1231
imp 1232 6
imp 1196 1233
imp 1234 6
imp 1235 6
imp 159 1236
imp 1237 6
imp 1238 6
all 1239
imp 1240 6
imp 1241 6
all 1242
imp 1243 6
* 10 377
+ 2 1245
= 30 1246
imp 1244 1247
imp 1184 1248
imp 1016 1249
all 1250
all 1251
all 1252
imp 1253 6
imp 1011 1254
imp 1255 6
imp 1256 6
imp 974 1257
imp 1258 6
imp 1259 6
imp 911 1260
imp 1261 6
imp 1262 6
imp 645 1263
imp 1264 6
imp 1265 6
all 1266
imp 1267 6
imp 1268 6
all 1269
imp 1270 6
imp 1271 6
all 1272
imp 1273 6
imp 1274 6
all 1275
imp 1276 6
= 12 326
imp 1278 6
all 1279
imp 1280 6
* 11 40
s 1282
= 32 1283
imp 1284 6
all 1285
imp 1286 6
* 2 1283
+ 1288 30
= 13 1289
imp 1290 6
all 1291
imp 1292 6
imp 1293 6
imp 1287 1294
imp 1295 6
* 160 258
s 1297
= 12 1298
imp 1299 6
all 1300
imp 1301 6
* 2 1298
+ 1303 10
= 326 1304
imp 1305 6
all 1306
imp 1307 6
imp 1308 6
imp 1302 1309
imp 1310 6
* 160 177
s 1312
= 32 1313
imp 1314 6
all 1315
imp 1316 6
* 2 1313
+ 1318 30
= 71 1319
imp 1320 6
all 1321
imp 1322 6
imp 1323 6
imp 1317 1324
imp 1325 6
+ 2 2
= 33 1327
imp 1328 6
all 1329
imp 1330 6
= 10 30
imp 1331 1332
imp 1331 6
= 10 2
imp 1334 1335
imp 1336 6
imp 1333 1337
imp 1338 6
imp 1339 6
imp 1326 1340
imp 1341 6
imp 1342 6
imp 1311 1343
imp 1344 6
imp 1345 6
all 1346
imp 1347 6
imp 1348 6
all 1349
imp 1350 6
imp 1296 1351
imp 1281 1352
all 1353
all 1354
= 12 1313
imp 1356 6
all 1357
imp 1358 6
+ 1318 10
= 71 1360
imp 1361 6
all 1362
imp 1363 6
imp 1364 6
imp 1359 1365
imp 1366 6
= 32 1298
imp 1368 6
all 1369
imp 1370 6
+ 1303 30
= 326 1372
imp 1373 6
all 1374
imp 1375 6
imp 1376 6
imp 1371 1377
imp 1378 6
imp 1379 1340
imp 1380 6
imp 1381 6
imp 1367 1382
imp 1383 6
imp 1384 6
all 1385
imp 1386 6
imp 1387 6
all 1388
imp 1389 6
imp 91 1390
imp 1281 1391
all 1392
all 1393
= 1012 249
imp 1395 6
all 1396
imp 1397 6
* 115 249
s 1399
= 12 1400
imp 1401 6
all 1402
imp 1403 6
* 2 1400
+ 1405 10
= 566 1406
imp 1407 6
all 1408
imp 1409 6
imp 1410 6
imp 1404 1411
imp 1412 6
imp 1413 1151
imp 1414 6
imp 1415 6
all 1416
imp 1417 6
imp 1418 6
all 1419
imp 1420 6
imp 1421 528
imp 1422 6
imp 1423 6
imp 193 1424
imp 1425 6
imp 1426 6
all 1427
imp 1428 6
imp 1429 6
all 1430
imp 1431 6
imp 1035 1432
all 1433
imp 1434 6
imp 1031 1435
imp 1436 6
imp 1437 6
imp 159 1438
imp 1439 6
imp 1440 6
all 1441
imp 1442 6
imp 1443 6
all 1444
imp 1445 6
* 115 258
s 1447
= 12 1448
imp 1449 6
all 1450
imp 1451 6
* 2 1448
+ 1453 10
= 326 1454
imp 1455 6
all 1456
imp 1457 6
imp 1458 6
imp 1452 1459
imp 1460 6
imp 1461 1151
imp 1462 6
imp 1463 6
all 1464
imp 1465 6
imp 1466 6
all 1467
imp 1468 6
imp 1469 528
imp 1470 6
imp 1471 6
imp 193 1472
imp 1473 6
imp 1474 6
all 1475
imp 1476 6
imp 1477 6
all 1478
imp 1479 6
imp 1035 1480
all 1481
imp 1482 6
imp 1196 1483
imp 1484 6
imp 1485 6
imp 159 1486
imp 1487 6
imp 1488 6
all 1489
imp 1490 6
imp 1491 6
all 1492
imp 1493 6
= 10 53
+ 2 258
= 30 1496
imp 1495 1497
imp 1495 6
= 30 2
imp 1499 1500
imp 1501 6
imp 1498 1502
imp 1503 6
imp 1494 1504
imp 1446 1505
imp 1398 1506
all 1507
all 1508
all 1509
= 3 249
imp 1511 6
all 1512
imp 1513 6
= 55 0
imp 1515 6
all 1516
imp 1517 6
= 0 1327
imp 1519 6
all 1520
imp 1521 6
imp 1522 6
* 1 71
s 1524
= 12 1525
imp 1526 6
all 1527
imp 1528 6
* 2 1525
+ 1530 10
= 258 1531
imp 1532 6
all 1533
imp 1534 6
imp 1535 6
imp 1529 1536
imp 1537 6
* 1 117
s 1539
= 32 1540
imp 1541 6
all 1542
imp 1543 6
* 2 1540
+ 1545 30
= 177 1546
imp 1547 6
all 1548
imp 1549 6
imp 1550 6
imp 1544 1551
imp 1552 6
imp 1553 1500
imp 1538 1554
imp 1523 1555
imp 1518 1556
imp 1514 1557
all 1558
all 1559
all 1560
= 116 377
imp 1562 6
all 1563
imp 1564 6
= 33 53
imp 1566 6
* 115 326
s 1568
= 161 1569
imp 1570 6
all 1571
imp 1572 6
* 2 1569
+ 1574 33
= 249 1575
imp 1576 6
all 1577
imp 1578 6
imp 1579 6
imp 1573 1580
imp 1581 6
* 115 71
s 1583
= 3 1584
imp 1585 6
all 1586
imp 1587 6
* 2 1584
+ 1589 0
= 258 1590
imp 1591 6
all 1592
imp 1593 6
imp 1594 6
imp 1588 1595
imp 1596 6
* 115 117
s 1598
= 12 1599
imp 1600 6
all 1601
imp 1602 6
* 2 1599
+ 1604 10
= 177 1605
imp 1606 6
all 1607
imp 1608 6
imp 1609 6
imp 1603 1610
imp 1611 6
* 115 13
s 1613
= 32 1614
imp 1615 6
all 1616
imp 1617 6
* 2 1614
+ 1619 30
= 20 1620
imp 1621 6
all 1622
imp 1623 6
imp 1624 6
imp 1618 1625
imp 1626 6
= 0 30
imp 1335 6
imp 1628 1629
imp 1630 6
imp 1627 1631
imp 1612 1632
imp 1597 1633
imp 1582 1634
imp 1567 1635
imp 1565 1636
all 1637
all 1638
all 1639
all 1640
all 1641
imp 1642 6
imp 1561 1643
imp 1644 6
imp 1645 6
imp 1510 1646
imp 1647 6
imp 1648 6
imp 1394 1649
imp 1650 6
imp 1651 6
imp 1355 1652
imp 1653 6
imp 1654 6
imp 1277 1655
imp 1656 6
imp 1657 6
all 1658
imp 1659 6
imp 1660 6
all 1661
imp 1662 6
imp 1663 6
all 1664
imp 1665 6
imp 1666 6
all 1667
imp 1668 6
imp 1669 6
all 1670
imp 1671 6
imp 1672 6
all 1673
imp 1674 6
imp 1675 6
all 1676
imp 1677 6
imp 1678 6
all 1679
imp 1680 6
imp 1681 6
all 1682
imp 1683 6
all 1684"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulOddConventionUniformLinked.target = (.imp Peanlib.FaulOddUniformTotalFormal.fullTarget (.imp FaulSwapTotalLinked.target (.imp Peanlib.FaulSignedConvolutionFormal.fullTarget (.imp FaulUniformConvProjectLinked.target (.imp Peanlib.FaulOddConventionFormal.fullTarget fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulOddUniformTotalFormal.fullTarget (.imp FaulSwapTotalLinked.target (.imp Peanlib.FaulSignedConvolutionFormal.fullTarget (.imp FaulUniformConvProjectLinked.target (.imp Peanlib.FaulOddConventionFormal.fullTarget fullTarget))))) := terminalExact ▸ FaulOddConventionUniformLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulOddUniformTotalFormal.fullTarget)
    Peanlib.FaulOddUniformTotalFormal.fullPA.2.1 h0 Peanlib.FaulOddUniformTotalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := FaulSwapTotalLinked.target)
    FaulSwapTotalLinked.paProof.2.1 h1 FaulSwapTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulSignedConvolutionFormal.fullTarget)
    Peanlib.FaulSignedConvolutionFormal.fullPA.2.1 h2 Peanlib.FaulSignedConvolutionFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := FaulUniformConvProjectLinked.target)
    FaulUniformConvProjectLinked.paProof.2.1 h3 FaulUniformConvProjectLinked.paProof.2.2
  have h5 := Derives.app (m := .pa) (a := Peanlib.FaulOddConventionFormal.fullTarget)
    Peanlib.FaulOddConventionFormal.fullPA.2.1 h4 Peanlib.FaulOddConventionFormal.fullDerivation
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulOddConventionUniformFormal
#print axioms Peanlib.FaulOddConventionUniformFormal.fullTargetExact
#print axioms Peanlib.FaulOddConventionUniformFormal.fullDerivation
#print axioms Peanlib.FaulOddConventionUniformFormal.fullPA
#print axioms Peanlib.FaulOddConventionUniformFormal.exportedNegative
