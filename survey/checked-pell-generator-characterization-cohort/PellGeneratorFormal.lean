import Replay
import PellGeneratorTerminalLinked
import PellMinimumFormal
import PellFullSignedGenerationCompleteFormal
import PellGeneratorFundFormal
import PellGeneratorGenFormal
import PellGeneratorUniqFormal
import PellGeneratorExistFormal
namespace Peanlib.PellGeneratorFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (PellGeneratorTerminalLinked.target))))))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
= 24 0
imp 108 9
all 109
imp 110 9
* 5 25
s 112
+ 113 3
= 114 55
imp 115 9
all 116
imp 117 9
+ 60 112
= 39 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 118 124
imp 125 9
imp 48 126
imp 111 127
all 128
all 129
= 74 7
imp 131 9
all 132
imp 133 9
+ 14 32
= 13 135
imp 136 9
all 137
imp 138 9
imp 139 9
imp 134 140
imp 141 9
imp 142 9
imp 130 143
imp 144 9
imp 145 9
imp 22 146
imp 147 9
imp 148 9
all 149
imp 150 9
imp 151 9
all 152
imp 153 9
= 3 1
imp 154 155
all 156
all 157
= 24 49
imp 159 9
all 160
imp 161 9
v n8
* 5 163
s 164
+ 165 3
= 166 55
imp 167 9
all 168
imp 169 9
+ 60 164
= 39 171
imp 172 9
all 173
imp 174 9
imp 175 9
imp 170 176
imp 177 9
imp 48 178
imp 162 179
all 180
all 181
+ 75 3
v n5
s 184
* 185 5
s 186
= 183 187
imp 188 9
all 189
imp 190 9
* 3 187
+ 192 39
= 13 193
imp 194 9
all 195
imp 196 9
imp 197 9
imp 191 198
imp 199 9
imp 200 9
imp 182 201
imp 202 9
imp 203 9
imp 22 204
imp 205 9
imp 206 9
all 207
imp 208 9
imp 209 9
all 210
imp 211 9
s 49
= 24 213
imp 214 9
all 215
imp 216 9
imp 217 179
all 218
all 219
s 185
* 221 5
s 222
= 74 223
imp 224 9
all 225
imp 226 9
* 3 223
+ 228 32
= 13 229
imp 230 9
all 231
imp 232 9
imp 233 9
imp 227 234
imp 235 9
imp 236 9
imp 220 237
imp 238 9
imp 239 9
imp 22 240
imp 241 9
imp 242 9
all 243
imp 244 9
imp 245 9
all 246
imp 247 9
* 5 32
= 3 249
imp 248 250
imp 212 251
all 252
all 253
all 254
all 255
imp 256 9
imp 158 257
imp 258 9
imp 259 9
imp 107 260
imp 261 9
+ 1 3
= 263 13
imp 264 9
all 265
imp 266 9
* 3 3
= 13 268
imp 269 9
all 270
s 2
s 272
* 273 49
+ 274 2
* 275 275
* 275 276
* 275 277
s 278
= 24 279
imp 280 9
all 281
imp 282 9
* 5 272
s 284
+ 285 3
= 286 55
imp 287 9
all 288
imp 289 9
+ 60 284
= 39 291
imp 292 9
all 293
imp 294 9
imp 295 9
imp 290 296
imp 297 9
imp 48 298
imp 283 299
all 300
all 301
* 273 184
+ 303 2
* 304 304
* 304 305
* 304 306
s 307
s 308
* 309 5
s 310
= 74 311
imp 312 9
all 313
imp 314 9
* 3 311
+ 316 32
= 13 317
imp 318 9
all 319
imp 320 9
imp 321 9
imp 315 322
imp 323 9
imp 324 9
imp 302 325
imp 326 9
imp 327 9
imp 22 328
imp 329 9
imp 330 9
all 331
imp 332 9
imp 333 9
all 334
imp 335 9
= 24 184
imp 337 9
all 338
imp 339 9
s 273
+ 274 341
* 5 342
s 343
+ 344 3
= 345 55
imp 346 9
all 347
imp 348 9
+ 60 343
= 39 350
imp 351 9
all 352
imp 353 9
imp 354 9
imp 349 355
imp 356 9
imp 48 357
imp 340 358
all 359
all 360
* 73 5
s 362
= 183 363
imp 364 9
all 365
imp 366 9
* 3 363
+ 368 39
= 13 369
imp 370 9
all 371
imp 372 9
imp 373 9
imp 367 374
imp 375 9
imp 376 9
imp 361 377
imp 378 9
imp 379 9
imp 22 380
imp 381 9
imp 382 9
all 383
imp 384 9
imp 385 9
all 386
imp 387 9
imp 388 9
imp 336 389
imp 390 9
imp 391 9
all 392
imp 393 9
+ 13 3
* 39 39
* 2 39
+ 396 397
+ 398 2
* 32 32
* 399 400
= 395 401
imp 402 9
all 403
imp 404 9
+ 5 3
= 406 401
imp 407 9
all 408
imp 409 9
= 4 13
imp 411 9
all 412
imp 413 9
= 263 5
imp 415 9
all 416
imp 417 9
* 5 5
* 32 268
+ 420 1
= 419 421
imp 422 9
imp 418 423
imp 424 9
* 184 268
+ 426 1
= 419 427
imp 428 9
imp 418 429
imp 430 9
imp 431 9
all 432
imp 433 9
+ 32 3
= 435 5
imp 436 9
all 437
imp 438 9
imp 434 439
all 440
imp 441 9
imp 425 442
imp 443 9
imp 444 9
imp 414 445
imp 446 9
imp 447 9
imp 410 448
imp 449 9
imp 450 9
imp 405 451
imp 452 9
imp 453 9
all 454
imp 455 9
imp 456 9
all 457
imp 458 9
imp 394 459
imp 271 460
imp 267 461
all 462
all 463
* 13 268
+ 465 1
= 419 466
* 0 0
+ 419 468
* 13 0
* 0 3
+ 470 471
* 472 3
* 13 3
+ 468 474
* 475 0
+ 473 476
+ 469 477
+ 478 0
* 0 5
* 5 0
+ 480 481
* 475 3
* 472 0
+ 483 484
+ 482 485
+ 486 1
= 479 487
* 5 3
+ 489 468
* 3 0
+ 480 491
+ 490 492
+ 493 0
+ 471 481
* 3 5
+ 496 468
+ 495 497
+ 498 0
= 494 499
+ 474 468
* 501 0
+ 471 470
* 503 3
+ 502 504
+ 469 505
+ 506 0
* 503 0
* 501 3
+ 508 509
+ 482 510
+ 511 1
= 507 512
+ 481 471
+ 514 497
+ 515 0
+ 468 489
+ 517 492
+ 518 0
= 516 519
imp 520 9
imp 513 521
imp 522 9
imp 523 9
imp 500 524
imp 525 9
imp 526 9
imp 488 527
imp 528 9
imp 467 529
all 530
all 531
all 532
* 32 13
= 534 0
= 489 0
* 13 13
+ 400 537
* 39 3
+ 539 480
* 540 5
* 39 5
+ 471 542
* 543 3
+ 541 544
+ 538 545
+ 546 0
* 13 32
+ 548 534
* 543 5
* 540 3
+ 550 551
+ 549 552
+ 553 1
= 547 554
+ 32 13
* 556 556
* 406 406
* 39 558
+ 559 1
= 557 560
imp 555 561
imp 536 562
imp 535 563
all 564
all 565
all 566
all 567
all 568
imp 467 418
imp 414 570
all 571
all 572
all 573
imp 574 9
imp 569 575
imp 576 9
imp 577 9
imp 533 578
imp 579 9
imp 580 9
imp 464 581
imp 582 9
imp 583 9
imp 262 584
imp 585 9
+ 1 0
* 587 587
+ 588 1
+ 0 0
* 590 590
+ 591 0
+ 589 592
* 593 593
+ 594 589
s 595
+ 596 3
= 597 7
imp 598 9
all 599
imp 600 9
+ 14 595
= 13 602
imp 603 9
all 604
imp 605 9
imp 606 9
imp 601 607
imp 608 9
+ 25 184
* 610 610
+ 611 25
+ 39 32
* 613 613
+ 614 39
+ 612 615
* 616 616
+ 617 612
s 618
+ 619 3
= 620 7
imp 621 9
all 622
imp 623 9
+ 14 618
= 13 625
imp 626 9
all 627
imp 628 9
imp 629 9
imp 624 630
imp 631 9
= 74 0
imp 633 9
all 634
imp 635 9
* 73 39
s 637
= 24 638
imp 639 9
all 640
imp 641 9
* 3 638
+ 643 13
= 184 644
imp 645 9
all 646
imp 647 9
imp 648 9
imp 642 649
imp 650 9
s 73
* 652 39
s 653
= 31 654
imp 655 9
all 656
imp 657 9
* 3 654
+ 659 5
= 184 660
imp 661 9
all 662
imp 663 9
imp 664 9
imp 658 665
imp 666 9
v n9
+ 49 25
* 669 669
+ 670 49
+ 184 39
* 672 672
+ 673 184
+ 671 674
* 675 675
+ 676 671
= 668 677
+ 557 32
+ 558 5
+ 679 680
* 681 681
+ 682 679
= 163 683
v n20
* 49 685
v n19
* 25 687
+ 686 688
v n22
v n18
* 184 691
v n17
* 39 693
+ 692 694
* 690 695
v n21
* 39 691
* 184 693
+ 698 699
* 697 700
+ 696 701
+ 689 702
+ 703 13
* 25 685
* 49 687
+ 705 706
* 697 695
* 690 700
+ 708 709
+ 707 710
+ 711 32
= 704 712
* 49 691
* 25 693
+ 714 715
* 184 685
* 39 687
+ 717 718
+ 716 719
+ 720 3
* 25 691
* 49 693
+ 722 723
* 39 685
* 184 687
+ 725 726
+ 724 727
+ 728 5
= 721 729
imp 730 9
imp 536 731
imp 732 9
imp 733 9
imp 713 734
imp 735 9
imp 736 9
imp 535 737
imp 738 9
imp 739 9
imp 684 740
imp 741 9
imp 742 9
imp 678 743
imp 744 9
imp 745 9
all 746
imp 747 9
imp 748 9
all 749
imp 750 9
imp 751 9
all 752
imp 753 9
imp 754 9
all 755
imp 756 9
imp 757 9
all 758
imp 759 9
imp 760 9
all 761
imp 762 9
imp 763 9
all 764
imp 765 9
imp 766 9
all 767
imp 768 9
imp 667 769
imp 651 770
imp 636 771
all 772
all 773
all 774
imp 775 9
imp 632 776
imp 777 9
imp 778 9
imp 609 779
imp 780 9
imp 781 9
all 782
imp 783 9
imp 784 9
all 785
imp 786 9
= 1 32
= 0 13
= 0 5
= 0 3
imp 791 9
imp 790 792
imp 793 9
imp 794 9
imp 789 795
imp 796 9
imp 797 9
imp 788 798
imp 799 9
imp 787 800
all 801
all 802
all 803
all 804
all 805
all 806
all 807
all 808
all 809
all 810
* 213 5
s 812
= 620 813
imp 814 9
all 815
imp 816 9
* 3 813
+ 818 618
= 13 819
imp 820 9
all 821
imp 822 9
imp 823 9
imp 817 824
imp 825 9
v n10
= 74 827
imp 828 9
all 829
imp 830 9
* 49 697
+ 832 705
v n23
+ 726 698
* 834 835
+ 718 692
* 690 837
+ 836 838
+ 833 839
+ 840 13
* 25 697
+ 842 686
* 690 835
* 834 837
+ 844 845
+ 843 846
+ 847 32
= 841 848
+ 706 722
* 184 697
+ 851 725
+ 850 852
+ 853 3
+ 688 714
* 39 697
+ 856 717
+ 855 857
+ 858 5
= 854 859
imp 860 9
imp 536 861
imp 862 9
imp 863 9
imp 849 864
imp 865 9
imp 866 9
imp 535 867
imp 868 9
imp 869 9
imp 684 870
imp 871 9
imp 872 9
imp 678 873
imp 874 9
imp 875 9
all 876
imp 877 9
imp 878 9
all 879
imp 880 9
imp 881 9
all 882
imp 883 9
imp 884 9
all 885
imp 886 9
imp 887 9
all 888
imp 889 9
imp 890 9
all 891
imp 892 9
imp 893 9
all 894
imp 895 9
imp 896 9
all 897
imp 898 9
imp 667 899
imp 651 900
imp 831 901
all 902
all 903
all 904
imp 905 9
imp 826 906
imp 907 9
imp 908 9
imp 609 909
imp 910 9
imp 911 9
all 912
imp 913 9
imp 914 9
all 915
imp 916 9
imp 917 9
all 918
imp 919 9
imp 920 9
all 921
imp 922 9
imp 923 9
all 924
imp 925 9
imp 926 9
all 927
imp 928 9
all 929
all 930
all 931
all 932
all 933
all 934
all 935
+ 827 668
* 937 937
+ 938 827
+ 163 49
* 940 940
+ 941 163
+ 939 942
* 943 943
+ 944 939
s 945
+ 946 3
v n11
s 948
* 949 5
s 950
= 947 951
imp 952 9
all 953
imp 954 9
* 3 951
+ 956 945
= 13 957
imp 958 9
all 959
imp 960 9
imp 961 9
imp 955 962
imp 963 9
v n14
= 74 965
imp 966 9
all 967
imp 968 9
v n25
* 49 970
v n24
* 25 972
+ 971 973
v n27
* 184 834
* 39 690
+ 976 977
* 975 978
v n26
* 39 834
* 184 690
+ 981 982
* 980 983
+ 979 984
+ 974 985
+ 986 13
* 25 970
* 49 972
+ 988 989
* 980 978
* 975 983
+ 991 992
+ 990 993
+ 994 32
= 987 995
* 49 834
* 25 690
+ 997 998
* 184 970
* 39 972
+ 1000 1001
+ 999 1002
+ 1003 3
* 25 834
* 49 690
+ 1005 1006
* 39 970
* 184 972
+ 1008 1009
+ 1007 1010
+ 1011 5
= 1004 1012
imp 1013 9
imp 536 1014
imp 1015 9
imp 1016 9
imp 996 1017
imp 1018 9
imp 1019 9
imp 535 1020
imp 1021 9
imp 1022 9
imp 684 1023
imp 1024 9
imp 1025 9
imp 678 1026
imp 1027 9
imp 1028 9
all 1029
imp 1030 9
imp 1031 9
all 1032
imp 1033 9
imp 1034 9
all 1035
imp 1036 9
imp 1037 9
all 1038
imp 1039 9
imp 1040 9
all 1041
imp 1042 9
imp 1043 9
all 1044
imp 1045 9
imp 1046 9
all 1047
imp 1048 9
imp 1049 9
all 1050
imp 1051 9
imp 667 1052
imp 651 1053
imp 969 1054
all 1055
all 1056
all 1057
imp 1058 9
imp 964 1059
imp 1060 9
imp 1061 9
imp 609 1062
imp 1063 9
imp 1064 9
all 1065
imp 1066 9
imp 1067 9
all 1068
imp 1069 9
= 620 951
imp 1071 9
all 1072
imp 1073 9
+ 956 618
= 13 1075
imp 1076 9
all 1077
imp 1078 9
imp 1079 9
imp 1074 1080
imp 1081 9
imp 1082 1059
imp 1083 9
imp 1084 9
imp 609 1085
imp 1086 9
imp 1087 9
all 1088
imp 1089 9
imp 1090 9
all 1091
imp 1092 9
= 49 32
= 25 13
= 184 5
= 39 3
imp 1097 9
imp 1096 1098
imp 1099 9
imp 1100 9
imp 1095 1101
imp 1102 9
imp 1103 9
imp 1094 1104
imp 1105 9
imp 1093 1106
imp 1070 1107
all 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
all 1115
all 1116
all 1117
all 1118
all 1119
all 1120
all 1121
all 1122
s 949
* 1124 5
s 1125
= 620 1126
imp 1127 9
all 1128
imp 1129 9
* 3 1126
+ 1131 618
= 13 1132
imp 1133 9
all 1134
imp 1135 9
imp 1136 9
imp 1130 1137
imp 1138 9
s 965
= 74 1140
imp 1141 9
all 1142
imp 1143 9
imp 1144 1054
all 1145
all 1146
all 1147
imp 1148 9
imp 1139 1149
imp 1150 9
imp 1151 9
imp 609 1152
imp 1153 9
imp 1154 9
all 1155
imp 1156 9
imp 1157 9
all 1158
imp 1159 9
v n12
* 49 1161
* 25 948
+ 1162 1163
* 184 827
* 39 668
+ 1165 1166
* 965 1167
v n13
* 39 827
* 184 668
+ 1170 1171
* 1169 1172
+ 1168 1173
+ 1164 1174
+ 1175 13
* 25 1161
* 49 948
+ 1177 1178
* 1169 1167
* 965 1172
+ 1180 1181
+ 1179 1182
+ 1183 32
= 1176 1184
* 49 827
* 25 668
+ 1186 1187
* 184 1161
* 39 948
+ 1189 1190
+ 1188 1191
+ 1192 3
* 25 827
* 49 668
+ 1194 1195
* 39 1161
* 184 948
+ 1197 1198
+ 1196 1199
+ 1200 5
= 1193 1201
imp 1202 9
imp 536 1203
imp 1204 9
imp 1205 9
imp 1185 1206
imp 1207 9
imp 1208 9
imp 535 1209
imp 1210 9
imp 1160 1211
imp 1070 1212
all 1213
all 1214
all 1215
all 1216
all 1217
all 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
all 1226
all 1227
* 184 39
= 1229 0
+ 419 268
* 39 1231
+ 496 489
* 184 1233
+ 1232 1234
+ 538 1235
+ 1236 0
* 184 1231
* 39 1233
+ 1238 1239
+ 549 1240
+ 1241 1
= 1237 1242
* 668 1231
* 827 1233
+ 1244 1245
+ 538 1246
+ 1247 0
* 827 1231
* 668 1233
+ 1249 1250
+ 549 1251
+ 1252 1
= 1248 1253
imp 1254 9
imp 536 1255
imp 1256 9
imp 1257 9
imp 535 1258
imp 1259 9
imp 917 1260
all 1261
all 1262
all 1263
all 1264
all 1265
imp 1243 1266
imp 536 1267
imp 535 1268
imp 1230 1269
all 1270
all 1271
all 1272
all 1273
all 1274
all 1275
= 74 39
imp 1277 9
all 1278
imp 1279 9
imp 917 1280
all 1281
all 1282
all 1283
all 1284
all 1285
imp 1280 1286
imp 1243 1287
imp 536 1288
imp 535 1289
imp 1230 1290
all 1291
all 1292
all 1293
all 1294
all 1295
all 1296
= 31 13
imp 1298 9
all 1299
imp 1300 9
s 213
* 1302 5
s 1303
= 620 1304
imp 1305 9
all 1306
imp 1307 9
* 3 1304
+ 1309 618
= 13 1310
imp 1311 9
all 1312
imp 1313 9
imp 1314 9
imp 1308 1315
imp 1316 9
s 827
= 74 1318
imp 1319 9
all 1320
imp 1321 9
imp 1322 901
all 1323
all 1324
all 1325
imp 1326 9
imp 1317 1327
imp 1328 9
imp 1329 9
imp 609 1330
imp 1331 9
imp 1332 9
all 1333
imp 1334 9
imp 1335 9
all 1336
imp 1337 9
imp 1338 1301
all 1339
all 1340
all 1341
all 1342
all 1343
imp 1301 1344
imp 1280 1345
imp 1243 1346
imp 536 1347
imp 535 1348
imp 1230 1349
all 1350
all 1351
all 1352
all 1353
all 1354
all 1355
imp 1356 9
imp 1297 1357
imp 1358 9
imp 1359 9
imp 1276 1360
imp 1361 9
imp 1362 9
imp 1228 1363
imp 1364 9
imp 1365 9
imp 1123 1366
imp 1367 9
imp 1368 9
imp 936 1369
imp 1370 9
imp 1371 9
imp 811 1372
imp 1373 9
* 668 163
= 1375 0
* 49 25
= 1377 0
* 49 49
* 25 25
+ 1379 1380
* 184 184
+ 1382 396
* 163 1383
* 39 184
+ 1385 1229
* 668 1386
+ 1384 1387
+ 1381 1388
+ 1389 0
* 25 49
+ 1391 1377
* 668 1383
* 163 1386
+ 1393 1394
+ 1392 1395
+ 1396 1
= 1390 1397
+ 1 49
s 1399
+ 1400 3
= 1401 163
imp 1402 9
all 1403
imp 1404 9
+ 185 3
= 1406 25
imp 1407 9
all 1408
imp 1409 9
* 1161 1231
* 1169 1233
+ 1411 1412
+ 538 1413
+ 1414 0
* 1169 1231
* 1161 1233
+ 1416 1417
+ 549 1418
+ 1419 1
= 1415 1420
+ 1 32
s 1422
+ 1423 3
= 1424 39
imp 1425 9
all 1426
imp 1427 9
+ 1161 948
+ 1429 3
= 1430 613
imp 1431 9
all 1432
imp 1433 9
imp 1428 1434
imp 1421 1435
imp 536 1436
imp 535 1437
all 1438
all 1439
all 1440
all 1441
imp 1442 9
imp 1410 1443
imp 1444 9
imp 1445 9
imp 1405 1446
imp 1447 9
* 163 1231
+ 1449 1250
+ 538 1450
+ 1451 0
* 163 1233
+ 1244 1453
+ 549 1454
+ 1455 1
= 1452 1456
= 406 672
imp 1458 9
all 1459
imp 1460 9
+ 669 0
* 1462 1462
+ 1463 669
+ 672 0
* 1465 1465
+ 1466 672
+ 1464 1467
* 1468 1468
+ 1469 1464
s 1470
+ 1471 3
= 1472 363
imp 1473 9
all 1474
imp 1475 9
+ 368 1470
= 13 1477
imp 1478 9
all 1479
imp 1480 9
imp 1481 9
imp 1476 1482
imp 1483 9
= 74 25
imp 1485 9
all 1486
imp 1487 9
imp 1488 901
all 1489
all 1490
all 1491
imp 1492 9
imp 1484 1493
imp 1494 9
imp 1495 9
imp 609 1496
imp 1497 9
imp 1498 9
all 1499
imp 1500 9
imp 1501 9
all 1502
imp 1503 9
= 39 613
= 32 0
+ 13 5
= 13 1507
= 5 0
imp 1509 9
imp 1508 1510
imp 1511 9
imp 1512 9
imp 1506 1513
imp 1514 9
imp 1515 9
imp 1505 1516
imp 1517 9
imp 1518 9
= 13 0
= 5 1507
imp 1521 9
imp 1520 1522
imp 1523 9
imp 1524 9
imp 1506 1525
imp 1526 9
imp 1527 9
imp 1505 1528
imp 1529 9
imp 1530 9
= 39 0
= 32 613
imp 1533 1525
imp 1534 9
imp 1535 9
imp 1532 1536
imp 1537 9
imp 1538 9
imp 1533 1513
imp 1540 9
imp 1541 9
imp 1532 1542
imp 1543 9
imp 1539 1544
imp 1531 1545
imp 1519 1546
imp 1547 9
imp 1504 1548
imp 1549 9
imp 1550 9
imp 1461 1551
imp 1552 9
imp 1553 9
all 1554
imp 1555 9
imp 1457 1556
imp 536 1557
imp 535 1558
imp 1448 1559
imp 1398 1560
imp 1230 1561
imp 1378 1562
imp 1376 1563
all 1564
all 1565
all 1566
all 1567
all 1568
all 1569
all 1570
all 1571
all 1572
all 1573
imp 1574 9
imp 1374 1575
imp 1576 9
s 163
* 1578 5
s 1579
= 620 1580
imp 1581 9
all 1582
imp 1583 9
* 3 1580
+ 1585 618
= 13 1586
imp 1587 9
all 1588
imp 1589 9
imp 1590 9
imp 1584 1591
imp 1592 9
= 74 948
imp 1594 9
all 1595
imp 1596 9
* 49 980
+ 1598 988
v n28
+ 1009 981
* 1600 1601
+ 1001 976
* 975 1603
+ 1602 1604
+ 1599 1605
+ 1606 13
* 25 980
+ 1608 971
* 975 1601
* 1600 1603
+ 1610 1611
+ 1609 1612
+ 1613 32
= 1607 1614
+ 989 1005
* 184 980
+ 1617 1008
+ 1616 1618
+ 1619 3
+ 973 997
* 39 980
+ 1622 1000
+ 1621 1623
+ 1624 5
= 1620 1625
imp 1626 9
imp 536 1627
imp 1628 9
imp 1629 9
imp 1615 1630
imp 1631 9
imp 1632 9
imp 535 1633
imp 1634 9
imp 1635 9
imp 684 1636
imp 1637 9
imp 1638 9
imp 678 1639
imp 1640 9
imp 1641 9
all 1642
imp 1643 9
imp 1644 9
all 1645
imp 1646 9
imp 1647 9
all 1648
imp 1649 9
imp 1650 9
all 1651
imp 1652 9
imp 1653 9
all 1654
imp 1655 9
imp 1656 9
all 1657
imp 1658 9
imp 1659 9
all 1660
imp 1661 9
imp 1662 9
all 1663
imp 1664 9
imp 667 1665
imp 651 1666
imp 1597 1667
all 1668
all 1669
all 1670
imp 1671 9
imp 1593 1672
imp 1673 9
imp 1674 9
imp 609 1675
imp 1676 9
imp 1677 9
all 1678
imp 1679 9
imp 1680 9
all 1681
imp 1682 9
imp 1532 1683
= 184 0
= 263 184
imp 1686 9
all 1687
imp 1688 9
v n30
* 49 1690
v n29
* 25 1692
+ 1691 1693
v n32
* 184 1600
* 39 975
+ 1696 1697
* 1695 1698
v n31
* 39 1600
* 184 975
+ 1701 1702
* 1700 1703
+ 1699 1704
+ 1694 1705
+ 1706 13
* 25 1690
* 49 1692
+ 1708 1709
* 1700 1698
* 1695 1703
+ 1711 1712
+ 1710 1713
+ 1714 32
= 1707 1715
* 49 1600
* 25 975
+ 1717 1718
* 184 1690
* 39 1692
+ 1720 1721
+ 1719 1722
+ 1723 3
* 25 1600
* 49 975
+ 1725 1726
* 39 1690
* 184 1692
+ 1728 1729
+ 1727 1730
+ 1731 5
= 1724 1732
imp 1733 9
imp 536 1734
imp 1735 9
imp 1736 9
imp 1716 1737
imp 1738 9
imp 1739 9
imp 535 1740
imp 1741 9
imp 1742 9
imp 684 1743
imp 1744 9
imp 1745 9
imp 678 1746
imp 1747 9
imp 1748 9
all 1749
imp 1750 9
imp 1751 9
all 1752
imp 1753 9
imp 1754 9
all 1755
imp 1756 9
imp 1757 9
all 1758
imp 1759 9
imp 1760 9
all 1761
imp 1762 9
imp 1763 9
all 1764
imp 1765 9
imp 1766 9
all 1767
imp 1768 9
imp 1769 9
all 1770
imp 1771 9
imp 667 1772
imp 651 1773
imp 969 1774
all 1775
all 1776
all 1777
imp 1778 9
imp 1082 1779
imp 1780 9
imp 1781 9
imp 609 1782
imp 1783 9
imp 1784 9
all 1785
imp 1786 9
imp 1787 9
all 1788
imp 1789 9
= 184 3
= 39 5
imp 1792 9
imp 1791 1793
imp 1794 9
imp 1795 9
imp 1095 1796
imp 1797 9
imp 1798 9
imp 1094 1799
imp 1800 9
imp 1790 1801
all 1802
all 1803
all 1804
all 1805
imp 1689 1806
imp 1685 1807
imp 1808 9
imp 1684 1809
imp 1810 9
= 668 32
= 163 13
= 49 5
= 25 3
imp 1815 9
imp 1814 1816
imp 1817 9
imp 1818 9
imp 1813 1819
imp 1820 9
imp 1821 9
imp 1812 1822
imp 1823 9
imp 1824 9
= 668 13
= 163 32
= 49 3
= 25 5
imp 1829 9
imp 1828 1830
imp 1831 9
imp 1832 9
imp 1827 1833
imp 1834 9
imp 1835 9
imp 1826 1836
imp 1837 9
imp 1825 1838
imp 1839 9
imp 1811 1840
imp 1841 9
imp 1842 9
imp 1230 1843
imp 1844 9
imp 1845 9
all 1846
imp 1847 9
imp 1848 9
all 1849
imp 1850 9
imp 1851 9
all 1852
imp 1853 9
imp 1854 9
all 1855
imp 1856 9
imp 1857 9
all 1858
imp 1859 9
imp 1860 9
all 1861
imp 1862 9
imp 1457 1863
imp 536 1864
imp 535 1865
all 1866
all 1867
all 1868
all 1869
imp 1870 9
imp 1301 1871
imp 1872 9
imp 1873 9
imp 1428 1874
imp 1875 9
+ 940 3
= 1877 613
imp 1878 9
all 1879
imp 1880 9
imp 1428 1881
imp 1457 1882
imp 536 1883
imp 535 1884
all 1885
all 1886
all 1887
all 1888
imp 1889 9
imp 1301 1890
imp 1891 9
imp 1892 9
imp 1428 1893
imp 1894 9
imp 1876 1895
imp 1243 1896
imp 536 1897
imp 535 1898
imp 1230 1899
all 1900
all 1901
all 1902
all 1903
all 1904
all 1905
imp 1895 1876
imp 1243 1907
imp 536 1908
imp 535 1909
imp 1230 1910
all 1911
all 1912
all 1913
all 1914
all 1915
all 1916
imp 1597 1774
all 1918
all 1919
all 1920
imp 1921 9
imp 1593 1922
imp 1923 9
imp 1924 9
imp 609 1925
imp 1926 9
imp 1927 9
all 1928
imp 1929 9
imp 1930 9
all 1931
imp 1932 9
imp 1532 1933
v n34
* 49 1935
v n33
* 25 1937
+ 1936 1938
v n36
* 184 1695
* 39 1700
+ 1941 1942
* 1940 1943
v n35
* 39 1695
* 184 1700
+ 1946 1947
* 1945 1948
+ 1944 1949
+ 1939 1950
+ 1951 13
* 25 1935
* 49 1937
+ 1953 1954
* 1945 1943
* 1940 1948
+ 1956 1957
+ 1955 1958
+ 1959 32
= 1952 1960
* 49 1695
* 25 1700
+ 1962 1963
* 184 1935
* 39 1937
+ 1965 1966
+ 1964 1967
+ 1968 3
* 25 1695
* 49 1700
+ 1970 1971
* 39 1935
* 184 1937
+ 1973 1974
+ 1972 1975
+ 1976 5
= 1969 1977
imp 1978 9
imp 536 1979
imp 1980 9
imp 1981 9
imp 1961 1982
imp 1983 9
imp 1984 9
imp 535 1985
imp 1986 9
imp 1987 9
imp 684 1988
imp 1989 9
imp 1990 9
imp 678 1991
imp 1992 9
imp 1993 9
all 1994
imp 1995 9
imp 1996 9
all 1997
imp 1998 9
imp 1999 9
all 2000
imp 2001 9
imp 2002 9
all 2003
imp 2004 9
imp 2005 9
all 2006
imp 2007 9
imp 2008 9
all 2009
imp 2010 9
imp 2011 9
all 2012
imp 2013 9
imp 2014 9
all 2015
imp 2016 9
imp 667 2017
imp 651 2018
imp 969 2019
all 2020
all 2021
all 2022
imp 2023 9
imp 1082 2024
imp 2025 9
imp 2026 9
imp 609 2027
imp 2028 9
imp 2029 9
all 2030
imp 2031 9
imp 2032 9
all 2033
imp 2034 9
imp 2035 1801
all 2036
all 2037
all 2038
all 2039
imp 1689 2040
imp 1685 2041
imp 2042 9
imp 1934 2043
imp 2044 9
imp 2045 1840
imp 2046 9
imp 2047 9
imp 1230 2048
imp 2049 9
imp 2050 9
all 2051
imp 2052 9
imp 2053 9
all 2054
imp 2055 9
imp 2056 9
all 2057
imp 2058 9
imp 2059 9
all 2060
imp 2061 9
imp 2062 9
all 2063
imp 2064 9
imp 2065 9
all 2066
imp 2067 9
imp 1421 2068
imp 536 2069
imp 535 2070
all 2071
all 2072
all 2073
all 2074
imp 2075 9
imp 1410 2076
imp 2077 9
imp 2078 9
imp 1405 2079
imp 2080 9
* 1695 1601
* 1700 1603
+ 2082 2083
+ 1599 2084
+ 2085 13
* 1700 1601
* 1695 1603
+ 2087 2088
+ 1609 2089
+ 2090 32
= 2086 2091
imp 2092 1630
imp 2093 9
imp 2094 9
imp 535 2095
imp 2096 9
imp 2097 9
imp 684 2098
imp 2099 9
imp 2100 9
imp 678 2101
imp 2102 9
imp 2103 9
all 2104
imp 2105 9
imp 2106 9
all 2107
imp 2108 9
imp 2109 9
all 2110
imp 2111 9
imp 2112 9
all 2113
imp 2114 9
imp 2115 9
all 2116
imp 2117 9
imp 2118 9
all 2119
imp 2120 9
imp 2121 9
all 2122
imp 2123 9
imp 2124 9
all 2125
imp 2126 9
imp 667 2127
imp 651 2128
imp 1597 2129
all 2130
all 2131
all 2132
imp 2133 9
imp 1593 2134
imp 2135 9
imp 2136 9
imp 609 2137
imp 2138 9
imp 2139 9
all 2140
imp 2141 9
imp 2142 9
all 2143
imp 2144 9
imp 1532 2145
* 1940 1698
* 1945 1703
+ 2147 2148
+ 1694 2149
+ 2150 13
* 1945 1698
* 1940 1703
+ 2152 2153
+ 1710 2154
+ 2155 32
= 2151 2156
imp 2157 1737
imp 2158 9
imp 2159 9
imp 535 2160
imp 2161 9
imp 2162 9
imp 684 2163
imp 2164 9
imp 2165 9
imp 678 2166
imp 2167 9
imp 2168 9
all 2169
imp 2170 9
imp 2171 9
all 2172
imp 2173 9
imp 2174 9
all 2175
imp 2176 9
imp 2177 9
all 2178
imp 2179 9
imp 2180 9
all 2181
imp 2182 9
imp 2183 9
all 2184
imp 2185 9
imp 2186 9
all 2187
imp 2188 9
imp 2189 9
all 2190
imp 2191 9
imp 667 2192
imp 651 2193
imp 969 2194
all 2195
all 2196
all 2197
imp 2198 9
imp 1082 2199
imp 2200 9
imp 2201 9
imp 609 2202
imp 2203 9
imp 2204 9
all 2205
imp 2206 9
imp 2207 9
all 2208
imp 2209 9
imp 2210 1801
all 2211
all 2212
all 2213
all 2214
imp 1689 2215
imp 1685 2216
imp 2217 9
imp 2146 2218
imp 2219 9
imp 2220 1840
imp 2221 9
imp 2222 9
imp 1230 2223
imp 2224 9
imp 2225 9
all 2226
imp 2227 9
imp 2228 9
all 2229
imp 2230 9
imp 2231 9
all 2232
imp 2233 9
imp 2234 9
all 2235
imp 2236 9
imp 2237 9
all 2238
imp 2239 9
imp 2240 9
all 2241
imp 2242 9
imp 1421 2243
imp 536 2244
imp 535 2245
all 2246
all 2247
all 2248
all 2249
imp 2250 9
imp 1301 2251
imp 2252 9
imp 2253 9
imp 1428 2254
imp 2255 9
imp 2256 1106
imp 2081 2257
imp 1457 2258
imp 536 2259
imp 535 2260
imp 1398 2261
imp 1230 2262
imp 1378 2263
imp 1376 2264
all 2265
all 2266
all 2267
all 2268
all 2269
all 2270
all 2271
all 2272
all 2273
all 2274
= 481 0
= 491 0
+ 268 468
* 0 2278
+ 471 491
* 32 2280
+ 2279 2281
+ 469 2282
+ 2283 0
* 32 2278
* 0 2280
+ 2285 2286
+ 482 2287
+ 2288 1
= 2284 2289
s 587
+ 2291 3
= 2292 13
imp 2293 9
all 2294
imp 2295 9
* 0 1231
* 49 1233
+ 2297 2298
+ 538 2299
+ 2300 0
* 49 1231
* 0 1233
+ 2302 2303
+ 549 2304
+ 2305 1
= 2301 2306
* 25 0
+ 989 2308
* 39 0
+ 976 2310
* 980 2311
* 184 0
+ 981 2313
* 0 2314
+ 2312 2315
+ 2309 2316
+ 2317 13
* 49 0
+ 973 2319
* 0 2311
* 980 2314
+ 2321 2322
+ 2320 2323
+ 2324 32
= 2318 2325
+ 997 2308
+ 1009 2310
+ 2327 2328
+ 2329 3
+ 1005 2319
+ 1001 2313
+ 2331 2332
+ 2333 5
= 2330 2334
imp 2335 9
imp 536 2336
imp 2337 9
imp 2338 9
imp 2326 2339
imp 2340 9
imp 2341 9
imp 535 2342
imp 2343 9
imp 2344 9
imp 684 2345
imp 2346 9
imp 2347 9
imp 678 2348
imp 2349 9
imp 2350 9
all 2351
imp 2352 9
imp 2353 9
all 2354
imp 2355 9
imp 2356 9
all 2357
imp 2358 9
imp 2359 9
all 2360
imp 2361 9
imp 2362 9
all 2363
imp 2364 9
imp 2365 9
all 2366
imp 2367 9
imp 2368 9
all 2369
imp 2370 9
imp 2371 9
all 2372
imp 2373 9
imp 667 2374
imp 651 2375
imp 1597 2376
all 2377
all 2378
all 2379
imp 2380 9
imp 1593 2381
imp 2382 9
imp 2383 9
imp 609 2384
imp 2385 9
imp 2386 9
all 2387
imp 2388 9
imp 2389 9
all 2390
imp 2391 9
imp 1532 2392
+ 1717 2308
+ 1702 2310
* 1690 2395
+ 1697 2313
* 0 2397
+ 2396 2398
+ 2394 2399
+ 2400 13
+ 1725 2319
* 0 2395
* 1690 2397
+ 2403 2404
+ 2402 2405
+ 2406 32
= 2401 2407
+ 1726 2308
+ 1696 2310
+ 2409 2410
+ 2411 3
+ 1718 2319
+ 1701 2313
+ 2413 2414
+ 2415 5
= 2412 2416
imp 2417 9
imp 536 2418
imp 2419 9
imp 2420 9
imp 2408 2421
imp 2422 9
imp 2423 9
imp 535 2424
imp 2425 9
imp 2426 9
imp 684 2427
imp 2428 9
imp 2429 9
imp 678 2430
imp 2431 9
imp 2432 9
all 2433
imp 2434 9
imp 2435 9
all 2436
imp 2437 9
imp 2438 9
all 2439
imp 2440 9
imp 2441 9
all 2442
imp 2443 9
imp 2444 9
all 2445
imp 2446 9
imp 2447 9
all 2448
imp 2449 9
imp 2450 9
all 2451
imp 2452 9
imp 2453 9
all 2454
imp 2455 9
imp 667 2456
imp 651 2457
imp 969 2458
all 2459
all 2460
all 2461
imp 2462 9
imp 1082 2463
imp 2464 9
imp 2465 9
imp 609 2466
imp 2467 9
imp 2468 9
all 2469
imp 2470 9
imp 2471 9
all 2472
imp 2473 9
imp 2474 1801
all 2475
all 2476
all 2477
all 2478
imp 1689 2479
imp 1685 2480
imp 2481 9
imp 2393 2482
imp 2483 9
imp 2484 1840
imp 2485 9
imp 2486 9
imp 1230 2487
imp 2488 9
imp 2489 9
all 2490
imp 2491 9
imp 2492 9
all 2493
imp 2494 9
imp 2495 9
all 2496
imp 2497 9
imp 2498 9
all 2499
imp 2500 9
imp 2501 9
all 2502
imp 2503 9
imp 2504 9
all 2505
imp 2506 9
imp 2307 2507
imp 536 2508
imp 535 2509
all 2510
all 2511
all 2512
all 2513
imp 2514 9
imp 418 2515
imp 2516 9
imp 2517 9
imp 2296 2518
imp 2519 9
imp 2520 9
imp 2290 2521
imp 2522 9
imp 2523 9
imp 2277 2524
imp 2525 9
imp 2526 9
imp 2276 2527
imp 2528 9
* 948 1233
+ 2297 2530
+ 538 2531
+ 2532 0
* 948 1231
+ 2534 2303
+ 549 2535
+ 2536 1
= 2533 2537
* 1690 1601
* 0 1603
+ 2539 2540
+ 1599 2541
+ 2542 13
* 0 1601
* 1690 1603
+ 2544 2545
+ 1609 2546
+ 2547 32
= 2543 2548
imp 2549 1630
imp 2550 9
imp 2551 9
imp 535 2552
imp 2553 9
imp 2554 9
imp 684 2555
imp 2556 9
imp 2557 9
imp 678 2558
imp 2559 9
imp 2560 9
all 2561
imp 2562 9
imp 2563 9
all 2564
imp 2565 9
imp 2566 9
all 2567
imp 2568 9
imp 2569 9
all 2570
imp 2571 9
imp 2572 9
all 2573
imp 2574 9
imp 2575 9
all 2576
imp 2577 9
imp 2578 9
all 2579
imp 2580 9
imp 2581 9
all 2582
imp 2583 9
imp 667 2584
imp 651 2585
imp 1597 2586
all 2587
all 2588
all 2589
imp 2590 9
imp 1593 2591
imp 2592 9
imp 2593 9
imp 609 2594
imp 2595 9
imp 2596 9
all 2597
imp 2598 9
imp 2599 9
all 2600
imp 2601 9
imp 1532 2602
* 1935 1698
* 0 1703
+ 2604 2605
+ 1694 2606
+ 2607 13
* 0 1698
* 1935 1703
+ 2609 2610
+ 1710 2611
+ 2612 32
= 2608 2613
imp 2614 1737
imp 2615 9
imp 2616 9
imp 535 2617
imp 2618 9
imp 2619 9
imp 684 2620
imp 2621 9
imp 2622 9
imp 678 2623
imp 2624 9
imp 2625 9
all 2626
imp 2627 9
imp 2628 9
all 2629
imp 2630 9
imp 2631 9
all 2632
imp 2633 9
imp 2634 9
all 2635
imp 2636 9
imp 2637 9
all 2638
imp 2639 9
imp 2640 9
all 2641
imp 2642 9
imp 2643 9
all 2644
imp 2645 9
imp 2646 9
all 2647
imp 2648 9
imp 667 2649
imp 651 2650
imp 969 2651
all 2652
all 2653
all 2654
imp 2655 9
imp 1082 2656
imp 2657 9
imp 2658 9
imp 609 2659
imp 2660 9
imp 2661 9
all 2662
imp 2663 9
imp 2664 9
all 2665
imp 2666 9
imp 2667 1801
all 2668
all 2669
all 2670
all 2671
imp 1689 2672
imp 1685 2673
imp 2674 9
imp 2603 2675
imp 2676 9
imp 2677 1840
imp 2678 9
imp 2679 9
imp 1230 2680
imp 2681 9
imp 2682 9
all 2683
imp 2684 9
imp 2685 9
all 2686
imp 2687 9
imp 2688 9
all 2689
imp 2690 9
imp 2691 9
all 2692
imp 2693 9
imp 2694 9
all 2695
imp 2696 9
imp 2697 9
all 2698
imp 2699 9
imp 2538 2700
imp 536 2701
imp 535 2702
all 2703
all 2704
all 2705
all 2706
imp 2707 9
imp 1301 2708
imp 2709 9
imp 2710 9
imp 1428 2711
imp 2712 9
= 184 32
imp 1792 792
imp 2715 9
imp 2716 9
imp 789 2717
imp 2718 9
imp 2719 9
imp 2714 2720
imp 2721 9
imp 2713 2722
imp 2307 2723
imp 536 2724
imp 535 2725
all 2726
all 2727
all 2728
all 2729
imp 2730 9
imp 2529 2731
imp 2732 9
imp 2733 9
imp 410 2734
imp 2735 9
imp 2736 9
imp 405 2737
imp 2738 9
imp 2739 9
all 2740
imp 2741 9
imp 2742 9
all 2743
imp 2744 9
imp 394 2745
imp 271 2746
imp 267 2747
all 2748
all 2749
imp 2750 9
imp 2275 2751
imp 2752 9
imp 2753 9
imp 1917 2754
imp 2755 9
imp 2756 9
imp 1906 2757
imp 2758 9
imp 2759 9
imp 1577 2760
imp 2761 9
imp 2762 9
imp 586 2763
imp 2764 9"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellGeneratorTerminalLinked.target = (.imp Peanlib.PellMinimumFormal.fullTarget (.imp Peanlib.PellFullSignedGenerationCompleteFormal.fullTarget (.imp Peanlib.PellGeneratorFundFormal.fullTarget (.imp Peanlib.PellGeneratorGenFormal.fullTarget (.imp Peanlib.PellGeneratorUniqFormal.fullTarget (.imp Peanlib.PellGeneratorExistFormal.fullTarget fullTarget)))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellMinimumFormal.fullTarget (.imp Peanlib.PellFullSignedGenerationCompleteFormal.fullTarget (.imp Peanlib.PellGeneratorFundFormal.fullTarget (.imp Peanlib.PellGeneratorGenFormal.fullTarget (.imp Peanlib.PellGeneratorUniqFormal.fullTarget (.imp Peanlib.PellGeneratorExistFormal.fullTarget fullTarget)))))) := terminalExact ▸ PellGeneratorTerminalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellMinimumFormal.fullTarget)
    Peanlib.PellMinimumFormal.fullPA.2.1 h0 Peanlib.PellMinimumFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellFullSignedGenerationCompleteFormal.fullTarget)
    Peanlib.PellFullSignedGenerationCompleteFormal.fullPA.2.1 h1 Peanlib.PellFullSignedGenerationCompleteFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.PellGeneratorFundFormal.fullTarget)
    Peanlib.PellGeneratorFundFormal.fullPA.2.1 h2 Peanlib.PellGeneratorFundFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.PellGeneratorGenFormal.fullTarget)
    Peanlib.PellGeneratorGenFormal.fullPA.2.1 h3 Peanlib.PellGeneratorGenFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := Peanlib.PellGeneratorUniqFormal.fullTarget)
    Peanlib.PellGeneratorUniqFormal.fullPA.2.1 h4 Peanlib.PellGeneratorUniqFormal.fullDerivation
  have h6 := Derives.app (m := .pa) (a := Peanlib.PellGeneratorExistFormal.fullTarget)
    Peanlib.PellGeneratorExistFormal.fullPA.2.1 h5 Peanlib.PellGeneratorExistFormal.fullDerivation
  exact h6
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellGeneratorFormal
#print axioms Peanlib.PellGeneratorFormal.fullTargetExact
#print axioms Peanlib.PellGeneratorFormal.fullDerivation
#print axioms Peanlib.PellGeneratorFormal.fullPA
#print axioms Peanlib.PellGeneratorFormal.exportedNegative
