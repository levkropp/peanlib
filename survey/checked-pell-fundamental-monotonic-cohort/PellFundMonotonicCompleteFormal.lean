import Replay
import PellFundMonotonicCompleteLinked
import PellPowerFormal
import PellFundMonotonicSignedFormal
import PellFundMonotonicIffFormal
import PellFundMonotonicOneFormal
import PellFundMonotonicNotNegFormal
namespace Peanlib.PellFundMonotonicCompleteFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (PellFundMonotonicCompleteLinked.target)))))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
+ 1 0
* 2 2
+ 3 1
+ 0 0
* 5 5
+ 6 0
+ 4 7
* 8 8
+ 9 4
s 10
v n0
+ 11 12
v n1
* 1 14
s 15
= 13 16
bot
imp 17 18
all 19
imp 20 18
v n2
* 12 16
+ 23 10
= 22 24
imp 25 18
all 26
imp 27 18
imp 28 18
imp 21 29
imp 30 18
v n6
v n5
+ 32 33
* 34 34
+ 35 32
v n4
v n3
+ 37 38
* 39 39
+ 40 37
+ 36 41
* 42 42
+ 43 36
s 44
+ 45 12
= 46 16
imp 47 18
all 48
imp 49 18
+ 23 44
= 22 51
imp 52 18
all 53
imp 54 18
imp 55 18
imp 50 56
imp 57 18
s 38
+ 59 12
= 60 0
imp 61 18
all 62
imp 63 18
s 22
+ 65 12
* 59 37
s 67
= 66 68
imp 69 18
all 70
imp 71 18
* 12 68
+ 73 22
= 33 74
imp 75 18
all 76
imp 77 18
imp 78 18
imp 72 79
imp 80 18
s 14
+ 82 12
s 59
* 84 37
s 85
= 83 86
imp 87 18
all 88
imp 89 18
* 12 86
+ 91 14
= 33 92
imp 93 18
all 94
imp 95 18
imp 96 18
imp 90 97
imp 98 18
v n9
v n7
+ 101 32
* 102 102
+ 103 101
+ 33 37
* 105 105
+ 106 33
+ 104 107
* 108 108
+ 109 104
= 100 110
v n8
+ 38 22
* 113 113
+ 114 38
+ 14 12
* 116 116
+ 117 14
+ 115 118
* 119 119
+ 120 115
= 112 121
* 38 22
= 123 0
v n20
* 101 125
v n19
* 32 127
+ 126 128
v n22
v n18
* 33 131
v n17
* 37 133
+ 132 134
* 130 135
v n21
* 37 131
* 33 133
+ 138 139
* 137 140
+ 136 141
+ 129 142
+ 143 22
* 32 125
* 101 127
+ 145 146
* 137 135
* 130 140
+ 148 149
+ 147 150
+ 151 38
= 144 152
* 14 12
= 154 0
* 101 131
* 32 133
+ 156 157
* 33 125
* 37 127
+ 159 160
+ 158 161
+ 162 12
* 32 131
* 101 133
+ 164 165
* 37 125
* 33 127
+ 167 168
+ 166 169
+ 170 14
= 163 171
imp 172 18
imp 155 173
imp 174 18
imp 175 18
imp 153 176
imp 177 18
imp 178 18
imp 124 179
imp 180 18
imp 181 18
imp 122 182
imp 183 18
imp 184 18
imp 111 185
imp 186 18
imp 187 18
all 188
imp 189 18
imp 190 18
all 191
imp 192 18
imp 193 18
all 194
imp 195 18
imp 196 18
all 197
imp 198 18
imp 199 18
all 200
imp 201 18
imp 202 18
all 203
imp 204 18
imp 205 18
all 206
imp 207 18
imp 208 18
all 209
imp 210 18
imp 99 211
imp 81 212
imp 64 213
all 214
all 215
all 216
imp 217 18
imp 58 218
imp 219 18
imp 220 18
imp 31 221
imp 222 18
imp 223 18
all 224
imp 225 18
imp 226 18
all 227
imp 228 18
= 1 38
= 0 22
= 0 14
= 0 12
imp 233 18
imp 232 234
imp 235 18
imp 236 18
imp 231 237
imp 238 18
imp 239 18
imp 230 240
imp 241 18
imp 229 242
all 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
s 101
* 254 14
s 255
= 46 256
imp 257 18
all 258
imp 259 18
* 12 256
+ 261 44
= 22 262
imp 263 18
all 264
imp 265 18
imp 266 18
imp 260 267
imp 268 18
v n10
= 60 270
imp 271 18
all 272
imp 273 18
* 101 137
+ 275 145
v n23
+ 168 138
* 277 278
+ 160 132
* 130 280
+ 279 281
+ 276 282
+ 283 22
* 32 137
+ 285 126
* 130 278
* 277 280
+ 287 288
+ 286 289
+ 290 38
= 284 291
+ 146 164
* 33 137
+ 294 167
+ 293 295
+ 296 12
+ 128 156
* 37 137
+ 299 159
+ 298 300
+ 301 14
= 297 302
imp 303 18
imp 155 304
imp 305 18
imp 306 18
imp 292 307
imp 308 18
imp 309 18
imp 124 310
imp 311 18
imp 312 18
imp 122 313
imp 314 18
imp 315 18
imp 111 316
imp 317 18
imp 318 18
all 319
imp 320 18
imp 321 18
all 322
imp 323 18
imp 324 18
all 325
imp 326 18
imp 327 18
all 328
imp 329 18
imp 330 18
all 331
imp 332 18
imp 333 18
all 334
imp 335 18
imp 336 18
all 337
imp 338 18
imp 339 18
all 340
imp 341 18
imp 99 342
imp 81 343
imp 274 344
all 345
all 346
all 347
imp 348 18
imp 269 349
imp 350 18
imp 351 18
imp 31 352
imp 353 18
imp 354 18
all 355
imp 356 18
imp 357 18
all 358
imp 359 18
imp 360 18
all 361
imp 362 18
imp 363 18
all 364
imp 365 18
imp 366 18
all 367
imp 368 18
imp 369 18
all 370
imp 371 18
all 372
all 373
all 374
all 375
all 376
all 377
all 378
+ 270 100
* 380 380
+ 381 270
+ 112 101
* 383 383
+ 384 112
+ 382 385
* 386 386
+ 387 382
s 388
+ 389 12
v n11
s 391
* 392 14
s 393
= 390 394
imp 395 18
all 396
imp 397 18
* 12 394
+ 399 388
= 22 400
imp 401 18
all 402
imp 403 18
imp 404 18
imp 398 405
imp 406 18
v n14
= 60 408
imp 409 18
all 410
imp 411 18
v n25
* 101 413
v n24
* 32 415
+ 414 416
v n27
* 33 277
* 37 130
+ 419 420
* 418 421
v n26
* 37 277
* 33 130
+ 424 425
* 423 426
+ 422 427
+ 417 428
+ 429 22
* 32 413
* 101 415
+ 431 432
* 423 421
* 418 426
+ 434 435
+ 433 436
+ 437 38
= 430 438
* 101 277
* 32 130
+ 440 441
* 33 413
* 37 415
+ 443 444
+ 442 445
+ 446 12
* 32 277
* 101 130
+ 448 449
* 37 413
* 33 415
+ 451 452
+ 450 453
+ 454 14
= 447 455
imp 456 18
imp 155 457
imp 458 18
imp 459 18
imp 439 460
imp 461 18
imp 462 18
imp 124 463
imp 464 18
imp 465 18
imp 122 466
imp 467 18
imp 468 18
imp 111 469
imp 470 18
imp 471 18
all 472
imp 473 18
imp 474 18
all 475
imp 476 18
imp 477 18
all 478
imp 479 18
imp 480 18
all 481
imp 482 18
imp 483 18
all 484
imp 485 18
imp 486 18
all 487
imp 488 18
imp 489 18
all 490
imp 491 18
imp 492 18
all 493
imp 494 18
imp 99 495
imp 81 496
imp 412 497
all 498
all 499
all 500
imp 501 18
imp 407 502
imp 503 18
imp 504 18
imp 31 505
imp 506 18
imp 507 18
all 508
imp 509 18
imp 510 18
all 511
imp 512 18
= 46 394
imp 514 18
all 515
imp 516 18
+ 399 44
= 22 518
imp 519 18
all 520
imp 521 18
imp 522 18
imp 517 523
imp 524 18
imp 525 502
imp 526 18
imp 527 18
imp 31 528
imp 529 18
imp 530 18
all 531
imp 532 18
imp 533 18
all 534
imp 535 18
= 101 38
= 32 22
= 33 14
= 37 12
imp 540 18
imp 539 541
imp 542 18
imp 543 18
imp 538 544
imp 545 18
imp 546 18
imp 537 547
imp 548 18
imp 536 549
imp 513 550
all 551
all 552
all 553
all 554
all 555
all 556
all 557
all 558
all 559
all 560
all 561
all 562
all 563
all 564
all 565
s 392
* 567 14
s 568
= 46 569
imp 570 18
all 571
imp 572 18
* 12 569
+ 574 44
= 22 575
imp 576 18
all 577
imp 578 18
imp 579 18
imp 573 580
imp 581 18
s 408
= 60 583
imp 584 18
all 585
imp 586 18
imp 587 497
all 588
all 589
all 590
imp 591 18
imp 582 592
imp 593 18
imp 594 18
imp 31 595
imp 596 18
imp 597 18
all 598
imp 599 18
imp 600 18
all 601
imp 602 18
v n12
* 101 604
* 32 391
+ 605 606
* 33 270
* 37 100
+ 608 609
* 408 610
v n13
* 37 270
* 33 100
+ 613 614
* 612 615
+ 611 616
+ 607 617
+ 618 22
* 32 604
* 101 391
+ 620 621
* 612 610
* 408 615
+ 623 624
+ 622 625
+ 626 38
= 619 627
* 101 270
* 32 100
+ 629 630
* 33 604
* 37 391
+ 632 633
+ 631 634
+ 635 12
* 32 270
* 101 100
+ 637 638
* 37 604
* 33 391
+ 640 641
+ 639 642
+ 643 14
= 636 644
imp 645 18
imp 155 646
imp 647 18
imp 648 18
imp 628 649
imp 650 18
imp 651 18
imp 124 652
imp 653 18
imp 603 654
imp 513 655
all 656
all 657
all 658
all 659
all 660
all 661
all 662
all 663
all 664
all 665
all 666
all 667
all 668
all 669
all 670
* 33 37
= 672 0
* 38 38
* 22 22
+ 674 675
* 14 14
* 12 12
+ 677 678
* 37 679
* 12 14
+ 681 154
* 33 682
+ 680 683
+ 676 684
+ 685 0
* 22 38
+ 687 123
* 33 679
* 37 682
+ 689 690
+ 688 691
+ 692 1
= 686 693
* 100 679
* 270 682
+ 695 696
+ 676 697
+ 698 0
* 270 679
* 100 682
+ 700 701
+ 688 702
+ 703 1
= 699 704
imp 705 18
imp 155 706
imp 707 18
imp 708 18
imp 124 709
imp 710 18
imp 360 711
all 712
all 713
all 714
all 715
all 716
imp 694 717
imp 155 718
imp 124 719
imp 673 720
all 721
all 722
all 723
all 724
all 725
all 726
= 60 37
imp 728 18
all 729
imp 730 18
imp 360 731
all 732
all 733
all 734
all 735
all 736
imp 731 737
imp 694 738
imp 155 739
imp 124 740
imp 673 741
all 742
all 743
all 744
all 745
all 746
all 747
= 83 22
imp 749 18
all 750
imp 751 18
s 254
* 753 14
s 754
= 46 755
imp 756 18
all 757
imp 758 18
* 12 755
+ 760 44
= 22 761
imp 762 18
all 763
imp 764 18
imp 765 18
imp 759 766
imp 767 18
s 270
= 60 769
imp 770 18
all 771
imp 772 18
imp 773 344
all 774
all 775
all 776
imp 777 18
imp 768 778
imp 779 18
imp 780 18
imp 31 781
imp 782 18
imp 783 18
all 784
imp 785 18
imp 786 18
all 787
imp 788 18
imp 789 752
all 790
all 791
all 792
all 793
all 794
imp 752 795
imp 731 796
imp 694 797
imp 155 798
imp 124 799
imp 673 800
all 801
all 802
all 803
all 804
all 805
all 806
imp 807 18
imp 748 808
imp 809 18
imp 810 18
imp 727 811
imp 812 18
imp 813 18
imp 671 814
imp 815 18
imp 816 18
imp 566 817
imp 818 18
imp 819 18
imp 379 820
imp 821 18
imp 822 18
imp 253 823
imp 824 18
v n16
* 133 826
= 827 0
v n15
* 829 408
= 830 0
* 612 604
= 832 0
* 829 829
* 408 408
+ 834 835
* 612 612
* 604 604
+ 837 838
* 826 839
* 604 612
+ 841 832
* 133 842
+ 840 843
+ 836 844
+ 845 0
* 408 829
+ 847 830
* 133 839
* 826 842
+ 849 850
+ 848 851
+ 852 1
= 846 853
+ 1 829
s 855
+ 856 12
= 857 826
imp 858 18
all 859
imp 860 18
s 612
+ 862 12
= 863 408
imp 864 18
all 865
imp 866 18
* 125 679
* 137 682
+ 868 869
+ 676 870
+ 871 0
* 137 679
* 125 682
+ 873 874
+ 688 875
+ 876 1
= 872 877
+ 1 38
s 879
+ 880 12
= 881 37
imp 882 18
all 883
imp 884 18
+ 125 127
+ 886 12
= 887 39
imp 888 18
all 889
imp 890 18
imp 885 891
imp 878 892
imp 155 893
imp 124 894
all 895
all 896
all 897
all 898
imp 899 18
imp 867 900
imp 901 18
imp 902 18
imp 861 903
imp 904 18
* 391 270
= 906 0
* 100 112
= 908 0
= 270 0
* 583 14
s 911
= 390 912
imp 913 18
all 914
imp 915 18
* 12 912
+ 917 388
= 22 918
imp 919 18
all 920
imp 921 18
imp 922 18
imp 916 923
imp 924 18
= 60 133
imp 926 18
all 927
imp 928 18
v n28
* 101 930
* 32 418
+ 931 932
v n30
* 33 423
+ 935 451
* 934 936
v n29
* 37 423
+ 939 443
* 938 940
+ 937 941
+ 933 942
+ 943 22
* 32 930
* 101 418
+ 945 946
* 938 936
* 934 940
+ 948 949
+ 947 950
+ 951 38
= 944 952
* 101 423
+ 954 431
* 33 930
* 37 418
+ 956 957
+ 955 958
+ 959 12
* 32 423
+ 961 414
* 37 930
* 33 418
+ 963 964
+ 962 965
+ 966 14
= 960 967
imp 968 18
imp 155 969
imp 970 18
imp 971 18
imp 953 972
imp 973 18
imp 974 18
imp 124 975
imp 976 18
imp 977 18
imp 122 978
imp 979 18
imp 980 18
imp 111 981
imp 982 18
imp 983 18
all 984
imp 985 18
imp 986 18
all 987
imp 988 18
imp 989 18
all 990
imp 991 18
imp 992 18
all 993
imp 994 18
imp 995 18
all 996
imp 997 18
imp 998 18
all 999
imp 1000 18
imp 1001 18
all 1002
imp 1003 18
imp 1004 18
all 1005
imp 1006 18
imp 99 1007
imp 81 1008
imp 929 1009
all 1010
all 1011
all 1012
imp 1013 18
imp 925 1014
imp 1015 18
imp 1016 18
imp 31 1017
imp 1018 18
imp 1019 18
all 1020
imp 1021 18
imp 1022 18
all 1023
imp 1024 18
imp 910 1025
= 391 0
+ 1 12
= 1028 391
imp 1029 18
all 1030
imp 1031 18
s 133
* 1033 14
s 1034
= 46 1035
imp 1036 18
all 1037
imp 1038 18
* 12 1035
+ 1040 44
= 22 1041
imp 1042 18
all 1043
imp 1044 18
imp 1045 18
imp 1039 1046
imp 1047 18
= 60 125
imp 1049 18
all 1050
imp 1051 18
v n32
* 101 1053
v n31
* 32 1055
+ 1054 1056
v n34
* 33 934
* 37 938
+ 1059 1060
* 1058 1061
v n33
* 37 934
* 33 938
+ 1064 1065
* 1063 1066
+ 1062 1067
+ 1057 1068
+ 1069 22
* 32 1053
* 101 1055
+ 1071 1072
* 1063 1061
* 1058 1066
+ 1074 1075
+ 1073 1076
+ 1077 38
= 1070 1078
* 101 934
* 32 938
+ 1080 1081
* 33 1053
* 37 1055
+ 1083 1084
+ 1082 1085
+ 1086 12
* 32 934
* 101 938
+ 1088 1089
* 37 1053
* 33 1055
+ 1091 1092
+ 1090 1093
+ 1094 14
= 1087 1095
imp 1096 18
imp 155 1097
imp 1098 18
imp 1099 18
imp 1079 1100
imp 1101 18
imp 1102 18
imp 124 1103
imp 1104 18
imp 1105 18
imp 122 1106
imp 1107 18
imp 1108 18
imp 111 1109
imp 1110 18
imp 1111 18
all 1112
imp 1113 18
imp 1114 18
all 1115
imp 1116 18
imp 1117 18
all 1118
imp 1119 18
imp 1120 18
all 1121
imp 1122 18
imp 1123 18
all 1124
imp 1125 18
imp 1126 18
all 1127
imp 1128 18
imp 1129 18
all 1130
imp 1131 18
imp 1132 18
all 1133
imp 1134 18
imp 99 1135
imp 81 1136
imp 1052 1137
all 1138
all 1139
all 1140
imp 1141 18
imp 1048 1142
imp 1143 18
imp 1144 18
imp 31 1145
imp 1146 18
imp 1147 18
all 1148
imp 1149 18
imp 1150 18
all 1151
imp 1152 18
= 391 38
= 270 22
= 100 12
= 112 14
imp 1157 18
imp 1156 1158
imp 1159 18
imp 1160 18
imp 1155 1161
imp 1162 18
imp 1163 18
imp 1154 1164
imp 1165 18
imp 1153 1166
all 1167
all 1168
all 1169
all 1170
imp 1032 1171
imp 1027 1172
imp 1173 18
imp 1026 1174
imp 1175 18
= 112 0
s 604
* 1178 14
s 1179
= 46 1180
imp 1181 18
all 1182
imp 1183 18
* 12 1180
+ 1185 44
= 22 1186
imp 1187 18
all 1188
imp 1189 18
imp 1190 18
imp 1184 1191
imp 1192 18
= 60 829
imp 1194 18
all 1195
imp 1196 18
imp 1197 1009
all 1198
all 1199
all 1200
imp 1201 18
imp 1193 1202
imp 1203 18
imp 1204 18
imp 31 1205
imp 1206 18
imp 1207 18
all 1208
imp 1209 18
imp 1210 18
all 1211
imp 1212 18
imp 1177 1213
= 100 0
= 1028 100
imp 1216 18
all 1217
imp 1218 18
s 829
* 1220 14
s 1221
= 46 1222
imp 1223 18
all 1224
imp 1225 18
* 12 1222
+ 1227 44
= 22 1228
imp 1229 18
all 1230
imp 1231 18
imp 1232 18
imp 1226 1233
imp 1234 18
= 60 131
imp 1236 18
all 1237
imp 1238 18
imp 1239 1137
all 1240
all 1241
all 1242
imp 1243 18
imp 1235 1244
imp 1245 18
imp 1246 18
imp 31 1247
imp 1248 18
imp 1249 18
all 1250
imp 1251 18
imp 1252 18
all 1253
imp 1254 18
= 33 12
= 37 14
imp 1257 18
imp 1256 1258
imp 1259 18
imp 1260 18
imp 538 1261
imp 1262 18
imp 1263 18
imp 537 1264
imp 1265 18
imp 1255 1266
all 1267
all 1268
all 1269
all 1270
imp 1219 1271
imp 1215 1272
imp 1273 18
imp 1214 1274
imp 1275 18
+ 604 100
s 1277
+ 1278 12
+ 391 270
= 1279 1280
imp 1281 18
all 1282
imp 1283 18
+ 32 14
s 1285
+ 1286 12
+ 33 22
= 1287 1288
imp 1289 18
all 1290
imp 1291 18
imp 1284 1292
imp 1276 1293
imp 1176 1294
imp 909 1295
imp 907 1296
imp 905 1297
imp 854 1298
imp 833 1299
imp 831 1300
imp 828 1301
all 1302
all 1303
all 1304
all 1305
all 1306
all 1307
all 1308
all 1309
all 1310
all 1311
all 1312
all 1313
all 1314
all 1315
all 1316
all 1317
all 1318
all 1319
imp 1292 1284
imp 1293 18
imp 1321 1322
imp 1323 18
imp 1276 1324
imp 1176 1325
imp 909 1326
imp 907 1327
imp 905 1328
imp 854 1329
imp 833 1330
imp 831 1331
imp 828 1332
all 1333
all 1334
all 1335
all 1336
all 1337
all 1338
all 1339
all 1340
all 1341
all 1342
all 1343
all 1344
all 1345
all 1346
all 1347
all 1348
all 1349
all 1350
* 101 32
= 1352 0
* 100 100
* 112 112
+ 1354 1355
* 101 101
* 32 32
+ 1357 1358
* 270 1359
* 32 101
+ 1361 1352
* 391 1362
+ 1360 1363
+ 1356 1364
+ 1365 0
* 112 100
+ 1367 908
* 391 1359
* 270 1362
+ 1369 1370
+ 1368 1371
+ 1372 1
= 1366 1373
+ 1 100
s 1375
+ 1376 12
= 1377 270
imp 1378 18
all 1379
imp 1380 18
+ 254 12
= 1382 112
imp 1383 18
all 1384
imp 1385 18
* 408 679
* 829 682
+ 1387 1388
+ 676 1389
+ 1390 0
* 829 679
* 408 682
+ 1392 1393
+ 688 1394
+ 1395 1
= 1391 1396
+ 408 612
+ 1398 12
= 1399 39
imp 1400 18
all 1401
imp 1402 18
imp 885 1403
imp 1397 1404
imp 155 1405
imp 124 1406
all 1407
all 1408
all 1409
all 1410
imp 1411 18
imp 1386 1412
imp 1413 18
imp 1414 18
imp 1381 1415
imp 1416 18
= 37 0
s 112
* 1419 14
s 1420
= 46 1421
imp 1422 18
all 1423
imp 1424 18
* 12 1421
+ 1426 44
= 22 1427
imp 1428 18
all 1429
imp 1430 18
imp 1431 18
imp 1425 1432
imp 1433 18
= 60 391
imp 1435 18
all 1436
imp 1437 18
+ 449 285
* 415 161
* 277 169
+ 1440 1441
+ 1439 1442
+ 1443 22
+ 441 275
* 277 161
* 415 169
+ 1446 1447
+ 1445 1448
+ 1449 38
= 1444 1450
+ 425 299
+ 129 1452
+ 1453 12
+ 420 294
+ 147 1455
+ 1456 14
= 1454 1457
imp 1458 18
imp 155 1459
imp 1460 18
imp 1461 18
imp 1451 1462
imp 1463 18
imp 1464 18
imp 124 1465
imp 1466 18
imp 1467 18
imp 122 1468
imp 1469 18
imp 1470 18
imp 111 1471
imp 1472 18
imp 1473 18
all 1474
imp 1475 18
imp 1476 18
all 1477
imp 1478 18
imp 1479 18
all 1480
imp 1481 18
imp 1482 18
all 1483
imp 1484 18
imp 1485 18
all 1486
imp 1487 18
imp 1488 18
all 1489
imp 1490 18
imp 1491 18
all 1492
imp 1493 18
imp 1494 18
all 1495
imp 1496 18
imp 99 1497
imp 81 1498
imp 1438 1499
all 1500
all 1501
all 1502
imp 1503 18
imp 1434 1504
imp 1505 18
imp 1506 18
imp 31 1507
imp 1508 18
imp 1509 18
all 1510
imp 1511 18
imp 1512 18
all 1513
imp 1514 18
imp 1418 1515
= 33 0
= 1028 33
imp 1518 18
all 1519
imp 1520 18
+ 452 424
* 930 1522
+ 444 419
* 418 1524
+ 1523 1525
+ 955 1526
+ 1527 22
* 418 1522
* 930 1524
+ 1529 1530
+ 962 1531
+ 1532 38
= 1528 1533
+ 432 448
+ 1535 936
+ 1536 12
+ 416 440
+ 1538 940
+ 1539 14
= 1537 1540
imp 1541 18
imp 155 1542
imp 1543 18
imp 1544 18
imp 1534 1545
imp 1546 18
imp 1547 18
imp 124 1548
imp 1549 18
imp 1550 18
imp 122 1551
imp 1552 18
imp 1553 18
imp 111 1554
imp 1555 18
imp 1556 18
all 1557
imp 1558 18
imp 1559 18
all 1560
imp 1561 18
imp 1562 18
all 1563
imp 1564 18
imp 1565 18
all 1566
imp 1567 18
imp 1568 18
all 1569
imp 1570 18
imp 1571 18
all 1572
imp 1573 18
imp 1574 18
all 1575
imp 1576 18
imp 1577 18
all 1578
imp 1579 18
imp 99 1580
imp 81 1581
imp 412 1582
all 1583
all 1584
all 1585
imp 1586 18
imp 525 1587
imp 1588 18
imp 1589 18
imp 31 1590
imp 1591 18
imp 1592 18
all 1593
imp 1594 18
imp 1595 18
all 1596
imp 1597 18
imp 1598 1266
all 1599
all 1600
all 1601
all 1602
imp 1521 1603
imp 1517 1604
imp 1605 18
imp 1516 1606
imp 1607 18
= 38 1
= 22 0
= 14 0
= 12 0
imp 1612 18
imp 1611 1613
imp 1614 18
imp 1615 18
imp 1610 1616
imp 1617 18
imp 1618 18
imp 1609 1619
imp 1620 18
+ 33 0
+ 37 0
= 1622 1623
imp 1621 1624
imp 1624 1621
imp 1626 18
imp 1625 1627
imp 1628 18
imp 1608 1629
imp 673 1630
imp 1417 1631
imp 1374 1632
imp 1353 1633
imp 909 1634
imp 907 1635
all 1636
all 1637
all 1638
all 1639
all 1640
all 1641
all 1642
all 1643
all 1644
all 1645
all 1646
all 1647
= 101 22
= 32 38
imp 1650 1261
imp 1651 18
imp 1652 18
imp 1649 1653
imp 1654 18
imp 1655 18
imp 1276 1656
imp 1176 1657
imp 909 1658
imp 907 1659
imp 905 1660
imp 854 1661
imp 833 1662
imp 831 1663
imp 828 1664
all 1665
all 1666
all 1667
all 1668
all 1669
all 1670
all 1671
all 1672
all 1673
all 1674
all 1675
all 1676
all 1677
all 1678
all 1679
all 1680
all 1681
all 1682
imp 1683 18
imp 1648 1684
imp 1685 18
imp 1686 18
imp 1351 1687
imp 1688 18
imp 1689 18
imp 1320 1690
imp 1691 18
imp 1692 18
imp 825 1693
imp 1694 18"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFundMonotonicCompleteLinked.target = (.imp Peanlib.PellPowerFormal.fullTarget (.imp Peanlib.PellFundMonotonicSignedFormal.fullTarget (.imp Peanlib.PellFundMonotonicIffFormal.fullTarget (.imp Peanlib.PellFundMonotonicOneFormal.fullTarget (.imp Peanlib.PellFundMonotonicNotNegFormal.fullTarget fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellPowerFormal.fullTarget (.imp Peanlib.PellFundMonotonicSignedFormal.fullTarget (.imp Peanlib.PellFundMonotonicIffFormal.fullTarget (.imp Peanlib.PellFundMonotonicOneFormal.fullTarget (.imp Peanlib.PellFundMonotonicNotNegFormal.fullTarget fullTarget))))) := terminalExact ▸ PellFundMonotonicCompleteLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellPowerFormal.fullTarget)
    Peanlib.PellPowerFormal.fullPA.2.1 h0 Peanlib.PellPowerFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellFundMonotonicSignedFormal.fullTarget)
    Peanlib.PellFundMonotonicSignedFormal.fullPA.2.1 h1 Peanlib.PellFundMonotonicSignedFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.PellFundMonotonicIffFormal.fullTarget)
    Peanlib.PellFundMonotonicIffFormal.fullPA.2.1 h2 Peanlib.PellFundMonotonicIffFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.PellFundMonotonicOneFormal.fullTarget)
    Peanlib.PellFundMonotonicOneFormal.fullPA.2.1 h3 Peanlib.PellFundMonotonicOneFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := Peanlib.PellFundMonotonicNotNegFormal.fullTarget)
    Peanlib.PellFundMonotonicNotNegFormal.fullPA.2.1 h4 Peanlib.PellFundMonotonicNotNegFormal.fullDerivation
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFundMonotonicCompleteFormal
#print axioms Peanlib.PellFundMonotonicCompleteFormal.fullTargetExact
#print axioms Peanlib.PellFundMonotonicCompleteFormal.fullDerivation
#print axioms Peanlib.PellFundMonotonicCompleteFormal.fullPA
#print axioms Peanlib.PellFundMonotonicCompleteFormal.exportedNegative
