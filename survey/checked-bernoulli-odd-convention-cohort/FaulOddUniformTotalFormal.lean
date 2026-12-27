import Replay
import FaulOddUniformTotalLinked
import FaulSignedUniformTotalFormal
import FaulOddStrongFormal
import FaulUniformConvProjectLinked
namespace Peanlib.FaulOddUniformTotalFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulOddUniformTotalLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n13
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
v n19
s 221
* 222 30
s 223
= 220 224
imp 225 6
all 226
imp 227 6
* 2 224
+ 229 13
= 10 230
imp 231 6
all 232
imp 233 6
imp 234 6
imp 228 235
imp 236 6
imp 237 6
imp 218 238
imp 239 6
imp 240 6
imp 70 241
imp 242 6
imp 243 6
all 244
imp 245 6
imp 246 6
all 247
imp 248 6
s 4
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
imp 249 480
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
= 12 326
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
s 20
+ 665 2
= 666 224
imp 667 6
all 668
imp 669 6
+ 229 20
= 10 671
imp 672 6
all 673
imp 674 6
imp 675 6
imp 670 676
imp 677 6
imp 678 6
imp 218 679
imp 680 6
imp 681 6
imp 70 682
imp 683 6
imp 684 6
all 685
imp 686 6
imp 687 6
all 688
imp 689 6
= 12 259
imp 691 6
all 692
imp 693 6
imp 694 111
all 695
all 696
s 177
s 698
* 699 30
s 700
= 220 701
imp 702 6
all 703
imp 704 6
* 2 701
+ 706 13
= 10 707
imp 708 6
all 709
imp 710 6
imp 711 6
imp 705 712
imp 713 6
imp 714 6
imp 697 715
imp 716 6
imp 717 6
imp 70 718
imp 719 6
imp 720 6
all 721
imp 722 6
imp 723 6
all 724
imp 725 6
= 0 51
imp 727 288
= 147 33
imp 729 6
all 730
imp 731 6
= 32 40
imp 733 6
all 734
imp 735 6
* 33 0
+ 737 2
= 738 40
imp 739 6
imp 736 740
imp 741 6
imp 742 6
all 743
imp 744 6
imp 732 745
imp 746 6
imp 728 747
imp 748 6
= 666 20
imp 750 6
all 751
imp 752 6
imp 753 289
+ 20 2
= 755 20
imp 756 6
all 757
imp 758 6
+ 71 0
= 760 71
= 12 377
imp 762 6
all 763
imp 764 6
imp 765 111
all 766
all 767
* 250 30
s 769
= 116 770
imp 771 6
all 772
imp 773 6
* 2 770
+ 775 40
= 10 776
imp 777 6
all 778
imp 779 6
imp 780 6
imp 774 781
imp 782 6
imp 783 6
imp 768 784
imp 785 6
imp 786 6
imp 70 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
= 161 770
imp 796 6
all 797
imp 798 6
+ 775 33
= 10 800
imp 801 6
all 802
imp 803 6
imp 804 6
imp 799 805
imp 806 6
imp 807 6
imp 768 808
imp 809 6
imp 810 6
imp 70 811
imp 812 6
imp 813 6
all 814
imp 815 6
imp 816 6
all 817
imp 818 6
* 50 40
= 820 10
imp 821 6
imp 439 822
imp 823 6
imp 824 6
imp 819 825
imp 826 6
imp 827 6
imp 795 828
imp 829 6
imp 830 6
imp 761 831
imp 832 6
imp 833 6
all 834
imp 835 6
imp 836 6
all 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
imp 759 845
imp 846 6
imp 754 847
imp 848 6
* 665 71
s 850
= 32 851
imp 852 6
all 853
imp 854 6
* 2 851
+ 856 30
= 258 857
imp 858 6
all 859
imp 860 6
imp 861 6
imp 855 862
imp 863 6
* 10 30
* 865 2
= 40 866
imp 867 6
imp 864 868
imp 869 6
imp 870 6
imp 849 871
imp 872 6
imp 873 6
imp 749 874
imp 875 6
imp 876 6
imp 726 877
imp 878 6
imp 879 6
imp 690 880
imp 881 6
imp 882 6
all 883
imp 884 6
imp 885 6
all 886
imp 887 6
imp 888 6
all 889
imp 890 6
imp 891 6
all 892
imp 893 6
imp 894 6
all 895
imp 896 6
imp 664 897
imp 649 898
all 899
all 900
* 11 20
s 902
= 32 903
imp 904 6
all 905
imp 906 6
* 2 903
+ 908 30
= 117 909
imp 910 6
all 911
imp 912 6
imp 913 6
imp 907 914
imp 915 6
* 665 117
s 917
= 32 918
imp 919 6
all 920
imp 921 6
* 2 918
+ 923 30
= 177 924
imp 925 6
all 926
imp 927 6
imp 928 6
imp 922 929
imp 930 6
imp 931 868
imp 932 6
imp 933 6
imp 849 934
imp 935 6
imp 936 6
imp 749 937
imp 938 6
imp 939 6
imp 726 940
imp 941 6
imp 942 6
imp 690 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 951 6
all 952
imp 953 6
imp 954 6
all 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 916 960
imp 649 961
all 962
all 963
= 12 566
imp 965 6
all 966
imp 967 6
imp 968 111
all 969
all 970
+ 259 2
s 326
* 973 30
s 974
= 972 975
imp 976 6
all 977
imp 978 6
* 2 975
+ 980 258
= 10 981
imp 982 6
all 983
imp 984 6
imp 985 6
imp 979 986
imp 987 6
imp 988 6
imp 971 989
imp 990 6
imp 991 6
imp 70 992
imp 993 6
imp 994 6
all 995
imp 996 6
imp 997 6
all 998
imp 999 6
+ 0 2
= 1001 4
imp 1002 6
all 1003
imp 1004 6
* 115 30
s 1006
= 161 1007
imp 1008 6
all 1009
imp 1010 6
* 2 1007
+ 1012 33
= 10 1013
imp 1014 6
all 1015
imp 1016 6
imp 1017 6
imp 1011 1018
imp 1019 6
= 32 13
imp 1021 6
all 1022
imp 1023 6
* 115 201
s 1025
= 12 1026
imp 1027 6
all 1028
imp 1029 6
v n18
* 2 1026
+ 1032 10
= 1031 1033
imp 1034 6
all 1035
imp 1036 6
imp 1037 6
imp 1030 1038
imp 1039 6
+ 72 2
= 1041 40
imp 1042 6
all 1043
imp 1044 6
imp 1045 319
+ 40 2
= 1047 71
imp 1048 6
all 1049
imp 1050 6
+ 117 0
= 1052 4
= 12 1031
imp 1054 6
all 1055
imp 1056 6
imp 1057 111
all 1058
all 1059
s 194
* 1061 30
s 1062
= 116 1063
imp 1064 6
all 1065
imp 1066 6
* 2 1063
+ 1068 40
= 10 1069
imp 1070 6
all 1071
imp 1072 6
imp 1073 6
imp 1067 1074
imp 1075 6
imp 1076 6
imp 1060 1077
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
= 12 4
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
imp 1053 1128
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
imp 1051 1142
imp 1143 6
imp 1046 1144
imp 1145 6
= 10 50
imp 1147 6
imp 1146 1148
imp 1149 6
imp 1150 6
imp 1040 1151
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
imp 1024 1170
all 1171
imp 1172 6
imp 1020 1173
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
= 3 1007
imp 1185 6
all 1186
imp 1187 6
+ 1012 0
= 10 1189
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
imp 1188 1194
imp 1195 6
* 115 377
s 1197
= 12 1198
imp 1199 6
all 1200
imp 1201 6
* 2 1198
+ 1203 10
= 194 1204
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
imp 1024 1230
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
* 10 258
+ 2 1245
= 30 1246
imp 1244 1247
imp 1184 1248
imp 1005 1249
all 1250
all 1251
all 1252
imp 1253 6
imp 1000 1254
imp 1255 6
imp 1256 6
imp 964 1257
imp 1258 6
imp 1259 6
imp 901 1260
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
= 3 177
imp 1278 6
all 1279
imp 1280 6
= 55 0
imp 1282 6
all 1283
imp 1284 6
+ 2 2
= 0 1286
imp 1287 6
all 1288
imp 1289 6
imp 1290 6
= 30 2
imp 49 1292
imp 29 1293
imp 1291 1294
imp 1285 1295
imp 1281 1296
all 1297
all 1298
all 1299
imp 1300 6
imp 1277 1301
imp 1302 6
imp 1303 6
all 1304
imp 1305 6
imp 1306 6
all 1307
imp 1308 6
imp 1309 6
all 1310
imp 1311 6
imp 1312 6
all 1313
imp 1314 6
imp 1315 6
all 1316
imp 1317 6
all 1318"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulOddUniformTotalLinked.target = (.imp Peanlib.FaulSignedUniformTotalFormal.fullTarget (.imp Peanlib.FaulOddStrongFormal.fullTarget (.imp FaulUniformConvProjectLinked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulSignedUniformTotalFormal.fullTarget (.imp Peanlib.FaulOddStrongFormal.fullTarget (.imp FaulUniformConvProjectLinked.target fullTarget))) := terminalExact ▸ FaulOddUniformTotalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulSignedUniformTotalFormal.fullTarget)
    Peanlib.FaulSignedUniformTotalFormal.fullPA.2.1 h0 Peanlib.FaulSignedUniformTotalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulOddStrongFormal.fullTarget)
    Peanlib.FaulOddStrongFormal.fullPA.2.1 h1 Peanlib.FaulOddStrongFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := FaulUniformConvProjectLinked.target)
    FaulUniformConvProjectLinked.paProof.2.1 h2 FaulUniformConvProjectLinked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulOddUniformTotalFormal
#print axioms Peanlib.FaulOddUniformTotalFormal.fullTargetExact
#print axioms Peanlib.FaulOddUniformTotalFormal.fullDerivation
#print axioms Peanlib.FaulOddUniformTotalFormal.fullPA
#print axioms Peanlib.FaulOddUniformTotalFormal.exportedNegative
