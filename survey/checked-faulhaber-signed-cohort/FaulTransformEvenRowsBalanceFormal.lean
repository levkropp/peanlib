import Replay
import FaulTransformEvenRowsBalanceLinked
import FaulTransformEvenRowsBalanceFoldLinked
import FaulTransformEvenRowBalanceLinked
namespace Peanlib.FaulTransformEvenRowsBalanceFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulTransformEvenRowsBalanceLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n0
+ 0 1
v n10
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 5
all 16
imp 17 5
v n2
* 1 14
+ 20 9
= 19 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 18 26
imp 27 5
v n4
s 29
+ 30 1
v n5
s 32
* 33 12
s 34
= 31 35
imp 36 5
all 37
imp 38 5
* 1 35
+ 40 29
= 19 41
imp 42 5
all 43
imp 44 5
imp 45 5
imp 39 46
imp 47 5
s 12
+ 49 1
v n6
= 50 51
imp 52 5
all 53
imp 54 5
s 19
+ 56 1
s 0
* 58 29
s 59
= 57 60
imp 61 5
all 62
imp 63 5
* 1 60
+ 65 19
= 32 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 64 71
imp 72 5
v n20
* 33 74
s 75
= 57 76
imp 77 5
all 78
imp 79 5
v n21
* 1 76
+ 82 19
= 81 83
imp 84 5
all 85
imp 86 5
imp 87 5
imp 80 88
imp 89 5
s 3
+ 91 1
= 92 32
imp 93 5
all 94
imp 95 5
= 1 9
imp 96 97
+ 32 1
= 99 3
imp 100 5
all 101
imp 102 5
v n8
+ 104 0
v n13
= 105 106
s 10
+ 108 1
= 109 14
imp 110 5
all 111
imp 112 5
+ 20 10
= 19 114
imp 115 5
all 116
imp 117 5
imp 118 5
imp 113 119
imp 120 5
v n18
= 57 122
imp 123 5
all 124
imp 125 5
* 56 0
s 127
= 50 128
imp 129 5
all 130
imp 131 5
* 1 128
+ 133 12
= 29 134
imp 135 5
all 136
imp 137 5
imp 138 5
imp 132 139
imp 140 5
* 56 12
s 142
+ 143 1
s 56
* 145 0
s 146
= 144 147
imp 148 5
all 149
imp 150 5
* 1 147
+ 152 142
= 29 153
imp 154 5
all 155
imp 156 5
imp 157 5
imp 151 158
imp 159 5
imp 141 160
imp 126 161
all 162
all 163
+ 33 1
v n16
s 166
* 167 12
s 168
= 165 169
imp 170 5
all 171
imp 172 5
* 1 169
+ 174 32
= 19 175
imp 176 5
all 177
imp 178 5
imp 179 5
imp 173 180
imp 181 5
imp 182 5
imp 164 183
imp 184 5
imp 185 5
imp 121 186
imp 187 5
imp 188 5
all 189
imp 190 5
imp 191 5
all 192
imp 193 5
= 57 106
imp 195 5
all 196
imp 197 5
imp 198 161
all 199
all 200
v n11
s 202
* 203 12
s 204
= 31 205
imp 206 5
all 207
imp 208 5
* 1 205
+ 210 29
= 19 211
imp 212 5
all 213
imp 214 5
imp 215 5
imp 209 216
imp 217 5
imp 218 5
imp 201 219
imp 220 5
imp 221 5
imp 121 222
imp 223 5
imp 224 5
all 225
imp 226 5
imp 227 5
all 228
imp 229 5
= 57 104
imp 231 5
all 232
imp 233 5
imp 234 161
all 235
all 236
+ 58 1
s 51
* 239 12
s 240
= 238 241
imp 242 5
all 243
imp 244 5
* 1 241
+ 246 0
= 19 247
imp 248 5
all 249
imp 250 5
imp 251 5
imp 245 252
imp 253 5
imp 254 5
imp 237 255
imp 256 5
imp 257 5
imp 121 258
imp 259 5
imp 260 5
all 261
imp 262 5
imp 263 5
all 264
imp 265 5
* 12 1
* 267 29
= 268 19
imp 269 5
imp 266 270
imp 271 5
imp 272 5
imp 230 273
imp 274 5
imp 275 5
imp 194 276
imp 277 5
imp 278 5
imp 107 279
imp 280 5
imp 281 5
all 282
imp 283 5
imp 284 5
all 285
imp 286 5
imp 287 5
all 288
imp 289 5
imp 290 5
all 291
imp 292 5
imp 103 293
imp 294 5
imp 98 295
imp 296 5
= 19 267
imp 298 5
imp 297 299
imp 300 5
imp 301 5
imp 90 302
imp 303 5
imp 304 5
all 305
imp 306 5
imp 307 5
all 308
imp 309 5
+ 19 12
s 311
+ 312 1
s 58
* 314 29
s 315
= 313 316
imp 317 5
all 318
imp 319 5
* 1 316
+ 321 311
= 32 322
imp 323 5
all 324
imp 325 5
imp 326 5
imp 320 327
imp 328 5
imp 329 5
imp 310 330
imp 331 5
imp 332 5
imp 73 333
imp 334 5
imp 335 5
all 336
imp 337 5
imp 338 5
all 339
imp 340 5
imp 55 341
all 342
imp 343 5
imp 48 344
imp 345 5
imp 346 5
imp 28 347
imp 348 5
imp 349 5
all 350
imp 351 5
imp 352 5
all 353
imp 354 5
= 238 35
imp 356 5
all 357
imp 358 5
+ 40 0
= 19 360
imp 361 5
all 362
imp 363 5
imp 364 5
imp 359 365
imp 366 5
* 33 122
s 368
= 57 369
imp 370 5
all 371
imp 372 5
v n19
* 1 369
+ 375 19
= 374 376
imp 377 5
all 378
imp 379 5
imp 380 5
imp 373 381
imp 382 5
imp 383 302
imp 384 5
imp 385 5
all 386
imp 387 5
imp 388 5
all 389
imp 390 5
imp 391 330
imp 392 5
imp 393 5
imp 73 394
imp 395 5
imp 396 5
all 397
imp 398 5
imp 399 5
all 400
imp 401 5
imp 55 402
all 403
imp 404 5
imp 367 405
imp 406 5
imp 407 5
imp 28 408
imp 409 5
imp 410 5
all 411
imp 412 5
imp 413 5
all 414
imp 415 5
* 19 104
+ 1 417
= 12 418
imp 416 419
imp 355 420
imp 8 421
all 422
all 423
all 424
v n7
s 426
+ 427 1
v n9
s 429
* 430 12
s 431
= 428 432
imp 433 5
all 434
imp 435 5
* 1 432
+ 437 426
= 19 438
imp 439 5
all 440
imp 441 5
imp 442 5
imp 436 443
imp 444 5
= 50 3
imp 446 5
all 447
imp 448 5
v n14
s 450
* 451 12
s 452
= 238 453
imp 454 5
all 455
imp 456 5
* 1 453
+ 458 0
= 19 459
imp 460 5
all 461
imp 462 5
imp 463 5
imp 457 464
imp 465 5
v n15
= 50 467
imp 468 5
all 469
imp 470 5
v n22
s 472
+ 473 1
= 474 106
imp 475 5
all 476
imp 477 5
imp 478 97
+ 106 1
= 480 472
imp 481 5
all 482
imp 483 5
+ 166 0
v n25
= 485 486
v n30
= 57 488
imp 489 5
all 490
imp 491 5
imp 492 161
all 493
all 494
v n28
s 496
* 497 12
s 498
= 165 499
imp 500 5
all 501
imp 502 5
* 1 499
+ 504 32
= 19 505
imp 506 5
all 507
imp 508 5
imp 509 5
imp 503 510
imp 511 5
imp 512 5
imp 495 513
imp 514 5
imp 515 5
imp 121 516
imp 517 5
imp 518 5
all 519
imp 520 5
imp 521 5
all 522
imp 523 5
= 57 81
imp 525 5
all 526
imp 527 5
imp 528 161
all 529
all 530
s 374
* 532 12
s 533
= 31 534
imp 535 5
all 536
imp 537 5
* 1 534
+ 539 29
= 19 540
imp 541 5
all 542
imp 543 5
imp 544 5
imp 538 545
imp 546 5
imp 547 5
imp 531 548
imp 549 5
imp 550 5
imp 121 551
imp 552 5
imp 553 5
all 554
imp 555 5
imp 556 5
all 557
imp 558 5
imp 559 273
imp 560 5
imp 561 5
imp 524 562
imp 563 5
imp 564 5
imp 487 565
imp 566 5
imp 567 5
all 568
imp 569 5
imp 570 5
all 571
imp 572 5
imp 573 5
all 574
imp 575 5
imp 576 5
all 577
imp 578 5
imp 484 579
imp 580 5
imp 479 581
imp 582 5
+ 1 1
= 106 584
imp 585 5
all 586
imp 587 5
= 19 1
imp 588 589
imp 588 5
= 19 9
imp 591 592
imp 593 5
imp 590 594
imp 595 5
imp 596 5
imp 583 597
imp 598 5
imp 599 5
all 600
imp 601 5
v n12
s 603
+ 604 1
= 605 426
imp 606 5
all 607
imp 608 5
imp 609 97
+ 426 1
= 611 603
imp 612 5
all 613
imp 614 5
+ 3 0
= 616 467
= 57 74
imp 618 5
all 619
imp 620 5
imp 621 161
all 622
all 623
s 122
* 625 12
s 626
= 165 627
imp 628 5
all 629
imp 630 5
* 1 627
+ 632 32
= 19 633
imp 634 5
all 635
imp 636 5
imp 637 5
imp 631 638
imp 639 5
imp 640 5
imp 624 641
imp 642 5
imp 643 5
imp 121 644
imp 645 5
imp 646 5
all 647
imp 648 5
imp 649 5
all 650
imp 651 5
= 57 467
imp 653 5
all 654
imp 655 5
imp 656 161
all 657
all 658
s 106
* 660 12
s 661
= 31 662
imp 663 5
all 664
imp 665 5
* 1 662
+ 667 29
= 19 668
imp 669 5
all 670
imp 671 5
imp 672 5
imp 666 673
imp 674 5
imp 675 5
imp 659 676
imp 677 5
imp 678 5
imp 121 679
imp 680 5
imp 681 5
all 682
imp 683 5
imp 684 5
all 685
imp 686 5
imp 687 273
imp 688 5
imp 689 5
imp 652 690
imp 691 5
imp 692 5
imp 617 693
imp 694 5
imp 695 5
all 696
imp 697 5
imp 698 5
all 699
imp 700 5
imp 701 5
all 702
imp 703 5
imp 704 5
all 705
imp 706 5
imp 615 707
imp 708 5
imp 610 709
imp 710 5
= 0 267
imp 712 5
imp 711 713
imp 714 5
imp 715 5
imp 602 716
imp 717 5
imp 718 5
all 719
imp 720 5
imp 721 5
all 722
imp 723 5
* 33 472
s 725
= 50 726
imp 727 5
all 728
imp 729 5
v n23
* 1 726
+ 732 12
= 731 733
imp 734 5
all 735
imp 736 5
imp 737 5
imp 730 738
imp 739 5
imp 740 299
imp 741 5
imp 742 5
imp 724 743
imp 744 5
imp 745 5
all 746
imp 747 5
imp 748 5
all 749
imp 750 5
imp 751 330
imp 752 5
imp 753 5
imp 73 754
imp 755 5
imp 756 5
all 757
imp 758 5
imp 759 5
all 760
imp 761 5
imp 471 762
all 763
imp 764 5
imp 466 765
imp 766 5
imp 767 5
imp 28 768
imp 769 5
imp 770 5
all 771
imp 772 5
imp 773 5
all 774
imp 775 5
imp 776 330
imp 777 5
imp 778 5
imp 73 779
imp 780 5
imp 781 5
all 782
imp 783 5
imp 784 5
all 785
imp 786 5
imp 449 787
all 788
imp 789 5
imp 445 790
imp 791 5
imp 792 5
imp 28 793
imp 794 5
imp 795 5
all 796
imp 797 5
imp 798 5
all 799
imp 800 5
+ 239 1
= 802 432
imp 803 5
all 804
imp 805 5
+ 437 51
= 19 807
imp 808 5
all 809
imp 810 5
imp 811 5
imp 806 812
imp 813 5
= 50 76
imp 815 5
all 816
imp 817 5
+ 82 12
= 81 819
imp 820 5
all 821
imp 822 5
imp 823 5
imp 818 824
imp 825 5
imp 826 299
imp 827 5
imp 828 5
imp 724 829
imp 830 5
imp 831 5
all 832
imp 833 5
imp 834 5
all 835
imp 836 5
imp 837 330
imp 838 5
imp 839 5
imp 73 840
imp 841 5
imp 842 5
all 843
imp 844 5
imp 845 5
all 846
imp 847 5
imp 471 848
all 849
imp 850 5
imp 466 851
imp 852 5
imp 853 5
imp 28 854
imp 855 5
imp 856 5
all 857
imp 858 5
imp 859 5
all 860
imp 861 5
imp 862 330
imp 863 5
imp 864 5
imp 73 865
imp 866 5
imp 867 5
all 868
imp 869 5
imp 870 5
all 871
imp 872 5
imp 449 873
all 874
imp 875 5
imp 814 876
imp 877 5
imp 878 5
imp 28 879
imp 880 5
imp 881 5
all 882
imp 883 5
imp 884 5
all 885
imp 886 5
= 165 432
imp 888 5
all 889
imp 890 5
+ 437 32
= 19 892
imp 893 5
all 894
imp 895 5
imp 896 5
imp 891 897
imp 898 5
s 467
+ 900 1
= 901 51
imp 902 5
all 903
imp 904 5
imp 905 97
+ 51 1
= 907 467
imp 908 5
all 909
imp 910 5
+ 429 0
= 912 122
= 57 731
imp 914 5
all 915
imp 916 5
imp 917 161
all 918
all 919
s 81
* 921 12
s 922
= 165 923
imp 924 5
all 925
imp 926 5
* 1 923
+ 928 32
= 19 929
imp 930 5
all 931
imp 932 5
imp 933 5
imp 927 934
imp 935 5
imp 936 5
imp 920 937
imp 938 5
imp 939 5
imp 121 940
imp 941 5
imp 942 5
all 943
imp 944 5
imp 945 5
all 946
imp 947 5
= 57 450
imp 949 5
all 950
imp 951 5
imp 952 161
all 953
all 954
* 604 12
s 956
= 31 957
imp 958 5
all 959
imp 960 5
* 1 957
+ 962 29
= 19 963
imp 964 5
all 965
imp 966 5
imp 967 5
imp 961 968
imp 969 5
imp 970 5
imp 955 971
imp 972 5
imp 973 5
imp 121 974
imp 975 5
imp 976 5
all 977
imp 978 5
imp 979 5
all 980
imp 981 5
imp 982 273
imp 983 5
imp 984 5
imp 948 985
imp 986 5
imp 987 5
imp 913 988
imp 989 5
imp 990 5
all 991
imp 992 5
imp 993 5
all 994
imp 995 5
imp 996 5
all 997
imp 998 5
imp 999 5
all 1000
imp 1001 5
imp 911 1002
imp 1003 5
imp 906 1004
imp 1005 5
= 51 584
imp 1007 5
all 1008
imp 1009 5
imp 1010 589
imp 1010 5
imp 1012 592
imp 1013 5
imp 1011 1014
imp 1015 5
imp 1016 5
imp 1006 1017
imp 1018 5
imp 1019 5
all 1020
imp 1021 5
v n17
* 33 1023
s 1024
= 50 1025
imp 1026 5
all 1027
imp 1028 5
* 1 1025
+ 1030 12
= 122 1031
imp 1032 5
all 1033
imp 1034 5
imp 1035 5
imp 1029 1036
imp 1037 5
imp 1038 299
imp 1039 5
imp 1040 5
imp 1022 1041
imp 1042 5
imp 1043 5
all 1044
imp 1045 5
imp 1046 5
all 1047
imp 1048 5
imp 1049 330
imp 1050 5
imp 1051 5
imp 73 1052
imp 1053 5
imp 1054 5
all 1055
imp 1056 5
imp 1057 5
all 1058
imp 1059 5
imp 449 1060
all 1061
imp 1062 5
imp 899 1063
imp 1064 5
imp 1065 5
imp 28 1066
imp 1067 5
imp 1068 5
all 1069
imp 1070 5
imp 1071 5
all 1072
imp 1073 5
= 31 432
imp 1075 5
all 1076
imp 1077 5
+ 437 29
= 19 1079
imp 1080 5
all 1081
imp 1082 5
imp 1083 5
imp 1078 1084
imp 1085 5
* 33 467
s 1087
= 50 1088
imp 1089 5
all 1090
imp 1091 5
* 1 1088
+ 1093 12
= 166 1094
imp 1095 5
all 1096
imp 1097 5
imp 1098 5
imp 1092 1099
imp 1100 5
imp 1101 299
imp 1102 5
imp 1103 5
imp 1022 1104
imp 1105 5
imp 1106 5
all 1107
imp 1108 5
imp 1109 5
all 1110
imp 1111 5
imp 1112 330
imp 1113 5
imp 1114 5
imp 73 1115
imp 1116 5
imp 1117 5
all 1118
imp 1119 5
imp 1120 5
all 1121
imp 1122 5
imp 449 1123
all 1124
imp 1125 5
imp 1086 1126
imp 1127 5
imp 1128 5
imp 28 1129
imp 1130 5
imp 1131 5
all 1132
imp 1133 5
imp 1134 5
all 1135
imp 1136 5
= 238 432
imp 1138 5
all 1139
imp 1140 5
+ 437 0
= 19 1142
imp 1143 5
all 1144
imp 1145 5
imp 1146 5
imp 1141 1147
imp 1148 5
= 165 10
imp 1150 5
all 1151
imp 1152 5
imp 1153 97
= 11 32
imp 1155 5
all 1156
imp 1157 5
+ 10 0
= 1159 104
= 165 205
imp 1161 5
all 1162
imp 1163 5
+ 210 32
= 19 1165
imp 1166 5
all 1167
imp 1168 5
imp 1169 5
imp 1164 1170
imp 1171 5
imp 1172 5
imp 201 1173
imp 1174 5
imp 1175 5
imp 121 1176
imp 1177 5
imp 1178 5
all 1179
imp 1180 5
imp 1181 5
all 1182
imp 1183 5
= 57 10
imp 1185 5
all 1186
imp 1187 5
imp 1188 161
all 1189
all 1190
* 108 12
s 1192
= 31 1193
imp 1194 5
all 1195
imp 1196 5
* 1 1193
+ 1198 29
= 19 1199
imp 1200 5
all 1201
imp 1202 5
imp 1203 5
imp 1197 1204
imp 1205 5
imp 1206 5
imp 1191 1207
imp 1208 5
imp 1209 5
imp 121 1210
imp 1211 5
imp 1212 5
all 1213
imp 1214 5
imp 1215 5
all 1216
imp 1217 5
imp 1218 273
imp 1219 5
imp 1220 5
imp 1184 1221
imp 1222 5
imp 1223 5
imp 1160 1224
imp 1225 5
imp 1226 5
all 1227
imp 1228 5
imp 1229 5
all 1230
imp 1231 5
imp 1232 5
all 1233
imp 1234 5
imp 1235 5
all 1236
imp 1237 5
imp 1158 1238
imp 1239 5
imp 1154 1240
imp 1241 5
imp 1242 299
imp 1243 5
imp 1244 5
imp 1022 1245
imp 1246 5
imp 1247 5
all 1248
imp 1249 5
imp 1250 5
all 1251
imp 1252 5
imp 1253 330
imp 1254 5
imp 1255 5
imp 73 1256
imp 1257 5
imp 1258 5
all 1259
imp 1260 5
imp 1261 5
all 1262
imp 1263 5
imp 449 1264
all 1265
imp 1266 5
imp 1149 1267
imp 1268 5
imp 1269 5
imp 28 1270
imp 1271 5
imp 1272 5
all 1273
imp 1274 5
imp 1275 5
all 1276
imp 1277 5
+ 29 12
+ 0 19
* 32 1
+ 1280 1281
= 1279 1282
imp 1278 1283
imp 1137 1284
imp 1074 1285
imp 887 1286
imp 801 1287
imp 425 1288
all 1289
all 1290
all 1291
all 1292
all 1293
all 1294
all 1295
all 1296
all 1297
all 1298
all 1299"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulTransformEvenRowsBalanceLinked.target = (.imp FaulTransformEvenRowsBalanceFoldLinked.target (.imp FaulTransformEvenRowBalanceLinked.target fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulTransformEvenRowsBalanceFoldLinked.target (.imp FaulTransformEvenRowBalanceLinked.target fullTarget)) := terminalExact ▸ FaulTransformEvenRowsBalanceLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulTransformEvenRowsBalanceFoldLinked.target)
    FaulTransformEvenRowsBalanceFoldLinked.paProof.2.1 h0 FaulTransformEvenRowsBalanceFoldLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulTransformEvenRowBalanceLinked.target)
    FaulTransformEvenRowBalanceLinked.paProof.2.1 h1 FaulTransformEvenRowBalanceLinked.paProof.2.2
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulTransformEvenRowsBalanceFormal
#print axioms Peanlib.FaulTransformEvenRowsBalanceFormal.fullTargetExact
#print axioms Peanlib.FaulTransformEvenRowsBalanceFormal.fullDerivation
#print axioms Peanlib.FaulTransformEvenRowsBalanceFormal.fullPA
#print axioms Peanlib.FaulTransformEvenRowsBalanceFormal.exportedNegative
