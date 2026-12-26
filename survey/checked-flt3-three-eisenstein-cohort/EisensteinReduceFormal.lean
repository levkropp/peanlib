import Replay
import EisensteinReduceLinked
import EisensteinReductionFormal
import EisensteinReducedCoprimeFormal
import EisensteinCubeAlgebraFormal
import EisensteinNormDescentLinked
import EisensteinDomainLinked
namespace Peanlib.EisensteinReduceFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (EisensteinReduceLinked.target)))))
def expectedFullTarget : Form :=
  peanis_table% "v n15
z
+ 0 1
v n14
+ 3 1
= 2 4
v n13
+ 6 1
v n12
+ 8 1
= 7 9
bot
imp 10 11
imp 5 12
imp 13 11
imp 14 11
v n3
* 0 16
v n2
* 3 18
+ 17 19
v n1
* 8 21
v n0
* 6 23
+ 22 24
+ 20 25
+ 26 1
* 3 16
* 0 18
+ 28 29
* 6 21
* 8 23
+ 31 32
+ 30 33
s 1
+ 34 35
= 27 36
* 0 21
* 3 23
+ 38 39
* 6 16
* 8 18
+ 41 42
+ 40 43
+ 44 25
+ 45 1
* 3 21
* 0 23
+ 47 48
* 8 16
* 6 18
+ 50 51
+ 49 52
+ 53 33
+ 54 1
= 46 55
imp 56 11
imp 37 57
imp 58 11
imp 59 11
all 60
imp 61 11
imp 62 11
all 63
imp 64 11
imp 65 11
all 66
imp 67 11
imp 68 11
all 69
imp 70 11
v n19
* 72 72
v n18
* 74 74
+ 73 75
v n16
v n17
* 77 78
* 78 77
+ 79 80
+ 76 81
+ 82 18
* 74 72
* 72 74
+ 84 85
* 78 78
* 77 77
+ 87 88
+ 86 89
+ 90 16
= 83 91
* 72 78
* 74 77
+ 93 94
* 78 72
* 77 74
+ 96 97
+ 95 98
+ 99 81
+ 100 23
* 74 78
* 72 77
+ 102 103
* 77 72
* 78 74
+ 105 106
+ 104 107
+ 108 89
+ 109 21
= 101 110
imp 111 11
imp 92 112
imp 113 11
* 16 72
* 18 74
+ 115 116
* 23 78
* 21 77
+ 118 119
+ 117 120
v n6
+ 121 122
* 18 72
* 16 74
+ 124 125
* 21 78
* 23 77
+ 127 128
+ 126 129
v n7
+ 130 131
= 123 132
* 16 78
* 18 77
+ 134 135
* 21 72
* 23 74
+ 137 138
+ 136 139
+ 140 120
v n4
+ 141 142
* 18 78
* 16 77
+ 144 145
* 23 72
* 21 74
+ 147 148
+ 146 149
+ 150 129
v n5
+ 151 152
= 143 153
imp 154 11
imp 133 155
imp 156 11
imp 157 11
imp 114 158
imp 159 11
imp 160 11
all 161
imp 162 11
imp 163 11
all 164
imp 165 11
imp 166 11
all 167
imp 168 11
imp 169 11
all 170
imp 171 11
* 1 16
* 1 18
+ 173 174
s 35
s 176
* 177 21
* 1 23
+ 178 179
+ 175 180
+ 181 74
* 1 21
* 177 23
+ 183 184
+ 175 185
+ 186 72
= 182 187
+ 183 179
* 177 18
+ 173 190
+ 189 191
+ 192 180
+ 193 77
* 177 16
+ 195 174
+ 189 196
+ 197 185
+ 198 78
= 194 199
imp 200 11
imp 188 201
imp 202 11
imp 203 11
all 204
imp 205 11
imp 206 11
all 207
imp 208 11
imp 209 11
all 210
imp 211 11
imp 212 11
all 213
imp 214 11
v n23
* 216 216
v n22
* 218 218
+ 217 219
v n20
v n21
* 221 222
* 222 221
+ 223 224
+ 220 225
+ 226 18
* 218 216
* 216 218
+ 228 229
* 222 222
* 221 221
+ 231 232
+ 230 233
+ 234 16
= 227 235
* 216 222
* 218 221
+ 237 238
* 222 216
* 221 218
+ 240 241
+ 239 242
+ 243 225
+ 244 23
* 218 222
* 216 221
+ 246 247
* 221 216
* 222 218
+ 249 250
+ 248 251
+ 252 233
+ 253 21
= 245 254
imp 255 11
imp 236 256
imp 257 11
* 16 216
* 18 218
+ 259 260
* 23 222
* 21 221
+ 262 263
+ 261 264
v n10
+ 265 266
* 18 216
* 16 218
+ 268 269
* 21 222
* 23 221
+ 271 272
+ 270 273
v n11
+ 274 275
= 267 276
* 16 222
* 18 221
+ 278 279
* 21 216
* 23 218
+ 281 282
+ 280 283
+ 284 264
v n8
+ 285 286
* 18 222
* 16 221
+ 288 289
* 23 216
* 21 218
+ 291 292
+ 290 293
+ 294 273
v n9
+ 295 296
= 287 297
imp 298 11
imp 277 299
imp 300 11
imp 301 11
imp 258 302
imp 303 11
imp 304 11
all 305
imp 306 11
imp 307 11
all 308
imp 309 11
imp 310 11
all 311
imp 312 11
imp 313 11
all 314
imp 315 11
v n31
* 131 317
v n30
* 122 319
+ 318 320
v n29
* 142 322
v n28
* 152 324
+ 323 325
+ 321 326
v n27
* 16 328
v n26
* 18 330
+ 329 331
v n25
* 23 333
v n24
* 21 335
+ 334 336
+ 332 337
+ 327 338
+ 339 1
* 122 317
* 131 319
+ 341 342
* 152 322
* 142 324
+ 344 345
+ 343 346
* 18 328
* 16 330
+ 348 349
* 21 333
* 23 335
+ 351 352
+ 350 353
+ 347 354
+ 355 35
= 340 356
* 131 322
* 122 324
+ 358 359
* 152 317
* 142 319
+ 361 362
+ 360 363
+ 364 326
* 16 333
* 18 335
+ 366 367
* 21 328
* 23 330
+ 369 370
+ 368 371
+ 372 337
+ 365 373
+ 374 1
* 122 322
* 131 324
+ 376 377
* 142 317
* 152 319
+ 379 380
+ 378 381
+ 382 346
* 18 333
* 16 335
+ 384 385
* 23 328
* 21 330
+ 387 388
+ 386 389
+ 390 353
+ 383 391
+ 392 1
= 375 393
imp 394 11
imp 357 395
imp 396 11
imp 397 11
all 398
imp 399 11
imp 400 11
all 401
imp 402 11
imp 403 11
all 404
imp 405 11
imp 406 11
all 407
imp 408 11
imp 409 11
all 410
imp 411 11
imp 412 11
all 413
imp 414 11
imp 415 11
all 416
imp 417 11
imp 418 11
all 419
imp 420 11
* 35 18
+ 173 422
* 35 23
+ 183 424
+ 423 425
+ 426 218
* 35 16
+ 428 174
* 35 21
+ 430 179
+ 429 431
+ 432 216
= 427 433
+ 425 429
+ 435 425
+ 436 221
+ 431 423
+ 438 431
+ 439 222
= 437 440
imp 441 11
imp 434 442
imp 443 11
imp 444 11
all 445
imp 446 11
imp 447 11
all 448
imp 449 11
imp 450 11
all 451
imp 452 11
imp 453 11
all 454
imp 455 11
imp 456 11
* 1 216
* 35 218
+ 458 459
* 1 222
* 1 221
+ 461 462
+ 460 463
+ 330 464
+ 181 465
* 35 216
* 1 218
+ 467 468
+ 469 463
+ 328 470
+ 186 471
= 466 472
* 35 221
+ 461 474
+ 458 468
+ 475 476
+ 477 463
+ 335 478
+ 193 479
* 35 222
+ 481 462
+ 482 476
+ 483 463
+ 333 484
+ 198 485
= 480 486
imp 487 11
imp 473 488
imp 489 11
imp 490 11
all 491
imp 492 11
imp 493 11
all 494
imp 495 11
imp 496 11
all 497
imp 498 11
imp 499 11
all 500
imp 501 11
* 35 72
* 1 74
+ 503 504
* 1 78
* 1 77
+ 506 507
+ 505 508
+ 216 509
* 1 72
+ 511 504
* 35 77
+ 506 513
+ 512 514
+ 216 515
* 35 74
+ 511 517
* 35 78
+ 519 507
+ 518 520
+ 216 521
* 516 522
+ 512 520
+ 218 524
+ 505 514
+ 218 526
* 525 527
+ 523 528
+ 508 518
+ 530 520
+ 221 531
+ 514 518
+ 533 520
+ 222 534
* 532 535
+ 508 505
+ 537 514
+ 222 538
+ 520 505
+ 540 514
+ 221 541
* 539 542
+ 536 543
+ 529 544
* 510 545
+ 518 508
+ 218 547
* 525 522
* 516 527
+ 549 550
* 539 535
* 532 542
+ 552 553
+ 551 554
* 548 555
+ 546 556
+ 514 512
+ 558 508
+ 221 559
* 516 535
* 525 542
+ 561 562
* 539 522
* 532 527
+ 564 565
+ 563 566
+ 567 544
* 560 568
+ 520 512
+ 570 508
+ 222 571
* 525 535
* 516 542
+ 573 574
* 532 522
* 539 527
+ 576 577
+ 575 578
+ 579 554
* 572 580
+ 569 581
+ 557 582
* 266 16
* 275 18
+ 584 585
* 296 21
* 286 23
+ 587 588
+ 586 589
+ 583 590
* 548 545
* 510 555
+ 592 593
* 572 568
* 560 580
+ 595 596
+ 594 597
* 275 16
* 266 18
+ 599 600
* 286 21
* 296 23
+ 602 603
+ 601 604
+ 598 605
= 591 606
* 510 568
* 548 580
+ 608 609
* 572 545
* 560 555
+ 611 612
+ 610 613
+ 614 582
* 266 21
* 275 23
+ 616 617
* 286 16
* 296 18
+ 619 620
+ 618 621
+ 622 589
+ 615 623
* 548 568
* 510 580
+ 625 626
* 560 545
* 572 555
+ 628 629
+ 627 630
+ 631 597
* 275 21
* 266 23
+ 633 634
* 296 16
* 286 18
+ 636 637
+ 635 638
+ 639 604
+ 632 640
= 624 641
imp 642 11
imp 607 643
imp 644 11
imp 645 11
imp 502 646
imp 647 11
imp 648 11
imp 457 649
imp 650 11
imp 651 11
imp 421 652
imp 653 11
imp 654 11
imp 316 655
imp 656 11
imp 657 11
imp 215 658
imp 659 11
s 177
s 661
s 662
s 663
s 664
s 665
* 666 74
+ 511 667
* 666 78
+ 669 507
+ 668 670
v n42
v n39
* 1 673
v n38
* 35 675
+ 674 676
v n37
* 1 678
v n36
* 1 680
+ 679 681
+ 677 682
+ 672 683
+ 671 684
* 666 72
+ 686 504
* 666 77
+ 506 688
+ 687 689
v n43
* 35 673
* 1 675
+ 692 693
+ 694 682
+ 691 695
+ 690 696
= 685 697
+ 689 668
+ 699 670
v n40
* 35 680
+ 679 702
+ 674 693
+ 703 704
+ 705 682
+ 701 706
+ 700 707
+ 670 687
+ 709 689
v n41
* 35 678
+ 712 681
+ 713 704
+ 714 682
+ 711 715
+ 710 716
= 708 717
imp 718 11
imp 698 719
imp 720 11
* 1 0
* 35 3
+ 722 723
* 1 6
* 35 8
+ 725 726
+ 724 727
+ 704 713
+ 672 729
+ 728 730
* 35 0
* 1 3
+ 732 733
* 35 6
* 1 8
+ 735 736
+ 734 737
+ 704 703
+ 691 739
+ 738 740
= 731 741
+ 727 734
+ 743 727
+ 682 677
+ 745 713
+ 701 746
+ 744 747
+ 737 724
+ 749 737
+ 682 694
+ 751 703
+ 711 752
+ 750 753
= 748 754
imp 755 11
imp 742 756
imp 757 11
* 1 275
* 35 266
+ 759 760
* 1 296
* 35 286
+ 762 763
+ 761 764
+ 694 703
+ 672 766
+ 765 767
* 35 275
* 1 266
+ 769 770
* 35 296
* 1 286
+ 772 773
+ 771 774
+ 677 713
+ 691 776
+ 775 777
= 768 778
+ 764 771
+ 780 764
+ 713 694
+ 782 703
+ 701 783
+ 781 784
+ 774 761
+ 786 774
+ 703 677
+ 788 713
+ 711 789
+ 787 790
= 785 791
imp 792 11
imp 779 793
imp 794 11
* 1 131
* 1 122
+ 796 797
* 177 152
* 1 142
+ 799 800
+ 798 801
v n34
+ 802 803
* 1 152
* 177 142
+ 805 806
+ 798 807
v n35
+ 808 809
= 804 810
+ 805 800
* 177 122
+ 796 813
+ 812 814
+ 815 801
v n32
+ 816 817
* 177 131
+ 819 797
+ 812 820
+ 821 807
v n33
+ 822 823
= 818 824
imp 825 11
imp 811 826
imp 827 11
* 275 275
* 266 266
+ 829 830
* 286 296
* 296 286
+ 832 833
+ 831 834
+ 835 18
* 266 275
* 275 266
+ 837 838
* 296 296
* 286 286
+ 840 841
+ 839 842
+ 843 16
= 836 844
* 275 296
* 266 286
+ 846 847
* 296 275
* 286 266
+ 849 850
+ 848 851
+ 852 834
+ 853 23
* 266 296
* 275 286
+ 855 856
* 286 275
* 296 266
+ 858 859
+ 857 860
+ 861 842
+ 862 21
= 854 863
imp 864 11
imp 845 865
imp 866 11
* 16 275
* 18 266
+ 868 869
* 23 296
* 21 286
+ 871 872
+ 870 873
+ 874 122
* 18 275
* 16 266
+ 876 877
* 21 296
* 23 286
+ 879 880
+ 878 881
+ 882 131
= 875 883
* 16 296
* 18 286
+ 885 886
* 21 275
* 23 266
+ 888 889
+ 887 890
+ 891 873
+ 892 142
* 18 296
* 16 286
+ 894 895
* 23 275
* 21 266
+ 897 898
+ 896 899
+ 900 881
+ 901 152
= 893 902
imp 903 11
imp 884 904
imp 905 11
imp 906 11
imp 867 907
imp 908 11
imp 909 11
all 910
imp 911 11
imp 912 11
all 913
imp 914 11
imp 915 11
all 916
imp 917 11
imp 918 11
all 919
imp 920 11
* 0 275
* 3 266
+ 922 923
* 8 296
* 6 286
+ 925 926
+ 924 927
* 72 928
* 3 275
* 0 266
+ 930 931
* 6 296
* 8 286
+ 933 934
+ 932 935
* 74 936
+ 929 937
* 0 296
* 3 286
+ 939 940
* 6 275
* 8 266
+ 942 943
+ 941 944
+ 945 927
* 77 946
* 3 296
* 0 286
+ 948 949
* 8 275
* 6 266
+ 951 952
+ 950 953
+ 954 935
* 78 955
+ 947 956
+ 938 957
* 319 16
* 317 18
+ 959 960
* 322 21
* 324 23
+ 962 963
+ 961 964
+ 958 965
* 74 928
* 72 936
+ 967 968
* 78 946
* 77 955
+ 970 971
+ 969 972
* 317 16
* 319 18
+ 974 975
* 324 21
* 322 23
+ 977 978
+ 976 979
+ 973 980
= 966 981
* 72 946
* 74 955
+ 983 984
* 78 928
* 77 936
+ 986 987
+ 985 988
+ 989 957
* 319 21
* 317 23
+ 991 992
* 324 16
* 322 18
+ 994 995
+ 993 996
+ 997 964
+ 990 998
* 74 946
* 72 955
+ 1000 1001
* 77 928
* 78 936
+ 1003 1004
+ 1002 1005
+ 1006 972
* 317 21
* 319 23
+ 1008 1009
* 322 16
* 324 18
+ 1011 1012
+ 1010 1013
+ 1014 979
+ 1007 1015
= 999 1016
imp 1017 11
imp 982 1018
imp 1019 11
+ 426 74
+ 432 72
= 1021 1022
+ 436 77
+ 439 78
= 1024 1025
imp 1026 11
imp 1023 1027
imp 1028 11
imp 1029 11
all 1030
imp 1031 11
imp 1032 11
all 1033
imp 1034 11
imp 1035 11
all 1036
imp 1037 11
imp 1038 11
all 1039
imp 1040 11
imp 1041 11
+ 426 3
+ 432 0
= 1043 1044
+ 436 8
+ 439 6
= 1046 1047
imp 1048 11
imp 1045 1049
imp 1050 11
imp 1051 11
all 1052
imp 1053 11
imp 1054 11
all 1055
imp 1056 11
imp 1057 11
all 1058
imp 1059 11
imp 1060 11
all 1061
imp 1062 11
imp 1063 11
* 131 328
* 122 330
+ 1065 1066
* 142 333
* 152 335
+ 1068 1069
+ 1067 1070
+ 1071 265
+ 1072 1
* 122 328
* 131 330
+ 1074 1075
* 152 333
* 142 335
+ 1077 1078
+ 1076 1079
+ 1080 274
+ 1081 35
= 1073 1082
* 131 333
* 122 335
+ 1084 1085
* 152 328
* 142 330
+ 1087 1088
+ 1086 1089
+ 1090 1070
+ 1091 285
+ 1092 1
* 122 333
* 131 335
+ 1094 1095
* 142 328
* 152 330
+ 1097 1098
+ 1096 1099
+ 1100 1079
+ 1101 295
+ 1102 1
= 1093 1103
imp 1104 11
imp 1083 1105
imp 1106 11
imp 1107 11
all 1108
imp 1109 11
imp 1110 11
all 1111
imp 1112 11
imp 1113 11
all 1114
imp 1115 11
imp 1116 11
all 1117
imp 1118 11
imp 1119 11
all 1120
imp 1121 11
imp 1122 11
all 1123
imp 1124 11
imp 1125 11
all 1126
imp 1127 11
imp 1128 11
all 1129
imp 1130 11
+ 1071 121
+ 1132 1
+ 1080 130
+ 1134 35
= 1133 1135
+ 1091 141
+ 1137 1
+ 1101 151
+ 1139 1
= 1138 1140
imp 1141 11
imp 1136 1142
imp 1143 11
imp 1144 11
all 1145
imp 1146 11
imp 1147 11
all 1148
imp 1149 11
imp 1150 11
all 1151
imp 1152 11
imp 1153 11
all 1154
imp 1155 11
imp 1156 11
all 1157
imp 1158 11
imp 1159 11
all 1160
imp 1161 11
imp 1162 11
all 1163
imp 1164 11
imp 1165 11
all 1166
imp 1167 11
* 131 216
* 122 218
+ 1169 1170
* 142 222
* 152 221
+ 1172 1173
+ 1171 1174
+ 1175 121
+ 1176 1
* 122 216
* 131 218
+ 1178 1179
* 152 222
* 142 221
+ 1181 1182
+ 1180 1183
+ 1184 130
+ 1185 35
= 1177 1186
* 131 222
* 122 221
+ 1188 1189
* 152 216
* 142 218
+ 1191 1192
+ 1190 1193
+ 1194 1174
+ 1195 141
+ 1196 1
* 122 222
* 131 221
+ 1198 1199
* 142 216
* 152 218
+ 1201 1202
+ 1200 1203
+ 1204 1183
+ 1205 151
+ 1206 1
= 1197 1207
imp 1208 11
imp 1187 1209
imp 1210 11
imp 1211 11
all 1212
imp 1213 11
imp 1214 11
all 1215
imp 1216 11
imp 1217 11
all 1218
imp 1219 11
imp 1220 11
all 1221
imp 1222 11
imp 1223 11
all 1224
imp 1225 11
imp 1226 11
all 1227
imp 1228 11
imp 1229 11
all 1230
imp 1231 11
imp 1232 11
all 1233
imp 1234 11
+ 72 1
+ 74 1
= 1236 1237
+ 78 1
+ 77 1
= 1239 1240
imp 1241 11
imp 1238 1242
imp 1243 11
imp 1244 11
+ 275 1
+ 266 1
= 1246 1247
+ 296 1
+ 286 1
= 1249 1250
imp 1251 11
imp 1248 1252
imp 1253 11
imp 1254 11
imp 1255 11
imp 15 1256
imp 1257 11
imp 1258 11
imp 1245 1259
imp 1260 11
imp 1261 11
imp 1235 1262
imp 1263 11
imp 1264 11
imp 1168 1265
imp 1266 11
imp 1267 11
imp 1131 1268
imp 1269 11
imp 1270 11
imp 1064 1271
imp 1272 11
imp 1273 11
imp 1042 1274
imp 1275 11
imp 1276 11
imp 1020 1277
imp 1278 11
imp 1279 11
imp 921 1280
imp 1281 11
imp 1282 11
imp 828 1283
imp 1284 11
imp 1285 11
imp 795 1286
imp 1287 11
imp 1288 11
imp 758 1289
imp 1290 11
imp 1291 11
imp 721 1292
imp 1293 11
imp 1294 11
all 1295
imp 1296 11
imp 1297 11
all 1298
imp 1299 11
imp 1300 11
all 1301
imp 1302 11
imp 1303 11
all 1304
imp 1305 11
imp 1306 11
all 1307
imp 1308 11
imp 1309 11
all 1310
imp 1311 11
imp 1312 11
all 1313
imp 1314 11
imp 1315 11
all 1316
imp 1317 11
imp 1318 11
all 1319
imp 1320 11
imp 1321 11
all 1322
imp 1323 11
imp 1324 11
all 1325
imp 1326 11
imp 1327 11
all 1328
imp 1329 11
imp 1330 11
all 1331
imp 1332 11
imp 1333 11
all 1334
imp 1335 11
imp 1336 11
all 1337
imp 1338 11
imp 1339 11
all 1340
imp 1341 11
imp 1342 11
all 1343
imp 1344 11
imp 1345 11
all 1346
imp 1347 11
imp 1348 11
all 1349
imp 1350 11
imp 1351 11
all 1352
imp 1353 11
imp 660 1354
imp 172 1355
imp 71 1356
imp 15 1357
all 1358
all 1359
all 1360
all 1361
all 1362
all 1363
all 1364
all 1365
all 1366
all 1367
all 1368
all 1369
all 1370
all 1371
all 1372
all 1373
all 1374
all 1375
all 1376
all 1377
all 1378
all 1379
all 1380
all 1381"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinReduceLinked.target = (.imp Peanlib.EisensteinReductionFormal.fullTarget (.imp Peanlib.EisensteinReducedCoprimeFormal.fullTarget (.imp Peanlib.EisensteinCubeAlgebraFormal.fullTarget (.imp EisensteinNormDescentLinked.target (.imp EisensteinDomainLinked.target fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.EisensteinReductionFormal.fullTarget (.imp Peanlib.EisensteinReducedCoprimeFormal.fullTarget (.imp Peanlib.EisensteinCubeAlgebraFormal.fullTarget (.imp EisensteinNormDescentLinked.target (.imp EisensteinDomainLinked.target fullTarget))))) := terminalExact ▸ EisensteinReduceLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.EisensteinReductionFormal.fullTarget)
    Peanlib.EisensteinReductionFormal.fullPA.2.1 h0 Peanlib.EisensteinReductionFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.EisensteinReducedCoprimeFormal.fullTarget)
    Peanlib.EisensteinReducedCoprimeFormal.fullPA.2.1 h1 Peanlib.EisensteinReducedCoprimeFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.EisensteinCubeAlgebraFormal.fullTarget)
    Peanlib.EisensteinCubeAlgebraFormal.fullPA.2.1 h2 Peanlib.EisensteinCubeAlgebraFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := EisensteinNormDescentLinked.target)
    EisensteinNormDescentLinked.paProof.2.1 h3 EisensteinNormDescentLinked.paProof.2.2
  have h5 := Derives.app (m := .pa) (a := EisensteinDomainLinked.target)
    EisensteinDomainLinked.paProof.2.1 h4 EisensteinDomainLinked.paProof.2.2
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinReduceFormal

#print axioms Peanlib.EisensteinReduceFormal.fullTargetExact
#print axioms Peanlib.EisensteinReduceFormal.fullDerivation
#print axioms Peanlib.EisensteinReduceFormal.fullPA
#print axioms Peanlib.EisensteinReduceFormal.exportedNegative
