import Replay

namespace PellApproxMleastLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 4 4
v n2
* 2 2
* 11 12
+ 13 1
= 10 14
imp 15 6
imp 9 16
imp 17 6
imp 18 6
all 19
imp 20 6
+ 11 2
v n3
= 22 23
imp 24 6
all 25
imp 26 6
* 23 12
+ 28 1
= 10 29
imp 30 6
imp 9 31
imp 32 6
v n5
* 34 12
+ 35 1
= 10 36
imp 37 6
imp 9 38
imp 39 6
imp 40 6
all 41
imp 42 6
+ 23 2
= 44 4
imp 45 6
all 46
imp 47 6
imp 43 48
all 49
imp 50 6
imp 33 51
imp 52 6
imp 53 6
imp 27 54
imp 55 6
imp 56 6
all 57
imp 58 6
imp 59 6
all 60
imp 61 6
imp 21 62
all 63
all 64"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 2 5
imp 49 44
all 50
imp 51 44
all 52
= 8 6
imp 54 44
all 55
imp 56 44
all 57
= 5 1
= 25 5
imp 60 44
all 61
imp 62 44
imp 59 63
all 64
all 65
v n3
+ 67 1
= 68 17
imp 69 44
all 70
imp 71 44
= 68 5
imp 73 44
all 74
imp 75 44
imp 63 76
imp 72 77
all 78
all 79
all 80
+ 67 5
+ 82 1
= 83 18
imp 84 44
all 85
imp 86 44
imp 87 72
all 88
all 89
all 90
s 17
+ 92 1
= 93 6
imp 94 44
all 95
imp 96 44
imp 63 97
all 98
all 99
= 7 5
imp 101 44
all 102
imp 103 44
imp 104 44
all 105
= 1 0
imp 107 44
s 1
= 5 109
imp 110 44
all 111
imp 112 44
imp 108 113
all 114
imp 63 44
= 8 17
imp 117 44
all 118
imp 119 44
imp 116 120
all 121
all 122
imp 59 44
= 93 5
imp 125 44
all 126
imp 127 44
imp 124 128
imp 63 129
all 130
all 131
imp 97 63
all 133
all 134
= 7 17
imp 136 44
all 137
imp 138 44
imp 116 139
all 140
all 141
imp 128 44
imp 143 120
all 144
all 145
s 0
+ 147 1
= 148 5
imp 149 44
all 150
imp 151 44
* 5 5
* 1 1
* 67 154
+ 155 147
= 153 156
imp 157 44
imp 152 158
imp 159 44
imp 160 44
all 161
imp 162 44
= 25 67
imp 164 44
all 165
imp 166 44
v n4
* 168 154
+ 169 147
= 153 170
imp 171 44
imp 152 172
imp 173 44
v n6
* 175 154
+ 176 147
= 153 177
imp 178 44
imp 152 179
imp 180 44
imp 181 44
all 182
imp 183 44
imp 184 76
all 185
imp 186 44
imp 174 187
imp 188 44
imp 189 44
imp 167 190
imp 191 44
imp 192 44
all 193
imp 194 44
imp 195 44
all 196
imp 197 44
imp 163 198
imp 139 199
all 200
all 201
= 7 6
imp 203 44
all 204
imp 205 44
= 7 92
imp 207 44
all 208
imp 209 44
imp 210 199
imp 174 44
all 212
imp 213 44
v n5
* 215 154
+ 216 147
= 153 217
imp 218 44
imp 152 219
imp 220 44
v n7
* 222 154
+ 223 147
= 153 224
imp 225 44
imp 152 226
imp 227 44
imp 228 44
all 229
imp 230 44
imp 231 76
all 232
imp 233 44
imp 221 234
imp 235 44
imp 236 44
imp 167 237
imp 238 44
imp 239 44
all 240
imp 241 44
imp 242 44
all 243
imp 244 44
imp 214 245
imp 139 246
all 247
hyp
spec 248 109 249
spec 211 1 250
spec 47 109 249
mp 206 251 252
gen 253
intro 254
all 211
imp 201 256
all 257
= 7 0
imp 259 44
all 260
imp 261 44
* 17 154
+ 263 147
= 153 264
imp 265 44
imp 152 266
imp 267 44
imp 268 44
all 269
imp 270 44
imp 221 44
all 272
imp 273 44
imp 274 76
all 275
imp 276 44
imp 160 277
imp 278 44
imp 279 44
imp 167 280
imp 281 44
imp 282 44
all 283
imp 284 44
imp 285 44
all 286
imp 287 44
imp 271 288
imp 262 289
all 290
ind 201
spec 105 1 249
= 93 0
imp 294 44
all 295
imp 296 44
imp 52 128
imp 297 298
s 67
+ 300 1
= 301 17
imp 302 44
all 303
imp 304 44
= 301 5
imp 306 44
all 307
imp 308 44
imp 63 309
imp 305 310
all 311
spec 80 109 249
spec 312 0 313
spec 299 1 314
mp 262 315 249
spec 52 1 249
mp 52 316 317
mp 104 293 318
intro 319
dne 320
intro 321
gen 322
mp 291 292 323
imp 214 44
imp 139 325
imp 326 44
imp 327 44
all 328
imp 329 44
imp 330 44
= 25 168
imp 332 44
all 333
imp 334 44
imp 335 237
imp 336 44
imp 337 44
all 338
imp 339 44
imp 340 44
all 341
imp 342 44
= 68 67
imp 344 44
all 345
imp 346 44
* 17 17
= 348 170
imp 349 44
imp 152 350
imp 351 44
+ 168 1
= 353 5
imp 354 44
all 355
imp 356 44
imp 184 357
all 358
imp 359 44
imp 352 360
imp 361 44
imp 362 44
imp 347 363
imp 364 44
imp 365 44
all 366
imp 367 44
spec 341 5 249
= 25 17
imp 370 44
all 371
imp 372 44
imp 373 280
imp 374 44
spec 366 1 249
spec 47 5 249
mp 373 249 377
mp 160 249 249
= 7 67
imp 380 44
all 381
imp 382 44
imp 383 44
spec 145 1 249
spec 144 17 385
= 7 168
imp 387 44
all 388
imp 389 44
imp 184 44
imp 390 391
imp 392 44
imp 393 44
all 394
imp 395 44
imp 274 44
imp 383 397
imp 398 44
spec 394 1 249
mp 383 249 249
mp 274 401 249
intro 402
mp 399 400 403
intro 404
mp 396 249 405
intro 406
mp 384 386 407
intro 408
gen 409
mp 276 379 410
intro 411
mp 279 378 412
intro 413
mp 375 376 414
intro 415
mp 368 369 416
intro 417
mp 343 249 418
intro 419
gen 420
mp 162 249 421
intro 422
dne 423
mp 198 249 424
intro 425
v n8
* 427 154
+ 428 147
= 153 429
imp 430 44
imp 152 431
imp 432 44
imp 433 44
all 434
imp 435 44
imp 436 76
all 437
imp 438 44
imp 181 439
imp 440 44
imp 441 44
imp 167 442
imp 443 44
imp 444 44
all 445
imp 446 44
imp 447 44
all 448
imp 449 44
imp 274 450
imp 383 451
spec 452 1 249
mp 139 453 249
mp 214 454 249
= 25 215
imp 456 44
all 457
imp 458 44
imp 459 442
imp 460 44
imp 461 44
all 462
imp 463 44
imp 464 44
all 465
imp 466 44
= 25 175
imp 468 44
all 469
imp 470 44
v n9
* 472 154
+ 473 147
= 153 474
imp 475 44
imp 152 476
imp 477 44
imp 478 44
all 479
imp 480 44
imp 481 76
all 482
imp 483 44
imp 228 484
imp 485 44
imp 486 44
imp 471 487
imp 488 44
imp 489 44
all 490
imp 491 44
imp 492 44
all 493
imp 494 44
= 68 215
imp 496 44
all 497
imp 498 44
= 348 177
imp 500 44
imp 152 501
imp 502 44
imp 436 357
all 504
imp 505 44
imp 503 506
imp 507 44
imp 508 44
imp 499 509
imp 510 44
imp 511 44
all 512
imp 513 44
spec 493 5 249
spec 512 1 249
= 68 168
imp 517 44
all 518
imp 519 44
imp 357 76
imp 520 521
= 353 17
imp 523 44
all 524
imp 525 44
imp 63 357
imp 526 527
all 528
spec 80 5 249
spec 529 17 530
spec 522 67 531
mp 167 532 249
= 301 168
imp 534 44
all 535
imp 536 44
= 68 300
imp 538 44
all 539
imp 540 44
s 168
= 353 542
imp 543 44
all 544
imp 545 44
+ 542 1
= 547 5
imp 548 44
all 549
imp 550 44
imp 551 357
imp 546 552
+ 215 1
= 554 17
imp 555 44
all 556
imp 557 44
= 554 5
imp 559 44
all 560
imp 561 44
imp 63 562
imp 558 563
all 564
spec 80 17 249
spec 565 92 566
spec 553 67 567
spec 57 17 249
mp 541 568 569
mp 537 570 249
mp 520 533 571
mp 335 249 572
mp 221 249 249
mp 233 574 249
intro 575
mp 236 573 576
intro 577
mp 337 516 578
intro 579
mp 514 515 580
intro 581
intro 582
mp 233 249 249
intro 584
intro 585
mp 235 249 586
intro 587
dne 588
mp 233 583 589
intro 590
intro 574
intro 592
mp 235 249 593
intro 594
dne 595
mp 221 591 596
intro 597
mp 236 249 249
intro 599
intro 600
mp 238 249 601
intro 602
dne 603
mp 236 598 604
intro 605
mp 167 249 249
intro 607
intro 608
mp 238 249 609
intro 610
dne 611
mp 167 606 612
intro 613
mp 239 614 249
mp 495 249 615
intro 616
gen 617
mp 241 249 618
intro 619
dne 620
mp 467 249 621
intro 622
gen 623
mp 244 455 624
intro 625
dne 626
intro 627
mp 214 249 249
intro 629
intro 630
mp 326 249 631
intro 632
dne 633
mp 214 628 634
intro 635
mp 139 249 249
intro 637
intro 638
mp 326 249 639
intro 640
dne 641
mp 139 636 642
intro 643
mp 327 644 249
mp 343 249 645
intro 646
gen 647
mp 329 249 648
intro 649
dne 650
mp 198 249 651
intro 652
mp 331 426 653
intro 654
dne 655
intro 656
intro 657
imp 390 451
spec 659 1 249
= 93 67
imp 661 44
all 662
imp 663 44
imp 76 128
imp 664 665
spec 312 5 313
spec 666 17 667
mp 139 668 249
= 93 300
imp 670 44
all 671
imp 672 44
= 301 6
imp 674 44
all 675
imp 676 44
imp 677 76
spec 134 5 249
spec 678 17 679
mp 673 680 249
mp 167 669 681
mp 383 660 682
intro 683
gen 684
mp 248 658 685
intro 686
gen 687
intro 688
gen 689
mp 258 324 690
mp 202 255 691
gen 692
intro 693
imp 120 44
spec 141 1 249
spec 140 5 696
mp 695 697 249
mp 128 249 698
intro 699
dne 700
intro 701
gen 702
gen 703
mp 146 694 704
intro 705
= 1 5
imp 707 44
spec 131 1 249
spec 130 5 709
imp 76 44
= 8 67
imp 712 44
all 713
imp 714 44
imp 711 715
spec 122 5 249
spec 716 1 717
mp 116 718 249
mp 120 710 719
= 17 1
imp 721 76
spec 65 5 249
spec 722 1 723
refl 1
law 725
subst 707 1 5 249 726
mp 59 724 727
mp 63 249 728
intro 729
mp 708 720 730
intro 731
gen 732
gen 733
mp 142 706 734
intro 735
+ 17 147
+ 737 1
+ 5 147
= 738 739
imp 740 44
all 741
imp 742 44
+ 168 5
+ 744 1
= 745 18
imp 746 44
all 747
imp 748 44
imp 749 526
all 750
spec 90 5 249
spec 751 1 752
spec 88 147 753
= 93 739
imp 755 44
all 756
imp 757 44
= 738 92
imp 759 44
all 760
imp 761 44
+ 67 147
+ 763 1
= 764 300
imp 765 44
all 766
imp 767 44
= 764 5
imp 769 44
all 770
imp 771 44
imp 309 772
imp 768 773
+ 1 147
+ 168 147
+ 776 1
= 777 17
imp 778 44
all 779
imp 780 44
= 777 5
imp 782 44
all 783
imp 784 44
imp 63 785
imp 781 786
all 787
spec 80 739 249
spec 788 6 789
spec 774 775 790
= 739 6
= 737 1
imp 793 772
spec 65 739 249
spec 794 6 795
+ 147 5
= 1 92
= 92 1
= 25 37
spec 15 5 249
spec 800 147 801
= 1 737
+ 5 0
s 804
+ 17 0
s 806
= 807 109
add0 5
law 809
refl 805
law 811
subst 808 804 5 810 812
addS 5 0
law 814
subst 793 805 6 813 815
refl 739
law 817
subst 803 739 6 816 818
subst 799 739 797 802 819
refl 6
law 821
subst 798 6 797 820 822
subst 793 797 6 823 802
mp 792 796 824
mp 762 791 825
= 7 739
imp 827 44
all 828
imp 829 44
= 301 92
imp 831 44
all 832
imp 833 44
imp 128 309
imp 834 835
= 547 17
imp 837 44
all 838
imp 839 44
imp 63 551
imp 840 841
all 842
spec 80 6 249
spec 843 109 844
spec 836 775 845
mp 97 846 249
= 109 775
= 6 1
imp 849 128
spec 65 109 249
spec 850 775 851
= 1 739
spec 15 1 249
spec 14 147 854
refl 775
law 856
subst 853 775 148 855 857
= 739 1
+ 1 0
s 860
= 805 109
add0 1
law 863
refl 861
law 865
subst 862 860 1 864 866
addS 1 0
law 868
subst 859 861 109 867 869
subst 853 775 109 870 857
subst 849 775 148 855 871
subst 849 148 775 858 872
mp 848 852 873
mp 830 847 874
mp 758 826 875
mp 743 754 876
intro 877
gen 878
gen 879
mp 135 736 880
intro 881
spec 114 1 249
mp 108 883 249
= 547 67
imp 885 44
all 886
imp 887 44
spec 886 1 249
+ 542 5
= 890 1
= 1 67
+ 168 17
= 1 893
refl 82
law 895
subst 894 82 17 249 896
refl 17
law 898
subst 892 17 82 897 899
= 890 353
= 1 17
refl 5
law 903
subst 902 5 109 249 904
+ 1 67
+ 147 906
+ 67 109
+ 168 6
= 1 909
= 909 1
+ 67 148
+ 168 797
= 913 1
+ 147 68
+ 147 744
= 916 148
+ 1 168
= 353 918
spec 15 67 249
spec 919 1 920
refl 915
law 922
subst 917 68 906 921 923
+ 168 148
+ 147 353
= 925 926
+ 215 8
+ 5 554
= 928 929
all 930
spec 29 67 249
spec 931 147 932
spec 927 1 933
subst 914 915 907 924 934
= 909 353
refl 908
law 937
subst 936 109 148 872 938
subst 911 912 907 935 939
subst 910 908 907 940 938
+ 147 67
+ 942 1
+ 147 168
+ 944 5
= 945 1
+ 944 1
= 947 926
+ 797 1
+ 147 8
= 949 950
all 951
spec 23 147 249
spec 952 67 953
spec 948 1 954
subst 946 915 907 924 955
= 890 13
= 542 1
spec 919 147 920
= 1 776
= 776 1
+ 67 0
s 962
+ 168 0
s 964
= 965 109
add0 67
law 967
refl 963
law 969
subst 966 962 67 968 970
addS 67 0
law 972
subst 961 963 300 971 973
refl 763
law 975
subst 960 763 300 974 976
subst 958 763 942 959 977
refl 301
law 979
subst 957 300 942 978 980
subst 891 943 907 956 981
subst 891 907 908 941 982
subst 901 109 5 905 983
subst 891 82 17 900 984
mp 302 889 985
intro 986
mp 888 249 987
intro 988
gen 989
mp 112 884 990
intro 991
dne 992
mp 305 249 993
intro 994
= 67 1
= 67 68
subst 707 1 0 249 726
= 1 962
add0 17
law 1000
refl 806
law 1002
subst 999 806 17 1001 1003
subst 997 0 1 998 1004
subst 996 25 5 249 1005
mp 32 249 1006
intro 1007
dne 1008
mp 305 249 1009
intro 1010
mp 108 995 1011
intro 1012
dne 1013
mp 305 249 1014
intro 1015
gen 1016
mp 62 249 1017
intro 1018
dne 1019
intro 1020
intro 1021
gen 1022
gen 1023
mp 132 882 1024
intro 1025
= 8 92
imp 1027 44
all 1028
imp 1029 44
imp 143 1030
all 1031
imp 122 1032
all 1033
imp 52 44
= 8 0
imp 1036 44
all 1037
imp 1038 44
imp 1035 1039
all 1040
ind 122
mp 52 249 317
intro 1043
dne 1044
intro 1045
gen 1046
mp 1041 1042 1047
= 25 300
imp 1049 44
all 1050
imp 1051 44
= 8 542
imp 1053 44
all 1054
imp 1055 44
spec 99 1 249
spec 98 17 1057
imp 357 44
= 8 168
imp 1060 44
all 1061
imp 1062 44
imp 1059 1063
spec 1064 1 249
= 547 6
imp 1066 44
all 1067
imp 1068 44
imp 357 1069
spec 99 17 249
spec 1070 1 1071
mp 76 1072 249
subst 551 109 5 905 1073
mp 305 249 1074
intro 1075
mp 711 1065 1076
mp 715 1058 1077
subst 1056 109 5 905 1078
mp 1052 249 1079
intro 1080
gen 1081
mp 112 884 1082
intro 1083
dne 1084
mp 1030 249 1085
intro 1086
= 8 300
imp 1088 44
all 1089
imp 1090 44
spec 52 6 249
subst 1091 0 1 998 1092
mp 1030 249 1093
intro 1094
mp 108 1087 1095
intro 1096
dne 1097
intro 1098
gen 1099
intro 1100
gen 1101
mp 1034 1048 1102
mp 123 1026 1103
intro 1104
= 109 0
imp 1106 44
= 6 109
imp 1108 44
all 1109
imp 1110 44
imp 1107 1111
imp 114 1112
all 1113
= 0 0
imp 1115 44
= 0 109
imp 1117 44
all 1118
imp 1119 44
imp 1116 1120
ind 114
refl 0
law 1123
mp 1115 249 1124
intro 1125
dne 1126
intro 1127
mp 1121 1122 1128
= 109 109
spec 1109 1 249
refl 109
law 1132
mp 1130 1131 1133
intro 1134
intro 1135
intro 1136
gen 1137
mp 1114 1129 1138
mp 115 1105 1139
intro 1140
nz 1
law 1142
+ 5 109
= 1144 804
+ 1 6
= 1146 860
= 6 0
imp 1147 1148
+ 1 92
= 1150 13
= 92 5
imp 1151 1152
all 1153
spec 41 109 249
spec 1154 0 1155
spec 1149 5 1156
+ 17 6
= 1158 1
+ 92 5
= 1160 1
= 1 806
refl 804
law 1163
subst 1162 804 5 810 1164
subst 1161 5 804 1165 249
+ 147 13
= 1 1160
+ 147 17
+ 1169 5
= 1170 1
+ 147 18
= 1172 148
spec 800 1 801
refl 950
law 1175
subst 1173 8 13 1174 1176
+ 1169 1
+ 147 25
= 1178 1179
spec 952 5 953
spec 1180 1 1181
subst 1171 950 1167 1177 1182
= 1160 13
refl 7
law 1185
subst 1184 6 797 820 1186
subst 1161 949 1167 1183 1187
subst 1168 7 1167 1188 1186
+ 5 148
+ 17 797
= 1191 1
+ 17 148
= 1193 1179
+ 67 8
+ 5 68
= 1195 1196
all 1197
spec 29 5 249
spec 1198 147 1199
spec 1194 1 1200
subst 1192 950 1167 1177 1201
= 1158 25
refl 1144
law 1204
subst 1203 109 148 872 1205
subst 1159 1190 1167 1202 1206
subst 1159 1167 7 1189 1207
subst 1159 7 804 1166 1208
mp 1145 1157 1209
mp 1106 1143 1210
mp 44 249 1211
intro 1212
gen 1213
mp 103 249 1214
intro 1215
dne 1216
intro 1217
gen 1218
mp 106 1141 1219
intro 1220
spec 832 1 249
+ 300 5
= 1223 109
= 1 82
refl 25
law 1226
subst 1225 25 5 249 1227
subst 902 5 25 1228 904
= 1223 1
+ 147 37
s 25
s 82
= 1 1233
= 1233 1
+ 37 147
+ 5 67
+ 1237 147
= 1238 1
+ 1 1169
= 1190 950
spec 29 1 249
spec 28 147 1242
spec 1241 17 1243
+ 1 737
+ 5 763
= 1246 8
= 68 906
spec 15 17 249
spec 1248 147 1249
refl 1245
law 1251
subst 1247 737 1169 1250 1252
+ 1237 1
= 1254 1196
spec 23 1 249
spec 22 17 1256
spec 1255 147 1257
subst 1239 1245 1240 1253 1258
subst 1239 1240 1231 1244 1259
s 37
= 1 1238
+ 37 0
s 1263
+ 1237 0
s 1265
= 1266 109
add0 37
law 1268
refl 1264
law 1270
subst 1267 1263 37 1269 1271
addS 37 0
law 1273
subst 1239 1264 1261 1272 1274
refl 1236
law 1276
subst 1262 1236 1261 1275 1277
= 1233 109
spec 1248 1 1249
refl 1232
law 1281
subst 1279 25 37 1280 1282
subst 1235 1261 1236 1278 1283
subst 1235 1236 1231 1260 1284
subst 1234 1232 1231 1285 1282
+ 942 5
= 1287 1
+ 147 82
= 1289 148
refl 1179
law 1291
subst 1290 25 37 1280 1292
= 943 915
spec 952 17 953
spec 1294 1 1295
subst 1288 1179 1231 1293 1296
= 1223 13
= 300 1
= 1 763
= 763 1
= 963 109
refl 807
law 1303
subst 1302 806 17 1001 1304
addS 17 0
law 1306
subst 1301 807 92 1305 1307
refl 737
law 1309
subst 1300 737 92 1308 1310
subst 1299 737 1169 1250 1311
refl 93
law 1313
subst 1298 92 1169 1312 1314
subst 1230 1178 1231 1297 1315
subst 1230 1231 1232 1286 1316
subst 1224 25 5 1229 1317
mp 94 1222 1318
intro 1319
mp 834 249 1320
intro 1321
gen 1322
mp 62 249 1323
intro 1324
dne 1325
intro 1326
gen 1327
gen 1328
mp 100 1221 1329
intro 1330
= 353 67
imp 1332 44
all 1333
imp 1334 44
spec 1333 1 249
+ 68 5
= 1337 18
= 745 68
= 744 67
imp 1339 1340
+ 215 17
+ 1342 1
= 1343 8
= 1342 5
imp 1344 1345
all 1346
spec 35 68 249
spec 1347 17 1348
spec 1341 5 1349
+ 744 17
= 1351 1
+ 1 1237
+ 893 5
= 1 1354
= 1354 1
+ 17 168
+ 1357 5
= 1358 1
+ 5 906
spec 1198 1 1199
spec 27 67 1361
+ 17 744
= 1363 25
refl 1196
law 1365
subst 1364 68 906 921 1366
+ 1357 1
+ 17 353
= 1368 1369
= 83 1195
all 1371
spec 23 5 249
spec 1372 67 1373
spec 1370 1 1374
subst 1359 1196 1360 1367 1375
subst 1359 1360 1353 1362 1376
= 1354 13
spec 919 5 920
refl 83
law 1380
subst 1378 82 1237 1379 1381
subst 1356 1254 1353 1377 1382
subst 1355 83 1353 1383 1381
+ 906 5
+ 5 168
+ 1386 17
= 1387 1
+ 1 82
+ 5 893
= 1390 8
refl 1389
law 1392
subst 1391 82 1237 1379 1393
+ 1386 1
+ 5 353
= 1395 1396
spec 22 67 1256
spec 1397 5 1398
subst 1388 1389 1353 1394 1399
= 1351 37
refl 1337
law 1402
subst 1401 68 906 921 1403
subst 1352 1385 1353 1400 1404
subst 1352 1353 83 1384 1405
subst 1352 83 18 249 1406
mp 1338 1350 1407
mp 69 1336 1408
intro 1409
mp 1335 249 1410
intro 1411
gen 1412
mp 86 249 1413
intro 1414
dne 1415
intro 1416
gen 1417
gen 1418
gen 1419
mp 91 1331 1420
intro 1421
= 554 67
imp 1423 44
all 1424
imp 1425 44
+ 168 8
= 1427 17
spec 1424 8 249
+ 215 18
= 1430 1
= 1 744
refl 68
law 1433
subst 1432 68 17 249 1434
subst 892 17 68 1435 899
= 1430 13
= 1 168
= 1 1342
refl 744
law 1440
subst 1439 744 67 249 1441
refl 67
law 1443
subst 1438 67 744 1442 1444
+ 1 1386
+ 1342 5
= 1 1447
= 1447 1
+ 17 215
+ 1450 5
= 1451 1
+ 5 918
spec 27 168 1361
+ 215 5
+ 17 1455
= 1456 25
+ 1 215
= 554 1458
spec 15 168 249
spec 1459 1 1460
refl 1396
law 1462
subst 1457 353 918 1461 1463
+ 1450 1
+ 17 554
= 1465 1466
spec 1372 168 1373
spec 1467 1 1468
subst 1452 1396 1453 1464 1469
subst 1452 1453 1446 1454 1470
= 1447 13
spec 1459 5 1460
refl 745
law 1474
subst 1472 744 1386 1473 1475
subst 1449 1395 1446 1471 1476
subst 1448 745 1446 1477 1475
+ 168 13
+ 5 17
+ 215 1480
= 1481 1
+ 1 744
+ 5 1342
= 1484 8
refl 1483
law 1486
subst 1485 744 1386 1473 1487
+ 175 8
+ 175 1
+ 5 1490
= 1489 1491
all 1492
spec 29 168 249
spec 1493 1 1494
spec 930 5 1495
subst 1482 1483 1446 1488 1496
= 1430 554
refl 1427
law 1499
subst 1498 8 13 1174 1500
subst 1431 1479 1446 1497 1501
subst 1431 1446 745 1478 1502
subst 1437 744 67 1445 1503
subst 1431 68 17 1436 1504
mp 1428 1429 1505
intro 1506
mp 1426 249 1507
intro 1508
gen 1509
mp 71 249 1510
intro 1511
dne 1512
mp 526 249 1513
intro 1514
gen 1515
mp 71 249 1516
intro 1517
dne 1518
intro 1519
intro 1520
gen 1521
gen 1522
gen 1523
mp 81 1422 1524
intro 1525
= 804 1
spec 61 0 249
= 806 1
subst 1529 5 1 249 810
mp 1527 1528 1530
intro 1531
intro 1532
gen 1533
gen 1534
mp 66 1526 1535
intro 1536
= 775 109
spec 55 147 249
= 1 6
subst 1540 109 148 872 1133
subst 859 148 109 1541 855
mp 1538 1539 1542
intro 1543
gen 1544
mp 58 1537 1545
intro 1546
spec 50 1 249
spec 3 1 249
mp 3 1548 1549
intro 1550
gen 1551
mp 53 1547 1552
intro 1553
= 860 1
spec 45 0 249
mp 1555 1556 864
intro 1557
gen 1558
mp 48 1554 1559
intro 1560
= 68 25
= 67 17
imp 1562 1563
= 353 8
= 168 5
imp 1565 1566
all 1567
spec 35 17 249
spec 1568 5 1569
spec 1564 1 1570
= 82 1
= 1237 1
spec 14 5 854
subst 1573 13 8 1574 249
subst 1572 37 8 1575 1280
mp 31 1571 1576
intro 1577
gen 1578
gen 1579
gen 1580
mp 42 1561 1581
intro 1582
+ 17 109
= 1584 1144
imp 1585 32
imp 33 1586
all 1587
= 804 860
imp 1589 59
ind 33
subst 1529 860 1 864 249
subst 721 804 1 1592 1165
intro 1593
mp 1590 1591 1594
= 1232 9
inj 25 8
law 1597
+ 67 6
= 1599 1
addS 5 1
law 1601
subst 1600 1144 9 1602 249
= 1 1599
addS 17 1
law 1605
refl 1584
law 1607
subst 1604 1584 1232 1606 1608
subst 1235 1584 9 1603 1609
mp 1596 1598 1610
mp 31 249 1611
intro 1612
intro 1613
gen 1614
mp 1588 1595 1615
gen 1616
gen 1617
mp 36 1583 1618
intro 1619
+ 67 18
= 1621 1
+ 67 17
+ 1623 5
= 1624 1
+ 1480 1
+ 17 67
+ 1627 1
+ 17 68
= 1628 1629
spec 1372 17 1373
spec 1630 1 1631
= 1624 13
spec 1248 5 1249
refl 19
law 1635
subst 1633 18 1480 1634 1636
subst 1625 1626 26 1632 1637
= 1 1624
+ 1623 1
+ 67 25
= 1640 1641
= 745 1427
all 1643
spec 23 17 249
spec 1644 5 1645
spec 1642 1 1646
subst 1639 19 20 1647 1636
subst 1622 19 26 1638 1648
gen 1649
gen 1650
gen 1651
mp 30 1620 1652
intro 1653
+ 18 109
+ 17 1144
= 1655 1656
imp 21 1657
all 1658
+ 8 0
+ 5 860
= 1660 1661
ind 21
+ 18 0
= 1664 1
= 18 25
= 1 804
refl 860
law 1668
subst 1667 860 1 864 1669
refl 8
law 1671
subst 1666 1 860 1670 1672
add0 8
law 1674
subst 1665 8 1661 1673 1675
mp 1662 1663 1676
+ 1623 6
= 1678 1
s 19
s 1624
= 1681 1
s 20
s 1621
= 1684 1
+ 17 9
s 18
+ 67 1687
= 1688 68
= 1 1158
subst 1690 1144 9 1602 1205
refl 1686
law 1692
subst 1689 9 1144 1691 1693
= 1 1688
addS 17 8
law 1696
subst 1695 1686 1683 1697 1693
subst 1685 1686 1656 1694 1698
= 1681 109
refl 1680
law 1701
subst 1700 19 20 249 1702
subst 1682 1683 1656 1699 1703
addS 18 1
law 1705
subst 1679 1680 1656 1704 1706
intro 1707
gen 1708
mp 1659 1677 1709
gen 1710
gen 1711
mp 24 1654 1712
intro 1713
+ 109 5
= 1144 1715
imp 14 1716
all 1717
= 860 2
ind 14
+ 0 5
= 1 1721
refl 2
law 1723
subst 1722 2 1 1549 1724
subst 1527 1 2 1725 864
mp 1719 1720 1726
= 1687 1
s 13
+ 6 17
= 1 1730
spec 11 1 249
spec 10 5 1732
refl 1715
law 1734
subst 1731 1715 1729 1733 1735
= 1687 109
refl 9
law 1738
subst 1737 8 13 249 1739
subst 1728 1729 1715 1736 1740
subst 1159 9 1715 1741 1602
intro 1742
gen 1743
mp 1718 1727 1744
gen 1745
mp 16 1714 1746
intro 1747
+ 6 109
s 1144
= 1749 1750
imp 10 1751
all 1752
+ 109 0
= 1754 861
ind 10
+ 6 0
= 1757 1
subst 1108 1 860 1670 1133
add0 109
law 1760
subst 1758 109 861 1759 1761
mp 1755 1756 1762
+ 92 6
= 1764 1
s 7
s 1160
= 1767 1
s 9
s 1687
= 1770 109
refl 1769
law 1772
subst 1771 9 1144 1691 1773
= 1767 109
refl 1766
law 1776
subst 1775 7 9 249 1777
subst 1768 1769 1750 1774 1778
addS 6 1
law 1780
subst 1765 1766 1750 1779 1781
intro 1782
gen 1783
mp 1753 1763 1784
gen 1785
mp 12 1748 1786
intro 1787
+ 0 109
= 1789 109
imp 3 1790
all 1791
+ 0 0
= 1793 0
ind 3
add0 0
law 1796
mp 1794 1795 1797
+ 0 6
= 1799 1
s 2
s 1721
= 1802 109
refl 1801
law 1804
subst 1803 2 1 249 1805
addS 0 1
law 1807
subst 1800 1801 109 1806 1808
intro 1809
gen 1810
mp 1792 1798 1811
mp 4 1788 1812"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellApproxMleastLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((n4 * n4) = ((n0 * (n5 * n5)) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, ((n2 + n4) = n1)) ∧ (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ ((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0)))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) ∧ ((n4 * n4) = ((n0 * (n5 * n5)) + (Nat.succ 0))))) → (∃ n5 : Nat, ((n2 + n5) = n4))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end PellApproxMleastLinked
