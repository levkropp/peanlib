import Replay

namespace PellApproxRinductLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
* 0 0
s 1
v n0
+ 2 3
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
s 5
+ 11 3
s 0
* 13 13
= 12 14
imp 15 7
all 16
imp 17 7
z
s 19
+ 20 3
v n1
= 21 22
imp 23 7
all 24
imp 25 7
* 22 22
* 3 3
* 0 28
= 27 29
s 22
+ 31 3
= 32 0
imp 33 7
all 34
imp 35 7
v n5
* 37 28
= 27 38
imp 39 7
imp 36 40
imp 41 7
imp 42 7
imp 26 43
imp 44 7
imp 45 7
all 46
imp 47 7
imp 48 7
all 49
imp 50 7
imp 30 51
imp 26 52
imp 18 53
imp 10 54
all 55
all 56
all 57
all 58
s 27
+ 60 3
v n2
= 61 62
imp 63 7
all 64
imp 65 7
s 62
+ 67 3
* 31 31
= 68 69
imp 70 7
all 71
imp 72 7
= 21 62
imp 74 7
all 75
imp 76 7
* 0 27
= 28 78
imp 79 7
imp 77 80
all 81
all 82
imp 73 83
imp 66 84
all 85
all 86
imp 59 87"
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
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
+ 62 5
+ 77 1
= 78 18
imp 79 44
all 80
imp 81 44
imp 82 67
all 83
all 84
all 85
= 7 5
imp 87 44
all 88
imp 89 44
imp 90 44
all 91
s 17
+ 93 1
= 94 6
imp 95 44
all 96
imp 97 44
imp 98 58
all 99
all 100
* 62 62
s 102
+ 103 1
v n4
= 104 105
imp 106 44
all 107
imp 108 44
s 105
+ 110 1
s 62
* 112 112
= 111 113
imp 114 44
all 115
imp 116 44
s 0
+ 118 1
= 119 5
imp 120 44
all 121
imp 122 44
* 5 5
* 1 1
* 62 125
= 124 126
= 7 62
imp 128 44
all 129
imp 130 44
v n5
* 132 125
= 124 133
imp 134 44
imp 131 135
imp 136 44
imp 137 44
imp 123 138
imp 139 44
imp 140 44
all 141
imp 142 44
imp 143 44
all 144
imp 145 44
imp 127 146
imp 123 147
imp 117 148
imp 109 149
all 150
all 151
all 152
all 153
imp 154 154
= 7 17
imp 156 44
all 157
imp 158 44
= 119 17
imp 160 44
all 161
imp 162 44
* 105 124
= 125 164
imp 165 44
imp 163 166
all 167
imp 159 168
all 169
all 170
= 7 6
imp 172 44
all 173
imp 174 44
= 7 93
imp 176 44
all 177
imp 178 44
imp 179 168
* 132 124
= 125 181
imp 182 44
imp 163 183
all 184
imp 159 185
all 186
s 1
hyp
spec 187 188 189
spec 180 1 190
spec 47 188 189
mp 175 191 192
gen 193
intro 194
all 180
imp 170 196
all 197
= 7 0
imp 199 44
all 200
imp 201 44
* 62 124
= 125 203
imp 204 44
imp 163 205
all 206
imp 202 207
all 208
ind 170
spec 91 1 189
= 94 0
imp 212 44
all 213
imp 214 44
= 94 5
imp 216 44
all 217
imp 218 44
imp 52 219
imp 215 220
+ 112 1
= 222 17
imp 223 44
all 224
imp 225 44
= 222 5
imp 227 44
all 228
imp 229 44
imp 58 230
imp 226 231
all 232
spec 75 188 189
spec 233 0 234
spec 221 1 235
mp 202 236 189
spec 52 1 189
mp 52 237 238
mp 90 211 239
intro 240
dne 241
intro 242
gen 243
mp 209 210 244
= 7 105
imp 246 44
all 247
imp 248 44
v n6
* 250 125
= 124 251
imp 252 44
imp 249 253
imp 254 44
imp 255 44
imp 123 256
imp 257 44
imp 258 44
all 259
imp 260 44
imp 261 44
all 262
s 132
+ 264 1
* 110 110
= 265 266
imp 267 44
all 268
imp 269 44
* 105 105
s 271
+ 272 1
= 273 132
imp 274 44
all 275
imp 276 44
* 132 132
s 278
+ 279 1
= 280 250
imp 281 44
all 282
imp 283 44
s 250
+ 285 1
* 264 264
= 286 287
imp 288 44
all 289
imp 290 44
v n7
* 292 125
= 124 293
imp 294 44
imp 131 295
imp 296 44
imp 297 44
imp 123 298
imp 299 44
imp 300 44
all 301
imp 302 44
imp 303 44
all 304
imp 305 44
imp 134 306
imp 123 307
imp 291 308
imp 284 309
* 250 250
s 311
+ 312 1
= 313 292
imp 314 44
all 315
imp 316 44
s 292
+ 318 1
* 285 285
= 319 320
imp 321 44
all 322
imp 323 44
v n8
* 325 125
= 124 326
imp 327 44
imp 131 328
imp 329 44
imp 330 44
imp 123 331
imp 332 44
imp 333 44
all 334
imp 335 44
imp 336 44
all 337
imp 338 44
imp 252 339
imp 123 340
imp 324 341
imp 317 342
all 343
= 104 325
imp 345 44
all 346
imp 347 44
s 325
+ 349 1
= 350 113
imp 351 44
all 352
imp 353 44
v n9
* 355 125
= 124 356
imp 357 44
imp 131 358
imp 359 44
imp 360 44
imp 123 361
imp 362 44
imp 363 44
all 364
imp 365 44
imp 366 44
all 367
imp 368 44
imp 294 369
imp 123 370
imp 354 371
imp 348 372
all 373
all 374
mp 154 189 189
spec 153 105 376
spec 375 62 377
spec 344 1 378
spec 310 5 379
mp 277 380 189
mp 270 381 189
mp 163 382 189
mp 165 383 189
* 292 124
= 125 385
imp 386 44
imp 163 387
= 7 132
imp 389 44
all 390
imp 391 44
* 325 124
= 125 393
imp 394 44
imp 163 395
all 396
imp 392 397
spec 398 1 189
mp 249 399 189
spec 388 5 400
mp 123 401 189
mp 252 402 189
intro 403
mp 252 189 189
intro 405
intro 406
mp 254 189 407
intro 408
dne 409
mp 252 404 410
intro 411
mp 249 189 189
intro 413
intro 414
mp 254 189 415
intro 416
dne 417
mp 249 412 418
intro 419
mp 255 189 189
intro 421
intro 422
mp 257 189 423
intro 424
dne 425
mp 255 420 426
intro 427
mp 123 189 189
intro 429
intro 430
mp 257 189 431
intro 432
dne 433
mp 123 428 434
intro 435
mp 258 436 189
mp 44 189 437
intro 438
gen 439
mp 260 189 440
intro 441
dne 442
mp 44 189 443
intro 444
gen 445
mp 263 384 446
intro 447
dne 448
intro 449
intro 450
gen 451
intro 452
* 250 124
= 125 454
imp 455 44
imp 163 456
all 457
imp 249 458
spec 459 1 189
= 25 62
imp 461 44
all 462
imp 463 44
= 94 62
imp 465 44
all 466
imp 467 44
imp 71 219
imp 468 469
spec 233 5 234
spec 470 17 471
mp 159 472 189
= 94 112
imp 474 44
all 475
imp 476 44
= 222 6
imp 478 44
all 479
imp 480 44
imp 481 71
spec 100 5 189
spec 482 17 483
mp 477 484 189
mp 464 473 485
mp 131 460 486
intro 487
gen 488
mp 187 453 489
intro 490
gen 491
intro 492
gen 493
mp 198 245 494
mp 171 195 495
intro 496
intro 497
gen 498
gen 499
intro 500
intro 501
intro 189
mp 155 502 503
intro 504
+ 17 118
+ 506 1
+ 5 118
= 507 508
imp 509 44
all 510
imp 511 44
+ 105 5
+ 513 1
= 514 18
imp 515 44
all 516
imp 517 44
+ 105 1
= 519 17
imp 520 44
all 521
imp 522 44
imp 518 523
all 524
spec 85 5 189
spec 525 1 526
spec 83 118 527
= 94 508
imp 529 44
all 530
imp 531 44
= 507 93
imp 533 44
all 534
imp 535 44
+ 62 118
+ 537 1
= 538 112
imp 539 44
all 540
imp 541 44
= 538 5
imp 543 44
all 544
imp 545 44
imp 230 546
imp 542 547
+ 1 118
+ 105 118
+ 550 1
= 551 17
imp 552 44
all 553
imp 554 44
= 551 5
imp 556 44
all 557
imp 558 44
imp 58 559
imp 555 560
all 561
spec 75 508 189
spec 562 6 563
spec 548 549 564
= 508 6
= 506 1
imp 567 546
spec 60 508 189
spec 568 6 569
+ 118 5
= 1 93
= 93 1
= 25 37
spec 15 5 189
spec 574 118 575
= 1 506
+ 5 0
s 578
+ 17 0
s 580
= 581 188
add0 5
law 583
refl 579
law 585
subst 582 578 5 584 586
addS 5 0
law 588
subst 567 579 6 587 589
refl 508
law 591
subst 577 508 6 590 592
subst 573 508 571 576 593
refl 6
law 595
subst 572 6 571 594 596
subst 567 571 6 597 576
mp 566 570 598
mp 536 565 599
= 7 508
imp 601 44
all 602
imp 603 44
= 222 93
imp 605 44
all 606
imp 607 44
imp 219 230
imp 608 609
= 111 17
imp 611 44
all 612
imp 613 44
= 111 5
imp 615 44
all 616
imp 617 44
imp 58 618
imp 614 619
all 620
spec 75 6 189
spec 621 188 622
spec 610 549 623
mp 98 624 189
= 188 549
= 6 1
imp 627 219
spec 60 188 189
spec 628 549 629
= 1 508
spec 15 1 189
spec 14 118 632
refl 549
law 634
subst 631 549 119 633 635
= 508 1
+ 1 0
s 638
= 579 188
add0 1
law 641
refl 639
law 643
subst 640 638 1 642 644
addS 1 0
law 646
subst 637 639 188 645 647
subst 631 549 188 648 635
subst 627 549 119 633 649
subst 627 119 549 636 650
mp 626 630 651
mp 604 625 652
mp 532 600 653
mp 512 528 654
intro 655
gen 656
gen 657
mp 101 505 658
intro 659
= 188 0
nz 1
law 662
+ 5 188
= 664 578
+ 1 6
= 666 638
= 6 0
imp 667 668
+ 1 93
= 670 13
= 93 5
imp 671 672
all 673
spec 41 188 189
spec 674 0 675
spec 669 5 676
+ 17 6
= 678 1
+ 93 5
= 680 1
= 1 580
refl 578
law 683
subst 682 578 5 584 684
subst 681 5 578 685 189
+ 118 13
= 1 680
+ 571 1
+ 118 17
+ 690 5
= 691 1
+ 118 8
+ 118 18
= 694 119
spec 574 1 575
refl 693
law 697
subst 695 8 13 696 698
+ 690 1
+ 118 25
= 700 701
= 689 693
all 703
spec 23 118 189
spec 704 5 705
spec 702 1 706
subst 692 693 687 699 707
= 680 13
refl 7
law 710
subst 709 6 571 594 711
subst 681 689 687 708 712
subst 688 7 687 713 711
+ 5 119
+ 17 571
= 716 1
+ 17 119
= 718 701
+ 62 8
+ 5 63
= 720 721
all 722
spec 29 5 189
spec 723 118 724
spec 719 1 725
subst 717 693 687 699 726
= 678 25
refl 664
law 729
subst 728 188 119 650 730
subst 679 715 687 727 731
subst 679 687 7 714 732
subst 679 7 578 686 733
mp 665 677 734
mp 661 663 735
mp 44 189 736
intro 737
gen 738
mp 89 189 739
intro 740
dne 741
intro 742
gen 743
mp 92 660 744
intro 745
= 519 62
imp 747 44
all 748
imp 749 44
spec 748 1 189
+ 63 5
= 752 18
= 514 63
= 513 62
imp 754 755
+ 132 17
+ 757 1
= 758 8
= 757 5
imp 759 760
all 761
spec 35 63 189
spec 762 17 763
spec 756 5 764
+ 513 17
= 766 1
+ 5 62
+ 1 768
+ 105 17
+ 770 5
= 1 771
= 771 1
+ 768 1
+ 17 105
+ 775 5
= 776 1
+ 1 62
+ 5 778
spec 723 1 724
spec 27 62 780
+ 17 513
= 782 25
+ 1 105
= 519 784
spec 15 62 189
spec 785 1 786
refl 721
law 788
subst 783 63 778 787 789
+ 775 1
+ 17 519
= 791 792
= 78 720
all 794
spec 23 5 189
spec 795 62 796
spec 793 1 797
subst 777 721 779 790 798
subst 777 779 769 781 799
= 771 13
spec 785 5 786
refl 78
law 803
subst 801 77 768 802 804
subst 773 774 769 800 805
subst 772 78 769 806 804
+ 778 5
+ 5 105
+ 809 17
= 810 1
+ 1 77
+ 5 770
= 813 8
refl 812
law 815
subst 814 77 768 802 816
+ 809 1
+ 5 519
= 818 819
spec 23 1 189
spec 22 62 821
spec 820 5 822
subst 811 812 769 817 823
= 766 37
refl 752
law 826
subst 825 63 778 787 827
subst 767 808 769 824 828
subst 767 769 78 807 829
subst 767 78 18 189 830
mp 753 765 831
mp 64 751 832
intro 833
mp 750 189 834
intro 835
gen 836
mp 81 189 837
intro 838
dne 839
intro 840
gen 841
gen 842
gen 843
mp 86 746 844
intro 845
+ 132 1
= 847 62
imp 848 44
all 849
imp 850 44
+ 105 8
= 852 17
spec 849 8 189
+ 132 18
= 855 1
= 1 62
= 1 513
refl 63
law 859
subst 858 63 17 189 860
refl 17
law 862
subst 857 17 63 861 863
= 855 13
= 1 105
= 1 757
refl 513
law 868
subst 867 513 62 189 869
refl 62
law 871
subst 866 62 513 870 872
+ 1 809
+ 757 5
= 1 875
= 875 1
+ 17 132
+ 878 5
= 879 1
+ 5 784
spec 27 105 780
+ 132 5
+ 17 883
= 884 25
+ 1 132
= 847 886
spec 15 105 189
spec 887 1 888
refl 819
law 890
subst 885 519 784 889 891
+ 878 1
+ 17 847
= 893 894
spec 795 105 796
spec 895 1 896
subst 880 819 881 892 897
subst 880 881 874 882 898
= 875 13
spec 887 5 888
refl 514
law 902
subst 900 513 809 901 903
subst 877 818 874 899 904
subst 876 514 874 905 903
+ 105 13
+ 5 17
+ 132 908
= 909 1
+ 1 513
+ 5 757
= 912 8
refl 911
law 914
subst 913 513 809 901 915
+ 132 8
+ 5 847
= 917 918
+ 250 8
+ 250 1
+ 5 921
= 920 922
all 923
spec 29 105 189
spec 924 1 925
spec 919 5 926
subst 910 911 874 916 927
= 855 847
refl 852
law 930
subst 929 8 13 696 931
subst 856 907 874 928 932
subst 856 874 514 906 933
subst 865 513 62 873 934
subst 856 63 17 864 935
mp 853 854 936
intro 937
mp 851 189 938
intro 939
gen 940
mp 66 189 941
intro 942
dne 943
mp 523 189 944
intro 945
gen 946
mp 66 189 947
intro 948
dne 949
intro 950
intro 951
gen 952
gen 953
gen 954
mp 76 846 955
intro 956
= 578 1
spec 56 0 189
= 580 1
subst 960 5 1 189 584
mp 958 959 961
intro 962
intro 963
gen 964
gen 965
mp 61 957 966
intro 967
spec 50 1 189
spec 3 1 189
mp 3 969 970
intro 971
gen 972
mp 53 968 973
intro 974
= 638 1
spec 45 0 189
mp 976 977 642
intro 978
gen 979
mp 48 975 980
intro 981
= 63 25
= 62 17
imp 983 984
= 519 8
= 105 5
imp 986 987
all 988
spec 35 17 189
spec 989 5 990
spec 985 1 991
= 77 1
= 768 1
spec 14 5 632
subst 994 13 8 995 189
= 63 778
spec 15 17 189
spec 997 1 998
subst 993 37 8 996 999
mp 31 992 1000
intro 1001
gen 1002
gen 1003
gen 1004
mp 42 982 1005
intro 1006
+ 17 188
= 1008 664
imp 1009 32
imp 33 1010
all 1011
= 578 638
imp 1013 54
ind 33
= 17 1
subst 960 638 1 642 189
subst 1016 578 1 1017 685
intro 1018
mp 1014 1015 1019
s 25
= 1021 9
inj 25 8
law 1023
s 77
= 1025 1
+ 62 6
= 1027 1
addS 5 1
law 1029
subst 1028 664 9 1030 189
= 1 1027
addS 17 1
law 1033
refl 1008
law 1035
subst 1032 1008 1021 1034 1036
subst 1026 1008 9 1031 1037
mp 1022 1024 1038
mp 31 189 1039
intro 1040
intro 1041
gen 1042
mp 1012 1020 1043
gen 1044
gen 1045
mp 36 1007 1046
intro 1047
+ 62 18
= 1049 1
+ 62 17
+ 1051 5
= 1052 1
+ 908 1
+ 17 62
+ 1055 1
+ 17 63
= 1056 1057
spec 795 17 796
spec 1058 1 1059
= 1052 13
spec 997 5 998
refl 19
law 1063
subst 1061 18 908 1062 1064
subst 1053 1054 26 1060 1065
= 1 1052
+ 1051 1
+ 62 25
= 1068 1069
= 514 852
all 1071
spec 23 17 189
spec 1072 5 1073
spec 1070 1 1074
subst 1067 19 20 1075 1064
subst 1050 19 26 1066 1076
gen 1077
gen 1078
gen 1079
mp 30 1048 1080
intro 1081
+ 18 188
+ 17 664
= 1083 1084
imp 21 1085
all 1086
+ 8 0
+ 5 638
= 1088 1089
ind 21
+ 18 0
= 1092 1
= 18 25
= 1 578
refl 638
law 1096
subst 1095 638 1 642 1097
refl 8
law 1099
subst 1094 1 638 1098 1100
add0 8
law 1102
subst 1093 8 1089 1101 1103
mp 1090 1091 1104
+ 1051 6
= 1106 1
s 19
s 1052
= 1109 1
s 20
s 1049
= 1112 1
+ 17 9
s 18
+ 62 1115
= 1116 63
= 1 678
subst 1118 664 9 1030 730
refl 1114
law 1120
subst 1117 9 664 1119 1121
= 1 1116
addS 17 8
law 1124
subst 1123 1114 1111 1125 1121
subst 1113 1114 1084 1122 1126
= 1109 188
refl 1108
law 1129
subst 1128 19 20 189 1130
subst 1110 1111 1084 1127 1131
addS 18 1
law 1133
subst 1107 1108 1084 1132 1134
intro 1135
gen 1136
mp 1087 1105 1137
gen 1138
gen 1139
mp 24 1082 1140
intro 1141
+ 188 5
= 664 1143
imp 14 1144
all 1145
= 638 2
ind 14
+ 0 5
= 1 1149
refl 2
law 1151
subst 1150 2 1 970 1152
subst 958 1 2 1153 642
mp 1147 1148 1154
= 1115 1
s 13
+ 6 17
= 1 1158
spec 11 1 189
spec 10 5 1160
refl 1143
law 1162
subst 1159 1143 1157 1161 1163
= 1115 188
refl 9
law 1166
subst 1165 8 13 189 1167
subst 1156 1157 1143 1164 1168
subst 679 9 1143 1169 1030
intro 1170
gen 1171
mp 1146 1155 1172
gen 1173
mp 16 1142 1174
intro 1175
+ 6 188
s 664
= 1177 1178
imp 10 1179
all 1180
+ 188 0
= 1182 639
ind 10
+ 6 0
= 1185 1
= 6 188
refl 188
law 1188
subst 1187 1 638 1098 1189
add0 188
law 1191
subst 1186 188 639 1190 1192
mp 1183 1184 1193
+ 93 6
= 1195 1
s 7
s 680
= 1198 1
s 9
s 1115
= 1201 188
refl 1200
law 1203
subst 1202 9 664 1119 1204
= 1198 188
refl 1197
law 1207
subst 1206 7 9 189 1208
subst 1199 1200 1178 1205 1209
addS 6 1
law 1211
subst 1196 1197 1178 1210 1212
intro 1213
gen 1214
mp 1181 1194 1215
gen 1216
mp 12 1176 1217
intro 1218
+ 0 188
= 1220 188
imp 3 1221
all 1222
+ 0 0
= 1224 0
ind 3
add0 0
law 1227
mp 1225 1226 1228
+ 0 6
= 1230 1
s 2
s 1149
= 1233 188
refl 1232
law 1235
subst 1234 2 1 189 1236
addS 0 1
law 1238
subst 1231 1232 188 1237 1239
intro 1240
gen 1241
mp 1223 1229 1242
mp 4 1219 1243"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellApproxRinductLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (n1 * n1)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((n2 * n2) = (n0 * (n3 * n3))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → (((n4 * n4) = (n0 * (n5 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (n1 * n1)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((n3 * n3) = (n0 * (n2 * n2))) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (n1 * n1)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n0) + n4) = ((Nat.succ n1) * (Nat.succ n1)))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) → (((n2 * n2) = (n0 * (n3 * n3))) → (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ ((n4 * n4) = (n0 * (n5 * n5))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (n1 * n1)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1)))) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (((n3 * n3) = (n0 * (n2 * n2))) → False))))))))) :=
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
end PellApproxRinductLinked
