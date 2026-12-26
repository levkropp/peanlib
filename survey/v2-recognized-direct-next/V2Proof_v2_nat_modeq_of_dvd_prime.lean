import RootRoundingReplay

namespace V2Proof_v2_nat_modeq_of_dvd_prime
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
+ 9 1
= 10 0
imp 11 5
all 12
imp 13 5
imp 14 4
= 2 9
imp 16 5
all 17
imp 18 5
z
= 1 20
imp 19 21
imp 22 5
imp 15 23
imp 24 5
v n4
* 26 1
= 27 3
imp 28 5
all 29
imp 30 5
imp 25 31
all 32
* 26 3
+ 9 34
+ 0 27
= 35 36
imp 37 5
all 38
imp 39 5
imp 40 5
all 41
imp 42 5
imp 33 43
imp 8 44
all 45
all 46
all 47"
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
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
v n3
+ 49 1
= 50 17
imp 51 44
all 52
imp 53 44
= 25 5
imp 55 44
all 56
imp 57 44
= 50 5
imp 59 44
all 60
imp 61 44
imp 58 62
imp 54 63
all 64
all 65
all 66
s 17
+ 68 1
= 69 6
imp 70 44
all 71
imp 72 44
imp 58 73
all 74
all 75
= 7 5
imp 77 44
all 78
imp 79 44
imp 80 44
all 81
= 1 0
imp 83 44
s 1
= 5 85
imp 86 44
all 87
imp 88 44
imp 84 89
all 90
imp 58 44
= 8 17
imp 93 44
all 94
imp 95 44
imp 92 96
all 97
all 98
= 5 1
imp 100 44
= 69 5
imp 102 44
all 103
imp 104 44
imp 101 105
imp 58 106
all 107
all 108
imp 96 100
imp 58 110
all 111
all 112
= 25 49
imp 114 44
all 115
imp 116 44
imp 117 93
imp 54 83
imp 119 44
imp 118 120
imp 121 44
imp 122 44
all 123
imp 124 44
all 125
all 126
imp 54 55
imp 117 83
imp 129 44
imp 128 130
imp 131 44
imp 132 44
all 133
hyp
spec 126 1 135
spec 125 5 136
v n4
v n5
* 139 5
+ 138 140
* 139 1
+ 49 142
= 141 143
imp 144 44
all 145
imp 146 44
imp 147 44
all 148
imp 149 44
* 138 1
= 151 5
imp 152 44
all 153
+ 138 1
= 155 49
imp 156 44
all 157
imp 158 44
imp 159 51
= 50 138
imp 161 44
all 162
imp 163 44
imp 164 83
imp 165 44
imp 160 166
imp 167 44
= 142 5
imp 169 44
all 170
imp 171 44
imp 168 172
spec 173 1 135
mp 132 174 135
v n6
* 176 5
+ 139 177
* 176 1
+ 138 179
= 178 180
imp 181 44
all 182
imp 183 44
imp 184 44
all 185
imp 186 44
spec 185 1 135
+ 49 151
* 138 0
+ 17 190
= 189 191
spec 145 0 135
= 141 1
+ 49 5
+ 138 17
= 196 1
* 139 0
+ 49 198
= 1 199
= 199 1
+ 17 0
add0 17
law 203
= 199 50
mul0 138
law 206
refl 191
law 208
subst 205 190 0 207 209
subst 201 202 17 204 210
subst 200 191 17 211 209
= 195 17
imp 159 213
= 5 0
imp 164 215
imp 216 44
imp 214 217
mp 214 135 135
intro 219
intro 220
mp 218 135 221
intro 222
dne 223
mp 159 224 135
subst 197 17 191 212 225
= 141 155
refl 189
law 228
subst 227 151 5 135 229
subst 194 195 191 226 230
mp 192 193 231
intro 232
mp 147 188 233
intro 234
mp 187 135 235
intro 236
gen 237
mp 154 175 238
intro 239
dne 240
mp 150 135 241
intro 242
gen 243
mp 134 137 244
intro 245
dne 246
intro 247
intro 248
gen 249
gen 250
gen 251
intro 252
imp 62 44
= 8 49
imp 255 44
all 256
imp 257 44
imp 254 258
spec 98 5 135
spec 259 1 260
mp 92 261 135
imp 164 114
imp 159 83
imp 264 44
imp 263 265
imp 266 44
imp 267 44
all 268
imp 269 44
spec 268 1 135
intro 135
mp 118 135 272
mp 54 135 135
intro 274
dne 275
intro 276
mp 119 273 277
intro 278
mp 122 271 279
intro 280
mp 270 135 281
intro 282
gen 283
mp 95 262 284
intro 285
dne 286
mp 125 135 287
intro 288
+ 1 0
= 290 5
imp 96 291
= 0 0
imp 58 293
imp 294 44
imp 292 295
imp 296 44
spec 123 0 135
+ 5 0
= 299 1
spec 112 1 135
spec 111 5 301
mp 96 302 135
mp 58 303 135
add0 1
law 305
subst 300 1 5 304 306
intro 307
mp 292 135 308
refl 0
law 310
intro 311
mp 294 309 312
intro 313
mp 297 298 314
intro 315
mp 125 135 316
intro 317
mp 92 289 318
intro 319
dne 320
gen 321
gen 322
mp 127 253 323
intro 324
= 69 17
imp 326 44
all 327
imp 328 44
spec 81 5 135
s 49
+ 331 1
= 332 17
imp 333 44
all 334
imp 335 44
= 332 5
imp 337 44
all 338
imp 339 44
imp 58 340
imp 336 341
s 138
+ 343 1
= 344 17
imp 345 44
all 346
imp 347 44
= 344 5
imp 349 44
all 350
imp 351 44
imp 58 352
imp 348 353
all 354
spec 66 6 135
spec 355 1 356
spec 342 5 357
= 17 1
imp 359 44
imp 360 340
imp 62 361
spec 108 5 135
spec 362 1 363
mp 58 364 135
mp 101 365 135
mp 105 358 366
mp 96 367 135
mp 329 330 368
intro 369
dne 370
intro 371
intro 372
gen 373
gen 374
mp 113 325 375
intro 376
spec 90 1 135
mp 84 378 135
= 344 49
imp 380 44
all 381
imp 382 44
spec 381 1 135
+ 343 5
= 385 1
= 1 49
= 1 196
refl 195
law 389
subst 388 195 17 135 390
refl 17
law 392
subst 387 17 195 391 393
= 385 155
= 1 17
refl 5
law 397
subst 396 5 85 135 398
s 0
+ 1 49
+ 400 401
+ 49 85
+ 138 6
= 1 404
= 404 1
+ 400 1
+ 49 407
+ 400 5
+ 138 409
= 410 1
+ 400 50
+ 138 5
+ 400 413
= 414 407
+ 1 138
= 155 416
spec 15 49 135
spec 417 1 418
refl 412
law 420
subst 415 50 401 419 421
+ 138 407
+ 400 155
= 423 424
+ 139 8
+ 139 1
+ 5 427
= 426 428
all 429
spec 29 49 135
spec 430 400 431
spec 425 1 432
subst 411 412 402 422 433
= 404 155
= 6 1
+ 1 400
spec 15 1 135
spec 14 400 438
+ 5 400
= 1 440
= 440 1
s 290
s 299
= 444 85
refl 443
law 446
subst 445 290 1 306 447
addS 1 0
law 449
subst 442 443 85 448 450
refl 437
law 452
subst 441 437 85 451 453
subst 436 437 407 439 454
refl 403
law 456
subst 435 85 407 455 457
subst 406 408 402 434 458
subst 405 403 402 459 457
+ 400 49
+ 461 1
+ 400 138
+ 463 5
= 464 1
+ 463 1
= 466 424
+ 409 1
+ 400 8
= 468 469
all 470
spec 23 400 135
spec 471 49 472
spec 467 1 473
subst 465 412 402 422 474
= 385 13
= 343 1
+ 49 400
spec 417 400 418
+ 138 400
= 1 480
= 480 1
+ 49 0
s 483
+ 138 0
s 485
= 486 85
add0 49
law 488
refl 484
law 490
subst 487 483 49 489 491
addS 49 0
law 493
subst 482 484 331 492 494
refl 478
law 496
subst 481 478 331 495 497
subst 477 478 461 479 498
refl 332
law 500
subst 476 331 461 499 501
subst 386 462 402 475 502
subst 386 402 403 460 503
subst 395 85 5 399 504
subst 386 195 17 394 505
mp 333 384 506
intro 507
mp 383 135 508
intro 509
gen 510
mp 88 379 511
intro 512
dne 513
mp 336 135 514
intro 515
= 49 1
= 49 50
= 1 5
refl 1
law 520
subst 519 1 0 135 521
= 1 483
refl 202
law 524
subst 523 202 17 204 525
subst 518 0 1 522 526
subst 517 25 5 135 527
mp 32 135 528
intro 529
dne 530
mp 336 135 531
intro 532
mp 84 516 533
intro 534
dne 535
mp 336 135 536
intro 537
gen 538
mp 57 135 539
intro 540
dne 541
intro 542
intro 543
gen 544
gen 545
mp 109 377 546
intro 547
imp 105 44
= 8 68
imp 550 44
all 551
imp 552 44
imp 549 553
all 554
imp 98 555
all 556
imp 47 44
= 8 0
imp 559 44
all 560
imp 561 44
imp 558 562
all 563
ind 98
spec 47 1 135
mp 47 135 566
intro 567
dne 568
intro 569
gen 570
mp 564 565 571
= 25 331
imp 573 44
all 574
imp 575 44
= 8 343
imp 577 44
all 578
imp 579 44
spec 75 1 135
spec 74 17 581
= 155 5
imp 583 44
all 584
imp 585 44
imp 586 44
= 8 138
imp 588 44
all 589
imp 590 44
imp 587 591
spec 592 1 135
= 344 6
imp 594 44
all 595
imp 596 44
imp 586 597
spec 75 17 135
spec 598 1 599
mp 62 600 135
subst 352 85 5 399 601
mp 336 135 602
intro 603
mp 254 593 604
mp 258 582 605
subst 580 85 5 399 606
mp 576 135 607
intro 608
gen 609
mp 88 379 610
intro 611
dne 612
mp 553 135 613
intro 614
= 8 331
imp 616 44
all 617
imp 618 44
spec 47 6 135
subst 619 0 1 522 620
mp 553 135 621
intro 622
mp 84 615 623
intro 624
dne 625
intro 626
gen 627
intro 628
gen 629
mp 557 572 630
mp 99 548 631
intro 632
= 85 0
imp 634 44
= 6 85
imp 636 44
all 637
imp 638 44
imp 635 639
imp 90 640
all 641
imp 293 44
= 0 85
imp 644 44
all 645
imp 646 44
imp 643 647
ind 90
mp 293 135 311
intro 650
dne 651
intro 652
mp 648 649 653
= 85 85
spec 637 1 135
refl 85
law 657
mp 655 656 658
intro 659
intro 660
intro 661
gen 662
mp 642 654 663
mp 91 633 664
intro 665
nz 1
law 667
+ 5 85
= 669 299
+ 1 6
= 671 290
= 6 0
imp 672 673
+ 1 68
= 675 13
= 68 5
imp 676 677
all 678
spec 41 85 135
spec 679 0 680
spec 674 5 681
+ 17 6
= 683 1
+ 68 5
= 685 1
= 1 202
add0 5
law 688
refl 299
law 690
subst 687 299 5 689 691
subst 686 5 299 692 135
+ 400 13
= 1 685
+ 400 17
+ 696 5
= 697 1
+ 400 18
= 699 407
= 25 37
spec 15 5 135
spec 701 1 702
refl 469
law 704
subst 700 8 13 703 705
+ 696 1
+ 400 25
= 707 708
spec 471 5 472
spec 709 1 710
subst 698 469 694 706 711
= 685 13
= 68 1
spec 701 400 702
+ 17 400
= 1 716
= 716 1
s 202
= 719 85
refl 444
law 721
subst 720 299 5 689 722
addS 5 0
law 724
subst 718 444 6 723 725
refl 440
law 727
subst 717 440 6 726 728
subst 714 440 409 715 729
refl 7
law 731
subst 713 6 409 730 732
subst 686 468 694 712 733
subst 695 7 694 734 732
+ 5 407
+ 17 409
= 737 1
+ 17 407
= 739 708
+ 49 8
+ 5 50
= 741 742
all 743
spec 29 5 135
spec 744 400 745
spec 740 1 746
subst 738 469 694 706 747
= 683 25
refl 669
law 750
subst 749 85 407 455 751
subst 684 736 694 748 752
subst 684 694 7 735 753
subst 684 7 299 693 754
mp 670 682 755
mp 634 668 756
mp 44 135 757
intro 758
gen 759
mp 79 135 760
intro 761
dne 762
intro 763
gen 764
mp 82 666 765
intro 766
= 332 68
imp 768 44
all 769
imp 770 44
spec 769 1 135
+ 331 5
= 773 85
= 1 195
refl 25
law 776
subst 775 25 5 135 777
subst 396 5 25 778 398
= 773 1
+ 400 37
s 25
s 195
= 1 783
= 783 1
+ 37 400
+ 5 49
+ 787 400
= 788 1
+ 1 696
= 736 469
spec 29 1 135
spec 28 400 792
spec 791 17 793
+ 1 716
+ 5 478
= 796 8
= 50 401
spec 15 17 135
spec 798 400 799
refl 795
law 801
subst 797 716 696 800 802
+ 787 1
= 804 742
spec 23 1 135
spec 22 17 806
spec 805 400 807
subst 789 795 790 803 808
subst 789 790 781 794 809
s 37
= 1 788
+ 37 0
s 813
+ 787 0
s 815
= 816 85
add0 37
law 818
refl 814
law 820
subst 817 813 37 819 821
addS 37 0
law 823
subst 789 814 811 822 824
refl 786
law 826
subst 812 786 811 825 827
= 783 85
spec 798 1 799
refl 782
law 831
subst 829 25 37 830 832
subst 785 811 786 828 833
subst 785 786 781 810 834
subst 784 782 781 835 832
+ 461 5
= 837 1
+ 400 195
= 839 407
refl 708
law 841
subst 840 25 37 830 842
= 462 412
spec 471 17 472
spec 844 1 845
subst 838 708 781 843 846
= 773 13
= 331 1
= 1 478
= 478 1
= 484 85
refl 719
law 853
subst 852 202 17 204 854
addS 17 0
law 856
subst 851 719 68 855 857
refl 716
law 859
subst 850 716 68 858 860
subst 849 716 696 800 861
refl 69
law 863
subst 848 68 696 862 864
subst 780 707 781 847 865
subst 780 781 782 836 866
subst 774 25 5 779 867
mp 70 772 868
intro 869
mp 771 135 870
intro 871
gen 872
mp 57 135 873
intro 874
dne 875
intro 876
gen 877
gen 878
mp 76 767 879
intro 880
= 155 17
imp 882 44
all 883
imp 884 44
= 427 49
imp 886 44
all 887
imp 888 44
+ 138 8
= 890 17
spec 887 8 135
+ 139 18
= 893 1
= 1 413
refl 50
law 896
subst 895 50 17 135 897
subst 387 17 50 898 393
= 893 13
= 1 138
+ 139 17
= 1 902
refl 413
law 904
subst 903 413 49 135 905
refl 49
law 907
subst 901 49 413 906 908
+ 5 138
+ 1 910
+ 413 1
+ 902 5
= 1 913
= 913 1
+ 910 1
+ 17 139
+ 917 5
= 918 1
+ 5 416
spec 744 1 745
spec 27 138 921
+ 5 155
+ 139 5
+ 17 924
= 925 25
+ 1 139
= 427 927
spec 15 138 135
spec 928 1 929
refl 923
law 931
subst 926 155 416 930 932
+ 917 1
+ 17 427
= 934 935
+ 195 1
= 937 741
all 938
spec 23 5 135
spec 939 138 940
spec 936 1 941
subst 919 923 920 933 942
subst 919 920 911 922 943
= 913 13
spec 928 5 929
refl 912
law 947
subst 945 413 910 946 948
subst 915 916 911 944 949
subst 914 912 911 950 948
+ 138 13
+ 5 17
+ 139 953
= 954 1
+ 1 413
+ 5 902
= 957 8
refl 956
law 959
subst 958 413 910 946 960
+ 176 8
+ 176 1
+ 5 963
= 962 964
all 965
spec 29 138 135
spec 966 1 967
spec 429 5 968
subst 955 956 911 961 969
= 893 427
refl 890
law 972
subst 971 8 13 703 973
subst 894 952 911 970 974
subst 894 911 912 951 975
subst 900 413 49 909 976
subst 894 50 17 899 977
mp 891 892 978
intro 979
mp 889 135 980
intro 981
gen 982
mp 53 135 983
intro 984
dne 985
mp 885 135 986
intro 987
gen 988
mp 53 135 989
intro 990
dne 991
intro 992
intro 993
gen 994
gen 995
gen 996
mp 67 881 997
intro 998
spec 45 1 135
spec 3 1 135
mp 3 1000 1001
intro 1002
gen 1003
mp 48 999 1004
intro 1005
= 50 25
= 49 17
imp 1007 1008
= 155 8
= 138 5
imp 1010 1011
all 1012
spec 35 17 135
spec 1013 5 1014
spec 1009 1 1015
= 195 1
= 787 1
spec 14 5 438
subst 1018 13 8 1019 135
subst 1017 37 8 1020 830
mp 31 1016 1021
intro 1022
gen 1023
gen 1024
gen 1025
mp 42 1006 1026
intro 1027
+ 17 85
= 1029 669
imp 1030 32
imp 33 1031
all 1032
= 299 290
imp 1034 100
ind 33
= 202 1
subst 1037 290 1 306 135
subst 359 299 1 1038 692
intro 1039
mp 1035 1036 1040
= 782 9
inj 25 8
law 1043
+ 49 6
= 1045 1
addS 5 1
law 1047
subst 1046 669 9 1048 135
= 1 1045
addS 17 1
law 1051
refl 1029
law 1053
subst 1050 1029 782 1052 1054
subst 785 1029 9 1049 1055
mp 1042 1044 1056
mp 31 135 1057
intro 1058
intro 1059
gen 1060
mp 1033 1041 1061
gen 1062
gen 1063
mp 36 1028 1064
intro 1065
+ 49 18
= 1067 1
+ 49 17
+ 1069 5
= 1070 1
+ 953 1
+ 17 49
+ 1073 1
+ 17 50
= 1074 1075
spec 939 17 940
spec 1076 1 1077
= 1070 13
spec 798 5 799
refl 19
law 1081
subst 1079 18 953 1080 1082
subst 1071 1072 26 1078 1083
= 1 1070
+ 1069 1
+ 49 25
= 1086 1087
= 912 890
all 1089
spec 23 17 135
spec 1090 5 1091
spec 1088 1 1092
subst 1085 19 20 1093 1082
subst 1068 19 26 1084 1094
gen 1095
gen 1096
gen 1097
mp 30 1066 1098
intro 1099
+ 18 85
+ 17 669
= 1101 1102
imp 21 1103
all 1104
+ 8 0
+ 5 290
= 1106 1107
ind 21
+ 18 0
= 1110 1
= 18 25
= 1 299
refl 290
law 1114
subst 1113 290 1 306 1115
refl 8
law 1117
subst 1112 1 290 1116 1118
add0 8
law 1120
subst 1111 8 1107 1119 1121
mp 1108 1109 1122
+ 1069 6
= 1124 1
s 19
s 1070
= 1127 1
s 20
s 1067
= 1130 1
+ 17 9
s 18
+ 49 1133
= 1134 50
= 1 683
subst 1136 669 9 1048 751
refl 1132
law 1138
subst 1135 9 669 1137 1139
= 1 1134
addS 17 8
law 1142
subst 1141 1132 1129 1143 1139
subst 1131 1132 1102 1140 1144
= 1127 85
refl 1126
law 1147
subst 1146 19 20 135 1148
subst 1128 1129 1102 1145 1149
addS 18 1
law 1151
subst 1125 1126 1102 1150 1152
intro 1153
gen 1154
mp 1105 1123 1155
gen 1156
gen 1157
mp 24 1100 1158
intro 1159
+ 85 5
= 669 1161
imp 14 1162
all 1163
= 290 2
ind 14
+ 0 5
= 1 1167
refl 2
law 1169
subst 1168 2 1 1001 1170
subst 300 1 2 1171 306
mp 1165 1166 1172
= 1133 1
s 13
+ 6 17
= 1 1176
spec 11 1 135
spec 10 5 1178
refl 1161
law 1180
subst 1177 1161 1175 1179 1181
= 1133 85
refl 9
law 1184
subst 1183 8 13 135 1185
subst 1174 1175 1161 1182 1186
subst 684 9 1161 1187 1048
intro 1188
gen 1189
mp 1164 1173 1190
gen 1191
mp 16 1160 1192
intro 1193
+ 6 85
s 669
= 1195 1196
imp 10 1197
all 1198
+ 85 0
= 1200 443
ind 10
+ 6 0
= 1203 1
subst 636 1 290 1116 658
add0 85
law 1206
subst 1204 85 443 1205 1207
mp 1201 1202 1208
+ 68 6
= 1210 1
s 7
s 685
= 1213 1
s 9
s 1133
= 1216 85
refl 1215
law 1218
subst 1217 9 669 1137 1219
= 1213 85
refl 1212
law 1222
subst 1221 7 9 135 1223
subst 1214 1215 1196 1220 1224
addS 6 1
law 1226
subst 1211 1212 1196 1225 1227
intro 1228
gen 1229
mp 1199 1209 1230
gen 1231
mp 12 1194 1232
intro 1233
+ 0 85
= 1235 85
imp 3 1236
all 1237
+ 0 0
= 1239 0
ind 3
add0 0
law 1242
mp 1240 1241 1243
+ 0 6
= 1245 1
s 2
s 1167
= 1248 85
refl 1247
law 1250
subst 1249 2 1 135 1251
addS 0 1
law 1253
subst 1246 1247 85 1252 1254
intro 1255
gen 1256
mp 1238 1244 1257
mp 4 1234 1258"
run_cmd PeanisMeta.Checked.install ``target ``certificate `V2Proof_v2_nat_modeq_of_dvd_prime.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → ((n1 + n3) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → ((∀ n3 : Nat, ((((∃ n4 : Nat, ((n1 + n4) = n2)) → ((n1 + n3) = n2)) ∧ ((∃ n4 : Nat, ((n2 + n4) = n1)) → (n3 = 0))) → (∃ n4 : Nat, ((n0 * n4) = n3)))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4)))))))))) :=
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
end V2Proof_v2_nat_modeq_of_dvd_prime
