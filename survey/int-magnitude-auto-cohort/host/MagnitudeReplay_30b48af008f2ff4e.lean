import IntMoreReplays

namespace Replay_magnitude_auto_30b48af008f2ff4e
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
+ 0 0
s 1
v n0
+ 2 3
= 4 1
bot
imp 5 6
all 7
imp 8 6
imp 9 6
s 0
+ 11 0
+ 0 11
= 12 13
= 12 11
= 4 13
imp 16 6
all 17
imp 18 6
+ 0 13
+ 0 12
= 20 21
imp 19 22
s 13
+ 24 3
= 25 1
imp 26 6
all 27
imp 28 6
imp 29 6
s 3
s 31
+ 32 0
s 11
+ 34 3
+ 0 35
= 33 36
+ 11 3
+ 11 38
= 39 35
v n1
s 41
s 42
+ 0 43
= 4 44
imp 45 6
all 46
imp 47 6
+ 38 13
+ 0 33
= 49 50
imp 48 51
s 44
+ 53 3
= 54 1
imp 55 6
all 56
imp 57 6
imp 58 6
imp 59 6
imp 52 60
imp 61 6
imp 62 6
imp 40 63
imp 64 6
imp 65 6
imp 37 66
imp 67 6
imp 68 6
imp 30 69
imp 70 6
imp 71 6
imp 23 72
imp 73 6
imp 74 6
imp 15 75
imp 76 6
imp 77 6
imp 14 78
imp 79 6
imp 80 6
imp 10 81
imp 82 6
all 83"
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
= 8 6
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
= 7 5
imp 72 44
all 73
imp 74 44
imp 75 44
all 76
s 17
+ 78 1
= 79 5
imp 80 44
all 81
imp 82 44
imp 49 44
imp 83 84
all 85
all 86
= 1 0
imp 88 44
s 1
= 5 90
imp 91 44
all 92
imp 93 44
imp 89 94
all 95
imp 84 83
imp 53 97
all 98
all 99
= 8 17
imp 101 44
all 102
imp 103 44
imp 104 49
imp 53 105
all 106
all 107
s 0
+ 109 0
+ 0 109
= 110 111
= 110 109
+ 0 0
s 114
+ 115 1
= 116 111
imp 117 44
all 118
imp 119 44
+ 0 111
+ 0 110
= 121 122
imp 120 123
s 111
+ 125 1
= 126 114
imp 127 44
all 128
imp 129 44
imp 130 44
s 90
+ 132 0
s 109
+ 134 1
+ 0 135
= 133 136
+ 109 1
+ 109 138
= 139 135
s 6
+ 0 141
= 116 142
imp 143 44
all 144
imp 145 44
+ 138 111
+ 0 133
= 147 148
imp 146 149
s 142
+ 151 1
= 152 114
imp 153 44
all 154
imp 155 44
imp 156 44
imp 157 44
imp 150 158
imp 159 44
imp 160 44
imp 140 161
imp 162 44
imp 163 44
imp 137 164
imp 165 44
imp 166 44
imp 131 167
imp 168 44
imp 169 44
imp 124 170
imp 171 44
imp 172 44
imp 113 173
imp 174 44
imp 175 44
imp 112 176
imp 177 44
= 116 114
imp 179 44
all 180
imp 181 44
imp 182 44
hyp
= 114 114
= 116 5
imp 186 44
all 187
imp 188 44
= 114 1
imp 190 44
imp 189 191
spec 86 114 184
spec 192 114 193
mp 182 194 184
+ 114 1
= 196 114
imp 197 44
all 198
imp 199 44
= 196 5
imp 201 44
all 202
imp 203 44
= 8 114
imp 205 44
all 206
imp 207 44
imp 208 190
imp 204 209
spec 107 114 184
spec 210 114 211
= 196 115
imp 213 44
all 214
imp 215 44
imp 189 204
imp 216 217
= 196 17
imp 219 44
all 220
imp 221 44
imp 53 204
imp 222 223
all 224
spec 70 114 184
spec 225 115 226
spec 218 114 227
spec 47 114 184
mp 216 228 229
mp 182 230 184
mp 200 212 231
+ 114 0
= 233 114
spec 198 0 184
= 233 1
= 1 114
add0 0
law 238
refl 114
law 240
subst 237 114 0 239 241
+ 1 0
= 233 243
refl 233
law 245
subst 244 114 0 239 246
subst 236 114 0 239 247
subst 236 0 114 242 248
mp 234 235 249
intro 250
mp 200 232 251
mp 185 195 252
intro 253
mp 183 184 254
= 110 1
= 1 111
spec 3 109 184
refl 111
law 259
subst 257 111 109 258 260
add0 109
law 262
subst 256 109 111 261 263
mp 112 184 264
mp 113 184 263
= 121 1
= 1 122
= 122 1
= 122 2
refl 122
law 271
subst 270 110 109 263 272
subst 269 111 109 258 273
subst 268 122 109 274 272
= 121 2
refl 121
law 277
subst 276 111 109 258 278
subst 267 111 109 258 279
subst 267 109 122 275 280
intro 281
mp 124 184 282
= 111 114
= 126 5
imp 285 44
all 286
imp 287 44
= 111 1
imp 289 44
imp 288 290
spec 86 111 184
spec 291 114 292
mp 130 293 184
= 196 111
imp 295 44
all 296
imp 297 44
+ 111 1
= 299 114
imp 300 44
all 301
imp 302 44
= 299 5
imp 304 44
all 305
imp 306 44
= 8 111
imp 308 44
all 309
imp 310 44
imp 311 289
imp 307 312
spec 107 111 184
spec 313 114 314
= 299 125
imp 316 44
all 317
imp 318 44
imp 288 307
imp 319 320
= 299 17
imp 322 44
all 323
imp 324 44
imp 53 307
imp 325 326
all 327
spec 70 111 184
spec 328 125 329
spec 321 114 330
spec 47 111 184
mp 319 331 332
mp 130 333 184
mp 303 315 334
+ 114 109
= 336 111
spec 296 109 184
= 336 1
+ 1 109
= 336 340
refl 336
law 342
subst 341 114 0 239 343
subst 339 111 109 258 344
subst 339 109 111 261 345
mp 337 338 346
intro 347
mp 298 335 348
mp 284 294 349
intro 350
mp 131 184 351
+ 141 0
= 353 1
+ 134 5
+ 0 355
= 1 356
= 356 1
+ 0 139
spec 3 139 184
= 356 2
= 355 1
+ 109 109
+ 363 1
= 364 139
+ 109 5
+ 366 1
+ 109 8
= 367 368
all 369
spec 23 109 184
spec 370 109 371
spec 365 1 372
= 355 13
= 1 363
= 363 1
s 110
= 377 90
refl 377
law 379
subst 378 110 109 263 380
addS 109 0
law 382
subst 376 377 134 381 383
refl 363
law 385
subst 375 363 134 384 386
refl 135
law 388
subst 374 134 363 387 389
subst 362 364 139 373 390
refl 136
law 392
subst 361 135 139 391 393
subst 358 359 139 360 394
subst 357 136 139 395 393
+ 139 0
add0 139
law 398
= 353 243
= 141 1
+ 138 109
+ 366 109
= 403 1
+ 109 340
+ 5 109
+ 109 406
= 407 138
spec 15 1 184
spec 14 109 409
refl 405
law 411
subst 408 340 138 410 412
spec 370 1 371
spec 369 109 414
subst 404 405 139 413 415
s 138
= 1 403
+ 138 0
s 419
+ 366 0
s 421
= 422 90
add0 138
law 424
refl 420
law 426
subst 423 419 138 425 427
addS 138 0
law 429
subst 404 420 417 428 430
refl 402
law 432
subst 418 402 417 431 433
= 141 90
= 6 1
= 1 406
= 406 1
s 243
+ 5 0
s 440
= 441 90
add0 1
law 443
refl 439
law 445
subst 442 243 1 444 446
addS 1 0
law 448
subst 438 439 90 447 449
refl 340
law 451
subst 437 340 90 450 452
subst 436 340 138 410 453
refl 132
law 455
subst 435 90 138 454 456
subst 401 417 402 434 457
subst 401 402 139 416 458
refl 133
law 460
subst 400 132 139 459 461
subst 354 397 139 399 462
subst 354 139 136 396 463
mp 137 184 464
= 1 355
subst 466 135 139 391 389
mp 140 184 467
+ 366 111
= 469 1
+ 0 353
= 1 471
= 471 1
= 471 2
refl 148
law 475
subst 474 133 139 463 476
subst 473 359 139 360 477
subst 472 148 139 478 476
= 469 367
refl 147
law 481
subst 480 111 109 258 482
subst 470 402 139 416 483
subst 470 139 148 479 484
intro 485
mp 150 184 486
+ 0 132
= 488 114
s 78
+ 0 490
s 491
+ 492 1
= 493 5
imp 494 44
all 495
imp 496 44
= 142 1
imp 498 44
imp 497 499
spec 86 488 184
spec 500 114 501
mp 156 502 184
= 196 142
imp 504 44
all 505
imp 506 44
+ 142 1
= 508 114
imp 509 44
all 510
imp 511 44
+ 491 1
= 513 5
imp 514 44
all 515
imp 516 44
= 8 491
imp 518 44
all 519
imp 520 44
imp 521 498
imp 517 522
spec 107 488 184
spec 523 114 524
= 508 151
imp 526 44
all 527
imp 528 44
= 513 492
imp 530 44
all 531
imp 532 44
imp 497 517
imp 533 534
s 57
s 536
+ 0 537
+ 538 1
= 539 17
imp 540 44
all 541
imp 542 44
= 539 5
imp 544 44
all 545
imp 546 44
imp 53 547
imp 543 548
all 549
s 488
spec 70 488 184
spec 550 551 552
spec 535 114 553
spec 47 488 184
mp 529 554 555
mp 156 556 184
mp 512 525 557
+ 114 135
= 559 488
spec 505 135 184
+ 114 355
= 562 1
= 1 142
= 142 2
refl 488
law 566
subst 565 132 139 459 567
subst 498 359 139 360 568
subst 564 488 139 569 567
+ 1 355
= 562 571
refl 559
law 573
subst 572 114 0 239 574
subst 563 136 359 394 575
subst 563 359 139 360 576
subst 563 139 488 570 577
mp 560 561 578
intro 579
mp 507 558 580
mp 489 503 581
intro 582
mp 157 487 583
intro 584
mp 160 468 585
intro 586
mp 163 465 587
intro 588
mp 166 352 589
intro 590
mp 169 283 591
intro 592
mp 172 266 593
intro 594
mp 175 265 595
intro 596
mp 178 255 597
intro 598
gen 599
intro 600
= 79 17
imp 602 44
all 603
imp 604 44
spec 76 5 184
+ 536 1
= 607 17
imp 608 44
all 609
imp 610 44
= 607 5
imp 612 44
all 613
imp 614 44
imp 53 615
imp 611 616
v n4
s 618
+ 619 1
= 620 17
imp 621 44
all 622
imp 623 44
= 620 5
imp 625 44
all 626
imp 627 44
imp 53 628
imp 624 629
all 630
spec 70 6 184
spec 631 1 632
spec 617 5 633
= 17 1
imp 635 44
imp 636 615
imp 66 637
spec 99 5 184
spec 638 1 639
mp 53 640 184
mp 84 641 184
mp 83 634 642
mp 104 643 184
mp 605 606 644
intro 645
dne 646
intro 647
intro 648
gen 649
gen 650
mp 108 601 651
intro 652
spec 95 1 184
mp 89 654 184
= 620 57
imp 656 44
all 657
imp 658 44
spec 657 1 184
+ 619 5
= 661 1
+ 57 5
= 1 57
+ 618 17
= 1 665
refl 663
law 667
subst 666 663 17 184 668
refl 17
law 670
subst 664 17 663 669 671
+ 618 1
= 661 673
= 1 17
refl 5
law 676
subst 675 5 90 184 677
+ 1 57
+ 109 679
+ 57 90
+ 618 6
= 1 682
= 682 1
+ 57 138
+ 618 366
= 686 1
+ 109 58
+ 618 5
+ 109 689
= 690 138
+ 1 618
= 673 692
spec 15 57 184
spec 693 1 694
refl 688
law 696
subst 691 58 679 695 697
+ 618 138
+ 109 673
= 699 700
v n5
+ 702 8
+ 702 1
+ 5 704
= 703 705
all 706
spec 29 57 184
spec 707 109 708
spec 701 1 709
subst 687 688 680 698 710
= 682 673
refl 681
law 713
subst 712 90 138 454 714
subst 684 685 680 711 715
subst 683 681 680 716 714
+ 109 57
+ 718 1
+ 109 618
+ 720 5
= 721 1
+ 720 1
= 723 700
spec 370 57 371
spec 724 1 725
subst 722 688 680 698 726
= 661 13
= 619 1
+ 57 109
spec 693 109 694
+ 618 109
= 1 732
= 732 1
+ 57 0
s 735
+ 618 0
s 737
= 738 90
add0 57
law 740
refl 736
law 742
subst 739 735 57 741 743
addS 57 0
law 745
subst 734 736 536 744 746
refl 730
law 748
subst 733 730 536 747 749
subst 729 730 718 731 750
refl 607
law 752
subst 728 536 718 751 753
subst 662 719 680 727 754
subst 662 680 681 717 755
subst 674 90 5 678 756
subst 662 663 17 672 757
mp 608 660 758
intro 759
mp 659 184 760
intro 761
gen 762
mp 93 655 763
intro 764
dne 765
mp 611 184 766
intro 767
= 57 1
= 57 58
= 1 5
refl 1
law 772
subst 771 1 0 184 773
= 1 735
+ 17 0
add0 17
law 777
refl 776
law 779
subst 775 776 17 778 780
subst 770 0 1 774 781
subst 769 25 5 184 782
mp 32 184 783
intro 784
dne 785
mp 611 184 786
intro 787
mp 89 768 788
intro 789
dne 790
mp 611 184 791
intro 792
gen 793
mp 52 184 794
intro 795
dne 796
intro 797
intro 798
gen 799
gen 800
mp 100 653 801
intro 802
= 90 0
imp 804 44
= 6 90
imp 806 44
all 807
imp 808 44
imp 805 809
imp 95 810
all 811
= 0 0
imp 813 44
= 0 90
imp 815 44
all 816
imp 817 44
imp 814 818
ind 95
refl 0
law 821
mp 813 184 822
intro 823
dne 824
intro 825
mp 819 820 826
= 90 90
spec 807 1 184
refl 90
law 830
mp 828 829 831
intro 832
intro 833
intro 834
gen 835
mp 812 827 836
mp 96 803 837
intro 838
mp 83 634 184
spec 55 1 184
spec 54 5 841
subst 675 5 1 184 677
mp 771 842 843
mp 104 840 844
mp 605 606 845
intro 846
intro 847
gen 848
gen 849
mp 87 839 850
intro 851
nz 1
law 853
+ 5 90
= 855 440
+ 1 6
= 857 243
= 6 0
imp 858 859
+ 1 78
= 861 13
= 78 5
imp 862 863
all 864
spec 41 90 184
spec 865 0 866
spec 860 5 867
+ 17 6
= 869 1
+ 78 5
= 871 1
= 1 776
add0 5
law 874
refl 440
law 876
subst 873 440 5 875 877
subst 872 5 440 878 184
+ 109 13
= 1 871
+ 109 17
+ 882 5
= 883 1
+ 109 18
= 885 138
= 25 37
spec 15 5 184
spec 887 1 888
refl 368
law 890
subst 886 8 13 889 891
+ 882 1
+ 109 25
= 893 894
spec 370 5 371
spec 895 1 896
subst 884 368 880 892 897
= 871 13
= 78 1
spec 887 109 888
+ 17 109
= 1 902
= 902 1
s 776
= 905 90
refl 441
law 907
subst 906 440 5 875 908
addS 5 0
law 910
subst 904 441 6 909 911
refl 406
law 913
subst 903 406 6 912 914
subst 900 406 366 901 915
refl 7
law 917
subst 899 6 366 916 918
subst 872 367 880 898 919
subst 881 7 880 920 918
+ 5 138
+ 17 366
= 923 1
+ 17 138
= 925 894
+ 57 8
+ 5 58
= 927 928
all 929
spec 29 5 184
spec 930 109 931
spec 926 1 932
subst 924 368 880 892 933
= 869 25
refl 855
law 936
subst 935 90 138 454 937
subst 870 922 880 934 938
subst 870 880 7 921 939
subst 870 7 440 879 940
mp 856 868 941
mp 804 854 942
mp 44 184 943
intro 944
gen 945
mp 74 184 946
intro 947
dne 948
intro 949
gen 950
mp 77 852 951
intro 952
= 673 17
imp 954 44
all 955
imp 956 44
= 704 57
imp 958 44
all 959
imp 960 44
+ 618 8
= 962 17
spec 959 8 184
+ 702 18
= 965 1
= 1 689
refl 58
law 968
subst 967 58 17 184 969
subst 664 17 58 970 671
= 965 13
= 1 618
+ 702 17
= 1 974
refl 689
law 976
subst 975 689 57 184 977
refl 57
law 979
subst 973 57 689 978 980
+ 5 618
+ 1 982
+ 689 1
+ 974 5
= 1 985
= 985 1
+ 982 1
+ 17 702
+ 989 5
= 990 1
+ 5 692
spec 930 1 931
spec 27 618 993
+ 5 673
+ 702 5
+ 17 996
= 997 25
+ 1 702
= 704 999
spec 15 618 184
spec 1000 1 1001
refl 995
law 1003
subst 998 673 692 1002 1004
+ 989 1
+ 17 704
= 1006 1007
+ 663 1
= 1009 927
all 1010
spec 23 5 184
spec 1011 618 1012
spec 1008 1 1013
subst 991 995 992 1005 1014
subst 991 992 983 994 1015
= 985 13
spec 1000 5 1001
refl 984
law 1019
subst 1017 689 982 1018 1020
subst 987 988 983 1016 1021
subst 986 984 983 1022 1020
+ 618 13
+ 5 17
+ 702 1025
= 1026 1
+ 1 689
+ 5 974
= 1029 8
refl 1028
law 1031
subst 1030 689 982 1018 1032
v n6
+ 1034 8
+ 1034 1
+ 5 1036
= 1035 1037
all 1038
spec 29 618 184
spec 1039 1 1040
spec 706 5 1041
subst 1027 1028 983 1033 1042
= 965 704
refl 962
law 1045
subst 1044 8 13 889 1046
subst 966 1024 983 1043 1047
subst 966 983 984 1023 1048
subst 972 689 57 981 1049
subst 966 58 17 971 1050
mp 963 964 1051
intro 1052
mp 961 184 1053
intro 1054
gen 1055
mp 61 184 1056
intro 1057
dne 1058
mp 957 184 1059
intro 1060
gen 1061
mp 61 184 1062
intro 1063
dne 1064
intro 1065
intro 1066
gen 1067
gen 1068
gen 1069
mp 71 953 1070
intro 1071
= 440 1
spec 51 0 184
= 776 1
subst 1075 5 1 184 875
mp 1073 1074 1076
intro 1077
intro 1078
gen 1079
gen 1080
mp 56 1072 1081
intro 1082
= 340 90
spec 45 109 184
= 1 6
subst 1086 90 138 454 831
subst 438 138 90 1087 410
mp 1084 1085 1088
intro 1089
gen 1090
mp 48 1083 1091
intro 1092
= 58 25
= 57 17
imp 1094 1095
= 673 8
= 618 5
imp 1097 1098
all 1099
spec 35 17 184
spec 1100 5 1101
spec 1096 1 1102
= 663 1
+ 5 57
= 1105 1
spec 14 5 409
subst 1106 13 8 1107 184
= 58 679
spec 15 17 184
spec 1109 1 1110
subst 1104 37 8 1108 1111
mp 31 1103 1112
intro 1113
gen 1114
gen 1115
gen 1116
mp 42 1093 1117
intro 1118
+ 17 90
= 1120 855
imp 1121 32
imp 33 1122
all 1123
= 440 243
imp 1125 49
ind 33
subst 1075 243 1 444 184
subst 635 440 1 1128 878
intro 1129
mp 1126 1127 1130
s 25
= 1132 9
inj 25 8
law 1134
s 663
= 1136 1
+ 57 6
= 1138 1
addS 5 1
law 1140
subst 1139 855 9 1141 184
= 1 1138
addS 17 1
law 1144
refl 1120
law 1146
subst 1143 1120 1132 1145 1147
subst 1137 1120 9 1142 1148
mp 1133 1135 1149
mp 31 184 1150
intro 1151
intro 1152
gen 1153
mp 1124 1131 1154
gen 1155
gen 1156
mp 36 1119 1157
intro 1158
+ 57 18
= 1160 1
+ 57 17
+ 1162 5
= 1163 1
+ 1025 1
+ 17 57
+ 1166 1
+ 17 58
= 1167 1168
spec 1011 17 1012
spec 1169 1 1170
= 1163 13
spec 1109 5 1110
refl 19
law 1174
subst 1172 18 1025 1173 1175
subst 1164 1165 26 1171 1176
= 1 1163
+ 1162 1
+ 57 25
= 1179 1180
= 984 962
all 1182
spec 23 17 184
spec 1183 5 1184
spec 1181 1 1185
subst 1178 19 20 1186 1175
subst 1161 19 26 1177 1187
gen 1188
gen 1189
gen 1190
mp 30 1159 1191
intro 1192
+ 18 90
+ 17 855
= 1194 1195
imp 21 1196
all 1197
+ 8 0
+ 5 243
= 1199 1200
ind 21
+ 18 0
= 1203 1
= 18 25
= 1 440
refl 243
law 1207
subst 1206 243 1 444 1208
refl 8
law 1210
subst 1205 1 243 1209 1211
add0 8
law 1213
subst 1204 8 1200 1212 1214
mp 1201 1202 1215
+ 1162 6
= 1217 1
s 19
s 1163
= 1220 1
s 20
s 1160
= 1223 1
+ 17 9
s 18
+ 57 1226
= 1227 58
= 1 869
subst 1229 855 9 1141 937
refl 1225
law 1231
subst 1228 9 855 1230 1232
= 1 1227
addS 17 8
law 1235
subst 1234 1225 1222 1236 1232
subst 1224 1225 1195 1233 1237
= 1220 90
refl 1219
law 1240
subst 1239 19 20 184 1241
subst 1221 1222 1195 1238 1242
addS 18 1
law 1244
subst 1218 1219 1195 1243 1245
intro 1246
gen 1247
mp 1198 1216 1248
gen 1249
gen 1250
mp 24 1193 1251
intro 1252
+ 90 5
= 855 1254
imp 14 1255
all 1256
= 243 2
ind 14
+ 0 5
= 1 1260
spec 3 1 184
refl 2
law 1263
subst 1261 2 1 1262 1264
subst 1073 1 2 1265 444
mp 1258 1259 1266
= 1226 1
s 13
+ 6 17
= 1 1270
spec 11 1 184
spec 10 5 1272
refl 1254
law 1274
subst 1271 1254 1269 1273 1275
= 1226 90
refl 9
law 1278
subst 1277 8 13 184 1279
subst 1268 1269 1254 1276 1280
subst 870 9 1254 1281 1141
intro 1282
gen 1283
mp 1257 1267 1284
gen 1285
mp 16 1253 1286
intro 1287
+ 6 90
s 855
= 1289 1290
imp 10 1291
all 1292
+ 90 0
= 1294 439
ind 10
+ 6 0
= 1297 1
subst 806 1 243 1209 831
add0 90
law 1300
subst 1298 90 439 1299 1301
mp 1295 1296 1302
+ 78 6
= 1304 1
s 7
s 871
= 1307 1
s 9
s 1226
= 1310 90
refl 1309
law 1312
subst 1311 9 855 1230 1313
= 1307 90
refl 1306
law 1316
subst 1315 7 9 184 1317
subst 1308 1309 1290 1314 1318
addS 6 1
law 1320
subst 1305 1306 1290 1319 1321
intro 1322
gen 1323
mp 1293 1303 1324
gen 1325
mp 12 1288 1326
intro 1327
+ 0 90
= 1329 90
imp 3 1330
all 1331
= 114 0
ind 3
mp 1333 1334 239
+ 0 6
= 1336 1
s 2
s 1260
= 1339 90
refl 1338
law 1341
subst 1340 2 1 184 1342
addS 0 1
law 1344
subst 1337 1338 90 1343 1345
intro 1346
gen 1347
mp 1332 1335 1348
mp 4 1328 1349"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (0 + 0)) + n1) = (0 + 0)) → False)) → False) → False) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (Nat.succ 0)) → ((((((∀ n1 : Nat, ((((Nat.succ (0 + 0)) + n1) = (0 + (Nat.succ 0))) → False)) → False) → ((0 + (0 + (Nat.succ 0))) = (0 + ((Nat.succ 0) + 0)))) → ((((((∀ n1 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n1) = (0 + 0)) → False)) → False) → False) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) → ((((((Nat.succ 0) + ((Nat.succ 0) + n0)) = ((Nat.succ (Nat.succ 0)) + n0)) → ((((((∀ n1 : Nat, ((((Nat.succ (0 + 0)) + n1) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → ((((Nat.succ 0) + n0) + (0 + (Nat.succ 0))) = (0 + ((Nat.succ (Nat.succ n0)) + 0)))) → ((((∀ n1 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n1) = (0 + 0)) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (0 + 0)) + n1) = (0 + 0))) → False) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ 0) + 0) = (Nat.succ 0)) ∧ (((∃ n1 : Nat, (((Nat.succ (0 + 0)) + n1) = (0 + (Nat.succ 0)))) → ((0 + (0 + (Nat.succ 0))) = (0 + ((Nat.succ 0) + 0)))) ∧ (((∃ n1 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n1) = (0 + 0))) → False) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) ∧ ((((Nat.succ 0) + ((Nat.succ 0) + n0)) = ((Nat.succ (Nat.succ 0)) + n0)) ∧ (((∃ n1 : Nat, (((Nat.succ (0 + 0)) + n1) = (0 + (Nat.succ (Nat.succ n0))))) → ((((Nat.succ 0) + n0) + (0 + (Nat.succ 0))) = (0 + ((Nat.succ (Nat.succ n0)) + 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n1) = (0 + 0))) → False)))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_magnitude_auto_30b48af008f2ff4e
