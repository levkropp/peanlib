import Replay

namespace PellApproxEsmallLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
+ 10 2
v n1
= 11 12
imp 13 6
all 14
imp 15 6
s 1
v n4
* 4 4
* 18 19
* 20 10
* 21 4
* 17 22
+ 23 19
* 17 20
+ 25 1
* 10 10
* 26 27
+ 24 28
+ 29 2
* 17 18
* 31 12
* 32 4
+ 31 1
* 12 12
* 34 35
+ 1 36
+ 33 37
* 19 38
= 30 39
imp 40 6
all 41
imp 42 6
imp 16 43
imp 9 44
all 45
all 46
all 47
all 48
= 3 10
imp 50 6
all 51
imp 52 6
* 17 4
* 54 12
+ 54 1
* 56 35
+ 1 57
+ 55 58
s 59
+ 60 2
= 61 10
imp 62 6
all 63
imp 64 6
* 55 10
+ 66 58
* 27 67
s 68
+ 69 2
* 27 27
= 70 71
imp 72 6
all 73
imp 74 6
imp 65 75
imp 53 76
all 77
all 78
all 79
+ 32 37
s 81
+ 82 2
= 83 4
imp 84 6
all 85
imp 86 6
s 24
+ 88 2
* 19 19
= 89 90
imp 91 6
all 92
imp 93 6
s 29
+ 95 2
= 96 90
imp 97 6
all 98
imp 99 6
imp 100 6
imp 94 101
imp 102 6
imp 87 103
imp 16 104
imp 9 105
all 106
all 107
all 108
all 109
imp 80 110
imp 49 111"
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
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
v n3
+ 76 1
= 77 17
bot
imp 78 79
all 80
imp 81 79
= 25 5
imp 83 79
all 84
imp 85 79
= 77 5
imp 87 79
all 88
imp 89 79
imp 86 90
imp 82 91
all 92
all 93
all 94
s 17
+ 96 1
= 97 6
imp 98 79
all 99
imp 100 79
imp 86 101
all 102
all 103
+ 39 1
= 105 76
imp 106 79
all 107
imp 108 79
s 39
v n4
* 76 76
* 111 112
* 113 17
* 114 76
* 110 115
+ 116 112
* 110 113
+ 118 39
* 17 17
* 119 120
+ 117 121
+ 122 1
* 110 111
* 124 5
* 125 76
+ 124 39
* 5 5
* 127 128
+ 39 129
+ 126 130
* 112 131
= 123 132
imp 133 79
all 134
imp 135 79
imp 86 136
imp 109 137
all 138
all 139
all 140
all 141
imp 142 142
= 105 17
imp 144 79
all 145
imp 146 79
* 110 76
* 148 5
+ 148 39
* 150 128
+ 39 151
+ 149 152
s 153
+ 154 1
= 155 17
imp 156 79
all 157
imp 158 79
* 149 17
+ 160 152
* 120 161
s 162
+ 163 1
* 120 120
= 164 165
imp 166 79
all 167
imp 168 79
imp 159 169
imp 147 170
all 171
all 172
all 173
imp 174 174
s 122
+ 176 1
* 112 112
= 177 178
imp 179 79
all 180
imp 181 79
s 117
+ 183 1
= 184 178
imp 185 79
all 186
imp 187 79
hyp
= 184 176
imp 190 79
all 191
imp 192 79
v n5
* 111 111
* 194 195
* 196 76
* 197 111
* 110 198
+ 199 195
s 200
+ 201 1
* 110 196
+ 203 39
* 204 112
+ 200 205
s 206
= 202 207
imp 208 79
all 209
imp 210 79
+ 207 1
= 212 5
imp 213 79
all 214
imp 215 79
= 202 5
imp 217 79
all 218
imp 219 79
imp 216 220
imp 211 221
v n6
* 194 194
* 223 224
* 225 111
* 226 194
* 110 227
+ 228 224
s 229
+ 230 1
= 231 17
imp 232 79
all 233
imp 234 79
= 231 5
imp 236 79
all 237
imp 238 79
imp 86 239
imp 235 240
all 241
* 76 120
* 243 5
* 244 17
* 110 245
+ 246 120
* 110 243
+ 248 39
* 249 128
+ 247 250
s 251
s 247
spec 94 253 189
spec 242 252 254
spec 222 165 255
+ 117 1
= 257 122
imp 258 79
all 259
imp 260 79
+ 200 1
= 262 5
imp 263 79
all 264
imp 265 79
= 202 6
imp 267 79
all 268
imp 269 79
imp 266 270
spec 103 247 189
spec 271 251 272
= 251 251
spec 259 250 189
refl 251
law 276
mp 274 275 277
intro 278
mp 261 273 279
mp 193 256 280
s 132
+ 282 1
= 283 178
imp 284 79
all 285
imp 286 79
= 177 282
imp 288 79
all 289
imp 290 79
* 110 194
* 292 17
* 293 111
+ 292 39
* 295 120
+ 39 296
+ 294 297
* 195 298
s 299
= 212 300
imp 301 79
all 302
imp 303 79
+ 300 1
= 305 5
imp 306 79
all 307
imp 308 79
imp 309 216
imp 304 310
* 110 225
+ 312 39
* 313 195
+ 229 314
s 315
+ 316 1
= 317 17
imp 318 79
all 319
imp 320 79
= 317 5
imp 322 79
all 323
imp 324 79
imp 86 325
imp 321 326
all 327
* 148 1
* 329 17
* 1 1
* 150 331
+ 39 332
+ 330 333
* 120 334
s 335
spec 94 252 189
spec 328 336 337
spec 311 165 338
+ 206 1
= 340 5
imp 341 79
all 342
imp 343 79
= 212 6
imp 345 79
all 346
imp 347 79
imp 344 348
spec 103 251 189
spec 349 335 350
= 105 111
imp 352 79
all 353
imp 354 79
* 292 5
* 356 111
* 295 128
+ 39 358
+ 357 359
* 195 360
= 340 361
imp 362 79
all 363
imp 364 79
imp 90 365
imp 355 366
= 105 194
imp 368 79
all 369
imp 370 79
* 225 17
* 372 194
* 110 373
+ 374 224
* 313 120
+ 375 376
+ 377 1
* 110 223
* 379 5
* 380 194
+ 379 39
* 382 128
+ 39 383
+ 381 384
* 224 385
= 378 386
imp 387 79
all 388
imp 389 79
imp 86 390
imp 371 391
all 392
v n7
* 394 112
* 395 17
* 396 76
* 110 397
+ 398 112
* 110 395
+ 400 39
* 401 120
+ 399 402
+ 403 1
* 110 394
* 405 5
* 406 76
+ 405 39
* 408 128
+ 39 409
+ 407 410
* 112 411
= 404 412
imp 413 79
all 414
imp 415 79
imp 86 416
imp 109 417
all 418
all 419
mp 142 189 189
spec 141 76 421
spec 420 17 422
spec 393 5 423
spec 367 1 424
mp 109 425 189
mp 86 426 189
mp 136 351 427
mp 291 339 428
+ 125 130
s 430
+ 431 1
= 432 76
imp 433 79
all 434
imp 435 79
+ 356 359
s 437
+ 438 1
= 439 111
imp 440 79
all 441
imp 442 79
s 361
+ 444 1
* 195 195
= 445 446
imp 447 79
all 448
imp 449 79
imp 443 450
imp 355 451
+ 380 384
s 453
+ 454 1
= 455 17
imp 456 79
all 457
imp 458 79
* 380 17
+ 460 384
* 120 461
s 462
+ 463 1
= 464 165
imp 465 79
all 466
imp 467 79
imp 459 468
imp 147 469
all 470
mp 174 189 189
spec 173 76 472
spec 471 17 473
spec 452 1 474
mp 109 475 189
mp 436 476 189
mp 287 429 477
mp 182 281 478
mp 188 189 479
mp 182 480 478
intro 481
intro 482
intro 483
intro 484
gen 485
gen 486
gen 487
gen 488
intro 489
intro 490
intro 491
intro 189
mp 175 492 493
intro 494
mp 143 495 493
intro 496
s 76
+ 498 1
= 499 96
imp 500 79
all 501
imp 502 79
spec 501 1 189
+ 498 5
s 1
= 505 506
= 1 17
+ 76 5
= 1 509
refl 25
law 511
subst 510 25 5 189 512
refl 5
law 514
subst 508 5 25 513 515
= 505 1
+ 1 17
+ 39 518
s 25
s 509
= 1 521
= 521 1
+ 518 39
+ 5 76
+ 525 39
= 526 1
+ 39 17
+ 1 528
+ 5 105
+ 39 8
= 530 531
spec 34 1 189
spec 33 39 533
spec 532 17 534
+ 17 39
+ 1 536
+ 76 39
+ 5 538
= 539 8
+ 1 76
= 77 541
spec 15 17 189
spec 542 39 543
refl 537
law 545
subst 540 536 528 544 546
+ 525 1
+ 5 77
= 548 549
spec 23 1 189
spec 22 17 551
spec 550 39 552
subst 527 537 529 547 553
subst 527 529 519 535 554
s 518
= 1 526
+ 518 0
s 558
+ 525 0
s 560
= 561 506
add0 518
law 563
refl 559
law 565
subst 562 558 518 564 566
addS 518 0
law 568
subst 527 559 556 567 569
refl 524
law 571
subst 557 524 556 570 572
= 521 506
spec 542 1 543
refl 520
law 576
subst 574 25 518 575 577
subst 523 556 524 573 578
subst 523 524 519 555 579
subst 522 520 519 580 577
+ 528 1
+ 39 76
+ 583 5
= 584 1
+ 39 25
+ 39 509
= 587 105
refl 586
law 589
subst 588 25 518 575 590
+ 583 1
+ 39 77
= 592 593
+ 39 5
+ 595 1
= 596 531
all 597
spec 23 39 189
spec 598 17 599
spec 594 1 600
subst 585 586 519 591 601
= 505 13
= 498 1
= 1 538
= 538 1
+ 17 0
s 607
+ 76 0
s 609
= 610 506
add0 17
law 612
refl 608
law 614
subst 611 607 17 613 615
addS 17 0
law 617
subst 606 608 96 616 618
refl 536
law 620
subst 605 536 96 619 621
subst 604 536 528 544 622
refl 97
law 624
subst 603 96 528 623 625
subst 517 582 519 602 626
subst 517 519 520 581 627
subst 507 25 5 516 628
mp 98 504 629
intro 630
mp 503 189 631
intro 632
gen 633
mp 85 189 634
intro 635
dne 636
intro 637
gen 638
gen 639
mp 104 497 640
intro 641
+ 111 1
= 643 17
imp 644 79
all 645
imp 646 79
+ 194 1
= 648 76
imp 649 79
all 650
imp 651 79
+ 111 8
= 653 17
spec 650 8 189
+ 194 18
= 656 1
= 1 76
+ 111 5
= 1 659
refl 77
law 661
subst 660 77 17 189 662
refl 17
law 664
subst 658 17 77 663 665
= 656 13
= 1 111
+ 194 17
= 1 669
refl 659
law 671
subst 670 659 76 189 672
refl 76
law 674
subst 668 76 659 673 675
+ 5 111
+ 1 677
+ 659 1
+ 669 5
= 1 680
= 680 1
+ 677 1
+ 17 194
+ 684 5
= 685 1
+ 1 111
+ 5 687
+ 76 8
= 689 549
all 690
spec 34 5 189
spec 691 1 692
spec 32 111 693
+ 5 643
+ 194 5
+ 17 696
= 697 25
+ 1 194
= 648 699
spec 15 111 189
spec 700 1 701
refl 695
law 703
subst 698 643 687 702 704
+ 684 1
+ 17 648
= 706 707
+ 509 1
= 709 689
all 710
spec 23 5 189
spec 711 111 712
spec 708 1 713
subst 686 695 688 705 714
subst 686 688 678 694 715
= 680 13
spec 700 5 701
refl 679
law 719
subst 717 659 677 718 720
subst 682 683 678 716 721
subst 681 679 678 722 720
+ 111 13
+ 5 17
+ 194 725
= 726 1
+ 1 659
+ 5 669
= 729 8
refl 728
law 731
subst 730 659 677 718 732
+ 194 8
+ 5 648
= 734 735
+ 223 8
+ 223 1
+ 5 738
= 737 739
all 740
spec 34 111 189
spec 741 1 742
spec 736 5 743
subst 727 728 678 733 744
= 656 648
= 25 518
spec 15 5 189
spec 747 1 748
refl 653
law 750
subst 746 8 13 749 751
subst 657 724 678 745 752
subst 657 678 679 723 753
subst 667 659 76 676 754
subst 657 77 17 666 755
mp 654 655 756
intro 757
mp 652 189 758
intro 759
gen 760
mp 81 189 761
intro 762
dne 763
mp 647 189 764
intro 765
gen 766
mp 81 189 767
intro 768
dne 769
intro 770
intro 771
gen 772
gen 773
gen 774
mp 95 642 775
intro 776
* 57 506
* 5 506
* 17 779
= 778 780
imp 72 781
all 782
* 47 0
* 1 0
* 5 785
= 784 786
ind 72
* 57 0
= 789 1
= 0 1
* 5 0
* 17 0
= 793 58
= 1 792
mul0 1
law 796
refl 785
law 798
subst 795 785 0 797 799
refl 792
law 801
subst 794 0 785 800 802
= 1 793
mul0 5
law 805
subst 804 792 0 806 802
subst 791 792 786 803 807
mul0 47
law 809
subst 790 0 786 808 810
mp 787 788 811
* 76 17
* 813 6
= 814 1
+ 70 57
* 813 5
+ 817 813
= 818 1
+ 71 57
* 76 57
+ 821 813
= 822 1
+ 47 5
* 17 824
+ 57 17
* 76 826
* 76 1
= 827 828
* 17 6
= 1 830
mulS 5 1
law 832
refl 779
law 834
subst 831 779 824 833 835
refl 825
law 837
subst 829 824 779 836 838
= 1 827
+ 57 1
* 76 841
+ 821 828
= 842 843
* 111 8
* 111 5
* 111 1
+ 846 847
= 845 848
all 849
spec 62 17 189
spec 850 47 851
spec 844 5 852
subst 840 825 820 853 838
subst 823 825 780 839 854
+ 1 813
= 818 856
refl 816
law 858
subst 857 70 71 189 859
subst 819 820 780 855 860
mulS 57 1
law 862
subst 815 816 780 861 863
intro 864
gen 865
mp 783 812 866
gen 867
gen 868
mp 75 777 869
intro 870
+ 76 17
* 872 5
= 873 1
* 1 18
* 5 872
= 876 1
* 1 17
+ 878 52
* 5 76
* 5 17
+ 880 881
= 882 1
+ 58 52
* 76 5
+ 885 881
+ 885 1
= 886 887
spec 54 1 189
spec 53 5 889
refl 884
law 891
subst 888 52 47 890 892
+ 1 881
= 882 894
spec 53 17 889
refl 879
law 897
subst 895 878 58 896 898
subst 883 884 65 893 899
* 5 77
+ 880 47
= 901 902
spec 62 1 189
spec 61 17 904
spec 903 5 905
subst 877 879 65 900 906
* 872 1
* 1 872
= 908 909
spec 54 18 189
spec 910 1 911
subst 874 875 65 907 912
gen 913
gen 914
gen 915
mp 69 871 916
intro 917
+ 5 506
* 17 919
* 17 506
+ 57 921
= 920 922
imp 60 923
all 924
+ 1 0
* 5 926
+ 47 792
= 927 928
ind 60
+ 5 0
* 17 931
= 932 1
= 57 1
+ 47 0
+ 57 0
= 936 841
refl 935
law 938
subst 937 0 792 807 939
= 1 936
add0 47
law 942
subst 941 935 47 943 939
subst 934 935 928 940 944
= 932 58
add0 1
law 947
refl 927
law 949
subst 946 926 1 948 950
subst 933 47 928 945 951
mp 929 930 952
+ 17 6
* 76 954
= 955 1
* 17 9
s 18
* 76 958
= 959 1
+ 56 17
* 76 18
+ 962 76
= 963 1
+ 59 17
+ 813 885
+ 966 76
= 967 1
+ 58 17
+ 57 969
+ 885 76
+ 813 971
+ 813 1
= 972 973
* 76 6
= 1 975
mulS 17 1
law 977
refl 921
law 979
subst 976 921 969 978 980
refl 970
law 982
subst 974 969 921 981 983
+ 966 1
+ 813 887
= 985 986
* 111 76
+ 988 5
+ 989 1
+ 988 8
= 990 991
all 992
spec 23 57 189
spec 993 58 994
spec 987 17 995
subst 968 970 922 984 996
= 963 541
refl 961
law 999
subst 998 56 59 189 1000
subst 964 965 922 997 1001
mulS 17 8
law 1003
subst 960 961 922 1002 1004
= 955 828
addS 5 1
law 1007
refl 920
law 1009
subst 1006 919 9 1008 1010
subst 956 957 922 1005 1011
intro 1012
gen 1013
mp 925 953 1014
gen 1015
gen 1016
mp 63 918 1017
intro 1018
* 506 5
= 779 1020
imp 53 1021
all 1022
= 785 36
ind 53
= 792 1
* 0 5
= 1 1027
spec 37 1 189
refl 36
law 1030
subst 1028 36 0 1029 1031
subst 1026 0 36 1032 797
mp 1024 1025 1033
= 830 1
= 826 1
+ 52 5
* 6 17
= 1 1038
spec 50 1 189
spec 49 5 1040
refl 1020
law 1042
subst 1039 1020 1037 1041 1043
= 826 518
refl 824
law 1046
subst 1045 47 52 189 1047
subst 1036 1037 1020 1044 1048
subst 1035 824 1020 1049 833
intro 1050
gen 1051
mp 1023 1034 1052
gen 1053
mp 55 1019 1054
intro 1055
* 6 506
+ 779 506
= 1057 1058
imp 49 1059
all 1060
* 506 0
+ 785 0
= 1062 1063
ind 49
* 6 0
= 1066 1
+ 792 0
= 1 1068
add0 785
law 1070
refl 1063
law 1072
subst 1069 1063 785 1071 1073
subst 791 785 1063 1074 800
mul0 506
law 1076
subst 1067 0 1063 1075 1077
mp 1064 1065 1078
* 96 6
= 1080 1
+ 46 6
* 96 5
+ 1083 96
= 1084 1
+ 48 6
+ 57 5
+ 1087 96
= 1088 1
+ 48 5
s 1090
+ 1087 17
s 1092
= 1093 1
+ 824 1
s 1095
+ 826 5
s 1097
= 1098 1
+ 824 506
+ 826 6
+ 1 6
= 1101 1102
refl 1100
law 1104
subst 1103 824 779 836 1105
= 1 1101
addS 824 1
law 1108
subst 1107 1100 1096 1109 1105
subst 1099 1100 1058 1106 1110
= 1093 506
+ 1087 1
+ 841 5
= 1113 1114
+ 813 5
+ 1116 1
+ 973 5
= 1117 1118
all 1119
spec 29 47 189
spec 1120 1 1121
spec 1115 5 1122
refl 1091
law 1124
subst 1112 1090 1095 1123 1125
subst 1094 1096 1058 1111 1126
addS 48 5
law 1128
subst 1089 1091 1058 1127 1129
+ 1 96
= 1084 1131
refl 1082
law 1133
subst 1132 46 48 189 1134
subst 1085 1086 1058 1130 1135
mulS 6 1
law 1137
subst 1081 1082 1058 1136 1138
intro 1139
gen 1140
mp 1061 1079 1141
gen 1142
mp 51 1056 1143
intro 1144
* 39 506
= 1146 506
imp 44 1147
all 1148
* 39 0
= 1150 0
ind 44
mul0 39
law 1153
mp 1151 1152 1154
* 39 6
= 1156 1
+ 43 39
* 39 5
+ 1159 39
= 1160 1
+ 43 0
s 1162
+ 1159 0
s 1164
= 1165 1
s 43
s 1159
= 1168 506
refl 1167
law 1170
subst 1169 43 1 189 1171
= 1165 506
add0 43
law 1174
refl 1163
law 1176
subst 1173 1162 43 1175 1177
subst 1166 1167 506 1172 1178
addS 43 0
law 1180
subst 1161 1163 506 1179 1181
mulS 39 1
law 1183
subst 1157 1158 506 1182 1184
intro 1185
gen 1186
mp 1149 1155 1187
mp 45 1145 1188
intro 1189
* 5 39
= 1191 1
+ 785 1
+ 792 5
= 1194 1
spec 3 1 189
= 1194 13
refl 1193
law 1198
subst 1197 785 0 797 1199
subst 1195 2 1 1196 1200
mulS 1 0
law 1202
subst 1192 1193 1 1201 1203
gen 1204
mp 42 1190 1205
intro 1206
* 0 506
= 1208 0
imp 37 1209
all 1210
* 0 0
= 1212 0
ind 37
mul0 0
law 1215
mp 1213 1214 1216
* 0 6
= 1218 1
+ 36 0
+ 1027 0
= 1221 1
add0 36
law 1223
subst 1222 36 0 189 1224
mulS 0 1
law 1226
subst 1219 1220 0 1225 1227
intro 1228
gen 1229
mp 1211 1217 1230
mp 38 1207 1231
intro 1232
+ 76 18
= 1234 1
+ 872 5
= 1236 1
+ 725 1
+ 17 76
+ 1239 1
+ 17 77
= 1240 1241
spec 711 17 712
spec 1242 1 1243
= 1236 13
spec 542 5 543
refl 19
law 1247
subst 1245 18 725 1246 1248
subst 1237 1238 31 1244 1249
= 1 1236
+ 872 1
+ 76 25
= 1252 1253
= 679 653
all 1255
spec 23 17 189
spec 1256 5 1257
spec 1254 1 1258
subst 1251 19 20 1259 1248
subst 1235 19 31 1250 1260
gen 1261
gen 1262
gen 1263
mp 35 1233 1264
intro 1265
+ 17 13
+ 509 17
= 1 1268
spec 1256 1 1257
spec 710 5 1270
refl 26
law 1272
subst 1269 26 1267 1271 1273
= 1234 77
refl 20
law 1276
subst 1275 8 13 749 1277
subst 1235 1267 26 1274 1278
subst 1237 20 26 1279 1259
gen 1280
gen 1281
gen 1282
mp 30 1266 1283
intro 1284
+ 18 506
+ 17 919
= 1286 1287
imp 21 1288
all 1289
+ 8 0
+ 5 926
= 1291 1292
ind 21
+ 18 0
= 1295 1
= 18 25
= 1 931
refl 926
law 1299
subst 1298 926 1 948 1300
refl 8
law 1302
subst 1297 1 926 1301 1303
add0 8
law 1305
subst 1296 8 1292 1304 1306
mp 1293 1294 1307
+ 872 6
= 1309 1
s 19
s 1236
= 1312 1
s 20
s 1234
= 1315 1
+ 17 9
+ 76 958
= 1318 77
= 1 954
refl 919
law 1321
subst 1320 919 9 1008 1322
refl 1317
law 1324
subst 1319 9 919 1323 1325
= 1 1318
addS 17 8
law 1328
subst 1327 1317 1314 1329 1325
subst 1316 1317 1287 1326 1330
= 1312 506
refl 1311
law 1333
subst 1332 19 20 189 1334
subst 1313 1314 1287 1331 1335
addS 18 1
law 1337
subst 1310 1311 1287 1336 1338
intro 1339
gen 1340
mp 1290 1308 1341
gen 1342
gen 1343
mp 24 1285 1344
intro 1345
+ 506 5
= 919 1347
imp 14 1348
all 1349
= 926 2
ind 14
= 931 1
+ 0 5
= 1 1354
refl 2
law 1356
subst 1355 2 1 1196 1357
subst 1353 1 2 1358 948
mp 1351 1352 1359
= 954 1
= 958 1
s 13
+ 6 17
= 1 1364
spec 11 1 189
spec 10 5 1366
refl 1347
law 1368
subst 1365 1347 1363 1367 1369
= 958 506
refl 9
law 1372
subst 1371 8 13 189 1373
subst 1362 1363 1347 1370 1374
subst 1361 9 1347 1375 1008
intro 1376
gen 1377
mp 1350 1360 1378
gen 1379
mp 16 1346 1380
intro 1381
+ 6 506
s 919
= 1383 1384
imp 10 1385
all 1386
+ 506 0
s 926
= 1388 1389
ind 10
+ 6 0
= 1392 1
= 6 506
refl 506
law 1395
subst 1394 1 926 1301 1396
add0 506
law 1398
subst 1393 506 1389 1397 1399
mp 1390 1391 1400
+ 96 6
= 1402 1
s 7
+ 96 5
s 1405
= 1406 1
s 9
s 958
= 1409 506
refl 1408
law 1411
subst 1410 9 919 1323 1412
= 1406 506
refl 1404
law 1415
subst 1414 7 9 189 1416
subst 1407 1408 1384 1413 1417
addS 6 1
law 1419
subst 1403 1404 1384 1418 1420
intro 1421
gen 1422
mp 1387 1401 1423
gen 1424
mp 12 1382 1425
intro 1426
+ 0 506
= 1428 506
imp 3 1429
all 1430
+ 0 0
= 1432 0
ind 3
add0 0
law 1435
mp 1433 1434 1436
+ 0 6
= 1438 1
s 2
s 1354
= 1441 506
refl 1440
law 1443
subst 1442 2 1 189 1444
addS 0 1
law 1446
subst 1439 1440 506 1445 1447
intro 1448
gen 1449
mp 1431 1437 1450
mp 4 1427 1451"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellApproxEsmallLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n2 * n2))) + n4) = ((n1 * n1) * (((((Nat.succ (Nat.succ 0)) * n0) * n3) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n3 * n3)))))) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n2) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n2 * n2))))) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ ((n1 * n1) * (((((Nat.succ (Nat.succ 0)) * n0) * n2) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n2 * n2)))))) + n3) = ((n1 * n1) * (n1 * n1))) → False)) → False)))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n3) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n3 * n3))))) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1))) + n4) = ((n1 * n1) * (n1 * n1))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n2 * n2)))) + n4) = ((n1 * n1) * (n1 * n1))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, ((n2 + n4) = n3)) → (∃ n4 : Nat, ((((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n2 * n2))) + n4) = ((n1 * n1) * (((((Nat.succ (Nat.succ 0)) * n0) * n3) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n3 * n3))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n2) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n2 * n2))))) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ ((n1 * n1) * (((((Nat.succ (Nat.succ 0)) * n0) * n2) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n2 * n2)))))) + n3) = ((n1 * n1) * (n1 * n1))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, ((n2 + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n3) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n3 * n3))))) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1))) + n4) = ((n1 * n1) * (n1 * n1)))) ∧ (∃ n4 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n2 * n2)))) + n4) = ((n1 * n1) * (n1 * n1)))))))))))))) :=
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
end PellApproxEsmallLinked
