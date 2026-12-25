import IntMoreReplays

namespace IntFibReplay_fib_start_zero
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 1
+ 22 2
* 22 4
s 24
= 23 25
imp 26 8
all 27
imp 28 8
* 2 25
+ 30 1
= 12 31
imp 32 8
all 33
imp 34 8
imp 35 8
imp 29 36
imp 37 8
v n3
s 39
s 40
+ 41 2
= 42 0
imp 43 8
all 44
imp 45 8
s 12
+ 47 2
v n4
* 40 49
s 50
= 48 51
imp 52 8
all 53
imp 54 8
v n5
* 2 51
+ 57 12
= 56 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 55 63
imp 64 8
s 4
+ 66 2
* 41 49
s 68
= 67 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 4
= 56 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
+ 12 4
s 83
+ 84 2
s 41
* 86 49
s 87
= 85 88
imp 89 8
all 90
imp 91 8
* 2 88
+ 93 83
= 56 94
imp 95 8
all 96
imp 97 8
imp 98 8
imp 92 99
imp 100 8
imp 82 101
imp 65 102
imp 46 103
all 104
all 105
all 106
imp 21 8
imp 107 108
imp 109 8
imp 110 8
imp 38 111
imp 112 8
imp 113 8
imp 21 114
imp 115 8
imp 116 8
all 117
imp 118 8
imp 119 8
all 120
imp 121 8"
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
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
v n3
+ 85 1
= 86 17
imp 87 80
all 88
imp 89 80
= 25 5
imp 91 80
all 92
imp 93 80
= 86 5
imp 95 80
all 96
imp 97 80
imp 94 98
imp 90 99
all 100
all 101
all 102
= 7 5
imp 104 80
all 105
imp 106 80
imp 107 80
all 108
+ 51 1
* 51 5
s 111
= 110 112
imp 113 80
all 114
imp 115 80
s 51
s 117
s 118
* 1 112
+ 120 0
= 119 121
imp 122 80
all 123
imp 124 80
imp 125 80
imp 116 126
imp 127 80
+ 117 1
* 117 5
s 130
= 129 131
imp 132 80
all 133
imp 134 80
* 1 131
+ 136 51
= 119 137
imp 138 80
all 139
imp 140 80
imp 141 80
imp 135 142
imp 143 80
s 85
s 145
+ 146 1
= 147 0
imp 148 80
all 149
imp 150 80
s 17
+ 152 1
v n4
* 145 154
s 155
= 153 156
imp 157 80
all 158
imp 159 80
* 1 156
+ 161 17
= 119 162
imp 163 80
all 164
imp 165 80
imp 166 80
imp 160 167
imp 168 80
* 146 154
s 170
= 7 171
imp 172 80
all 173
imp 174 80
* 1 171
+ 176 5
= 119 177
imp 178 80
all 179
imp 180 80
imp 181 80
imp 175 182
imp 183 80
s 18
+ 185 1
s 146
* 187 154
s 188
= 186 189
imp 190 80
all 191
imp 192 80
* 1 189
+ 194 18
= 119 195
imp 196 80
all 197
imp 198 80
imp 199 80
imp 193 200
imp 201 80
imp 184 202
imp 169 203
imp 151 204
all 205
all 206
all 207
imp 128 80
imp 208 209
imp 210 80
imp 211 80
imp 144 212
imp 213 80
imp 214 80
imp 128 215
imp 216 80
imp 217 80
all 218
imp 219 80
= 17 121
imp 221 80
all 222
imp 223 80
imp 224 80
imp 116 225
imp 226 80
= 17 137
imp 228 80
all 229
imp 230 80
imp 231 80
imp 135 232
imp 233 80
v n5
= 235 162
imp 236 80
all 237
imp 238 80
imp 239 80
imp 160 240
imp 241 80
= 235 177
imp 243 80
all 244
imp 245 80
imp 246 80
imp 175 247
imp 248 80
= 235 195
imp 250 80
all 251
imp 252 80
imp 253 80
imp 193 254
imp 255 80
imp 249 256
imp 242 257
imp 151 258
all 259
all 260
all 261
imp 227 80
imp 262 263
imp 264 80
imp 265 80
imp 234 266
imp 267 80
imp 268 80
imp 227 269
imp 270 80
imp 271 80
all 272
imp 273 80
imp 274 80
hyp
spec 275 119 276
* 51 51
s 278
= 110 279
imp 280 80
all 281
imp 282 80
* 1 279
+ 284 0
= 119 285
imp 286 80
all 287
imp 288 80
imp 289 80
imp 283 290
imp 291 80
* 117 51
s 293
= 129 294
imp 295 80
all 296
imp 297 80
* 1 294
+ 299 51
= 119 300
imp 301 80
all 302
imp 303 80
imp 304 80
imp 298 305
imp 306 80
* 145 51
s 308
= 153 309
imp 310 80
all 311
imp 312 80
* 1 309
+ 314 17
= 119 315
imp 316 80
all 317
imp 318 80
imp 319 80
imp 313 320
imp 321 80
* 146 51
s 323
= 7 324
imp 325 80
all 326
imp 327 80
* 1 324
+ 329 5
= 119 330
imp 331 80
all 332
imp 333 80
imp 334 80
imp 328 335
imp 336 80
* 187 51
s 338
= 186 339
imp 340 80
all 341
imp 342 80
* 1 339
+ 344 18
= 119 345
imp 346 80
all 347
imp 348 80
imp 349 80
imp 343 350
imp 351 80
imp 337 352
imp 322 353
imp 151 354
all 355
all 356
all 357
imp 292 80
imp 358 359
imp 360 80
imp 361 80
imp 307 362
imp 363 80
imp 364 80
imp 292 365
imp 366 80
spec 218 51 276
+ 51 51
= 369 279
spec 281 51 276
= 1 279
= 279 1
= 1 369
= 369 1
+ 51 0
s 376
s 1
= 377 378
add0 51
law 380
refl 377
law 382
subst 379 376 51 381 383
addS 51 0
law 385
subst 375 377 117 384 386
refl 369
law 388
subst 374 369 117 387 389
= 279 378
spec 53 51 276
refl 279
law 393
subst 391 278 51 392 394
subst 373 117 369 390 395
subst 372 279 369 396 394
mp 370 371 397
intro 398
mp 283 276 399
* 117 279
+ 401 0
= 119 402
spec 287 117 276
= 119 1
+ 51 369
+ 51 406
= 1 402
= 402 1
+ 407 0
add0 407
law 411
+ 1 0
= 402 413
= 401 1
* 369 369
= 416 1
+ 369 369
+ 369 1
+ 51 110
= 419 420
+ 51 5
+ 422 1
+ 51 8
= 423 424
all 425
spec 23 51 276
spec 426 51 427
spec 421 369 428
* 51 369
+ 430 430
= 431 1
+ 369 430
= 433 419
= 430 1
+ 278 278
= 436 1
+ 51 278
= 438 110
refl 438
law 440
subst 439 278 51 392 441
+ 1 278
= 436 443
refl 436
law 445
subst 444 278 51 392 446
subst 437 438 369 442 447
* 51 110
+ 278 52
= 449 450
* 51 8
+ 111 52
= 452 453
all 454
spec 71 51 276
spec 455 51 456
spec 451 51 457
subst 435 436 369 448 458
refl 433
law 460
subst 434 430 369 459 461
+ 1 430
= 431 463
refl 431
law 465
subst 464 430 369 459 466
subst 432 433 418 462 467
* 369 1
+ 52 52
= 469 470
* 422 1
+ 52 56
= 472 473
all 474
spec 77 51 276
spec 475 51 476
spec 471 369 477
subst 417 431 418 468 478
subst 417 418 407 429 479
* 369 279
= 481 469
refl 481
law 483
subst 482 279 369 396 484
= 401 284
refl 401
law 487
subst 486 117 369 390 488
subst 415 481 416 485 489
subst 415 416 407 480 490
refl 402
law 492
subst 414 401 407 491 493
subst 409 410 407 412 494
subst 408 402 407 495 493
+ 406 51
= 497 1
+ 369 51
+ 51 499
= 500 110
spec 421 51 428
refl 500
law 503
subst 501 499 406 502 504
+ 406 1
+ 51 419
= 506 507
spec 426 369 427
spec 508 51 509
subst 498 500 407 505 510
s 406
= 1 497
+ 406 0
s 514
= 515 378
add0 406
law 517
refl 515
law 519
subst 516 514 406 518 520
addS 406 0
law 522
subst 498 515 512 521 523
refl 497
law 525
subst 513 497 512 524 526
= 119 378
= 118 1
s 369
= 1 499
= 499 1
+ 369 0
s 533
= 534 378
add0 369
law 536
refl 534
law 538
subst 535 533 369 537 539
addS 369 0
law 541
subst 532 534 530 540 542
refl 499
law 544
subst 531 499 530 543 545
= 118 378
refl 118
law 548
subst 547 117 369 390 549
subst 529 530 499 546 550
subst 529 499 406 502 551
refl 119
law 553
subst 528 118 406 552 554
subst 405 512 497 527 555
subst 405 497 407 511 556
subst 405 407 402 496 557
mp 403 404 558
intro 559
mp 289 400 560
intro 561
mp 292 276 562
+ 117 51
= 564 294
spec 296 51 276
= 564 1
= 1 294
= 294 1
= 294 378
= 293 1
* 369 51
= 572 1
spec 471 51 477
subst 573 436 369 448 574
* 1 51
= 293 576
refl 293
law 578
subst 577 117 369 390 579
subst 571 572 369 575 580
refl 294
law 582
subst 570 293 369 581 583
subst 569 530 499 546 584
subst 569 499 406 502 585
subst 568 294 406 586 583
+ 1 51
= 564 588
refl 564
law 590
subst 589 117 369 390 591
subst 567 499 406 502 592
subst 567 406 294 587 593
mp 565 566 594
intro 595
mp 298 276 596
* 51 294
+ 598 51
= 119 599
spec 302 51 276
= 1 599
= 599 1
= 599 588
= 598 1
* 51 406
= 606 1
+ 278 430
= 608 1
+ 51 430
= 610 110
refl 610
law 612
subst 611 430 369 459 613
= 608 463
refl 608
law 616
subst 615 278 51 392 617
subst 609 610 406 614 618
spec 451 369 457
subst 607 608 406 619 620
= 598 52
refl 598
law 623
subst 622 294 406 586 624
subst 605 606 406 621 625
refl 599
law 627
subst 604 598 406 626 628
subst 603 497 407 511 629
subst 602 599 407 630 628
subst 405 407 599 631 557
mp 600 601 632
intro 633
mp 304 597 634
intro 635
mp 307 276 636
= 147 145
imp 638 80
all 639
imp 640 80
spec 108 152 276
= 2 145
imp 643 80
all 644
imp 645 80
s 154
s 647
+ 648 1
= 649 0
imp 650 80
all 651
imp 652 80
= 649 5
imp 654 80
all 655
imp 656 80
imp 83 657
imp 653 658
s 235
s 660
+ 661 1
= 662 17
imp 663 80
all 664
imp 665 80
= 662 5
imp 667 80
all 668
imp 669 80
imp 94 670
imp 666 671
all 672
s 152
spec 102 674 276
spec 673 0 675
spec 659 152 676
mp 151 677 276
spec 83 152 276
mp 646 678 679
mp 641 642 680
intro 681
dne 682
intro 683
intro 684
intro 685
gen 686
gen 687
gen 688
mp 358 276 689
mp 292 690 562
intro 691
mp 361 637 692
intro 693
mp 364 563 694
intro 695
mp 367 368 696
intro 697
mp 220 277 698
intro 699
intro 700
= 378 0
nz 1
law 703
+ 5 378
+ 5 0
= 705 706
+ 1 6
= 708 413
= 6 0
imp 709 710
+ 1 152
= 712 13
= 152 5
imp 713 714
all 715
spec 46 378 276
spec 716 0 717
spec 711 5 718
+ 17 6
= 720 1
+ 152 5
= 722 1
+ 17 0
= 1 724
add0 5
law 726
refl 706
law 728
subst 725 706 5 727 729
subst 723 5 706 730 276
+ 51 13
= 1 722
+ 51 17
+ 734 5
= 735 1
+ 51 18
= 737 110
= 25 42
spec 15 5 276
spec 739 1 740
refl 424
law 742
subst 738 8 13 741 743
+ 734 1
+ 51 25
= 745 746
spec 426 5 427
spec 747 1 748
subst 736 424 732 744 749
= 722 13
= 152 1
+ 5 51
spec 739 51 740
+ 17 51
= 1 755
= 755 1
s 706
s 724
= 759 378
refl 758
law 761
subst 760 706 5 727 762
addS 5 0
law 764
subst 757 758 6 763 765
refl 753
law 767
subst 756 753 6 766 768
subst 752 753 422 754 769
refl 7
law 771
subst 751 6 422 770 772
subst 723 423 732 750 773
subst 733 7 732 774 772
+ 5 110
+ 17 422
= 777 1
+ 17 110
= 779 746
+ 85 8
+ 5 86
= 781 782
all 783
spec 34 5 276
spec 784 51 785
spec 780 1 786
subst 778 424 732 744 787
= 720 25
= 6 1
spec 15 1 276
spec 14 51 791
= 1 753
= 753 1
s 413
= 758 378
add0 1
law 797
refl 795
law 799
subst 796 413 1 798 800
addS 1 0
law 802
subst 794 795 378 801 803
refl 588
law 805
subst 793 588 378 804 806
subst 790 588 110 792 807
refl 705
law 809
subst 789 378 110 808 810
subst 721 776 732 788 811
subst 721 732 7 775 812
subst 721 7 706 731 813
mp 707 719 814
mp 702 704 815
mp 80 276 816
intro 817
gen 818
mp 106 276 819
intro 820
dne 821
intro 822
gen 823
mp 109 701 824
intro 825
+ 154 1
= 827 17
imp 828 80
all 829
imp 830 80
+ 235 1
= 832 85
imp 833 80
all 834
imp 835 80
+ 154 8
= 837 17
spec 834 8 276
+ 235 18
= 840 1
= 1 85
+ 154 5
= 1 843
refl 86
law 845
subst 844 86 17 276 846
refl 17
law 848
subst 842 17 86 847 849
= 840 13
= 1 154
+ 235 17
= 1 853
refl 843
law 855
subst 854 843 85 276 856
refl 85
law 858
subst 852 85 843 857 859
+ 5 154
+ 1 861
+ 843 1
+ 853 5
= 1 864
= 864 1
+ 861 1
+ 17 235
+ 868 5
= 869 1
+ 1 154
+ 5 871
spec 784 1 785
spec 32 154 873
+ 5 827
+ 235 5
+ 17 876
= 877 25
+ 1 235
= 832 879
spec 15 154 276
spec 880 1 881
refl 875
law 883
subst 878 827 871 882 884
+ 868 1
+ 17 832
= 886 887
+ 85 5
+ 889 1
= 890 781
all 891
spec 23 5 276
spec 892 154 893
spec 888 1 894
subst 870 875 872 885 895
subst 870 872 862 874 896
= 864 13
spec 880 5 881
refl 863
law 900
subst 898 843 861 899 901
subst 866 867 862 897 902
subst 865 863 862 903 901
+ 154 13
+ 5 17
+ 235 906
= 907 1
+ 1 843
+ 5 853
= 910 8
refl 909
law 912
subst 911 843 861 899 913
+ 235 8
+ 5 832
= 915 916
v n6
+ 918 8
+ 918 1
+ 5 920
= 919 921
all 922
spec 34 154 276
spec 923 1 924
spec 917 5 925
subst 908 909 862 914 926
= 840 832
refl 837
law 929
subst 928 8 13 741 930
subst 841 905 862 927 931
subst 841 862 863 904 932
subst 851 843 85 860 933
subst 841 86 17 850 934
mp 838 839 935
intro 936
mp 836 276 937
intro 938
gen 939
mp 89 276 940
intro 941
dne 942
mp 831 276 943
intro 944
gen 945
mp 89 276 946
intro 947
dne 948
intro 949
intro 950
gen 951
gen 952
gen 953
mp 103 826 954
intro 955
spec 81 1 276
spec 3 1 276
mp 3 957 958
intro 959
gen 960
mp 84 956 961
intro 962
+ 85 17
* 964 5
= 965 1
* 1 18
* 5 964
= 968 1
* 1 17
+ 970 61
* 5 85
* 5 17
+ 972 973
= 974 1
+ 67 61
* 85 5
+ 977 973
+ 977 1
= 978 979
spec 63 1 276
spec 62 5 981
refl 976
law 983
subst 980 61 56 982 984
+ 1 973
= 974 986
spec 62 17 981
refl 971
law 989
subst 987 970 67 988 990
subst 975 976 74 985 991
* 5 86
+ 972 56
= 993 994
spec 71 1 276
spec 70 17 996
spec 995 5 997
subst 969 971 74 992 998
* 964 1
* 1 964
= 1000 1001
spec 63 18 276
spec 1002 1 1003
subst 966 967 74 999 1004
gen 1005
gen 1006
gen 1007
mp 78 963 1008
intro 1009
* 17 705
* 17 378
+ 66 1012
= 1011 1013
imp 69 1014
all 1015
* 5 413
* 5 0
+ 56 1018
= 1017 1019
ind 69
* 17 706
= 1022 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1026 1027
* 17 0
= 1 1029
mul0 5
law 1031
refl 1018
law 1033
subst 1030 1018 0 1032 1034
refl 1025
law 1036
subst 1028 0 1018 1035 1037
= 1 1026
add0 56
law 1040
subst 1039 1025 56 1041 1037
subst 1024 1025 1019 1038 1042
= 1022 67
refl 1017
law 1045
subst 1044 413 1 798 1046
subst 1023 56 1019 1043 1047
mp 1020 1021 1048
* 85 720
= 1050 1
* 17 9
* 85 185
= 1053 1
+ 65 17
* 85 18
+ 1056 85
= 1057 1
+ 68 17
* 85 17
+ 1060 977
+ 1061 85
= 1062 1
+ 67 17
+ 66 1064
+ 977 85
+ 1060 1066
+ 1060 1
= 1067 1068
* 85 6
= 1 1070
mulS 17 1
law 1072
refl 1012
law 1074
subst 1071 1012 1064 1073 1075
refl 1065
law 1077
subst 1069 1064 1012 1076 1078
+ 1061 1
+ 1060 979
= 1080 1081
* 154 85
+ 1083 5
+ 1084 1
+ 1083 8
= 1085 1086
all 1087
spec 23 66 276
spec 1088 67 1089
spec 1082 17 1090
subst 1063 1065 1013 1079 1091
+ 1 85
= 1057 1093
refl 1055
law 1095
subst 1094 65 68 276 1096
subst 1058 1059 1013 1092 1097
mulS 17 8
law 1099
subst 1054 1055 1013 1098 1100
* 85 1
= 1050 1102
addS 5 1
law 1104
refl 1011
law 1106
subst 1103 705 9 1105 1107
subst 1051 1052 1013 1101 1108
intro 1109
gen 1110
mp 1016 1049 1111
gen 1112
gen 1113
mp 72 1010 1114
intro 1115
* 5 378
* 378 5
= 1117 1118
imp 62 1119
all 1120
* 1 0
= 1122 48
ind 62
= 1018 1
* 0 5
= 1 1126
spec 49 1 276
refl 48
law 1129
subst 1127 48 0 1128 1130
mul0 1
law 1132
subst 1125 0 48 1131 1133
mp 1123 1124 1134
* 17 6
= 1136 1
+ 56 5
+ 66 17
= 1139 1
+ 61 5
* 6 17
= 1 1142
spec 59 1 276
spec 58 5 1144
refl 1118
law 1146
subst 1143 1118 1141 1145 1147
= 1139 42
refl 1138
law 1150
subst 1149 56 61 276 1151
subst 1140 1141 1118 1148 1152
mulS 5 1
law 1154
subst 1137 1138 1118 1153 1155
intro 1156
gen 1157
mp 1121 1135 1158
gen 1159
mp 64 1116 1160
intro 1161
* 6 378
+ 1117 378
= 1163 1164
imp 58 1165
all 1166
* 378 0
+ 1122 0
= 1168 1169
ind 58
* 6 0
= 1172 1
= 0 1
+ 1018 0
= 1 1175
add0 1122
law 1177
refl 1169
law 1179
subst 1176 1169 1122 1178 1180
= 1 1018
refl 1122
law 1183
subst 1182 1122 0 1133 1184
subst 1174 1122 1169 1181 1185
mul0 378
law 1187
subst 1173 0 1169 1186 1188
mp 1170 1171 1189
* 152 6
= 1191 1
+ 55 6
* 152 5
+ 1194 152
= 1195 1
+ 57 6
+ 66 5
+ 1198 152
= 1199 1
+ 57 5
s 1201
+ 1198 17
s 1203
= 1204 1
+ 1138 1
s 1206
+ 1139 5
s 1208
= 1209 1
+ 1138 378
+ 1139 6
= 1212 708
= 1 1136
refl 1117
law 1215
subst 1214 1117 1138 1155 1216
refl 1211
law 1218
subst 1213 1138 1117 1217 1219
= 1 1212
addS 1138 1
law 1222
subst 1221 1211 1207 1223 1219
subst 1210 1211 1164 1220 1224
= 1204 378
+ 1198 1
+ 1027 5
= 1227 1228
+ 1060 5
+ 1230 1
+ 1068 5
= 1231 1232
all 1233
spec 29 56 276
spec 1234 1 1235
spec 1229 5 1236
refl 1202
law 1238
subst 1226 1201 1206 1237 1239
subst 1205 1207 1164 1225 1240
addS 57 5
law 1242
subst 1200 1202 1164 1241 1243
= 1195 712
refl 1193
law 1246
subst 1245 55 57 276 1247
subst 1196 1197 1164 1244 1248
mulS 6 1
law 1250
subst 1192 1193 1164 1249 1251
intro 1252
gen 1253
mp 1167 1190 1254
gen 1255
mp 60 1162 1256
intro 1257
* 51 378
= 1259 378
imp 53 1260
all 1261
* 51 0
= 1263 0
ind 53
mul0 51
law 1266
mp 1264 1265 1267
* 51 6
= 1269 1
+ 52 51
+ 111 51
= 1272 1
+ 52 0
s 1274
+ 111 0
s 1276
= 1277 1
s 52
= 112 378
refl 1279
law 1281
subst 1280 52 1 276 1282
= 1277 378
add0 52
law 1285
refl 1275
law 1287
subst 1284 1274 52 1286 1288
subst 1278 1279 378 1283 1289
addS 52 0
law 1291
subst 1273 1275 378 1290 1292
mulS 51 1
law 1294
subst 1270 1271 378 1293 1295
intro 1296
gen 1297
mp 1262 1268 1298
mp 54 1258 1299
intro 1300
* 0 378
= 1302 0
imp 49 1303
all 1304
* 0 0
= 1306 0
ind 49
mul0 0
law 1309
mp 1307 1308 1310
* 0 6
= 1312 1
+ 48 0
+ 1126 0
= 1315 1
add0 48
law 1317
subst 1316 48 0 276 1318
mulS 0 1
law 1320
subst 1313 1314 0 1319 1321
intro 1322
gen 1323
mp 1305 1311 1324
mp 50 1301 1325
intro 1326
= 86 25
= 85 17
imp 1328 1329
= 827 8
= 154 5
imp 1331 1332
all 1333
spec 40 17 276
spec 1334 5 1335
spec 1330 1 1336
= 889 1
+ 5 85
= 1339 1
spec 14 5 791
subst 1340 13 8 1341 276
= 86 1093
spec 15 17 276
spec 1343 1 1344
subst 1338 42 8 1342 1345
mp 36 1337 1346
intro 1347
gen 1348
gen 1349
gen 1350
mp 47 1327 1351
intro 1352
+ 17 378
= 1354 705
imp 1355 37
imp 38 1356
all 1357
= 706 413
= 5 1
imp 1359 1360
ind 38
= 17 1
= 724 1
subst 1364 413 1 798 276
subst 1363 706 1 1365 730
intro 1366
mp 1361 1362 1367
s 25
= 1369 9
inj 25 8
law 1371
s 889
= 1373 1
+ 85 6
= 1375 1
subst 1376 705 9 1105 276
= 1 1375
addS 17 1
law 1379
refl 1354
law 1381
subst 1378 1354 1369 1380 1382
subst 1374 1354 9 1377 1383
mp 1370 1372 1384
mp 36 276 1385
intro 1386
intro 1387
gen 1388
mp 1358 1368 1389
gen 1390
gen 1391
mp 41 1353 1392
intro 1393
+ 85 18
= 1395 1
+ 964 5
= 1397 1
+ 906 1
+ 17 85
+ 1400 1
+ 17 86
= 1401 1402
spec 892 17 893
spec 1403 1 1404
= 1397 13
spec 1343 5 1344
refl 19
law 1408
subst 1406 18 906 1407 1409
subst 1398 1399 31 1405 1410
= 1 1397
+ 964 1
+ 85 25
= 1413 1414
= 863 837
all 1416
spec 23 17 276
spec 1417 5 1418
spec 1415 1 1419
subst 1412 19 20 1420 1409
subst 1396 19 31 1411 1421
gen 1422
gen 1423
gen 1424
mp 35 1394 1425
intro 1426
+ 17 13
+ 889 17
= 1 1429
spec 1417 1 1418
spec 891 5 1431
refl 26
law 1433
subst 1430 26 1428 1432 1434
= 1395 86
refl 20
law 1437
subst 1436 8 13 741 1438
subst 1396 1428 26 1435 1439
subst 1398 20 26 1440 1420
gen 1441
gen 1442
gen 1443
mp 30 1427 1444
intro 1445
+ 18 378
+ 17 705
= 1447 1448
imp 21 1449
all 1450
+ 8 0
+ 5 413
= 1452 1453
ind 21
+ 18 0
= 1456 1
= 18 25
= 1 706
refl 413
law 1460
subst 1459 413 1 798 1461
refl 8
law 1463
subst 1458 1 413 1462 1464
add0 8
law 1466
subst 1457 8 1453 1465 1467
mp 1454 1455 1468
+ 964 6
= 1470 1
s 19
s 1397
= 1473 1
s 20
s 1395
= 1476 1
+ 17 9
+ 85 185
= 1479 86
= 1 720
subst 1481 705 9 1105 810
refl 1478
law 1483
subst 1480 9 705 1482 1484
= 1 1479
addS 17 8
law 1487
subst 1486 1478 1475 1488 1484
subst 1477 1478 1448 1485 1489
= 1473 378
refl 1472
law 1492
subst 1491 19 20 276 1493
subst 1474 1475 1448 1490 1494
addS 18 1
law 1496
subst 1471 1472 1448 1495 1497
intro 1498
gen 1499
mp 1451 1469 1500
gen 1501
gen 1502
mp 24 1446 1503
intro 1504
+ 378 5
= 705 1506
imp 14 1507
all 1508
= 413 2
ind 14
= 706 1
+ 0 5
= 1 1513
refl 2
law 1515
subst 1514 2 1 958 1516
subst 1512 1 2 1517 798
mp 1510 1511 1518
= 185 1
s 13
+ 6 17
= 1 1522
spec 11 1 276
spec 10 5 1524
refl 1506
law 1526
subst 1523 1506 1521 1525 1527
= 185 378
refl 9
law 1530
subst 1529 8 13 276 1531
subst 1520 1521 1506 1528 1532
subst 721 9 1506 1533 1105
intro 1534
gen 1535
mp 1509 1519 1536
gen 1537
mp 16 1505 1538
intro 1539
+ 6 378
s 705
= 1541 1542
imp 10 1543
all 1544
+ 378 0
= 1546 795
ind 10
+ 6 0
= 1549 1
= 6 378
refl 378
law 1552
subst 1551 1 413 1462 1553
add0 378
law 1555
subst 1550 378 795 1554 1556
mp 1547 1548 1557
+ 152 6
= 1559 1
s 7
s 722
= 1562 1
s 9
s 185
= 1565 378
refl 1564
law 1567
subst 1566 9 705 1482 1568
= 1562 378
refl 1561
law 1571
subst 1570 7 9 276 1572
subst 1563 1564 1542 1569 1573
addS 6 1
law 1575
subst 1560 1561 1542 1574 1576
intro 1577
gen 1578
mp 1545 1558 1579
gen 1580
mp 12 1540 1581
intro 1582
+ 0 378
= 1584 378
imp 3 1585
all 1586
+ 0 0
= 1588 0
ind 3
add0 0
law 1591
mp 1589 1590 1592
+ 0 6
= 1594 1
s 2
s 1513
= 1597 378
refl 1596
law 1599
subst 1598 2 1 276 1600
addS 0 1
law 1602
subst 1595 1596 378 1601 1603
intro 1604
gen 1605
mp 1587 1593 1606
mp 4 1583 1607"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    ((∀ n0 : Nat, (((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ n2)) + n5) = 0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n3 + n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) + (n3 + n4))) → False)) → False) → False)) → False))))))) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∃ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) ∧ (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ n2)) + n5) = 0)) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n3 + n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) + (n3 + n4))))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end IntFibReplay_fib_start_zero

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace IntFibReplay_fib_start_zero
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end IntFibReplay_fib_start_zero
