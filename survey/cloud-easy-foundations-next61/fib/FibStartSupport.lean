import GraphBridge

namespace Peanlib.Checked.fib_start_zero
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
end Peanlib.Checked.fib_start_zero

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.fib_start_zero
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

end Peanlib.Checked.fib_start_zero


namespace Peanlib.Checked.fib_start_one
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
= 42 1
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
imp 38 8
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
s 17
+ 104 1
= 105 6
imp 106 80
all 107
imp 108 80
imp 94 109
all 110
all 111
= 7 5
imp 113 80
all 114
imp 115 80
imp 116 80
all 117
+ 51 1
= 119 6
imp 120 80
all 121
imp 122 80
all 123
* 51 5
s 125
= 119 126
imp 127 80
all 128
imp 129 80
s 51
s 131
s 132
* 1 126
+ 134 0
= 133 135
imp 136 80
all 137
imp 138 80
imp 139 80
imp 130 140
imp 141 80
+ 131 1
* 131 5
s 144
= 143 145
imp 146 80
all 147
imp 148 80
* 1 145
+ 150 51
= 133 151
imp 152 80
all 153
imp 154 80
imp 155 80
imp 149 156
imp 157 80
s 85
s 159
+ 160 1
= 161 51
imp 162 80
all 163
imp 164 80
v n4
* 159 166
s 167
= 105 168
imp 169 80
all 170
imp 171 80
* 1 168
+ 173 17
= 133 174
imp 175 80
all 176
imp 177 80
imp 178 80
imp 172 179
imp 180 80
* 160 166
s 182
= 7 183
imp 184 80
all 185
imp 186 80
* 1 183
+ 188 5
= 133 189
imp 190 80
all 191
imp 192 80
imp 193 80
imp 187 194
imp 195 80
s 18
+ 197 1
s 160
* 199 166
s 200
= 198 201
imp 202 80
all 203
imp 204 80
* 1 201
+ 206 18
= 133 207
imp 208 80
all 209
imp 210 80
imp 211 80
imp 205 212
imp 213 80
imp 196 214
imp 181 215
imp 165 216
all 217
all 218
all 219
imp 158 80
imp 220 221
imp 222 80
imp 223 80
imp 158 224
imp 225 80
imp 226 80
imp 142 227
imp 228 80
imp 229 80
all 230
imp 231 80
= 17 135
imp 233 80
all 234
imp 235 80
imp 236 80
imp 130 237
imp 238 80
= 17 151
imp 240 80
all 241
imp 242 80
imp 243 80
imp 149 244
imp 245 80
v n5
= 247 174
imp 248 80
all 249
imp 250 80
imp 251 80
imp 172 252
imp 253 80
= 247 189
imp 255 80
all 256
imp 257 80
imp 258 80
imp 187 259
imp 260 80
= 247 207
imp 262 80
all 263
imp 264 80
imp 265 80
imp 205 266
imp 267 80
imp 261 268
imp 254 269
imp 165 270
all 271
all 272
all 273
imp 246 80
imp 274 275
imp 276 80
imp 277 80
imp 246 278
imp 279 80
imp 280 80
imp 239 281
imp 282 80
imp 283 80
all 284
imp 285 80
imp 286 80
hyp
spec 287 133 288
* 51 51
s 290
= 119 291
imp 292 80
all 293
imp 294 80
* 1 291
+ 296 0
= 133 297
imp 298 80
all 299
imp 300 80
imp 301 80
imp 295 302
imp 303 80
* 131 51
s 305
= 143 306
imp 307 80
all 308
imp 309 80
* 1 306
+ 311 51
= 133 312
imp 313 80
all 314
imp 315 80
imp 316 80
imp 310 317
imp 318 80
* 159 51
s 320
= 105 321
imp 322 80
all 323
imp 324 80
* 1 321
+ 326 17
= 133 327
imp 328 80
all 329
imp 330 80
imp 331 80
imp 325 332
imp 333 80
* 160 51
s 335
= 7 336
imp 337 80
all 338
imp 339 80
* 1 336
+ 341 5
= 133 342
imp 343 80
all 344
imp 345 80
imp 346 80
imp 340 347
imp 348 80
* 199 51
s 350
= 198 351
imp 352 80
all 353
imp 354 80
* 1 351
+ 356 18
= 133 357
imp 358 80
all 359
imp 360 80
imp 361 80
imp 355 362
imp 363 80
imp 349 364
imp 334 365
imp 165 366
all 367
all 368
all 369
imp 319 80
imp 370 371
imp 372 80
imp 373 80
imp 319 374
imp 375 80
imp 376 80
imp 304 377
imp 378 80
spec 230 51 288
+ 51 51
= 381 291
spec 293 51 288
= 1 291
= 291 1
= 1 381
= 381 1
+ 51 0
s 388
s 1
= 389 390
add0 51
law 392
refl 389
law 394
subst 391 388 51 393 395
addS 51 0
law 397
subst 387 389 131 396 398
refl 381
law 400
subst 386 381 131 399 401
= 291 390
spec 53 51 288
refl 291
law 405
subst 403 290 51 404 406
subst 385 131 381 402 407
subst 384 291 381 408 406
mp 382 383 409
intro 410
mp 295 288 411
* 131 291
+ 413 0
= 133 414
spec 299 131 288
= 133 1
+ 51 381
+ 51 418
= 1 414
= 414 1
+ 419 0
add0 419
law 423
+ 1 0
= 414 425
= 413 1
* 381 381
= 428 1
+ 381 381
+ 381 1
+ 51 119
= 431 432
+ 51 5
+ 434 1
+ 51 8
= 435 436
all 437
spec 23 51 288
spec 438 51 439
spec 433 381 440
* 51 381
+ 442 442
= 443 1
+ 381 442
= 445 431
= 442 1
+ 290 290
= 448 1
+ 51 290
= 450 119
refl 450
law 452
subst 451 290 51 404 453
+ 1 290
= 448 455
refl 448
law 457
subst 456 290 51 404 458
subst 449 450 381 454 459
* 51 119
+ 290 52
= 461 462
* 51 8
+ 125 52
= 464 465
all 466
spec 71 51 288
spec 467 51 468
spec 463 51 469
subst 447 448 381 460 470
refl 445
law 472
subst 446 442 381 471 473
+ 1 442
= 443 475
refl 443
law 477
subst 476 442 381 471 478
subst 444 445 430 474 479
* 381 1
+ 52 52
= 481 482
* 434 1
+ 52 56
= 484 485
all 486
spec 77 51 288
spec 487 51 488
spec 483 381 489
subst 429 443 430 480 490
subst 429 430 419 441 491
* 381 291
= 493 481
refl 493
law 495
subst 494 291 381 408 496
= 413 296
refl 413
law 499
subst 498 131 381 402 500
subst 427 493 428 497 501
subst 427 428 419 492 502
refl 414
law 504
subst 426 413 419 503 505
subst 421 422 419 424 506
subst 420 414 419 507 505
+ 418 51
= 509 1
+ 381 51
+ 51 511
= 512 119
spec 433 51 440
refl 512
law 515
subst 513 511 418 514 516
+ 418 1
+ 51 431
= 518 519
spec 438 381 439
spec 520 51 521
subst 510 512 419 517 522
s 418
= 1 509
+ 418 0
s 526
= 527 390
add0 418
law 529
refl 527
law 531
subst 528 526 418 530 532
addS 418 0
law 534
subst 510 527 524 533 535
refl 509
law 537
subst 525 509 524 536 538
= 133 390
= 132 1
s 381
= 1 511
= 511 1
+ 381 0
s 545
= 546 390
add0 381
law 548
refl 546
law 550
subst 547 545 381 549 551
addS 381 0
law 553
subst 544 546 542 552 554
refl 511
law 556
subst 543 511 542 555 557
= 132 390
refl 132
law 560
subst 559 131 381 402 561
subst 541 542 511 558 562
subst 541 511 418 514 563
refl 133
law 565
subst 540 132 418 564 566
subst 417 524 509 539 567
subst 417 509 419 523 568
subst 417 419 414 508 569
mp 415 416 570
intro 571
mp 301 412 572
intro 573
mp 304 288 574
+ 131 51
= 576 306
spec 308 51 288
= 576 1
= 1 306
= 306 1
= 306 390
= 305 1
* 381 51
= 584 1
spec 483 51 489
subst 585 448 381 460 586
* 1 51
= 305 588
refl 305
law 590
subst 589 131 381 402 591
subst 583 584 381 587 592
refl 306
law 594
subst 582 305 381 593 595
subst 581 542 511 558 596
subst 581 511 418 514 597
subst 580 306 418 598 595
+ 1 51
= 576 600
refl 576
law 602
subst 601 131 381 402 603
subst 579 511 418 514 604
subst 579 418 306 599 605
mp 577 578 606
intro 607
mp 310 288 608
* 51 306
+ 610 51
= 133 611
spec 314 51 288
= 1 611
= 611 1
= 611 600
= 610 1
* 51 418
= 618 1
+ 290 442
= 620 1
+ 51 442
= 622 119
refl 622
law 624
subst 623 442 381 471 625
= 620 475
refl 620
law 628
subst 627 290 51 404 629
subst 621 622 418 626 630
spec 463 381 469
subst 619 620 418 631 632
= 610 52
refl 610
law 635
subst 634 306 418 598 636
subst 617 618 418 633 637
refl 611
law 639
subst 616 610 418 638 640
subst 615 509 419 523 641
subst 614 611 419 642 640
subst 417 419 611 643 569
mp 612 613 644
intro 645
mp 316 609 646
intro 647
mp 319 288 648
= 161 159
imp 650 80
all 651
imp 652 80
spec 117 104 288
= 119 159
imp 655 80
all 656
imp 657 80
s 166
s 659
+ 660 1
= 661 51
imp 662 80
all 663
imp 664 80
= 119 5
imp 666 80
all 667
imp 668 80
= 661 5
imp 670 80
all 671
imp 672 80
imp 669 673
imp 665 674
s 247
s 676
+ 677 1
= 678 17
imp 679 80
all 680
imp 681 80
= 678 5
imp 683 80
all 684
imp 685 80
imp 94 686
imp 682 687
all 688
s 104
spec 102 690 288
spec 689 51 691
spec 675 104 692
mp 165 693 288
spec 123 17 288
mp 658 694 695
mp 653 654 696
intro 697
dne 698
intro 699
intro 700
intro 701
gen 702
gen 703
gen 704
mp 370 288 705
mp 319 706 648
intro 707
mp 373 649 708
intro 709
mp 376 575 710
intro 711
mp 379 380 712
intro 713
mp 232 289 714
intro 715
intro 716
imp 83 123
spec 111 0 288
spec 718 1 719
spec 83 1 288
mp 83 720 721
gen 722
mp 124 717 723
intro 724
= 390 0
nz 1
law 727
+ 5 390
+ 5 0
= 729 730
+ 1 6
= 732 425
= 6 0
imp 733 734
+ 1 104
= 736 13
= 104 5
imp 737 738
all 739
spec 46 390 288
spec 740 0 741
spec 735 5 742
+ 17 6
= 744 1
+ 104 5
= 746 1
+ 17 0
= 1 748
add0 5
law 750
refl 730
law 752
subst 749 730 5 751 753
subst 747 5 730 754 288
+ 51 13
= 1 746
+ 51 17
+ 758 5
= 759 1
+ 51 18
= 761 119
= 25 42
spec 15 5 288
spec 763 1 764
refl 436
law 766
subst 762 8 13 765 767
+ 758 1
+ 51 25
= 769 770
spec 438 5 439
spec 771 1 772
subst 760 436 756 768 773
= 746 13
= 104 1
+ 5 51
spec 763 51 764
+ 17 51
= 1 779
= 779 1
s 730
s 748
= 783 390
refl 782
law 785
subst 784 730 5 751 786
addS 5 0
law 788
subst 781 782 6 787 789
refl 777
law 791
subst 780 777 6 790 792
subst 776 777 434 778 793
refl 7
law 795
subst 775 6 434 794 796
subst 747 435 756 774 797
subst 757 7 756 798 796
+ 5 119
+ 17 434
= 801 1
+ 17 119
= 803 770
+ 85 8
+ 5 86
= 805 806
all 807
spec 34 5 288
spec 808 51 809
spec 804 1 810
subst 802 436 756 768 811
= 744 25
= 6 1
spec 15 1 288
spec 14 51 815
= 1 777
= 777 1
s 425
= 782 390
add0 1
law 821
refl 819
law 823
subst 820 425 1 822 824
addS 1 0
law 826
subst 818 819 390 825 827
refl 600
law 829
subst 817 600 390 828 830
subst 814 600 119 816 831
refl 729
law 833
subst 813 390 119 832 834
subst 745 800 756 812 835
subst 745 756 7 799 836
subst 745 7 730 755 837
mp 731 743 838
mp 726 728 839
mp 80 288 840
intro 841
gen 842
mp 115 288 843
intro 844
dne 845
intro 846
gen 847
mp 118 725 848
intro 849
+ 159 1
= 851 104
imp 852 80
all 853
imp 854 80
spec 853 1 288
+ 159 5
= 857 390
= 1 17
+ 85 5
= 1 860
refl 25
law 862
subst 861 25 5 288 863
refl 5
law 865
subst 859 5 25 864 866
= 857 1
+ 51 42
s 25
s 860
= 1 871
= 871 1
+ 42 51
+ 5 85
+ 875 51
= 876 1
+ 1 758
= 800 436
spec 34 1 288
spec 33 51 880
spec 879 17 881
+ 1 779
+ 85 51
+ 5 884
= 885 8
+ 1 85
= 86 887
spec 15 17 288
spec 888 51 889
refl 883
law 891
subst 886 779 758 890 892
+ 875 1
= 894 806
spec 23 1 288
spec 22 17 896
spec 895 51 897
subst 877 883 878 893 898
subst 877 878 869 882 899
s 42
= 1 876
+ 42 0
s 903
+ 875 0
s 905
= 906 390
add0 42
law 908
refl 904
law 910
subst 907 903 42 909 911
addS 42 0
law 913
subst 877 904 901 912 914
refl 874
law 916
subst 902 874 901 915 917
= 871 390
spec 888 1 889
refl 870
law 921
subst 919 25 42 920 922
subst 873 901 874 918 923
subst 873 874 869 900 924
subst 872 870 869 925 922
+ 51 85
+ 927 5
= 928 1
+ 51 860
= 930 119
refl 770
law 932
subst 931 25 42 920 933
+ 927 1
+ 51 86
= 935 936
spec 438 17 439
spec 937 1 938
subst 929 770 869 934 939
= 857 13
= 159 1
= 1 884
= 884 1
+ 85 0
s 945
= 946 390
add0 17
law 948
refl 783
law 950
subst 947 748 17 949 951
addS 17 0
law 953
subst 944 783 104 952 954
refl 779
law 956
subst 943 779 104 955 957
subst 942 779 758 890 958
refl 105
law 960
subst 941 104 758 959 961
subst 868 769 869 940 962
subst 868 869 870 926 963
subst 858 25 5 867 964
mp 106 856 965
intro 966
mp 855 288 967
intro 968
gen 969
mp 93 288 970
intro 971
dne 972
intro 973
gen 974
gen 975
mp 112 850 976
intro 977
+ 166 1
= 979 17
imp 980 80
all 981
imp 982 80
+ 247 1
= 984 85
imp 985 80
all 986
imp 987 80
+ 166 8
= 989 17
spec 986 8 288
+ 247 18
= 992 1
= 1 85
+ 166 5
= 1 995
refl 86
law 997
subst 996 86 17 288 998
refl 17
law 1000
subst 994 17 86 999 1001
= 992 13
= 1 166
+ 247 17
= 1 1005
refl 995
law 1007
subst 1006 995 85 288 1008
refl 85
law 1010
subst 1004 85 995 1009 1011
+ 5 166
+ 1 1013
+ 995 1
+ 1005 5
= 1 1016
= 1016 1
+ 1013 1
+ 17 247
+ 1020 5
= 1021 1
+ 1 166
+ 5 1023
spec 808 1 809
spec 32 166 1025
+ 5 979
+ 247 5
+ 17 1028
= 1029 25
+ 1 247
= 984 1031
spec 15 166 288
spec 1032 1 1033
refl 1027
law 1035
subst 1030 979 1023 1034 1036
+ 1020 1
+ 17 984
= 1038 1039
+ 860 1
= 1041 805
all 1042
spec 23 5 288
spec 1043 166 1044
spec 1040 1 1045
subst 1022 1027 1024 1037 1046
subst 1022 1024 1014 1026 1047
= 1016 13
spec 1032 5 1033
refl 1015
law 1051
subst 1049 995 1013 1050 1052
subst 1018 1019 1014 1048 1053
subst 1017 1015 1014 1054 1052
+ 166 13
+ 5 17
+ 247 1057
= 1058 1
+ 1 995
+ 5 1005
= 1061 8
refl 1060
law 1063
subst 1062 995 1013 1050 1064
+ 247 8
+ 5 984
= 1066 1067
v n6
+ 1069 8
+ 1069 1
+ 5 1071
= 1070 1072
all 1073
spec 34 166 288
spec 1074 1 1075
spec 1068 5 1076
subst 1059 1060 1014 1065 1077
= 992 984
refl 989
law 1080
subst 1079 8 13 765 1081
subst 993 1056 1014 1078 1082
subst 993 1014 1015 1055 1083
subst 1003 995 85 1012 1084
subst 993 86 17 1002 1085
mp 990 991 1086
intro 1087
mp 988 288 1088
intro 1089
gen 1090
mp 89 288 1091
intro 1092
dne 1093
mp 983 288 1094
intro 1095
gen 1096
mp 89 288 1097
intro 1098
dne 1099
intro 1100
intro 1101
gen 1102
gen 1103
gen 1104
mp 103 978 1105
intro 1106
spec 81 1 288
spec 3 1 288
mp 3 1108 1109
intro 1110
gen 1111
mp 84 1107 1112
intro 1113
+ 85 17
* 1115 5
= 1116 1
* 1 18
* 5 1115
= 1119 1
* 1 17
+ 1121 61
* 5 85
* 5 17
+ 1123 1124
= 1125 1
+ 67 61
* 85 5
+ 1128 1124
+ 1128 1
= 1129 1130
spec 63 1 288
spec 62 5 1132
refl 1127
law 1134
subst 1131 61 56 1133 1135
+ 1 1124
= 1125 1137
spec 62 17 1132
refl 1122
law 1140
subst 1138 1121 67 1139 1141
subst 1126 1127 74 1136 1142
* 5 86
+ 1123 56
= 1144 1145
spec 71 1 288
spec 70 17 1147
spec 1146 5 1148
subst 1120 1122 74 1143 1149
* 1115 1
* 1 1115
= 1151 1152
spec 63 18 288
spec 1153 1 1154
subst 1117 1118 74 1150 1155
gen 1156
gen 1157
gen 1158
mp 78 1114 1159
intro 1160
* 17 729
* 17 390
+ 66 1163
= 1162 1164
imp 69 1165
all 1166
* 5 425
* 5 0
+ 56 1169
= 1168 1170
ind 69
* 17 730
= 1173 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1177 1178
* 17 0
= 1 1180
mul0 5
law 1182
refl 1169
law 1184
subst 1181 1169 0 1183 1185
refl 1176
law 1187
subst 1179 0 1169 1186 1188
= 1 1177
add0 56
law 1191
subst 1190 1176 56 1192 1188
subst 1175 1176 1170 1189 1193
= 1173 67
refl 1168
law 1196
subst 1195 425 1 822 1197
subst 1174 56 1170 1194 1198
mp 1171 1172 1199
* 85 744
= 1201 1
* 17 9
* 85 197
= 1204 1
+ 65 17
* 85 18
+ 1207 85
= 1208 1
+ 68 17
* 85 17
+ 1211 1128
+ 1212 85
= 1213 1
+ 67 17
+ 66 1215
+ 1128 85
+ 1211 1217
+ 1211 1
= 1218 1219
* 85 6
= 1 1221
mulS 17 1
law 1223
refl 1163
law 1225
subst 1222 1163 1215 1224 1226
refl 1216
law 1228
subst 1220 1215 1163 1227 1229
+ 1212 1
+ 1211 1130
= 1231 1232
* 166 85
+ 1234 5
+ 1235 1
+ 1234 8
= 1236 1237
all 1238
spec 23 66 288
spec 1239 67 1240
spec 1233 17 1241
subst 1214 1216 1164 1230 1242
= 1208 887
refl 1206
law 1245
subst 1244 65 68 288 1246
subst 1209 1210 1164 1243 1247
mulS 17 8
law 1249
subst 1205 1206 1164 1248 1250
* 85 1
= 1201 1252
addS 5 1
law 1254
refl 1162
law 1256
subst 1253 729 9 1255 1257
subst 1202 1203 1164 1251 1258
intro 1259
gen 1260
mp 1167 1200 1261
gen 1262
gen 1263
mp 72 1161 1264
intro 1265
* 5 390
* 390 5
= 1267 1268
imp 62 1269
all 1270
* 1 0
= 1272 48
ind 62
= 1169 1
* 0 5
= 1 1276
spec 49 1 288
refl 48
law 1279
subst 1277 48 0 1278 1280
mul0 1
law 1282
subst 1275 0 48 1281 1283
mp 1273 1274 1284
* 17 6
= 1286 1
+ 56 5
+ 66 17
= 1289 1
+ 61 5
* 6 17
= 1 1292
spec 59 1 288
spec 58 5 1294
refl 1268
law 1296
subst 1293 1268 1291 1295 1297
= 1289 42
refl 1288
law 1300
subst 1299 56 61 288 1301
subst 1290 1291 1268 1298 1302
mulS 5 1
law 1304
subst 1287 1288 1268 1303 1305
intro 1306
gen 1307
mp 1271 1285 1308
gen 1309
mp 64 1266 1310
intro 1311
* 6 390
+ 1267 390
= 1313 1314
imp 58 1315
all 1316
* 390 0
+ 1272 0
= 1318 1319
ind 58
* 6 0
= 1322 1
= 0 1
+ 1169 0
= 1 1325
add0 1272
law 1327
refl 1319
law 1329
subst 1326 1319 1272 1328 1330
= 1 1169
refl 1272
law 1333
subst 1332 1272 0 1283 1334
subst 1324 1272 1319 1331 1335
mul0 390
law 1337
subst 1323 0 1319 1336 1338
mp 1320 1321 1339
* 104 6
= 1341 1
+ 55 6
* 104 5
+ 1344 104
= 1345 1
+ 57 6
+ 66 5
+ 1348 104
= 1349 1
+ 57 5
s 1351
+ 1348 17
s 1353
= 1354 1
+ 1288 1
s 1356
+ 1289 5
s 1358
= 1359 1
+ 1288 390
+ 1289 6
= 1362 732
= 1 1286
refl 1267
law 1365
subst 1364 1267 1288 1305 1366
refl 1361
law 1368
subst 1363 1288 1267 1367 1369
= 1 1362
addS 1288 1
law 1372
subst 1371 1361 1357 1373 1369
subst 1360 1361 1314 1370 1374
= 1354 390
+ 1348 1
+ 1178 5
= 1377 1378
+ 1211 5
+ 1380 1
+ 1219 5
= 1381 1382
all 1383
spec 29 56 288
spec 1384 1 1385
spec 1379 5 1386
refl 1352
law 1388
subst 1376 1351 1356 1387 1389
subst 1355 1357 1314 1375 1390
addS 57 5
law 1392
subst 1350 1352 1314 1391 1393
= 1345 736
refl 1343
law 1396
subst 1395 55 57 288 1397
subst 1346 1347 1314 1394 1398
mulS 6 1
law 1400
subst 1342 1343 1314 1399 1401
intro 1402
gen 1403
mp 1317 1340 1404
gen 1405
mp 60 1312 1406
intro 1407
* 51 390
= 1409 390
imp 53 1410
all 1411
* 51 0
= 1413 0
ind 53
mul0 51
law 1416
mp 1414 1415 1417
* 51 6
= 1419 1
+ 52 51
+ 125 51
= 1422 1
+ 52 0
s 1424
+ 125 0
s 1426
= 1427 1
s 52
= 126 390
refl 1429
law 1431
subst 1430 52 1 288 1432
= 1427 390
add0 52
law 1435
refl 1425
law 1437
subst 1434 1424 52 1436 1438
subst 1428 1429 390 1433 1439
addS 52 0
law 1441
subst 1423 1425 390 1440 1442
mulS 51 1
law 1444
subst 1420 1421 390 1443 1445
intro 1446
gen 1447
mp 1412 1418 1448
mp 54 1408 1449
intro 1450
* 0 390
= 1452 0
imp 49 1453
all 1454
* 0 0
= 1456 0
ind 49
mul0 0
law 1459
mp 1457 1458 1460
* 0 6
= 1462 1
+ 48 0
+ 1276 0
= 1465 1
add0 48
law 1467
subst 1466 48 0 288 1468
mulS 0 1
law 1470
subst 1463 1464 0 1469 1471
intro 1472
gen 1473
mp 1455 1461 1474
mp 50 1451 1475
intro 1476
= 86 25
= 85 17
imp 1478 1479
= 979 8
= 166 5
imp 1481 1482
all 1483
spec 40 17 288
spec 1484 5 1485
spec 1480 1 1486
= 860 1
= 875 1
spec 14 5 815
subst 1489 13 8 1490 288
subst 1488 42 8 1491 920
mp 36 1487 1492
intro 1493
gen 1494
gen 1495
gen 1496
mp 47 1477 1497
intro 1498
+ 17 390
= 1500 729
imp 1501 37
imp 38 1502
all 1503
= 730 425
= 5 1
imp 1505 1506
ind 38
= 17 1
= 748 1
subst 1510 425 1 822 288
subst 1509 730 1 1511 754
intro 1512
mp 1507 1508 1513
= 870 9
inj 25 8
law 1516
+ 85 6
= 1518 1
subst 1519 729 9 1255 288
= 1 1518
addS 17 1
law 1522
refl 1500
law 1524
subst 1521 1500 870 1523 1525
subst 873 1500 9 1520 1526
mp 1515 1517 1527
mp 36 288 1528
intro 1529
intro 1530
gen 1531
mp 1504 1514 1532
gen 1533
gen 1534
mp 41 1499 1535
intro 1536
+ 85 18
= 1538 1
+ 1115 5
= 1540 1
+ 1057 1
+ 17 85
+ 1543 1
+ 17 86
= 1544 1545
spec 1043 17 1044
spec 1546 1 1547
= 1540 13
spec 888 5 889
refl 19
law 1551
subst 1549 18 1057 1550 1552
subst 1541 1542 31 1548 1553
= 1 1540
+ 1115 1
+ 85 25
= 1556 1557
= 1015 989
all 1559
spec 23 17 288
spec 1560 5 1561
spec 1558 1 1562
subst 1555 19 20 1563 1552
subst 1539 19 31 1554 1564
gen 1565
gen 1566
gen 1567
mp 35 1537 1568
intro 1569
+ 17 13
+ 860 17
= 1 1572
spec 1560 1 1561
spec 1042 5 1574
refl 26
law 1576
subst 1573 26 1571 1575 1577
= 1538 86
refl 20
law 1580
subst 1579 8 13 765 1581
subst 1539 1571 26 1578 1582
subst 1541 20 26 1583 1563
gen 1584
gen 1585
gen 1586
mp 30 1570 1587
intro 1588
+ 18 390
+ 17 729
= 1590 1591
imp 21 1592
all 1593
+ 8 0
+ 5 425
= 1595 1596
ind 21
+ 18 0
= 1599 1
= 18 25
= 1 730
refl 425
law 1603
subst 1602 425 1 822 1604
refl 8
law 1606
subst 1601 1 425 1605 1607
add0 8
law 1609
subst 1600 8 1596 1608 1610
mp 1597 1598 1611
+ 1115 6
= 1613 1
s 19
s 1540
= 1616 1
s 20
s 1538
= 1619 1
+ 17 9
+ 85 197
= 1622 86
= 1 744
subst 1624 729 9 1255 834
refl 1621
law 1626
subst 1623 9 729 1625 1627
= 1 1622
addS 17 8
law 1630
subst 1629 1621 1618 1631 1627
subst 1620 1621 1591 1628 1632
= 1616 390
refl 1615
law 1635
subst 1634 19 20 288 1636
subst 1617 1618 1591 1633 1637
addS 18 1
law 1639
subst 1614 1615 1591 1638 1640
intro 1641
gen 1642
mp 1594 1612 1643
gen 1644
gen 1645
mp 24 1589 1646
intro 1647
+ 390 5
= 729 1649
imp 14 1650
all 1651
= 425 2
ind 14
= 730 1
+ 0 5
= 1 1656
refl 2
law 1658
subst 1657 2 1 1109 1659
subst 1655 1 2 1660 822
mp 1653 1654 1661
= 197 1
s 13
+ 6 17
= 1 1665
spec 11 1 288
spec 10 5 1667
refl 1649
law 1669
subst 1666 1649 1664 1668 1670
= 197 390
refl 9
law 1673
subst 1672 8 13 288 1674
subst 1663 1664 1649 1671 1675
subst 745 9 1649 1676 1255
intro 1677
gen 1678
mp 1652 1662 1679
gen 1680
mp 16 1648 1681
intro 1682
+ 6 390
s 729
= 1684 1685
imp 10 1686
all 1687
+ 390 0
= 1689 819
ind 10
+ 6 0
= 1692 1
= 6 390
refl 390
law 1695
subst 1694 1 425 1605 1696
add0 390
law 1698
subst 1693 390 819 1697 1699
mp 1690 1691 1700
+ 104 6
= 1702 1
s 7
s 746
= 1705 1
s 9
s 197
= 1708 390
refl 1707
law 1710
subst 1709 9 729 1625 1711
= 1705 390
refl 1704
law 1714
subst 1713 7 9 288 1715
subst 1706 1707 1685 1712 1716
addS 6 1
law 1718
subst 1703 1704 1685 1717 1719
intro 1720
gen 1721
mp 1688 1701 1722
gen 1723
mp 12 1683 1724
intro 1725
+ 0 390
= 1727 390
imp 3 1728
all 1729
+ 0 0
= 1731 0
ind 3
add0 0
law 1734
mp 1732 1733 1735
+ 0 6
= 1737 1
s 2
s 1656
= 1740 390
refl 1739
law 1742
subst 1741 2 1 288 1743
addS 0 1
law 1745
subst 1738 1739 390 1744 1746
intro 1747
gen 1748
mp 1730 1736 1749
mp 4 1726 1750"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    ((∀ n0 : Nat, (((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ n2)) + n5) = (Nat.succ 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n3 + n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) + (n3 + n4))) → False)) → False) → False)) → False))))))) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∃ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) ∧ (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ n2)) + n5) = (Nat.succ 0))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n3 + n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) + (n3 + n4))))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0)))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.fib_start_one

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.fib_start_one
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

end Peanlib.Checked.fib_start_one
