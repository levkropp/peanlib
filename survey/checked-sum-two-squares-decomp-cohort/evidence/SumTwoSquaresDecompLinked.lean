import Replay

namespace SumTwoSquaresDecompLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n1
* 1 1
v n0
* 3 3
+ 2 4
= 0 5
* 1 3
v n3
= 7 8
bot
imp 9 10
all 11
imp 12 10
= 7 0
imp 14 10
all 15
imp 16 10
z
s 18
= 3 19
imp 17 20
imp 13 21
all 22
* 0 0
+ 24 19
v n5
* 26 1
+ 25 27
* 26 3
+ 18 29
= 28 30
imp 31 10
all 32
imp 33 10
imp 34 10
all 35
imp 36 10
imp 37 10
all 38
imp 39 10
imp 23 40
imp 6 41
all 42
all 43
all 44
v n4
* 2 3
= 46 47
* 8 1
+ 25 49
* 8 3
+ 18 51
= 50 52
imp 53 10
all 54
imp 55 10
imp 56 10
all 57
imp 58 10
imp 59 10
all 60
imp 61 10
imp 62 10
imp 48 63
imp 64 10
imp 65 10
all 66
imp 67 10
imp 68 10
all 69
imp 70 10
imp 6 71
all 72
all 73
all 74
imp 75 10
imp 45 76
imp 77 10
+ 19 3
= 79 0
imp 80 10
all 81
imp 82 10
= 8 5
imp 84 10
all 85
imp 86 10
imp 87 10
all 88
imp 89 10
imp 59 90
imp 83 91
all 92
all 93
imp 6 10
all 95
imp 96 10
imp 97 10
all 98
imp 99 10
= 0 47
imp 101 63
imp 102 10
imp 103 10
all 104
imp 105 10
imp 106 10
all 107
imp 108 10
imp 100 109
imp 109 100
imp 111 10
imp 110 112
imp 113 10
all 114
imp 94 115
imp 78 116"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 62 1
* 17 52
= 69 70
all 71
all 72
all 73
= 2 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 5 1
= 25 5
imp 82 76
all 83
imp 84 76
imp 81 85
all 86
all 87
v n3
+ 89 1
= 90 17
imp 91 76
all 92
imp 93 76
= 90 5
imp 95 76
all 96
imp 97 76
imp 85 98
imp 94 99
all 100
all 101
all 102
= 7 5
imp 104 76
all 105
imp 106 76
imp 107 76
all 108
s 17
+ 110 1
= 111 5
imp 112 76
all 113
imp 114 76
imp 81 76
imp 115 116
all 117
all 118
= 1 0
imp 120 76
s 1
= 5 122
imp 123 76
all 124
imp 125 76
imp 121 126
all 127
imp 116 115
imp 85 129
all 130
all 131
* 89 5
+ 17 133
* 89 1
+ 17 135
= 134 136
imp 137 76
all 138
imp 139 76
imp 140 76
all 141
imp 142 76
all 143
all 144
* 0 5
+ 89 146
+ 17 48
= 147 148
imp 149 76
all 150
imp 151 76
imp 152 76
all 153
imp 154 76
imp 155 81
imp 81 155
imp 157 76
imp 156 158
imp 159 76
all 160
all 161
* 5 5
* 163 1
= 17 164
* 17 17
s 0
+ 166 167
+ 168 133
+ 0 135
= 169 170
imp 171 76
all 172
imp 173 76
imp 174 76
all 175
imp 176 76
imp 177 76
all 178
imp 179 76
imp 180 76
imp 165 181
imp 182 76
imp 183 76
all 184
imp 185 76
imp 186 76
all 187
imp 188 76
* 1 1
+ 163 190
= 17 191
imp 192 76
all 193
imp 194 76
imp 195 76
all 196
imp 197 76
imp 189 198
imp 198 189
hyp
= 89 164
imp 202 181
imp 203 76
imp 204 76
all 205
imp 206 76
imp 207 76
all 208
imp 209 76
v n4
= 211 164
imp 212 181
imp 213 76
imp 214 76
all 215
imp 216 76
imp 217 76
all 218
imp 219 76
+ 166 190
= 89 221
v n5
= 223 164
imp 224 181
imp 225 76
imp 226 76
all 227
imp 228 76
imp 229 76
all 230
imp 231 76
imp 222 232
= 211 191
v n6
= 235 164
imp 236 181
imp 237 76
imp 238 76
all 239
imp 240 76
imp 241 76
all 242
imp 243 76
imp 234 244
all 245
imp 192 220
all 247
all 248
= 52 89
imp 250 76
all 251
imp 252 76
= 52 17
imp 254 76
all 255
imp 256 76
= 1 167
imp 257 258
imp 253 259
all 260
* 223 5
+ 168 262
* 223 1
+ 0 264
= 263 265
imp 266 76
all 267
imp 268 76
imp 269 76
all 270
imp 271 76
imp 272 76
all 273
imp 274 76
imp 261 275
imp 192 276
all 277
all 278
all 279
all 249
imp 281 76
imp 280 282
mp 281 201 201
intro 284
intro 285
mp 283 201 286
intro 287
dne 288
spec 249 17 289
spec 246 5 290
spec 233 1 291
mp 192 292 201
mp 220 201 293
intro 294
gen 295
mp 194 201 296
intro 297
dne 298
mp 210 201 299
intro 300
gen 301
mp 197 201 302
intro 303
dne 304
intro 305
mp 200 201 306
= 89 191
imp 308 76
all 309
imp 310 76
imp 311 76
all 312
imp 313 76
imp 234 76
all 315
imp 316 76
imp 317 76
all 318
imp 319 76
= 223 191
imp 321 76
all 322
imp 323 76
imp 324 76
all 325
imp 326 76
+ 167 1
= 328 17
imp 329 76
all 330
imp 331 76
= 328 89
imp 333 76
all 334
imp 335 76
* 211 5
+ 168 337
* 211 1
+ 0 339
= 338 340
imp 341 76
all 342
imp 343 76
imp 344 76
all 345
imp 346 76
imp 347 320
imp 336 348
imp 177 314
imp 332 350
all 351
spec 352 5 201
spec 349 1 353
= 0 5
imp 355 76
= 2 17
imp 357 76
all 358
imp 359 76
= 0 1
imp 361 76
= 328 5
imp 363 76
all 364
imp 365 76
imp 362 366
imp 79 367
spec 131 0 201
spec 368 5 369
spec 79 5 201
mp 360 370 371
= 5 0
+ 190 167
= 0 374
+ 163 167
= 328 376
imp 377 76
all 378
imp 379 76
imp 366 362
spec 118 0 201
spec 381 374 382
+ 167 190
= 384 374
spec 378 190 201
= 1 376
+ 163 1
+ 1 163
= 388 389
spec 15 190 201
spec 390 167 391
refl 374
law 393
subst 387 374 384 392 394
mp 385 386 395
intro 396
mp 380 383 397
+ 168 146
+ 0 48
= 399 400
imp 401 76
all 402
imp 403 76
imp 404 76
all 405
imp 406 76
= 374 0
imp 407 408
imp 408 407
imp 410 76
imp 409 411
* 89 89
+ 413 167
+ 414 146
= 415 148
imp 416 76
all 417
imp 418 76
imp 419 76
all 420
imp 421 76
= 376 1
imp 422 423
imp 423 422
imp 425 76
imp 424 426
imp 427 76
spec 161 374 201
spec 428 0 429
mp 409 201 201
intro 431
intro 432
mp 412 430 433
intro 434
dne 435
+ 414 62
+ 0 63
= 437 438
imp 439 76
all 440
imp 441 76
imp 442 76
all 443
imp 444 76
subst 445 5 0 201 201
mp 407 436 446
subst 387 374 0 447 394
mp 375 398 448
intro 449
refl 0
law 451
subst 120 0 5 201 452
mp 373 450 453
intro 454
mp 356 372 455
mp 332 354 456
mp 177 457 201
= 235 191
imp 459 76
all 460
imp 461 76
imp 462 76
all 463
imp 464 76
v n7
= 466 191
imp 467 76
all 468
imp 469 76
imp 470 76
all 471
imp 472 76
* 223 17
* 474 474
+ 475 190
= 235 476
imp 477 76
all 478
imp 479 76
spec 471 337 201
* 337 337
* 339 339
+ 482 483
= 223 484
spec 478 339 201
= 235 1
* 211 211
* 488 89
* 223 223
* 490 211
= 491 1
* 488 191
+ 166 163
* 490 494
= 495 1
* 1 488
* 1 497
* 5 488
* 5 499
+ 498 500
* 262 262
+ 475 502
= 1 503
= 503 1
+ 500 498
* 17 490
* 17 507
+ 508 1
+ 1 508
= 509 510
spec 15 500 201
spec 511 498 512
+ 500 483
+ 508 502
= 515 509
= 502 1
* 1 211
* 518 518
* 5 223
* 520 520
= 521 1
* 211 518
* 1 523
* 223 520
* 5 525
= 526 52
= 525 1
* 518 211
* 520 1
* 5 264
= 530 531
spec 73 1 201
spec 72 211 533
spec 532 211 534
* 339 211
* 262 223
* 1 223
= 537 538
= 264 538
spec 59 211 201
spec 540 1 541
refl 536
law 543
subst 539 339 518 542 544
= 1 537
* 262 1
* 223 52
= 547 548
* 235 5
* 550 1
* 235 52
= 551 552
all 553
spec 73 211 201
spec 554 1 555
spec 549 211 556
subst 546 536 523 557 544
subst 528 536 529 545 558
subst 528 529 497 535 559
refl 524
law 561
subst 527 523 497 560 562
spec 532 518 534
subst 522 524 498 563 564
* 518 339
* 520 262
= 567 530
refl 566
law 569
subst 568 339 518 542 570
* 1 262
= 502 572
refl 483
law 574
subst 573 339 518 542 575
subst 517 566 519 571 576
subst 517 519 498 565 577
refl 514
law 579
subst 516 483 498 578 580
+ 1 502
= 503 582
= 475 1
* 5 211
* 585 585
* 17 223
* 587 587
= 588 1
* 211 585
* 5 590
* 223 587
* 17 592
= 593 63
= 592 1
* 585 211
* 587 1
* 17 264
= 597 598
* 133 1
* 89 52
= 600 601
all 602
spec 73 5 201
spec 603 211 604
spec 599 211 605
* 337 211
* 474 223
= 608 538
spec 540 5 541
refl 607
law 611
subst 609 337 585 610 612
= 1 608
* 474 1
* 223 63
= 615 616
spec 554 5 555
spec 617 211 618
subst 614 607 590 619 612
subst 595 607 596 613 620
subst 595 596 499 606 621
refl 591
law 623
subst 594 590 499 622 624
spec 599 585 605
subst 589 591 500 625 626
* 585 337
* 587 474
= 629 597
refl 628
law 631
subst 630 337 585 610 632
* 1 474
= 475 634
refl 482
law 636
subst 635 337 585 610 637
subst 584 628 586 633 638
subst 584 586 500 627 639
refl 484
law 641
subst 583 482 500 640 642
subst 505 514 506 581 643
subst 505 506 501 513 644
subst 504 484 501 645 642
+ 190 163
* 488 647
+ 163 166
* 490 649
= 650 1
* 488 190
* 488 163
+ 652 653
* 490 163
* 490 166
+ 655 656
= 657 1
+ 498 653
* 5 490
* 5 660
+ 661 656
+ 661 1
= 662 663
= 656 1
* 5 585
* 211 666
* 17 587
* 223 668
= 669 1
* 337 585
* 474 587
* 1 587
= 672 673
refl 671
law 675
subst 674 337 585 610 676
= 1 672
spec 617 585 618
subst 678 671 667 679 676
subst 670 671 586 677 680
subst 670 586 591 626 681
subst 670 591 500 625 682
* 211 163
* 211 684
* 223 166
* 223 686
= 687 264
= 686 1
* 5 337
* 17 474
= 691 63
refl 690
law 693
subst 692 337 585 610 694
* 585 5
spec 599 5 605
* 337 5
* 474 17
* 1 17
= 699 700
refl 698
law 702
subst 701 337 585 610 703
= 1 699
spec 617 5 618
subst 705 698 684 706 703
subst 689 698 696 704 707
subst 689 696 690 697 708
subst 689 690 666 695 709
refl 685
law 711
subst 688 684 666 710 712
* 490 1
* 223 264
= 714 715
spec 554 211 555
spec 716 163 717
subst 665 685 667 713 718
subst 665 667 500 683 719
refl 659
law 721
subst 664 653 500 720 722
+ 1 656
= 657 724
= 655 1
* 1 518
* 211 727
* 5 520
* 223 729
= 730 1
* 339 518
* 262 520
* 1 520
= 733 734
refl 732
law 736
subst 735 339 518 542 737
= 1 733
spec 549 518 556
subst 739 732 728 740 737
subst 731 732 519 738 741
subst 731 519 524 564 742
subst 731 524 498 563 743
* 211 190
* 211 745
* 223 163
* 223 747
= 748 264
= 747 1
* 1 339
* 5 262
= 752 52
refl 751
law 754
subst 753 339 518 542 755
* 518 1
spec 532 1 534
* 339 1
* 262 5
= 760 57
refl 759
law 762
subst 761 339 518 542 763
= 1 760
spec 549 1 556
subst 765 759 745 766 763
subst 750 759 757 764 767
subst 750 757 751 758 768
subst 750 751 727 756 769
refl 746
law 771
subst 749 745 727 770 772
spec 716 190 717
subst 726 746 728 773 774
subst 726 728 498 744 775
refl 654
law 777
subst 725 652 498 776 778
subst 658 659 501 723 779
* 490 388
+ 655 714
= 781 782
* 235 235
* 784 8
* 784 5
* 784 1
+ 786 787
= 785 788
all 789
spec 67 488 201
spec 790 190 791
spec 783 163 792
subst 651 654 501 780 793
= 495 714
+ 166 1
+ 1 166
= 796 797
spec 15 163 201
spec 798 190 799
refl 493
law 801
subst 795 191 647 800 802
subst 496 648 501 794 803
subst 496 501 484 646 804
= 714 495
= 1 211
refl 89
law 808
subst 807 89 191 201 809
subst 806 191 89 810 802
subst 492 493 484 805 811
subst 487 489 484 812 201
mp 485 486 813
intro 814
mp 480 481 815
intro 816
mp 473 201 817
intro 818
gen 819
mp 310 201 820
intro 821
dne 822
mp 465 201 823
intro 824
gen 825
mp 313 458 826
intro 827
dne 828
mp 327 201 829
intro 830
gen 831
mp 179 201 832
intro 833
dne 834
intro 835
mp 180 201 201
intro 837
intro 838
mp 182 201 839
intro 840
dne 841
mp 180 836 842
intro 843
mp 165 201 201
intro 845
intro 846
mp 182 201 847
intro 848
dne 849
mp 165 844 850
intro 851
mp 183 852 201
mp 320 201 853
intro 854
gen 855
mp 185 201 856
intro 857
dne 858
mp 314 201 859
intro 860
gen 861
mp 188 201 862
intro 863
dne 864
intro 865
mp 199 307 866
intro 867
gen 868
intro 869
intro 870
intro 871
= 89 17
= 211 1
* 0 17
+ 211 875
= 876 1
= 147 1
+ 17 0
add0 17
law 880
= 147 90
spec 49 1 201
refl 148
law 884
subst 882 48 0 883 885
subst 878 879 17 881 886
subst 877 148 17 887 201
= 1 876
+ 89 0
add0 89
law 891
+ 211 1
= 876 893
spec 49 5 201
refl 147
law 896
subst 894 146 0 895 897
subst 877 890 89 892 898
subst 889 147 89 899 897
subst 874 147 17 888 900
mp 873 201 901
intro 902
gen 903
mp 151 201 904
intro 905
dne 906
mp 37 201 907
intro 908
gen 909
mp 154 201 910
intro 911
dne 912
intro 913
mp 156 201 914
+ 211 146
= 916 148
imp 917 76
all 918
imp 919 76
imp 920 76
all 921
imp 922 76
+ 17 146
= 924 148
imp 925 76
all 926
imp 927 76
imp 928 76
all 929
imp 930 76
spec 144 0 201
spec 931 5 932
subst 923 5 1 201 933
intro 934
mp 157 915 935
intro 936
gen 937
gen 938
mp 162 872 939
intro 940
* 17 0
+ 5 942
+ 5 63
= 943 944
imp 945 76
all 946
imp 947 76
spec 141 0 201
* 5 0
+ 1 950
= 951 951
spec 946 0 201
refl 951
law 954
mp 952 953 955
intro 956
mp 948 949 957
intro 958
gen 959
gen 960
mp 145 941 961
intro 962
s 89
+ 964 1
= 965 17
imp 966 76
all 967
imp 968 76
spec 127 1 201
mp 121 970 201
s 211
+ 972 1
= 973 89
imp 974 76
all 975
imp 976 76
spec 975 1 201
+ 972 5
= 979 1
+ 89 5
= 1 89
+ 211 17
= 1 983
refl 981
law 985
subst 984 981 17 201 986
refl 17
law 988
subst 982 17 981 987 989
= 979 893
= 1 17
refl 5
law 993
subst 992 5 122 201 994
+ 1 89
+ 167 996
+ 89 122
+ 211 6
= 1 999
= 999 1
+ 89 328
+ 167 5
+ 211 1003
= 1004 1
+ 167 90
+ 211 5
+ 167 1007
= 1008 328
+ 1 211
= 893 1010
spec 15 89 201
spec 1011 1 1012
refl 1006
law 1014
subst 1009 90 996 1013 1015
+ 211 328
+ 167 893
= 1017 1018
+ 223 8
+ 223 1
+ 5 1021
= 1020 1022
all 1023
spec 34 89 201
spec 1024 167 1025
spec 1019 1 1026
subst 1005 1006 997 1016 1027
= 999 893
= 6 1
+ 1 167
spec 15 1 201
spec 14 167 1032
+ 5 167
= 1 1034
= 1034 1
+ 1 0
s 1037
+ 5 0
s 1039
= 1040 122
add0 1
law 1042
refl 1038
law 1044
subst 1041 1037 1 1043 1045
addS 1 0
law 1047
subst 1036 1038 122 1046 1048
refl 1031
law 1050
subst 1035 1031 122 1049 1051
subst 1030 1031 328 1033 1052
refl 998
law 1054
subst 1029 122 328 1053 1055
subst 1001 1002 997 1028 1056
subst 1000 998 997 1057 1055
+ 167 89
+ 1059 1
+ 167 211
+ 1061 5
= 1062 1
+ 1061 1
= 1064 1018
+ 1003 1
+ 167 8
= 1066 1067
all 1068
spec 23 167 201
spec 1069 89 1070
spec 1065 1 1071
subst 1063 1006 997 1016 1072
= 979 13
= 972 1
+ 89 167
spec 1011 167 1012
+ 211 167
= 1 1078
= 1078 1
s 890
+ 211 0
s 1082
= 1083 122
refl 1081
law 1085
subst 1084 890 89 892 1086
addS 89 0
law 1088
subst 1080 1081 964 1087 1089
refl 1076
law 1091
subst 1079 1076 964 1090 1092
subst 1075 1076 1059 1077 1093
refl 965
law 1095
subst 1074 964 1059 1094 1096
subst 980 1060 997 1073 1097
subst 980 997 998 1058 1098
subst 991 122 5 995 1099
subst 980 981 17 990 1100
mp 966 978 1101
intro 1102
mp 977 201 1103
intro 1104
gen 1105
mp 125 971 1106
intro 1107
dne 1108
mp 969 201 1109
intro 1110
= 89 1
= 89 90
= 1 5
refl 1
law 1115
subst 1114 1 0 201 1116
= 1 890
refl 879
law 1119
subst 1118 879 17 881 1120
subst 1113 0 1 1117 1121
subst 1112 25 5 201 1122
mp 37 201 1123
intro 1124
dne 1125
mp 969 201 1126
intro 1127
mp 121 1111 1128
intro 1129
dne 1130
mp 969 201 1131
intro 1132
gen 1133
mp 84 201 1134
intro 1135
dne 1136
intro 1137
intro 1138
gen 1139
gen 1140
mp 132 963 1141
intro 1142
= 122 0
imp 1144 76
= 6 122
imp 1146 76
all 1147
imp 1148 76
imp 1145 1149
imp 127 1150
all 1151
= 0 0
imp 1153 76
= 0 122
imp 1155 76
all 1156
imp 1157 76
imp 1154 1158
ind 127
mp 1153 201 452
intro 1161
dne 1162
intro 1163
mp 1159 1160 1164
= 122 122
spec 1147 1 201
refl 122
law 1168
mp 1166 1167 1169
intro 1170
intro 1171
intro 1172
gen 1173
mp 1152 1165 1174
mp 128 1143 1175
intro 1176
= 111 17
imp 1178 76
all 1179
imp 1180 76
spec 108 5 201
= 8 17
imp 1183 76
all 1184
imp 1185 76
= 965 5
imp 1187 76
all 1188
imp 1189 76
imp 85 1190
imp 969 1191
= 973 17
imp 1193 76
all 1194
imp 1195 76
= 973 5
imp 1197 76
all 1198
imp 1199 76
imp 85 1200
imp 1196 1201
all 1202
spec 102 6 201
spec 1203 1 1204
spec 1192 5 1205
mp 115 1206 201
spec 87 1 201
spec 86 5 1208
subst 992 5 1 201 994
mp 1114 1209 1210
mp 1186 1207 1211
mp 1181 1182 1212
intro 1213
intro 1214
gen 1215
gen 1216
mp 119 1177 1217
intro 1218
nz 1
law 1220
+ 5 122
= 1222 1039
+ 1 6
= 1224 1037
= 6 0
imp 1225 1226
+ 1 110
= 1228 13
= 110 5
imp 1229 1230
all 1231
spec 46 122 201
spec 1232 0 1233
spec 1227 5 1234
+ 17 6
= 1236 1
+ 110 5
= 1238 1
= 1 879
add0 5
law 1241
refl 1039
law 1243
subst 1240 1039 5 1242 1244
subst 1239 5 1039 1245 201
+ 167 13
= 1 1238
+ 167 17
+ 1249 5
= 1250 1
+ 167 18
= 1252 328
= 25 42
spec 15 5 201
spec 1254 1 1255
refl 1067
law 1257
subst 1253 8 13 1256 1258
+ 1249 1
+ 167 25
= 1260 1261
spec 1069 5 1070
spec 1262 1 1263
subst 1251 1067 1247 1259 1264
= 1238 13
= 110 1
spec 1254 167 1255
+ 17 167
= 1 1269
= 1269 1
s 879
= 1272 122
refl 1040
law 1274
subst 1273 1039 5 1242 1275
addS 5 0
law 1277
subst 1271 1040 6 1276 1278
refl 1034
law 1280
subst 1270 1034 6 1279 1281
subst 1267 1034 1003 1268 1282
refl 7
law 1284
subst 1266 6 1003 1283 1285
subst 1239 1066 1247 1265 1286
subst 1248 7 1247 1287 1285
+ 5 328
+ 17 1003
= 1290 1
+ 17 328
= 1292 1261
+ 89 8
+ 5 90
= 1294 1295
all 1296
spec 34 5 201
spec 1297 167 1298
spec 1293 1 1299
subst 1291 1067 1247 1259 1300
= 1236 25
refl 1222
law 1303
subst 1302 122 328 1053 1304
subst 1237 1289 1247 1301 1305
subst 1237 1247 7 1288 1306
subst 1237 7 1039 1246 1307
mp 1223 1235 1308
mp 1144 1221 1309
mp 76 201 1310
intro 1311
gen 1312
mp 106 201 1313
intro 1314
dne 1315
intro 1316
gen 1317
mp 109 1219 1318
intro 1319
= 893 17
imp 1321 76
all 1322
imp 1323 76
= 1021 89
imp 1325 76
all 1326
imp 1327 76
+ 211 8
= 1329 17
spec 1326 8 201
+ 223 18
= 1332 1
= 1 1007
refl 90
law 1335
subst 1334 90 17 201 1336
subst 982 17 90 1337 989
= 1332 13
+ 223 17
= 1 1340
refl 1007
law 1342
subst 1341 1007 89 201 1343
subst 807 89 1007 1344 809
+ 5 211
+ 1 1346
+ 1007 1
+ 1340 5
= 1 1349
= 1349 1
+ 1346 1
+ 17 223
+ 1353 5
= 1354 1
+ 5 1010
spec 1297 1 1298
spec 32 211 1357
+ 5 893
+ 223 5
+ 17 1360
= 1361 25
+ 1 223
= 1021 1363
spec 15 211 201
spec 1364 1 1365
refl 1359
law 1367
subst 1362 893 1010 1366 1368
+ 1353 1
+ 17 1021
= 1370 1371
+ 981 1
= 1373 1294
all 1374
spec 23 5 201
spec 1375 211 1376
spec 1372 1 1377
subst 1355 1359 1356 1369 1378
subst 1355 1356 1347 1358 1379
= 1349 13
spec 1364 5 1365
refl 1348
law 1383
subst 1381 1007 1346 1382 1384
subst 1351 1352 1347 1380 1385
subst 1350 1348 1347 1386 1384
+ 211 13
+ 5 17
+ 223 1389
= 1390 1
+ 1 1007
+ 5 1340
= 1393 8
refl 1392
law 1395
subst 1394 1007 1346 1382 1396
+ 235 8
+ 235 1
+ 5 1399
= 1398 1400
all 1401
spec 34 211 201
spec 1402 1 1403
spec 1023 5 1404
subst 1391 1392 1347 1397 1405
= 1332 1021
refl 1329
law 1408
subst 1407 8 13 1256 1409
subst 1333 1388 1347 1406 1410
subst 1333 1347 1348 1387 1411
subst 1339 1007 89 1345 1412
subst 1333 90 17 1338 1413
mp 1330 1331 1414
intro 1415
mp 1328 201 1416
intro 1417
gen 1418
mp 93 201 1419
intro 1420
dne 1421
mp 1324 201 1422
intro 1423
gen 1424
mp 93 201 1425
intro 1426
dne 1427
intro 1428
intro 1429
gen 1430
gen 1431
gen 1432
mp 103 1320 1433
intro 1434
= 1039 1
spec 83 0 201
= 879 1
subst 1438 5 1 201 1242
mp 1436 1437 1439
intro 1440
intro 1441
gen 1442
gen 1443
mp 88 1435 1444
intro 1445
spec 77 1 201
spec 3 1 201
mp 3 1447 1448
intro 1449
gen 1450
mp 80 1446 1451
intro 1452
* 62 122
* 5 122
* 17 1455
= 1454 1456
imp 71 1457
all 1458
* 52 0
* 1 0
* 5 1461
= 1460 1462
ind 71
* 62 0
= 1465 1
= 942 63
= 1 950
mul0 1
law 1469
refl 1461
law 1471
subst 1468 1461 0 1470 1472
refl 950
law 1474
subst 1467 0 1461 1473 1475
= 1 942
mul0 5
law 1478
subst 1477 950 0 1479 1475
subst 361 950 1462 1476 1480
mul0 52
law 1482
subst 1466 0 1462 1481 1483
mp 1463 1464 1484
* 89 17
* 1486 6
= 1487 1
+ 69 62
* 1486 5
+ 1490 1486
= 1491 1
+ 70 62
* 89 62
+ 1494 1486
= 1495 1
+ 52 5
* 17 1497
+ 62 17
* 89 1499
= 1500 135
* 17 6
= 1 1502
mulS 5 1
law 1504
refl 1455
law 1506
subst 1503 1455 1497 1505 1507
refl 1498
law 1509
subst 1501 1497 1455 1508 1510
= 1 1500
+ 62 1
* 89 1513
+ 1494 135
= 1514 1515
* 211 8
+ 337 339
= 1517 1518
all 1519
spec 67 17 201
spec 1520 52 1521
spec 1516 5 1522
subst 1512 1498 1493 1523 1510
subst 1496 1498 1456 1511 1524
+ 1 1486
= 1491 1526
refl 1489
law 1528
subst 1527 69 70 201 1529
subst 1492 1493 1456 1525 1530
mulS 62 1
law 1532
subst 1488 1489 1456 1531 1533
intro 1534
gen 1535
mp 1459 1485 1536
gen 1537
gen 1538
mp 74 1453 1539
intro 1540
* 17 1222
* 17 122
+ 62 1543
= 1542 1544
imp 65 1545
all 1546
* 5 1037
+ 52 950
= 1548 1549
ind 65
* 17 1039
= 1552 1
= 62 1
+ 52 0
+ 62 0
= 1556 1513
refl 1555
law 1558
subst 1557 0 950 1480 1559
= 1 1556
add0 52
law 1562
subst 1561 1555 52 1563 1559
subst 1554 1555 1549 1560 1564
= 1552 63
refl 1548
law 1567
subst 1566 1037 1 1043 1568
subst 1553 52 1549 1565 1569
mp 1550 1551 1570
* 89 1236
= 1572 1
* 17 9
s 18
* 89 1575
= 1576 1
+ 61 17
* 89 18
+ 1579 89
= 1580 1
+ 64 17
+ 1486 133
+ 1583 89
= 1584 1
+ 63 17
+ 62 1586
+ 133 89
+ 1486 1588
+ 1486 1
= 1589 1590
* 89 6
= 1 1592
mulS 17 1
law 1594
refl 1543
law 1596
subst 1593 1543 1586 1595 1597
refl 1587
law 1599
subst 1591 1586 1543 1598 1600
+ 1583 1
+ 133 1
+ 1486 1603
= 1602 1604
* 211 89
+ 1606 5
+ 1607 1
+ 1606 8
= 1608 1609
all 1610
spec 23 62 201
spec 1611 63 1612
spec 1605 17 1613
subst 1585 1587 1544 1601 1614
= 1580 996
refl 1578
law 1617
subst 1616 61 64 201 1618
subst 1581 1582 1544 1615 1619
mulS 17 8
law 1621
subst 1577 1578 1544 1620 1622
= 1572 135
addS 5 1
law 1625
refl 1542
law 1627
subst 1624 1222 9 1626 1628
subst 1573 1574 1544 1623 1629
intro 1630
gen 1631
mp 1547 1571 1632
gen 1633
gen 1634
mp 68 1541 1635
intro 1636
* 122 5
= 1455 1638
imp 58 1639
all 1640
= 1461 48
ind 58
= 950 1
= 1 146
refl 48
law 1646
subst 1645 48 0 883 1647
subst 1644 0 48 1648 1470
mp 1642 1643 1649
= 1502 1
= 1499 1
+ 57 5
* 6 17
= 1 1654
spec 55 1 201
spec 54 5 1656
refl 1638
law 1658
subst 1655 1638 1653 1657 1659
= 1499 42
refl 1497
law 1662
subst 1661 52 57 201 1663
subst 1652 1653 1638 1660 1664
subst 1651 1497 1638 1665 1505
intro 1666
gen 1667
mp 1641 1650 1668
gen 1669
mp 60 1637 1670
intro 1671
* 6 122
+ 1455 122
= 1673 1674
imp 54 1675
all 1676
* 122 0
+ 1461 0
= 1678 1679
ind 54
* 6 0
= 1682 1
+ 950 0
= 1 1684
add0 1461
law 1686
refl 1679
law 1688
subst 1685 1679 1461 1687 1689
subst 361 1461 1679 1690 1473
mul0 122
law 1692
subst 1683 0 1679 1691 1693
mp 1680 1681 1694
* 110 6
= 1696 1
+ 51 6
* 110 5
+ 1699 110
= 1700 1
+ 53 6
+ 62 5
+ 1703 110
= 1704 1
+ 53 5
s 1706
+ 1703 17
s 1708
= 1709 1
+ 1497 1
s 1711
+ 1499 5
s 1713
= 1714 1
+ 1497 122
+ 1499 6
= 1717 1224
refl 1716
law 1719
subst 1718 1497 1455 1508 1720
= 1 1717
addS 1497 1
law 1723
subst 1722 1716 1712 1724 1720
subst 1715 1716 1674 1721 1725
= 1709 122
+ 1703 1
+ 1513 5
= 1728 1729
+ 1486 5
+ 1731 1
+ 1590 5
= 1732 1733
all 1734
spec 29 52 201
spec 1735 1 1736
spec 1730 5 1737
refl 1707
law 1739
subst 1727 1706 1711 1738 1740
subst 1710 1712 1674 1726 1741
addS 53 5
law 1743
subst 1705 1707 1674 1742 1744
= 1700 1228
refl 1698
law 1747
subst 1746 51 53 201 1748
subst 1701 1702 1674 1745 1749
mulS 6 1
law 1751
subst 1697 1698 1674 1750 1752
intro 1753
gen 1754
mp 1677 1695 1755
gen 1756
mp 56 1672 1757
intro 1758
* 0 122
= 1760 0
imp 49 1761
all 1762
* 0 0
= 1764 0
ind 49
mul0 0
law 1767
mp 1765 1766 1768
* 0 6
= 1770 1
+ 48 0
+ 146 0
= 1773 1
add0 48
law 1775
subst 1774 48 0 201 1776
mulS 0 1
law 1778
subst 1771 1772 0 1777 1779
intro 1780
gen 1781
mp 1763 1769 1782
mp 50 1759 1783
intro 1784
= 90 25
imp 1786 873
= 893 8
= 211 5
imp 1788 1789
all 1790
spec 40 17 201
spec 1791 5 1792
spec 1787 1 1793
= 981 1
+ 5 89
= 1796 1
spec 14 5 1032
subst 1797 13 8 1798 201
= 90 996
spec 15 17 201
spec 1800 1 1801
subst 1795 42 8 1799 1802
mp 36 1794 1803
intro 1804
gen 1805
gen 1806
gen 1807
mp 47 1785 1808
intro 1809
+ 17 122
= 1811 1222
imp 1812 37
imp 38 1813
all 1814
= 1039 1037
imp 1816 81
ind 38
= 17 1
subst 1438 1037 1 1043 201
subst 1819 1039 1 1820 1245
intro 1821
mp 1817 1818 1822
s 25
= 1824 9
inj 25 8
law 1826
s 981
= 1828 1
+ 89 6
= 1830 1
subst 1831 1222 9 1626 201
= 1 1830
addS 17 1
law 1834
refl 1811
law 1836
subst 1833 1811 1824 1835 1837
subst 1829 1811 9 1832 1838
mp 1825 1827 1839
mp 36 201 1840
intro 1841
intro 1842
gen 1843
mp 1815 1823 1844
gen 1845
gen 1846
mp 41 1810 1847
intro 1848
+ 89 18
= 1850 1
+ 89 17
+ 1852 5
= 1853 1
+ 1389 1
+ 17 89
+ 1856 1
+ 17 90
= 1857 1858
spec 1375 17 1376
spec 1859 1 1860
= 1853 13
spec 1800 5 1801
refl 19
law 1864
subst 1862 18 1389 1863 1865
subst 1854 1855 31 1861 1866
= 1 1853
+ 1852 1
+ 89 25
= 1869 1870
= 1348 1329
all 1872
spec 23 17 201
spec 1873 5 1874
spec 1871 1 1875
subst 1868 19 20 1876 1865
subst 1851 19 31 1867 1877
gen 1878
gen 1879
gen 1880
mp 35 1849 1881
intro 1882
+ 17 13
+ 981 17
= 1 1885
spec 1873 1 1874
spec 1374 5 1887
refl 26
law 1889
subst 1886 26 1884 1888 1890
= 1850 90
refl 20
law 1893
subst 1892 8 13 1256 1894
subst 1851 1884 26 1891 1895
subst 1854 20 26 1896 1876
gen 1897
gen 1898
gen 1899
mp 30 1883 1900
intro 1901
+ 18 122
+ 17 1222
= 1903 1904
imp 21 1905
all 1906
+ 8 0
+ 5 1037
= 1908 1909
ind 21
+ 18 0
= 1912 1
= 18 25
= 1 1039
refl 1037
law 1916
subst 1915 1037 1 1043 1917
refl 8
law 1919
subst 1914 1 1037 1918 1920
add0 8
law 1922
subst 1913 8 1909 1921 1923
mp 1910 1911 1924
+ 1852 6
= 1926 1
s 19
s 1853
= 1929 1
s 20
s 1850
= 1932 1
+ 17 9
+ 89 1575
= 1935 90
= 1 1236
subst 1937 1222 9 1626 1304
refl 1934
law 1939
subst 1936 9 1222 1938 1940
= 1 1935
addS 17 8
law 1943
subst 1942 1934 1931 1944 1940
subst 1933 1934 1904 1941 1945
= 1929 122
refl 1928
law 1948
subst 1947 19 20 201 1949
subst 1930 1931 1904 1946 1950
addS 18 1
law 1952
subst 1927 1928 1904 1951 1953
intro 1954
gen 1955
mp 1907 1925 1956
gen 1957
gen 1958
mp 24 1902 1959
intro 1960
+ 122 5
= 1222 1962
imp 14 1963
all 1964
= 1037 2
ind 14
+ 0 5
= 1 1968
refl 2
law 1970
subst 1969 2 1 1448 1971
subst 1436 1 2 1972 1043
mp 1966 1967 1973
= 1575 1
s 13
+ 6 17
= 1 1977
spec 11 1 201
spec 10 5 1979
refl 1962
law 1981
subst 1978 1962 1976 1980 1982
= 1575 122
refl 9
law 1985
subst 1984 8 13 201 1986
subst 1975 1976 1962 1983 1987
subst 1237 9 1962 1988 1626
intro 1989
gen 1990
mp 1965 1974 1991
gen 1992
mp 16 1961 1993
intro 1994
+ 6 122
s 1222
= 1996 1997
imp 10 1998
all 1999
+ 122 0
= 2001 1038
ind 10
+ 6 0
= 2004 1
subst 1146 1 1037 1918 1169
add0 122
law 2007
subst 2005 122 1038 2006 2008
mp 2002 2003 2009
+ 110 6
= 2011 1
s 7
s 1238
= 2014 1
s 9
s 1575
= 2017 122
refl 2016
law 2019
subst 2018 9 1222 1938 2020
= 2014 122
refl 2013
law 2023
subst 2022 7 9 201 2024
subst 2015 2016 1997 2021 2025
addS 6 1
law 2027
subst 2012 2013 1997 2026 2028
intro 2029
gen 2030
mp 2000 2010 2031
gen 2032
mp 12 1995 2033
intro 2034
+ 0 122
= 2036 122
imp 3 2037
all 2038
+ 0 0
= 2040 0
ind 3
add0 0
law 2043
mp 2041 2042 2044
+ 0 6
= 2046 1
s 2
s 1968
= 2049 122
refl 2048
law 2051
subst 2050 2 1 201 2052
addS 0 1
law 2054
subst 2047 2048 122 2053 2055
intro 2056
gen 2057
mp 2039 2045 2058
mp 4 2035 2059"
run_cmd PeanisMeta.Checked.install ``target ``certificate `SumTwoSquaresDecompLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n3 * n3) + (Nat.succ 0)) + (n0 * n4)) = (0 + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 = ((n3 * n3) * n4)) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n5 * n5) + (Nat.succ 0)) + (n4 * n6)) = (0 + (n4 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((n0 = ((n2 * n2) + (n3 * n3))) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (((((∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 = ((n1 * n1) * n2)) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n3 * n3) + (Nat.succ 0)) + (n2 * n4)) = (0 + (n2 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 = ((n1 * n1) * n2)) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n3 * n3) + (Nat.succ 0)) + (n2 * n4)) = (0 + (n2 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → False)) → False) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((((n3 * n3) + (Nat.succ 0)) + (n0 * n4)) = (0 + (n0 * n5))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n0 = ((n3 * n3) * n4)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((n5 * n5) + (Nat.succ 0)) + (n4 * n6)) = (0 + (n4 * n7)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, ((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))))) → (∃ n2 : Nat, (∃ n3 : Nat, (n0 = ((n2 * n2) + (n3 * n3))))))))) → (∀ n0 : Nat, (((∃ n1 : Nat, (∃ n2 : Nat, (n0 = ((n1 * n1) + (n2 * n2))))) → (∃ n1 : Nat, (∃ n2 : Nat, ((n0 = ((n1 * n1) * n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((((n3 * n3) + (Nat.succ 0)) + (n2 * n4)) = (0 + (n2 * n5)))))))))) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, ((n0 = ((n1 * n1) * n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((((n3 * n3) + (Nat.succ 0)) + (n2 * n4)) = (0 + (n2 * n5))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (n0 = ((n1 * n1) + (n2 * n2)))))))))) :=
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
end SumTwoSquaresDecompLinked
