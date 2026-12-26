import Replay

namespace PellApproxQresLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n7
v n6
+ 4 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n5
+ 5 12
v n1
* 13 14
v n2
+ 15 16
v n4
= 17 18
imp 19 8
imp 11 20
imp 21 8
* 13 2
+ 23 16
= 24 0
imp 25 8
imp 11 26
imp 27 8
v n8
+ 29 4
* 30 14
+ 5 31
* 30 2
+ 12 33
= 32 34
imp 35 8
all 36
imp 37 8
imp 38 8
all 39
imp 40 8
imp 28 41
imp 22 42
all 43
all 44
all 45
all 46
all 47
all 48
all 49"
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
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
* 18 1
+ 51 40
= 57 58
all 59
all 60
all 61
v n3
s 63
+ 64 1
v n7
v n6
+ 66 67
= 65 68
bot
imp 69 70
all 71
imp 72 70
v n5
+ 67 74
* 75 5
+ 76 17
v n4
= 77 78
imp 79 70
imp 73 80
imp 81 70
* 75 1
+ 83 17
= 84 63
imp 85 70
imp 73 86
imp 87 70
* 68 5
+ 74 89
* 68 1
+ 78 91
= 90 92
imp 93 70
all 94
imp 95 70
v n8
+ 97 66
* 98 5
+ 67 99
* 98 1
+ 74 101
= 100 102
imp 103 70
all 104
imp 105 70
imp 106 70
hyp
spec 107 1 108
+ 78 83
+ 63 76
= 110 111
spec 94 5 108
+ 1 89
* 68 17
+ 78 115
= 114 116
= 1 74
+ 115 63
= 1 119
refl 77
law 121
subst 120 77 78 108 122
refl 78
law 124
subst 118 78 77 123 125
+ 119 89
+ 1 115
= 127 128
= 1 78
+ 89 63
= 1 131
refl 84
law 133
subst 132 84 63 108 134
refl 63
law 136
subst 130 63 84 135 137
= 127 1
* 1 74
* 1 67
* 5 74
* 5 67
+ 143 17
+ 142 144
+ 141 145
+ 140 146
+ 84 76
+ 131 115
= 1 149
= 149 1
+ 141 17
+ 140 152
+ 142 143
+ 153 154
* 5 66
+ 156 63
+ 143 157
* 17 67
* 17 66
+ 159 160
+ 158 161
= 162 1
+ 152 154
+ 140 164
+ 157 161
+ 143 166
+ 143 1
= 167 168
= 166 1
+ 17 154
+ 141 171
+ 63 161
+ 156 173
+ 156 1
= 174 175
= 173 1
+ 17 143
+ 142 178
+ 63 160
+ 159 180
+ 159 1
= 181 182
+ 63 1
+ 1 63
= 184 185
spec 15 17 108
spec 186 143 187
refl 179
law 189
subst 183 178 144 188 190
+ 63 182
+ 159 184
= 192 193
+ 78 8
+ 78 1
+ 5 196
= 195 197
all 198
spec 34 17 108
spec 199 142 200
spec 194 143 201
subst 177 179 145 191 202
refl 172
law 204
subst 176 171 145 203 205
+ 157 1
+ 156 184
= 207 208
* 17 97
+ 210 5
+ 211 1
+ 210 8
= 212 213
all 214
spec 23 141 108
spec 215 17 216
spec 209 154 217
subst 170 172 146 206 218
refl 165
law 220
subst 169 164 146 219 221
+ 158 1
+ 143 207
= 223 224
+ 160 5
+ 226 1
+ 160 8
= 227 228
all 229
spec 23 140 108
spec 230 152 231
spec 225 154 232
subst 163 165 147 222 233
+ 153 76
+ 158 115
= 236 223
= 115 1
+ 74 67
* 239 5
+ 67 66
* 241 17
= 242 1
* 74 5
* 67 5
+ 244 245
* 67 17
* 66 17
+ 247 248
= 249 1
+ 142 245
+ 159 248
= 252 182
* 66 1
* 1 66
= 254 255
spec 47 67 108
spec 256 5 257
refl 251
law 259
subst 253 245 143 258 260
+ 1 248
= 249 262
* 67 1
= 264 141
spec 47 74 108
spec 265 5 266
refl 246
law 268
subst 263 244 142 267 269
subst 250 251 154 261 270
* 241 1
+ 264 254
= 272 273
+ 66 5
* 275 1
+ 254 40
= 276 277
all 278
spec 61 74 108
spec 279 67 280
spec 274 5 281
subst 243 246 154 271 282
* 1 17
= 115 284
+ 66 1
+ 1 66
= 286 287
spec 15 67 108
spec 288 74 289
refl 76
law 291
subst 285 75 239 290 292
subst 238 240 154 283 293
refl 235
law 295
subst 237 76 154 294 296
= 149 128
= 131 1
+ 140 141
+ 300 17
+ 143 156
+ 302 1
+ 143 175
= 303 304
spec 230 141 231
spec 305 17 306
= 131 185
= 89 1
* 239 1
* 241 5
= 311 1
* 74 1
+ 313 264
* 66 5
+ 245 315
= 316 1
+ 140 264
+ 143 315
= 319 168
spec 256 1 257
refl 318
law 322
subst 320 264 141 321 323
+ 1 315
= 316 325
spec 265 1 266
refl 314
law 328
subst 326 313 140 327 329
subst 317 318 300 324 330
spec 274 1 281
subst 312 314 300 331 332
= 89 45
refl 83
law 335
subst 334 75 239 290 336
subst 309 310 300 333 337
subst 308 83 300 338 134
subst 299 301 153 307 339
refl 148
law 341
subst 298 84 153 340 342
subst 151 235 155 297 343
subst 151 155 147 234 344
subst 150 148 147 345 342
+ 145 300
+ 160 63
+ 159 348
+ 349 302
= 350 1
+ 141 144
+ 140 352
+ 142 353
+ 156 348
+ 143 355
+ 159 356
= 357 1
+ 142 352
+ 140 359
+ 159 355
+ 143 361
= 362 168
+ 159 175
+ 156 182
= 364 365
* 63 66
+ 367 8
+ 367 1
+ 5 369
= 368 370
all 371
spec 34 142 108
spec 372 141 373
spec 366 144 374
refl 360
law 376
subst 363 359 146 375 377
+ 159 168
+ 143 182
= 379 380
spec 372 140 373
spec 381 352 382
subst 358 360 147 378 383
+ 144 300
+ 142 385
+ 348 302
+ 159 387
= 388 182
= 387 1
+ 143 153
+ 160 158
= 392 1
+ 143 152
+ 140 394
+ 160 157
+ 143 396
= 397 168
+ 160 175
+ 160 1
+ 156 400
= 399 401
* 63 97
+ 403 8
+ 403 1
+ 5 405
= 404 406
all 407
spec 34 143 108
spec 408 141 409
spec 402 17 410
refl 395
law 412
subst 398 394 352 411 413
+ 160 168
+ 143 400
= 415 416
spec 408 140 409
spec 417 152 418
subst 393 395 353 414 419
+ 17 300
+ 143 421
+ 63 302
+ 160 423
= 424 400
= 423 1
+ 17 141
+ 140 427
+ 63 156
+ 143 429
= 430 168
spec 186 141 187
refl 428
law 433
subst 431 427 152 432 434
+ 63 168
+ 143 184
= 436 437
spec 199 140 200
spec 438 141 439
subst 426 428 153 435 440
refl 422
law 442
subst 425 421 153 441 443
+ 348 1
+ 160 184
= 445 446
+ 403 5
+ 448 1
= 449 404
all 450
spec 23 143 108
spec 451 17 452
spec 447 300 453
subst 390 422 391 444 454
subst 390 391 353 420 455
refl 386
law 457
subst 389 385 353 456 458
+ 349 1
+ 159 445
= 460 461
+ 367 5
+ 463 1
= 464 368
all 465
spec 23 142 108
spec 466 144 467
spec 462 300 468
subst 351 386 354 459 469
subst 351 354 147 384 470
+ 145 83
+ 349 89
= 473 460
refl 472
law 475
subst 474 83 300 338 476
= 127 114
= 119 1
+ 154 17
+ 161 1
+ 159 400
= 481 482
spec 466 143 467
spec 483 17 484
= 119 185
subst 486 76 154 294 122
subst 479 480 145 485 487
+ 77 83
refl 489
law 490
subst 478 77 145 488 491
subst 139 472 347 477 492
subst 139 347 147 471 493
subst 139 147 148 346 494
subst 129 84 63 138 495
subst 117 77 78 126 496
mp 112 113 497
intro 498
mp 96 109 499
intro 500
intro 501
mp 85 108 108
intro 503
intro 504
mp 87 108 505
intro 506
dne 507
mp 85 502 508
intro 509
mp 73 108 108
intro 511
intro 512
mp 87 108 513
intro 514
dne 515
mp 73 510 516
intro 517
mp 88 518 108
intro 519
mp 79 108 108
intro 521
intro 522
mp 81 108 523
intro 524
dne 525
mp 79 520 526
intro 527
mp 81 108 513
intro 529
dne 530
mp 73 528 531
intro 532
mp 82 533 108
intro 534
intro 535
gen 536
gen 537
gen 538
gen 539
gen 540
gen 541
gen 542
intro 543
+ 63 17
* 545 5
= 546 1
* 1 18
* 5 545
= 549 1
+ 284 45
* 5 63
* 5 17
+ 552 553
= 554 1
+ 51 45
* 63 5
+ 557 553
+ 557 1
= 558 559
spec 47 1 108
spec 46 5 561
refl 556
law 563
subst 560 45 40 562 564
+ 1 553
= 554 566
spec 46 17 561
refl 551
law 569
subst 567 284 51 568 570
subst 555 556 58 565 571
* 5 184
+ 552 40
= 573 574
spec 55 1 108
spec 54 17 576
spec 575 5 577
subst 550 551 58 572 578
* 545 1
* 1 545
= 580 581
spec 47 18 108
spec 582 1 583
subst 547 548 58 579 584
gen 585
gen 586
gen 587
mp 62 544 588
intro 589
s 1
+ 5 591
* 17 592
* 17 591
+ 50 594
= 593 595
imp 53 596
all 597
+ 1 0
* 5 599
* 5 0
+ 40 601
= 600 602
ind 53
+ 5 0
* 17 605
= 606 1
= 50 1
+ 40 0
+ 50 0
+ 50 1
= 610 611
* 17 0
= 1 613
mul0 5
law 615
refl 601
law 617
subst 614 601 0 616 618
refl 609
law 620
subst 612 0 601 619 621
= 1 610
add0 40
law 624
subst 623 609 40 625 621
subst 608 609 602 622 626
= 606 51
add0 1
law 629
refl 600
law 631
subst 628 599 1 630 632
subst 607 40 602 627 633
mp 603 604 634
+ 17 6
* 63 636
= 637 1
* 17 9
s 18
* 63 640
= 641 1
+ 49 17
* 63 18
+ 644 63
= 645 1
+ 52 17
* 63 17
+ 648 557
+ 649 63
= 650 1
+ 51 17
+ 50 652
+ 557 63
+ 648 654
+ 648 1
= 655 656
* 63 6
= 1 658
mulS 17 1
law 660
refl 594
law 662
subst 659 594 652 661 663
refl 653
law 665
subst 657 652 594 664 666
+ 649 1
+ 648 559
= 668 669
* 78 63
+ 671 5
+ 672 1
+ 671 8
= 673 674
all 675
spec 23 50 108
spec 676 51 677
spec 670 17 678
subst 651 653 595 667 679
= 645 185
refl 643
law 682
subst 681 49 52 108 683
subst 646 647 595 680 684
mulS 17 8
law 686
subst 642 643 595 685 687
* 63 1
= 637 689
addS 5 1
law 691
refl 593
law 693
subst 690 592 9 692 694
subst 638 639 595 688 695
intro 696
gen 697
mp 598 635 698
gen 699
gen 700
mp 56 590 701
intro 702
* 5 591
* 591 5
= 704 705
imp 46 706
all 707
* 1 0
= 709 36
ind 46
= 601 1
* 0 5
= 1 713
spec 37 1 108
refl 36
law 716
subst 714 36 0 715 717
mul0 1
law 719
subst 712 0 36 718 720
mp 710 711 721
* 17 6
= 723 1
+ 40 5
+ 50 17
= 726 1
+ 45 5
* 6 17
= 1 729
spec 43 1 108
spec 42 5 731
refl 705
law 733
subst 730 705 728 732 734
+ 1 17
= 726 736
refl 725
law 738
subst 737 40 45 108 739
subst 727 728 705 735 740
mulS 5 1
law 742
subst 724 725 705 741 743
intro 744
gen 745
mp 708 722 746
gen 747
mp 48 703 748
intro 749
* 6 591
+ 704 591
= 751 752
imp 42 753
all 754
* 591 0
+ 709 0
= 756 757
ind 42
* 6 0
= 760 1
= 0 1
+ 601 0
= 1 763
add0 709
law 765
refl 757
law 767
subst 764 757 709 766 768
= 1 601
refl 709
law 771
subst 770 709 0 720 772
subst 762 709 757 769 773
mul0 591
law 775
subst 761 0 757 774 776
mp 758 759 777
s 17
* 779 6
= 780 1
+ 39 6
* 779 5
+ 783 779
= 784 1
+ 41 6
+ 50 5
+ 787 779
= 788 1
+ 41 5
s 790
+ 787 17
s 792
= 793 1
+ 725 1
s 795
+ 726 5
s 797
= 798 1
+ 725 591
+ 726 6
+ 1 6
= 801 802
= 1 723
refl 704
law 805
subst 804 704 725 743 806
refl 800
law 808
subst 803 725 704 807 809
= 1 801
addS 725 1
law 812
subst 811 800 796 813 809
subst 799 800 752 810 814
= 793 591
+ 787 1
+ 611 5
= 817 818
+ 648 5
+ 820 1
+ 656 5
= 821 822
all 823
spec 29 40 108
spec 824 1 825
spec 819 5 826
refl 791
law 828
subst 816 790 795 827 829
subst 794 796 752 815 830
addS 41 5
law 832
subst 789 791 752 831 833
+ 1 779
= 784 835
refl 782
law 837
subst 836 39 41 108 838
subst 785 786 752 834 839
mulS 6 1
law 841
subst 781 782 752 840 842
intro 843
gen 844
mp 755 778 845
gen 846
mp 44 750 847
intro 848
* 0 591
= 850 0
imp 37 851
all 852
* 0 0
= 854 0
ind 37
mul0 0
law 857
mp 855 856 858
* 0 6
= 860 1
+ 36 0
+ 713 0
= 863 1
add0 36
law 865
subst 864 36 0 108 866
mulS 0 1
law 868
subst 861 862 0 867 869
intro 870
gen 871
mp 853 859 872
mp 38 849 873
intro 874
+ 63 18
= 876 1
+ 545 5
= 878 1
+ 5 17
+ 880 1
+ 17 63
+ 882 1
+ 17 184
= 883 884
+ 63 5
+ 886 1
+ 63 8
= 887 888
all 889
spec 23 5 108
spec 890 17 891
spec 885 1 892
= 878 13
spec 186 5 187
refl 19
law 896
subst 894 18 880 895 897
subst 879 881 31 893 898
= 1 878
+ 545 1
+ 63 25
= 901 902
+ 78 5
+ 904 1
= 905 195
all 906
spec 23 17 108
spec 907 5 908
spec 903 1 909
subst 900 19 20 910 897
subst 877 19 31 899 911
gen 912
gen 913
gen 914
mp 35 875 915
intro 916
+ 17 13
+ 886 17
= 1 919
spec 907 1 908
spec 889 5 921
refl 26
law 923
subst 920 26 918 922 924
= 876 184
= 25 736
spec 15 5 108
spec 927 1 928
refl 20
law 930
subst 926 8 13 929 931
subst 877 918 26 925 932
subst 879 20 26 933 910
gen 934
gen 935
gen 936
mp 30 917 937
intro 938
+ 18 591
+ 17 592
= 940 941
imp 21 942
all 943
+ 8 0
+ 5 599
= 945 946
ind 21
+ 18 0
= 949 1
= 18 25
= 1 605
refl 599
law 953
subst 952 599 1 630 954
refl 8
law 956
subst 951 1 599 955 957
add0 8
law 959
subst 950 8 946 958 960
mp 947 948 961
+ 545 6
= 963 1
s 19
s 878
= 966 1
s 20
s 876
= 969 1
+ 17 9
+ 63 640
= 972 184
= 1 636
refl 592
law 975
subst 974 592 9 692 976
refl 971
law 978
subst 973 9 592 977 979
= 1 972
addS 17 8
law 982
subst 981 971 968 983 979
subst 970 971 941 980 984
= 966 591
refl 965
law 987
subst 986 19 20 108 988
subst 967 968 941 985 989
addS 18 1
law 991
subst 964 965 941 990 992
intro 993
gen 994
mp 944 962 995
gen 996
gen 997
mp 24 939 998
intro 999
+ 591 5
= 592 1001
imp 14 1002
all 1003
= 599 2
ind 14
= 605 1
+ 0 5
= 1 1008
spec 3 1 108
refl 2
law 1011
subst 1009 2 1 1010 1012
subst 1007 1 2 1013 630
mp 1005 1006 1014
= 636 1
= 640 1
s 13
+ 6 17
= 1 1019
spec 11 1 108
spec 10 5 1021
refl 1001
law 1023
subst 1020 1001 1018 1022 1024
= 640 591
refl 9
law 1027
subst 1026 8 13 108 1028
subst 1017 1018 1001 1025 1029
subst 1016 9 1001 1030 692
intro 1031
gen 1032
mp 1004 1015 1033
gen 1034
mp 16 1000 1035
intro 1036
+ 6 591
s 592
= 1038 1039
imp 10 1040
all 1041
+ 591 0
s 599
= 1043 1044
ind 10
+ 6 0
= 1047 1
= 6 591
refl 591
law 1050
subst 1049 1 599 955 1051
add0 591
law 1053
subst 1048 591 1044 1052 1054
mp 1045 1046 1055
+ 779 6
= 1057 1
s 7
+ 779 5
s 1060
= 1061 1
s 9
s 640
= 1064 591
refl 1063
law 1066
subst 1065 9 592 977 1067
= 1061 591
refl 1059
law 1070
subst 1069 7 9 108 1071
subst 1062 1063 1039 1068 1072
addS 6 1
law 1074
subst 1058 1059 1039 1073 1075
intro 1076
gen 1077
mp 1042 1056 1078
gen 1079
mp 12 1037 1080
intro 1081
+ 0 591
= 1083 591
imp 3 1084
all 1085
+ 0 0
= 1087 0
ind 3
add0 0
law 1090
mp 1088 1089 1091
+ 0 6
= 1093 1
s 2
s 1008
= 1096 591
refl 1095
law 1098
subst 1097 2 1 108 1099
addS 0 1
law 1101
subst 1094 1095 591 1100 1102
intro 1103
gen 1104
mp 1086 1092 1105
mp 4 1082 1106"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellApproxQresLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (n0 + n1)) → False)) → False) → (((((n0 + n1) * n5) + n4) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (n0 + n1)) → False)) → False) → (((((n0 + n1) * n6) + n4) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n2 + ((n0 + n1) * n7)) = (n3 + ((n0 + n1) * n8))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (n0 + n1))) ∧ ((((n0 + n1) * n5) + n4) = n2)) → (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (n0 + n1))) ∧ ((((n0 + n1) * n6) + n4) = n3)) → (∃ n7 : Nat, (∃ n8 : Nat, ((n2 + ((n0 + n1) * n7)) = (n3 + ((n0 + n1) * n8)))))))))))))) :=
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
end PellApproxQresLinked
