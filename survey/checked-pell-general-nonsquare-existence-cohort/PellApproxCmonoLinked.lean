import Replay

namespace PellApproxCmonoLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
+ 12 2
v n1
* 11 14
s 15
= 13 16
imp 17 6
all 18
imp 19 6
v n2
* 2 16
+ 22 11
= 21 23
imp 24 6
all 25
imp 26 6
imp 27 6
imp 20 28
imp 29 6
s 21
+ 31 2
v n9
= 32 33
imp 34 6
all 35
imp 36 6
s 14
+ 38 2
* 31 4
s 40
= 39 41
imp 42 6
all 43
imp 44 6
* 2 41
+ 46 14
= 0 47
imp 48 6
all 49
imp 50 6
imp 51 6
imp 45 52
imp 53 6
s 12
* 14 55
s 56
+ 57 2
s 31
* 59 4
s 60
= 58 61
imp 62 6
all 63
imp 64 6
* 2 61
+ 66 56
= 0 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
imp 54 74
imp 37 75
all 76
all 77
s 4
+ 79 2
v n7
s 81
* 82 14
s 83
= 80 84
imp 85 6
all 86
imp 87 6
* 2 84
+ 89 4
= 21 90
imp 91 6
all 92
imp 93 6
imp 94 6
imp 88 95
imp 96 6
imp 97 6
imp 78 98
imp 99 6
imp 100 6
imp 30 101
imp 102 6
imp 103 6
all 104
imp 105 6
imp 106 6
all 107
imp 108 6
v n5
= 32 110
imp 111 6
all 112
imp 113 6
s 55
v n10
* 115 116
s 115
+ 117 118
* 14 119
s 120
+ 121 2
= 122 61
imp 123 6
all 124
imp 125 6
+ 66 120
= 0 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 126 132
imp 133 6
imp 54 134
imp 114 135
all 136
all 137
s 110
+ 139 2
* 79 14
s 141
= 140 142
imp 143 6
all 144
imp 145 6
* 2 142
+ 147 110
= 21 148
imp 149 6
all 150
imp 151 6
imp 152 6
imp 146 153
imp 154 6
imp 155 6
imp 138 156
imp 157 6
imp 158 6
imp 30 159
imp 160 6
imp 161 6
all 162
imp 163 6
imp 164 6
all 165
imp 166 6
imp 167 6
imp 109 168
imp 169 6
imp 170 6
all 171
imp 172 6
v n8
= 32 174
imp 175 6
all 176
imp 177 6
imp 178 75
all 179
all 180
v n6
s 182
* 183 14
s 184
= 80 185
imp 186 6
all 187
imp 188 6
* 2 185
+ 190 4
= 21 191
imp 192 6
all 193
imp 194 6
imp 195 6
imp 189 196
imp 197 6
imp 198 6
imp 181 199
imp 200 6
imp 201 6
imp 30 202
imp 203 6
imp 204 6
all 205
imp 206 6
imp 207 6
all 208
imp 209 6
= 3 142
imp 211 6
all 212
imp 213 6
+ 147 0
= 21 215
imp 216 6
all 217
imp 218 6
imp 219 6
imp 214 220
imp 221 6
imp 222 6
imp 138 223
imp 224 6
imp 225 6
imp 30 226
imp 227 6
imp 228 6
all 229
imp 230 6
imp 231 6
all 232
imp 233 6
imp 234 6
imp 210 235
imp 236 6
imp 237 6
all 238
imp 239 6
= 32 14
imp 241 6
all 242
imp 243 6
imp 240 244
imp 173 245
imp 9 246
all 247
all 248
all 249
all 250
all 251
* 115 33
+ 253 118
* 14 254
s 255
+ 256 2
= 257 61
imp 258 6
all 259
imp 260 6
+ 66 255
= 0 262
imp 263 6
all 264
imp 265 6
imp 266 6
imp 261 267
imp 268 6
imp 54 269
imp 114 270
all 271
all 272
imp 273 156
imp 274 6
imp 275 6
imp 30 276
imp 277 6
imp 278 6
all 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
imp 210 285
imp 286 6
imp 287 6
all 288
imp 289 6
imp 273 223
imp 291 6
imp 292 6
imp 30 293
imp 294 6
imp 295 6
all 296
imp 297 6
imp 298 6
all 299
imp 300 6
imp 301 6
imp 210 302
imp 303 6
imp 304 6
all 305
imp 306 6
= 14 2
imp 307 308
imp 290 309
all 310
all 311
all 312
all 313
+ 0 2
= 315 4
imp 316 6
all 317
imp 318 6
+ 21 2
= 320 14
imp 321 6
all 322
imp 323 6
imp 240 324
imp 173 325
imp 319 326
all 327
all 328
all 329
all 330
all 331
imp 314 332
imp 252 333"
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
= 8 6
bot
imp 76 77
all 78
imp 79 77
all 80
= 5 1
= 25 5
imp 83 77
all 84
imp 85 77
imp 82 86
all 87
all 88
v n3
+ 90 1
= 91 17
imp 92 77
all 93
imp 94 77
= 91 5
imp 96 77
all 97
imp 98 77
imp 86 99
imp 95 100
all 101
all 102
all 103
= 1 0
imp 105 77
s 1
= 5 107
imp 108 77
all 109
imp 110 77
imp 106 111
all 112
imp 82 77
s 17
+ 115 1
= 116 5
imp 117 77
all 118
imp 119 77
imp 114 120
imp 86 121
all 122
all 123
v n4
s 125
+ 126 1
= 127 90
imp 128 77
all 129
imp 130 77
s 39
+ 132 1
* 39 5
s 134
= 133 135
imp 136 77
all 137
imp 138 77
* 1 135
+ 140 39
= 17 141
imp 142 77
all 143
imp 144 77
imp 145 77
imp 139 146
imp 147 77
v n9
= 116 149
imp 150 77
all 151
imp 152 77
* 115 90
s 154
= 7 155
imp 156 77
all 157
imp 158 77
* 1 155
+ 160 5
= 125 161
imp 162 77
all 163
imp 164 77
imp 165 77
imp 159 166
imp 167 77
s 132
* 5 169
s 170
+ 171 1
s 115
* 173 90
s 174
= 172 175
imp 176 77
all 177
imp 178 77
* 1 175
+ 180 170
= 125 181
imp 182 77
all 183
imp 184 77
imp 185 77
imp 179 186
imp 187 77
imp 168 188
imp 153 189
all 190
all 191
s 90
+ 193 1
v n7
s 195
* 196 5
s 197
= 194 198
imp 199 77
all 200
imp 201 77
* 1 198
+ 203 90
= 17 204
imp 205 77
all 206
imp 207 77
imp 208 77
imp 202 209
imp 210 77
imp 211 77
imp 192 212
imp 213 77
imp 214 77
imp 148 215
imp 216 77
imp 217 77
all 218
imp 219 77
imp 220 77
all 221
imp 222 77
v n5
= 116 224
imp 225 77
all 226
imp 227 77
s 169
v n10
* 229 230
s 229
+ 231 232
* 5 233
s 234
+ 235 1
= 236 175
imp 237 77
all 238
imp 239 77
+ 180 234
= 125 241
imp 242 77
all 243
imp 244 77
imp 245 77
imp 240 246
imp 247 77
imp 168 248
imp 228 249
all 250
all 251
s 224
+ 253 1
* 193 5
s 255
= 254 256
imp 257 77
all 258
imp 259 77
* 1 256
+ 261 224
= 17 262
imp 263 77
all 264
imp 265 77
imp 266 77
imp 260 267
imp 268 77
imp 269 77
imp 252 270
imp 271 77
imp 272 77
imp 148 273
imp 274 77
imp 275 77
all 276
imp 277 77
imp 278 77
all 279
imp 280 77
imp 281 77
imp 223 282
imp 283 77
imp 284 77
all 285
imp 286 77
v n8
= 116 288
imp 289 77
all 290
imp 291 77
imp 292 189
all 293
all 294
v n6
s 296
* 297 5
s 298
= 194 299
imp 300 77
all 301
imp 302 77
* 1 299
+ 304 90
= 17 305
imp 306 77
all 307
imp 308 77
imp 309 77
imp 303 310
imp 311 77
imp 312 77
imp 295 313
imp 314 77
imp 315 77
imp 148 316
imp 317 77
imp 318 77
all 319
imp 320 77
imp 321 77
all 322
imp 323 77
= 127 256
imp 325 77
all 326
imp 327 77
+ 261 125
= 17 329
imp 330 77
all 331
imp 332 77
imp 333 77
imp 328 334
imp 335 77
imp 336 77
imp 252 337
imp 338 77
imp 339 77
imp 148 340
imp 341 77
imp 342 77
all 343
imp 344 77
imp 345 77
all 346
imp 347 77
imp 348 77
imp 324 349
imp 350 77
imp 351 77
all 352
imp 353 77
imp 354 120
imp 287 355
imp 131 356
all 357
all 358
all 359
all 360
all 361
imp 362 362
* 229 149
+ 364 232
* 5 365
s 366
+ 367 1
= 368 175
imp 369 77
all 370
imp 371 77
+ 180 366
= 125 373
imp 374 77
all 375
imp 376 77
imp 377 77
imp 372 378
imp 379 77
imp 168 380
imp 228 381
all 382
all 383
imp 384 270
imp 385 77
imp 386 77
imp 148 387
imp 388 77
imp 389 77
all 390
imp 391 77
imp 392 77
all 393
imp 394 77
imp 395 77
imp 324 396
imp 397 77
imp 398 77
all 399
imp 400 77
imp 384 337
imp 402 77
imp 403 77
imp 148 404
imp 405 77
imp 406 77
all 407
imp 408 77
imp 409 77
all 410
imp 411 77
imp 412 77
imp 324 413
imp 414 77
imp 415 77
all 416
imp 417 77
imp 418 82
imp 401 419
all 420
all 421
all 422
all 423
imp 424 424
= 90 17
imp 426 77
hyp
= 25 115
imp 429 77
all 430
imp 431 77
= 91 193
imp 433 77
all 434
imp 435 77
= 194 5
imp 437 77
all 438
imp 439 77
imp 440 99
imp 436 441
+ 125 1
= 443 17
imp 444 77
all 445
imp 446 77
= 443 5
imp 448 77
all 449
imp 450 77
imp 86 451
imp 447 452
all 453
spec 103 5 428
spec 454 6 455
spec 442 1 456
spec 80 5 428
mp 432 457 458
= 254 125
imp 460 77
all 461
imp 462 77
= 116 230
imp 464 77
all 465
imp 466 77
imp 467 189
all 468
all 469
s 288
* 471 5
s 472
= 194 473
imp 474 77
all 475
imp 476 77
* 1 473
+ 478 90
= 17 479
imp 480 77
all 481
imp 482 77
imp 483 77
imp 477 484
imp 485 77
imp 486 77
imp 470 487
imp 488 77
imp 489 77
imp 148 490
imp 491 77
imp 492 77
all 493
imp 494 77
imp 495 77
all 496
imp 497 77
v n11
* 229 499
+ 500 232
* 5 501
s 502
+ 503 1
= 504 175
imp 505 77
all 506
imp 507 77
+ 180 502
= 125 509
imp 510 77
all 511
imp 512 77
imp 513 77
imp 508 514
imp 515 77
imp 168 516
imp 228 517
all 518
all 519
+ 297 1
= 521 256
imp 522 77
all 523
imp 524 77
+ 261 296
= 17 526
imp 527 77
all 528
imp 529 77
imp 530 77
imp 525 531
imp 532 77
imp 533 77
imp 520 534
imp 535 77
imp 536 77
imp 148 537
imp 538 77
imp 539 77
all 540
imp 541 77
imp 542 77
all 543
imp 544 77
imp 545 77
imp 498 546
imp 547 77
imp 548 77
all 549
imp 550 77
imp 520 337
imp 552 77
imp 553 77
imp 148 554
imp 555 77
imp 556 77
all 557
imp 558 77
imp 559 77
all 560
imp 561 77
imp 562 77
imp 223 563
imp 564 77
imp 565 77
all 566
imp 567 77
imp 568 440
imp 551 569
imp 463 570
= 521 224
imp 572 77
all 573
imp 574 77
= 116 499
imp 576 77
all 577
imp 578 77
imp 579 189
all 580
all 581
s 149
* 583 5
s 584
= 194 585
imp 586 77
all 587
imp 588 77
* 1 585
+ 590 90
= 17 591
imp 592 77
all 593
imp 594 77
imp 595 77
imp 589 596
imp 597 77
imp 598 77
imp 582 599
imp 600 77
imp 601 77
imp 148 602
imp 603 77
imp 604 77
all 605
imp 606 77
imp 607 77
all 608
imp 609 77
v n12
* 229 611
+ 612 232
* 5 613
s 614
+ 615 1
= 616 175
imp 617 77
all 618
imp 619 77
+ 180 614
= 125 621
imp 622 77
all 623
imp 624 77
imp 625 77
imp 620 626
imp 627 77
imp 168 628
imp 228 629
all 630
all 631
imp 632 270
imp 633 77
imp 634 77
imp 148 635
imp 636 77
imp 637 77
all 638
imp 639 77
imp 640 77
all 641
imp 642 77
imp 643 77
imp 610 644
imp 645 77
imp 646 77
all 647
imp 648 77
imp 632 337
imp 650 77
imp 651 77
imp 148 652
imp 653 77
imp 654 77
all 655
imp 656 77
imp 657 77
all 658
imp 659 77
imp 660 77
imp 498 661
imp 662 77
imp 663 77
all 664
imp 665 77
imp 666 120
imp 649 667
imp 575 668
all 669
+ 196 1
= 671 90
imp 672 77
all 673
imp 674 77
= 116 611
imp 676 77
all 677
imp 678 77
imp 679 189
all 680
all 681
s 230
* 683 5
s 684
= 194 685
imp 686 77
all 687
imp 688 77
* 1 685
+ 690 90
= 17 691
imp 692 77
all 693
imp 694 77
imp 695 77
imp 689 696
imp 697 77
imp 698 77
imp 682 699
imp 700 77
imp 701 77
imp 148 702
imp 703 77
imp 704 77
all 705
imp 706 77
imp 707 77
all 708
imp 709 77
v n13
* 229 711
+ 712 232
* 5 713
s 714
+ 715 1
= 716 175
imp 717 77
all 718
imp 719 77
+ 180 714
= 125 721
imp 722 77
all 723
imp 724 77
imp 725 77
imp 720 726
imp 727 77
imp 168 728
imp 228 729
all 730
all 731
imp 732 270
imp 733 77
imp 734 77
imp 148 735
imp 736 77
imp 737 77
all 738
imp 739 77
imp 740 77
all 741
imp 742 77
imp 743 77
imp 710 744
imp 745 77
imp 746 77
all 747
imp 748 77
imp 732 337
imp 750 77
imp 751 77
imp 148 752
imp 753 77
imp 754 77
all 755
imp 756 77
imp 757 77
all 758
imp 759 77
imp 760 77
imp 324 761
imp 762 77
imp 763 77
all 764
imp 765 77
imp 766 120
imp 749 767
imp 675 768
all 769
all 770
v n14
* 229 772
+ 773 232
* 5 774
s 775
+ 776 1
= 777 175
imp 778 77
all 779
imp 780 77
+ 180 775
= 125 782
imp 783 77
all 784
imp 785 77
imp 786 77
imp 781 787
imp 788 77
imp 168 789
imp 228 790
all 791
all 792
imp 793 270
imp 794 77
imp 795 77
imp 148 796
imp 797 77
imp 798 77
all 799
imp 800 77
imp 801 77
all 802
imp 803 77
imp 804 77
imp 223 805
imp 806 77
imp 807 77
all 808
imp 809 77
imp 793 337
imp 811 77
imp 812 77
imp 148 813
imp 814 77
imp 815 77
all 816
imp 817 77
imp 818 77
all 819
imp 820 77
imp 821 77
imp 324 822
imp 823 77
imp 824 77
all 825
imp 826 77
imp 827 120
imp 810 828
imp 131 829
all 830
all 831
all 832
mp 362 428 428
spec 361 125 834
spec 833 90 835
spec 771 17 836
spec 670 5 837
spec 571 1 838
= 443 90
imp 840 77
all 841
imp 842 77
+ 224 1
= 844 5
imp 845 77
all 846
imp 847 77
= 125 1
imp 849 77
= 254 5
imp 851 77
all 852
imp 853 77
imp 850 854
imp 848 855
spec 123 90 428
spec 856 17 857
mp 843 858 428
mp 427 859 428
mp 131 839 860
mp 287 861 428
mp 354 862 428
mp 120 459 863
mp 86 428 864
intro 865
= 17 1
imp 867 99
spec 88 5 428
spec 868 1 869
imp 324 282
imp 871 77
imp 872 77
all 873
imp 874 77
imp 223 546
imp 876 77
imp 877 77
all 878
imp 879 77
imp 568 867
imp 880 881
imp 498 644
imp 883 77
imp 884 77
all 885
imp 886 77
imp 666 82
imp 887 888
all 889
imp 324 744
imp 891 77
imp 892 77
all 893
imp 894 77
imp 766 82
imp 895 896
all 897
all 898
mp 424 428 428
spec 423 125 900
spec 899 17 901
spec 890 5 902
spec 882 1 903
= 116 296
imp 905 77
all 906
imp 907 77
imp 908 189
all 909
all 910
* 126 5
s 912
= 194 913
imp 914 77
all 915
imp 916 77
* 1 913
+ 918 90
= 17 919
imp 920 77
all 921
imp 922 77
imp 923 77
imp 917 924
imp 925 77
imp 926 77
imp 911 927
imp 928 77
imp 929 77
imp 148 930
imp 931 77
imp 932 77
all 933
imp 934 77
imp 935 77
all 936
imp 937 77
imp 938 546
imp 939 77
imp 940 77
all 941
imp 942 77
subst 943 90 17 428 428
mp 875 904 944
mp 354 945 428
mp 82 870 946
mp 86 428 947
intro 948
mp 427 866 949
intro 950
dne 951
intro 952
intro 953
intro 954
gen 955
gen 956
gen 957
gen 958
gen 959
intro 960
intro 961
intro 962
intro 428
mp 425 963 964
intro 965
mp 363 966 964
intro 967
= 194 17
imp 969 77
all 970
imp 971 77
spec 112 1 428
mp 106 973 428
spec 129 1 428
+ 126 5
= 976 1
+ 90 5
= 1 90
+ 125 17
= 1 980
refl 978
law 982
subst 981 978 17 428 983
refl 17
law 985
subst 979 17 978 984 986
= 976 443
= 1 17
refl 5
law 990
subst 989 5 107 428 991
+ 1 90
+ 39 993
+ 90 107
+ 125 6
= 1 996
= 996 1
+ 39 1
+ 90 999
+ 39 5
+ 125 1001
= 1002 1
+ 39 91
+ 125 5
+ 39 1005
= 1006 999
+ 1 125
= 443 1008
spec 15 90 428
spec 1009 1 1010
refl 1004
law 1012
subst 1007 91 993 1011 1013
+ 125 999
+ 39 443
= 1015 1016
+ 224 8
+ 5 844
= 1018 1019
all 1020
spec 34 90 428
spec 1021 39 1022
spec 1017 1 1023
subst 1003 1004 994 1014 1024
= 996 443
= 6 1
+ 1 39
spec 15 1 428
spec 14 39 1029
+ 5 39
= 1 1031
= 1031 1
+ 1 0
s 1034
+ 5 0
s 1036
= 1037 107
add0 1
law 1039
refl 1035
law 1041
subst 1038 1034 1 1040 1042
addS 1 0
law 1044
subst 1033 1035 107 1043 1045
refl 1028
law 1047
subst 1032 1028 107 1046 1048
subst 1027 1028 999 1030 1049
refl 995
law 1051
subst 1026 107 999 1050 1052
subst 998 1000 994 1025 1053
subst 997 995 994 1054 1052
+ 39 90
+ 1056 1
+ 39 125
+ 1058 5
= 1059 1
+ 1058 1
= 1061 1016
+ 1001 1
+ 39 8
= 1063 1064
all 1065
spec 23 39 428
spec 1066 90 1067
spec 1062 1 1068
subst 1060 1004 994 1014 1069
= 976 13
= 126 1
+ 90 39
spec 1009 39 1010
+ 125 39
= 1 1075
= 1075 1
+ 90 0
s 1078
+ 125 0
s 1080
= 1081 107
add0 90
law 1083
refl 1079
law 1085
subst 1082 1078 90 1084 1086
addS 90 0
law 1088
subst 1077 1079 193 1087 1089
refl 1073
law 1091
subst 1076 1073 193 1090 1092
subst 1072 1073 1056 1074 1093
refl 194
law 1095
subst 1071 193 1056 1094 1096
subst 977 1057 994 1070 1097
subst 977 994 995 1055 1098
subst 988 107 5 992 1099
subst 977 978 17 987 1100
mp 969 975 1101
intro 1102
mp 131 428 1103
intro 1104
gen 1105
mp 110 974 1106
intro 1107
dne 1108
mp 972 428 1109
intro 1110
= 17 5
= 90 1
= 90 91
= 1 5
refl 1
law 1116
subst 1115 1 0 428 1117
= 1 1078
+ 17 0
add0 17
law 1121
refl 1120
law 1123
subst 1119 1120 17 1122 1124
subst 1114 0 1 1118 1125
subst 1113 25 5 428 1126
mp 1112 428 1127
intro 1128
dne 1129
mp 972 428 1130
intro 1131
mp 106 1111 1132
intro 1133
dne 1134
mp 972 428 1135
intro 1136
gen 1137
mp 85 428 1138
intro 1139
dne 1140
intro 1141
intro 1142
gen 1143
gen 1144
mp 124 968 1145
intro 1146
= 107 0
imp 1148 77
= 6 107
imp 1150 77
all 1151
imp 1152 77
imp 1149 1153
imp 112 1154
all 1155
= 0 0
imp 1157 77
= 0 107
imp 1159 77
all 1160
imp 1161 77
imp 1158 1162
ind 112
refl 0
law 1165
mp 1157 428 1166
intro 1167
dne 1168
intro 1169
mp 1163 1164 1170
= 107 107
spec 1151 1 428
refl 107
law 1174
mp 1172 1173 1175
intro 1176
intro 1177
intro 1178
gen 1179
mp 1156 1171 1180
mp 113 1147 1181
intro 1182
= 844 90
imp 1184 77
all 1185
imp 1186 77
+ 125 8
= 1188 17
spec 1185 8 428
+ 224 18
= 1191 1
= 1 1005
refl 91
law 1194
subst 1193 91 17 428 1195
subst 979 17 91 1196 986
= 1191 13
= 1 125
+ 224 17
= 1 1200
refl 1005
law 1202
subst 1201 1005 90 428 1203
refl 90
law 1205
subst 1199 90 1005 1204 1206
+ 5 125
+ 1 1208
+ 1005 1
+ 1200 5
= 1 1211
= 1211 1
+ 1208 1
+ 17 224
+ 1215 5
= 1216 1
+ 5 1008
+ 90 8
+ 5 91
= 1219 1220
all 1221
spec 34 5 428
spec 1222 1 1223
spec 32 125 1224
+ 5 443
+ 224 5
+ 17 1227
= 1228 25
+ 1 224
= 844 1230
spec 15 125 428
spec 1231 1 1232
refl 1226
law 1234
subst 1229 443 1008 1233 1235
+ 1215 1
+ 17 844
= 1237 1238
+ 978 1
= 1240 1219
all 1241
spec 23 5 428
spec 1242 125 1243
spec 1239 1 1244
subst 1217 1226 1218 1236 1245
subst 1217 1218 1209 1225 1246
= 1211 13
spec 1231 5 1232
refl 1210
law 1250
subst 1248 1005 1208 1249 1251
subst 1213 1214 1209 1247 1252
subst 1212 1210 1209 1253 1251
+ 125 13
+ 5 17
+ 224 1256
= 1257 1
+ 1 1005
+ 5 1200
= 1260 8
refl 1259
law 1262
subst 1261 1005 1208 1249 1263
+ 296 8
+ 296 1
+ 5 1266
= 1265 1267
all 1268
spec 34 125 428
spec 1269 1 1270
spec 1020 5 1271
subst 1258 1259 1209 1264 1272
= 1191 844
+ 1 17
= 25 1275
spec 15 5 428
spec 1276 1 1277
refl 1188
law 1279
subst 1274 8 13 1278 1280
subst 1192 1255 1209 1273 1281
subst 1192 1209 1210 1254 1282
subst 1198 1005 90 1207 1283
subst 1192 91 17 1197 1284
mp 1189 1190 1285
intro 1286
mp 1187 428 1287
intro 1288
gen 1289
mp 94 428 1290
intro 1291
dne 1292
mp 447 428 1293
intro 1294
gen 1295
mp 94 428 1296
intro 1297
dne 1298
intro 1299
intro 1300
gen 1301
gen 1302
gen 1303
mp 104 1183 1304
intro 1305
= 1036 1
spec 84 0 428
= 1120 1
add0 5
law 1310
subst 1309 5 1 428 1311
mp 1307 1308 1312
intro 1313
intro 1314
gen 1315
gen 1316
mp 89 1306 1317
intro 1318
= 1028 107
spec 78 39 428
= 1 6
subst 1322 107 999 1050 1175
subst 1033 999 107 1323 1030
mp 1320 1321 1324
intro 1325
gen 1326
mp 81 1319 1327
intro 1328
* 57 107
* 5 107
* 17 1331
= 1330 1332
imp 72 1333
all 1334
* 47 0
* 1 0
* 5 1337
= 1336 1338
ind 72
* 57 0
= 1341 1
= 0 1
* 5 0
* 17 0
= 1345 58
= 1 1344
mul0 1
law 1348
refl 1337
law 1350
subst 1347 1337 0 1349 1351
refl 1344
law 1353
subst 1346 0 1337 1352 1354
= 1 1345
mul0 5
law 1357
subst 1356 1344 0 1358 1354
subst 1343 1344 1338 1355 1359
mul0 47
law 1361
subst 1342 0 1338 1360 1362
mp 1339 1340 1363
* 90 17
* 1365 6
= 1366 1
+ 70 57
* 1365 5
+ 1369 1365
= 1370 1
+ 71 57
* 90 57
+ 1373 1365
= 1374 1
+ 47 5
* 17 1376
+ 57 17
* 90 1378
* 90 1
= 1379 1380
* 17 6
= 1 1382
mulS 5 1
law 1384
refl 1331
law 1386
subst 1383 1331 1376 1385 1387
refl 1377
law 1389
subst 1381 1376 1331 1388 1390
= 1 1379
+ 57 1
* 90 1393
+ 1373 1380
= 1394 1395
* 125 8
* 125 5
* 125 1
+ 1398 1399
= 1397 1400
all 1401
spec 62 17 428
spec 1402 47 1403
spec 1396 5 1404
subst 1392 1377 1372 1405 1390
subst 1375 1377 1332 1391 1406
+ 1 1365
= 1370 1408
refl 1368
law 1410
subst 1409 70 71 428 1411
subst 1371 1372 1332 1407 1412
mulS 57 1
law 1414
subst 1367 1368 1332 1413 1415
intro 1416
gen 1417
mp 1335 1364 1418
gen 1419
gen 1420
mp 75 1329 1421
intro 1422
+ 90 17
* 1424 5
= 1425 1
* 1 18
* 5 1424
= 1428 1
* 1 17
+ 1430 52
* 5 90
* 5 17
+ 1432 1433
= 1434 1
+ 58 52
* 90 5
+ 1437 1433
+ 1437 1
= 1438 1439
spec 54 1 428
spec 53 5 1441
refl 1436
law 1443
subst 1440 52 47 1442 1444
+ 1 1433
= 1434 1446
spec 53 17 1441
refl 1431
law 1449
subst 1447 1430 58 1448 1450
subst 1435 1436 65 1445 1451
* 5 91
+ 1432 47
= 1453 1454
spec 62 1 428
spec 61 17 1456
spec 1455 5 1457
subst 1429 1431 65 1452 1458
* 1424 1
* 1 1424
= 1460 1461
spec 54 18 428
spec 1462 1 1463
subst 1426 1427 65 1459 1464
gen 1465
gen 1466
gen 1467
mp 69 1423 1468
intro 1469
+ 5 107
* 17 1471
* 17 107
+ 57 1473
= 1472 1474
imp 60 1475
all 1476
* 5 1034
+ 47 1344
= 1478 1479
ind 60
* 17 1036
= 1482 1
= 57 1
+ 47 0
+ 57 0
= 1486 1393
refl 1485
law 1488
subst 1487 0 1344 1359 1489
= 1 1486
add0 47
law 1492
subst 1491 1485 47 1493 1489
subst 1484 1485 1479 1490 1494
= 1482 58
refl 1478
law 1497
subst 1496 1034 1 1040 1498
subst 1483 47 1479 1495 1499
mp 1480 1481 1500
+ 17 6
* 90 1502
= 1503 1
* 17 9
s 18
* 90 1506
= 1507 1
+ 56 17
* 90 18
+ 1510 90
= 1511 1
+ 59 17
+ 1365 1437
+ 1514 90
= 1515 1
+ 58 17
+ 57 1517
+ 1437 90
+ 1365 1519
+ 1365 1
= 1520 1521
* 90 6
= 1 1523
mulS 17 1
law 1525
refl 1473
law 1527
subst 1524 1473 1517 1526 1528
refl 1518
law 1530
subst 1522 1517 1473 1529 1531
+ 1514 1
+ 1365 1439
= 1533 1534
* 125 90
+ 1536 5
+ 1537 1
+ 1536 8
= 1538 1539
all 1540
spec 23 57 428
spec 1541 58 1542
spec 1535 17 1543
subst 1516 1518 1474 1532 1544
= 1511 993
refl 1509
law 1547
subst 1546 56 59 428 1548
subst 1512 1513 1474 1545 1549
mulS 17 8
law 1551
subst 1508 1509 1474 1550 1552
= 1503 1380
addS 5 1
law 1555
refl 1472
law 1557
subst 1554 1471 9 1556 1558
subst 1504 1505 1474 1553 1559
intro 1560
gen 1561
mp 1477 1501 1562
gen 1563
gen 1564
mp 63 1470 1565
intro 1566
* 107 5
= 1331 1568
imp 53 1569
all 1570
= 1337 36
ind 53
= 1344 1
* 0 5
= 1 1575
spec 37 1 428
refl 36
law 1578
subst 1576 36 0 1577 1579
subst 1574 0 36 1580 1349
mp 1572 1573 1581
= 1382 1
= 1378 1
+ 52 5
* 6 17
= 1 1586
spec 50 1 428
spec 49 5 1588
refl 1568
law 1590
subst 1587 1568 1585 1589 1591
= 1378 1275
refl 1376
law 1594
subst 1593 47 52 428 1595
subst 1584 1585 1568 1592 1596
subst 1583 1376 1568 1597 1385
intro 1598
gen 1599
mp 1571 1582 1600
gen 1601
mp 55 1567 1602
intro 1603
* 6 107
+ 1331 107
= 1605 1606
imp 49 1607
all 1608
* 107 0
+ 1337 0
= 1610 1611
ind 49
* 6 0
= 1614 1
+ 1344 0
= 1 1616
add0 1337
law 1618
refl 1611
law 1620
subst 1617 1611 1337 1619 1621
subst 1343 1337 1611 1622 1352
mul0 107
law 1624
subst 1615 0 1611 1623 1625
mp 1612 1613 1626
* 115 6
= 1628 1
+ 46 6
* 115 5
+ 1631 115
= 1632 1
+ 48 6
+ 57 5
+ 1635 115
= 1636 1
+ 48 5
s 1638
+ 1635 17
s 1640
= 1641 1
+ 1376 1
s 1643
+ 1378 5
s 1645
= 1646 1
+ 1376 107
+ 1378 6
+ 1 6
= 1649 1650
refl 1648
law 1652
subst 1651 1376 1331 1388 1653
= 1 1649
addS 1376 1
law 1656
subst 1655 1648 1644 1657 1653
subst 1647 1648 1606 1654 1658
= 1641 107
+ 1635 1
+ 1393 5
= 1661 1662
+ 1365 5
+ 1664 1
+ 1521 5
= 1665 1666
all 1667
spec 29 47 428
spec 1668 1 1669
spec 1663 5 1670
refl 1639
law 1672
subst 1660 1638 1643 1671 1673
subst 1642 1644 1606 1659 1674
addS 48 5
law 1676
subst 1637 1639 1606 1675 1677
+ 1 115
= 1632 1679
refl 1630
law 1681
subst 1680 46 48 428 1682
subst 1633 1634 1606 1678 1683
mulS 6 1
law 1685
subst 1629 1630 1606 1684 1686
intro 1687
gen 1688
mp 1609 1627 1689
gen 1690
mp 51 1604 1691
intro 1692
* 39 107
= 1694 107
imp 44 1695
all 1696
* 39 0
= 1698 0
ind 44
mul0 39
law 1701
mp 1699 1700 1702
* 39 6
= 1704 1
+ 43 39
+ 134 39
= 1707 1
+ 43 0
s 1709
+ 134 0
s 1711
= 1712 1
s 43
= 135 107
refl 1714
law 1716
subst 1715 43 1 428 1717
= 1712 107
add0 43
law 1720
refl 1710
law 1722
subst 1719 1709 43 1721 1723
subst 1713 1714 107 1718 1724
addS 43 0
law 1726
subst 1708 1710 107 1725 1727
mulS 39 1
law 1729
subst 1705 1706 107 1728 1730
intro 1731
gen 1732
mp 1697 1703 1733
mp 45 1693 1734
intro 1735
* 5 39
= 1737 1
+ 1337 1
+ 1344 5
= 1740 1
spec 3 1 428
= 1740 13
refl 1739
law 1744
subst 1743 1337 0 1349 1745
subst 1741 2 1 1742 1746
mulS 1 0
law 1748
subst 1738 1739 1 1747 1749
gen 1750
mp 42 1736 1751
intro 1752
* 0 107
= 1754 0
imp 37 1755
all 1756
* 0 0
= 1758 0
ind 37
mul0 0
law 1761
mp 1759 1760 1762
* 0 6
= 1764 1
+ 36 0
+ 1575 0
= 1767 1
add0 36
law 1769
subst 1768 36 0 428 1770
mulS 0 1
law 1772
subst 1765 1766 0 1771 1773
intro 1774
gen 1775
mp 1757 1763 1776
mp 38 1753 1777
intro 1778
+ 90 18
= 1780 1
+ 1424 5
= 1782 1
+ 1256 1
+ 17 90
+ 1785 1
+ 17 91
= 1786 1787
spec 1242 17 1243
spec 1788 1 1789
= 1782 13
= 91 993
spec 15 17 428
spec 1792 5 1793
refl 19
law 1795
subst 1791 18 1256 1794 1796
subst 1783 1784 31 1790 1797
= 1 1782
+ 1424 1
+ 90 25
= 1800 1801
= 1210 1188
all 1803
spec 23 17 428
spec 1804 5 1805
spec 1802 1 1806
subst 1799 19 20 1807 1796
subst 1781 19 31 1798 1808
gen 1809
gen 1810
gen 1811
mp 35 1779 1812
intro 1813
+ 17 13
+ 978 17
= 1 1816
spec 1804 1 1805
spec 1241 5 1818
refl 26
law 1820
subst 1817 26 1815 1819 1821
= 1780 91
refl 20
law 1824
subst 1823 8 13 1278 1825
subst 1781 1815 26 1822 1826
subst 1783 20 26 1827 1807
gen 1828
gen 1829
gen 1830
mp 30 1814 1831
intro 1832
+ 18 107
+ 17 1471
= 1834 1835
imp 21 1836
all 1837
+ 8 0
+ 5 1034
= 1839 1840
ind 21
+ 18 0
= 1843 1
= 18 25
= 1 1036
refl 1034
law 1847
subst 1846 1034 1 1040 1848
refl 8
law 1850
subst 1845 1 1034 1849 1851
add0 8
law 1853
subst 1844 8 1840 1852 1854
mp 1841 1842 1855
+ 1424 6
= 1857 1
s 19
s 1782
= 1860 1
s 20
s 1780
= 1863 1
+ 17 9
+ 90 1506
= 1866 91
= 1 1502
refl 1471
law 1869
subst 1868 1471 9 1556 1870
refl 1865
law 1872
subst 1867 9 1471 1871 1873
= 1 1866
addS 17 8
law 1876
subst 1875 1865 1862 1877 1873
subst 1864 1865 1835 1874 1878
= 1860 107
refl 1859
law 1881
subst 1880 19 20 428 1882
subst 1861 1862 1835 1879 1883
addS 18 1
law 1885
subst 1858 1859 1835 1884 1886
intro 1887
gen 1888
mp 1838 1856 1889
gen 1890
gen 1891
mp 24 1833 1892
intro 1893
+ 107 5
= 1471 1895
imp 14 1896
all 1897
= 1034 2
ind 14
+ 0 5
= 1 1901
refl 2
law 1903
subst 1902 2 1 1742 1904
subst 1307 1 2 1905 1040
mp 1899 1900 1906
= 1502 1
= 1506 1
s 13
+ 6 17
= 1 1911
spec 11 1 428
spec 10 5 1913
refl 1895
law 1915
subst 1912 1895 1910 1914 1916
= 1506 107
refl 9
law 1919
subst 1918 8 13 428 1920
subst 1909 1910 1895 1917 1921
subst 1908 9 1895 1922 1556
intro 1923
gen 1924
mp 1898 1907 1925
gen 1926
mp 16 1894 1927
intro 1928
+ 6 107
s 1471
= 1930 1931
imp 10 1932
all 1933
+ 107 0
= 1935 1035
ind 10
+ 6 0
= 1938 1
subst 1150 1 1034 1849 1175
add0 107
law 1941
subst 1939 107 1035 1940 1942
mp 1936 1937 1943
+ 115 6
= 1945 1
s 7
+ 115 5
s 1948
= 1949 1
s 9
s 1506
= 1952 107
refl 1951
law 1954
subst 1953 9 1471 1871 1955
= 1949 107
refl 1947
law 1958
subst 1957 7 9 428 1959
subst 1950 1951 1931 1956 1960
addS 6 1
law 1962
subst 1946 1947 1931 1961 1963
intro 1964
gen 1965
mp 1934 1944 1966
gen 1967
mp 12 1929 1968
intro 1969
+ 0 107
= 1971 107
imp 3 1972
all 1973
+ 0 0
= 1975 0
ind 3
add0 0
law 1978
mp 1976 1977 1979
+ 0 6
= 1981 1
s 2
s 1901
= 1984 107
refl 1983
law 1986
subst 1985 2 1 428 1987
addS 0 1
law 1989
subst 1982 1983 107 1988 1990
intro 1991
gen 1992
mp 1974 1980 1993
mp 4 1970 1994"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellApproxCmonoLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n5) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n5) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n5) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n5) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n5) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n3)))))))))) → ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n5) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n4)))))))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n2)))))))))) → ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n3)))))))))) → (n2 = n3))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n5) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n3)))))))))) → ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n5) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n4)))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))))) :=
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
end PellApproxCmonoLinked
