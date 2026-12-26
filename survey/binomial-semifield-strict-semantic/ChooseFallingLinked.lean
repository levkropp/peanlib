import Replay
import LegacyBlockSupport

namespace ChooseFallingLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
v n3
= 11 12
imp 13 6
all 14
imp 15 6
v n1
* 1 17
s 18
= 11 19
imp 20 6
all 21
imp 22 6
v n2
* 2 19
+ 25 1
= 24 26
imp 27 6
all 28
imp 29 6
imp 30 6
imp 23 31
imp 32 6
s 24
+ 34 2
v n9
= 35 36
imp 37 6
all 38
imp 39 6
s 17
+ 41 2
* 34 12
s 43
= 42 44
imp 45 6
all 46
imp 47 6
* 2 44
+ 49 17
= 4 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 48 55
imp 56 6
* 34 17
s 58
+ 59 2
s 34
* 61 12
s 62
= 60 63
imp 64 6
all 65
imp 66 6
* 2 63
+ 68 58
= 4 69
imp 70 6
all 71
imp 72 6
imp 73 6
imp 67 74
imp 75 6
imp 57 76
imp 40 77
all 78
all 79
s 4
+ 81 2
v n7
s 83
* 84 17
s 85
= 82 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 4
= 24 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 99 6
imp 80 100
imp 101 6
imp 102 6
imp 33 103
imp 104 6
imp 105 6
all 106
imp 107 6
imp 108 6
all 109
imp 110 6
v n6
s 112
+ 113 2
v n5
= 114 115
imp 116 6
all 117
imp 118 6
= 2 0
imp 119 120
+ 115 2
= 122 112
imp 123 6
all 124
imp 125 6
v n8
+ 127 12
= 128 36
v n14
= 35 130
imp 131 6
all 132
imp 133 6
imp 134 77
all 135
all 136
s 115
+ 138 2
v n12
s 140
* 141 17
s 142
= 139 143
imp 144 6
all 145
imp 146 6
* 2 143
+ 148 115
= 24 149
imp 150 6
all 151
imp 152 6
imp 153 6
imp 147 154
imp 155 6
imp 156 6
imp 137 157
imp 158 6
imp 159 6
imp 33 160
imp 161 6
imp 162 6
all 163
imp 164 6
imp 165 6
all 166
imp 167 6
v n13
= 35 169
imp 170 6
all 171
imp 172 6
imp 173 77
all 174
all 175
v n11
s 177
* 178 17
s 179
= 82 180
imp 181 6
all 182
imp 183 6
* 2 180
+ 185 4
= 24 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 184 191
imp 192 6
imp 193 6
imp 176 194
imp 195 6
imp 196 6
imp 33 197
imp 198 6
imp 199 6
all 200
imp 201 6
imp 202 6
all 203
imp 204 6
= 35 127
imp 206 6
all 207
imp 208 6
imp 209 77
all 210
all 211
s 12
+ 213 2
* 113 17
s 215
= 214 216
imp 217 6
all 218
imp 219 6
* 2 216
+ 221 12
= 24 222
imp 223 6
all 224
imp 225 6
imp 226 6
imp 220 227
imp 228 6
imp 229 6
imp 212 230
imp 231 6
imp 232 6
imp 33 233
imp 234 6
imp 235 6
all 236
imp 237 6
imp 238 6
all 239
imp 240 6
* 17 2
* 242 4
= 243 24
imp 244 6
imp 241 245
imp 246 6
imp 247 6
imp 205 248
imp 249 6
imp 250 6
imp 168 251
imp 252 6
imp 253 6
imp 129 254
imp 255 6
imp 256 6
all 257
imp 258 6
imp 259 6
all 260
imp 261 6
imp 262 6
all 263
imp 264 6
imp 265 6
all 266
imp 267 6
imp 126 268
imp 269 6
imp 121 270
imp 271 6
= 12 242
imp 273 6
imp 272 274
imp 275 6
imp 276 6
imp 111 277
imp 278 6
imp 279 6
all 280
imp 281 6
imp 282 6
all 283
imp 284 6
= 35 83
imp 286 6
all 287
imp 288 6
* 17 127
s 290
+ 291 2
= 292 63
imp 293 6
all 294
imp 295 6
+ 68 290
= 4 297
imp 298 6
all 299
imp 300 6
imp 301 6
imp 296 302
imp 303 6
imp 57 304
imp 289 305
all 306
all 307
* 138 17
s 309
= 214 310
imp 311 6
all 312
imp 313 6
* 2 310
+ 315 12
= 24 316
imp 317 6
all 318
imp 319 6
imp 320 6
imp 314 321
imp 322 6
imp 323 6
imp 308 324
imp 325 6
imp 326 6
imp 33 327
imp 328 6
imp 329 6
all 330
imp 331 6
imp 332 6
all 333
imp 334 6
= 35 17
imp 336 6
all 337
imp 338 6
imp 335 339
imp 285 340
imp 16 341
imp 9 342
all 343
all 344
all 345
all 346"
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
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
s 51
+ 238 1
* 51 5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 51
= 17 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
= 169 0
imp 255 89
all 256
imp 257 89
* 168 112
s 259
= 7 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 5
= 127 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
v n5
* 5 274
s 275
+ 276 1
s 168
* 278 112
s 279
= 277 280
imp 281 89
all 282
imp 283 89
* 1 280
+ 285 275
= 127 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 273 293
imp 258 294
all 295
all 296
imp 254 89
imp 297 298
imp 299 89
imp 300 89
imp 254 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
= 231 6
imp 311 89
all 312
imp 313 89
all 314
= 231 17
imp 316 89
all 317
imp 318 89
= 231 69
imp 320 89
all 321
imp 322 89
imp 235 323
imp 319 324
all 325
all 326
* 112 1
= 328 17
imp 329 89
all 330
imp 331 89
= 328 69
imp 333 89
all 334
imp 335 89
imp 332 336
all 337
all 338
all 339
imp 173 108
all 341
all 342
= 25 69
imp 344 89
all 345
imp 346 89
imp 235 347
all 348
all 349
= 8 112
imp 351 89
all 352
imp 353 89
= 59 17
imp 355 89
all 356
imp 357 89
imp 354 358
imp 235 359
all 360
imp 121 89
imp 361 362
imp 363 89
imp 364 89
imp 235 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
s 112
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 17
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
all 390
* 260 1
+ 392 5
= 393 127
imp 394 89
all 395
imp 396 89
imp 397 89
imp 264 398
imp 399 89
imp 400 273
all 401
all 402
all 403
all 404
imp 273 89
all 406
imp 407 89
all 408
all 409
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 235 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 231 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 274
imp 437 89
all 438
imp 439 89
imp 436 440
imp 235 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 274
s 452
* 453 5
* 373 274
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 235 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 373 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 319 512
all 513
all 514
s 378
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 373
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 274 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 274 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 231 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 354 569
imp 235 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 274
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 354 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 273 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 274
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 274
* 633 1
+ 643 17
= 644 274
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 373
imp 655 89
all 656
imp 657 89
+ 378 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 379 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 377 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 273 400
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 274 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 361 730
imp 235 731
all 732
all 733
all 734
all 735
+ 373 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 273
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 274 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 280
imp 833 89
all 834
imp 835 89
+ 285 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 273 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 254 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 274
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 254 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
* 168 5
s 909
+ 910 1
= 911 280
imp 912 89
all 913
imp 914 89
+ 285 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 273 923
imp 258 924
all 925
all 926
imp 927 298
imp 928 89
imp 929 89
imp 254 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 755 924
all 939
all 940
imp 941 849
imp 942 89
imp 943 89
imp 254 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 865 924
all 953
all 954
* 633 112
s 956
+ 957 1
= 958 874
imp 959 89
all 960
imp 961 89
+ 879 956
= 17 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 970 89
imp 955 971
imp 972 89
imp 973 89
imp 254 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 952 982
all 983
all 984
imp 952 89
all 986
imp 987 89
all 988
= 0 0
imp 186 990
+ 127 112
= 992 274
v n10
= 169 994
imp 995 89
all 996
imp 997 89
imp 998 924
all 999
all 1000
+ 635 1
s 762
* 1003 5
s 1004
= 1002 1005
imp 1006 89
all 1007
imp 1008 89
* 1 1005
+ 1010 274
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1009 1016
imp 1017 89
imp 1018 89
imp 1001 1019
imp 1020 89
imp 1021 89
imp 254 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
= 169 795
imp 1031 89
all 1032
imp 1033 89
imp 1034 924
all 1035
all 1036
s 591
* 1038 5
s 1039
= 634 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 127
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
imp 1053 89
imp 1037 1054
imp 1055 89
imp 1056 89
imp 254 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
= 169 762
imp 1066 89
all 1067
imp 1068 89
imp 1069 924
all 1070
all 1071
* 861 5
s 1073
= 737 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 112
= 17 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1087 89
imp 1072 1088
imp 1089 89
imp 1090 89
imp 254 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
* 59 0
= 1100 17
imp 1101 89
imp 1099 1102
imp 1103 89
imp 1104 89
imp 1065 1105
imp 1106 89
imp 1107 89
imp 1030 1108
imp 1109 89
imp 1110 89
imp 993 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 204 1125
imp 1126 89
imp 991 1127
imp 1128 89
imp 186 1129
all 1130
all 1131
+ 274 112
= 1133 584
v n11
= 169 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 924
all 1140
all 1141
s 795
* 1143 5
s 1144
= 1002 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 274
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1142 1159
imp 1160 89
imp 1161 89
imp 254 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
= 634 1005
imp 1171 89
all 1172
imp 1173 89
+ 1010 127
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1174 1180
imp 1181 89
imp 1182 89
imp 1001 1183
imp 1184 89
imp 1185 89
imp 254 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 127
= 1195 17
+ 1038 1
= 1197 584
imp 1198 89
all 1199
imp 1200 89
= 127 0
imp 1201 1202
+ 584 1
= 1204 591
imp 1205 89
all 1206
imp 1207 89
+ 795 112
= 1209 994
v n15
= 169 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 924
all 1216
all 1217
v n13
s 1219
* 1220 5
s 1221
= 1002 1222
imp 1223 89
all 1224
imp 1225 89
* 1 1222
+ 1227 274
= 17 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
imp 1226 1233
imp 1234 89
imp 1235 89
imp 1218 1236
imp 1237 89
imp 1238 89
imp 254 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
v n14
= 169 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 924
all 1253
all 1254
v n12
s 1256
* 1257 5
s 1258
= 634 1259
imp 1260 89
all 1261
imp 1262 89
* 1 1259
+ 1264 127
= 17 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 1255 1273
imp 1274 89
imp 1275 89
imp 254 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
* 59 762
= 1285 17
imp 1286 89
imp 1099 1287
imp 1288 89
imp 1289 89
imp 1284 1290
imp 1291 89
imp 1292 89
imp 1247 1293
imp 1294 89
imp 1295 89
imp 1210 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1208 1310
imp 1311 89
imp 1203 1312
imp 1313 89
imp 1196 1314
imp 1099 1315
imp 1194 1316
imp 1170 1317
imp 1134 1318
all 1319
all 1320
all 1321
all 1322
all 1323
all 1324
all 1325
= 7 0
imp 1327 89
all 1328
imp 1329 89
= 51 0
imp 1330 1331
+ 0 112
= 1333 127
= 1002 1040
imp 1335 89
all 1336
imp 1337 89
+ 1045 274
= 17 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1338 1344
imp 1345 89
imp 1346 89
imp 1037 1347
imp 1348 89
imp 1349 89
imp 254 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
= 634 241
imp 1359 89
all 1360
imp 1361 89
+ 246 127
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
imp 1370 89
imp 927 1371
imp 1372 89
imp 1373 89
imp 254 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
* 59 51
= 1383 17
imp 1384 89
imp 1099 1385
imp 1386 89
imp 1387 89
imp 1382 1388
imp 1389 89
imp 1390 89
imp 1358 1391
imp 1392 89
imp 1393 89
imp 1334 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 97 1408
imp 1409 89
imp 1332 1410
imp 1411 89
all 1412
imp 186 89
imp 1414 204
all 1415
all 1416
= 737 241
imp 1418 89
all 1419
imp 1420 89
+ 246 112
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
imp 1429 89
imp 927 1430
imp 1431 89
imp 1432 89
imp 254 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
= 1 51
imp 1441 1442
all 1443
= 737 874
imp 1445 89
all 1446
imp 1447 89
+ 879 112
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1448 1454
imp 1455 89
imp 1456 89
imp 955 1457
imp 1458 89
imp 1459 89
imp 254 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
= 169 591
imp 1469 89
all 1470
imp 1471 89
imp 1472 924
all 1473
all 1474
* 635 5
s 1476
= 737 1477
imp 1478 89
all 1479
imp 1480 89
* 1 1477
+ 1482 112
= 17 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1481 1488
imp 1489 89
imp 1490 89
imp 1475 1491
imp 1492 89
imp 1493 89
imp 254 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
* 168 1
= 5 1503
imp 1504 89
imp 1502 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1468 1510
all 1511
all 1512
= 634 1477
imp 1514 89
all 1515
imp 1516 89
+ 1482 127
= 17 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1517 1523
imp 1524 89
imp 1525 89
imp 1475 1526
imp 1527 89
imp 1528 89
imp 254 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1502 104
imp 1537 1538
all 1539
all 1540
all 1541
imp 1099 1196
imp 1194 1543
imp 1170 1544
imp 1134 1545
imp 1314 1546
all 1547
all 1548
all 1549
all 1550
all 1551
all 1552
all 1553
+ 373 17
= 1555 127
= 1002 127
imp 1557 89
all 1558
imp 1559 89
= 5 0
imp 1560 1561
= 128 274
imp 1563 89
all 1564
imp 1565 89
+ 591 112
= 1567 762
= 169 1219
imp 1569 89
all 1570
imp 1571 89
imp 1572 924
all 1573
all 1574
s 1135
* 1576 5
s 1577
= 1002 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 274
= 17 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
imp 1591 89
imp 1575 1592
imp 1593 89
imp 1594 89
imp 254 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
= 169 1256
imp 1604 89
all 1605
imp 1606 89
imp 1607 924
all 1608
all 1609
s 994
* 1611 5
s 1612
= 634 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 127
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1626 89
imp 1610 1627
imp 1628 89
imp 1629 89
imp 254 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
* 59 274
= 1639 17
imp 1640 89
imp 1099 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 1646 89
imp 1603 1647
imp 1648 89
imp 1649 89
imp 1568 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1566 1664
imp 1665 89
imp 1562 1666
imp 1667 89
= 1002 633
imp 1669 89
all 1670
imp 1671 89
imp 1672 191
= 634 274
imp 1674 89
all 1675
imp 1676 89
+ 1038 112
= 1678 762
= 169 1257
imp 1680 89
all 1681
imp 1682 89
imp 1683 924
all 1684
all 1685
s 1611
* 1687 5
s 1688
= 634 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 127
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1702 89
imp 1686 1703
imp 1704 89
imp 1705 89
imp 254 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1196 89
imp 1099 1715
imp 1716 89
imp 1717 89
imp 1714 1718
imp 1719 89
imp 1720 89
imp 1603 1721
imp 1722 89
imp 1723 89
imp 1679 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1677 1738
imp 1739 89
imp 1673 1740
imp 1741 89
s 635
+ 1743 1
= 1744 633
imp 1745 89
all 1746
imp 1747 89
imp 1748 216
= 1678 1003
= 169 1220
imp 1751 89
all 1752
imp 1753 89
imp 1754 924
all 1755
all 1756
s 1576
* 1758 5
s 1759
= 1002 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 274
= 17 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
imp 1773 89
imp 1757 1774
imp 1775 89
imp 1776 89
imp 254 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
+ 274 127
* 59 1786
= 1787 17
imp 1788 89
imp 1099 1789
imp 1790 89
imp 1791 89
imp 1714 1792
imp 1793 89
imp 1794 89
imp 1785 1795
imp 1796 89
imp 1797 89
imp 1750 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 639 1812
imp 1813 89
imp 1749 1814
imp 1815 89
imp 1742 1816
imp 1668 1817
imp 1556 1818
all 1819
all 1820
all 1821
all 1822
all 1823
imp 952 235
all 1825
all 1826
= 737 17
imp 1828 89
all 1829
imp 1830 89
imp 1831 191
imp 1194 1718
imp 1833 89
imp 1834 89
imp 1170 1835
imp 1836 89
imp 1837 89
imp 1134 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 447 1852
imp 1853 89
imp 1832 1854
imp 1855 89
imp 1856 191
imp 1831 1857
all 1858
all 1859
all 1860
= 634 112
imp 1862 89
all 1863
imp 1864 89
imp 1865 1561
= 113 127
imp 1867 89
all 1868
imp 1869 89
+ 584 112
= 1871 591
= 1002 1613
imp 1873 89
all 1874
imp 1875 89
+ 1618 274
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1610 1885
imp 1886 89
imp 1887 89
imp 254 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
= 634 1145
imp 1897 89
all 1898
imp 1899 89
+ 1150 127
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1900 1906
imp 1907 89
imp 1908 89
imp 1142 1909
imp 1910 89
imp 1911 89
imp 254 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 1644
imp 1921 89
imp 1922 89
imp 1896 1923
imp 1924 89
imp 1925 89
imp 1872 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1870 1940
imp 1941 89
imp 1866 1942
imp 1943 89
imp 1865 191
imp 1920 1718
imp 1946 89
imp 1947 89
imp 1896 1948
imp 1949 89
imp 1950 89
imp 1872 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1870 1965
imp 1966 89
imp 1945 1967
imp 1968 89
imp 1969 104
imp 1944 1970
all 1971
all 1972
all 1973
all 1974
imp 180 1331
= 992 127
imp 1065 1388
imp 1978 89
imp 1979 89
imp 1358 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 92 1997
imp 1998 89
imp 1976 1999
imp 2000 89
all 2001
= 634 373
imp 2003 89
all 2004
imp 2005 89
imp 2006 191
= 737 127
imp 2008 89
all 2009
imp 2010 89
+ 861 112
= 2012 591
= 169 1576
imp 2014 89
all 2015
imp 2016 89
imp 2017 924
all 2018
all 2019
s 1143
* 2021 5
s 2022
= 634 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 127
= 17 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
imp 2036 89
imp 2020 2037
imp 2038 89
imp 2039 89
imp 254 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 1718
imp 2049 89
imp 2050 89
imp 1896 2051
imp 2052 89
imp 2053 89
imp 2013 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2011 2068
imp 2069 89
imp 2007 2070
imp 2071 89
+ 872 1
= 2073 373
imp 2074 89
all 2075
imp 2076 89
imp 2077 216
= 737 633
imp 2079 89
all 2080
imp 2081 89
= 2012 1038
= 1002 1689
imp 2084 89
all 2085
imp 2086 89
+ 1694 274
= 17 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2094 89
imp 2095 89
imp 1686 2096
imp 2097 89
imp 2098 89
imp 254 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2048 1792
imp 2108 89
imp 2109 89
imp 2107 2110
imp 2111 89
imp 2112 89
imp 2083 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2082 2127
imp 2128 89
imp 2078 2129
imp 2130 89
imp 2072 2131
imp 1944 2132
all 2133
all 2134
all 2135
all 2136
imp 1856 89
all 2138
imp 2139 89
all 2140
all 2141
= 634 1074
imp 2143 89
all 2144
imp 2145 89
+ 1079 127
= 17 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2146 2152
imp 2153 89
imp 2154 89
imp 1072 2155
imp 2156 89
imp 2157 89
imp 254 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 1560 191
imp 1638 1718
imp 2168 89
imp 2169 89
imp 1603 2170
imp 2171 89
imp 2172 89
imp 1568 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 1566 2187
imp 2188 89
imp 2167 2189
imp 2190 89
= 17 59
imp 2192 89
imp 2191 2193
imp 2194 89
imp 2195 89
imp 2166 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
all 2207
all 2208
imp 447 201
imp 117 191
imp 2211 89
imp 2210 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
all 2217
all 2218
imp 1201 191
imp 1284 1718
imp 2221 89
imp 2222 89
imp 1247 2223
imp 2224 89
imp 2225 89
imp 1210 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 1208 2240
imp 2241 89
imp 2220 2242
imp 2243 89
= 127 59
imp 2245 89
imp 2244 2246
imp 2247 89
imp 2248 89
imp 1194 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2191 2192
imp 2166 2258
imp 2257 2259
all 2260
all 2261
all 2262
all 2263
all 2264
imp 2077 191
imp 2107 2051
imp 2267 89
imp 2268 89
imp 2083 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2082 2283
imp 2284 89
imp 2266 2285
imp 2286 89
* 373 5
* 1 168
= 2288 2289
imp 2287 2290
imp 1944 2291
all 2292
all 2293
all 2294
all 2295
= 17 0
imp 1560 2297
* 59 584
= 2299 17
imp 2300 89
imp 1099 2301
imp 2302 89
imp 2303 89
imp 1638 2304
imp 2305 89
imp 2306 89
imp 1603 2307
imp 2308 89
imp 2309 89
imp 1568 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 1566 2324
imp 2325 89
imp 2298 2326
imp 2327 89
imp 1672 1561
imp 1714 1644
imp 2330 89
imp 2331 89
imp 1603 2332
imp 2333 89
imp 2334 89
imp 1679 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 1677 2349
imp 2350 89
imp 2329 2351
imp 2352 89
imp 1566 1867
+ 274 1
= 2355 127
imp 2356 89
all 2357
imp 2358 89
imp 2359 191
imp 2360 89
imp 2354 2361
imp 2362 89
* 5 373
= 2364 70
imp 2363 2365
imp 2353 2366
imp 2328 2367
all 2368
all 2369
all 2370
all 2371
all 2372
+ 994 51
= 169 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 924
all 2379
all 2380
+ 762 51
s 2382
* 2383 5
s 2384
= 634 2385
imp 2386 89
all 2387
imp 2388 89
* 1 2385
+ 2390 127
= 17 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2389 2396
imp 2397 89
imp 2398 89
imp 2381 2399
imp 2400 89
imp 2401 89
imp 254 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
+ 584 51
= 1197 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 191
+ 2411 1
= 2417 591
imp 2418 89
all 2419
imp 2420 89
+ 795 51
+ 2422 112
= 2423 994
+ 1248 51
= 169 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 924
all 2430
all 2431
+ 1256 51
s 2433
* 2434 5
s 2435
= 634 2436
imp 2437 89
all 2438
imp 2439 89
* 1 2436
+ 2441 127
= 17 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2440 2447
imp 2448 89
imp 2449 89
imp 2432 2450
imp 2451 89
imp 2452 89
imp 254 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 1718
imp 2462 89
imp 2463 89
imp 1247 2464
imp 2465 89
imp 2466 89
imp 2424 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2421 2481
imp 2482 89
imp 2416 2483
imp 2484 89
imp 2485 2246
imp 2486 89
imp 2487 89
imp 2410 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
= 135 127
imp 1566 2497
imp 2359 1561
imp 2499 89
imp 2498 2500
imp 2501 89
imp 2244 2193
imp 2503 89
imp 2504 89
imp 1194 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 2192
imp 2502 2514
imp 2496 2515
all 2516
all 2517
all 2518
all 2519
all 2520
= 634 0
imp 2522 89
all 2523
imp 2524 89
imp 2525 191
= 2 127
imp 2527 89
all 2528
imp 2529 89
= 1333 591
imp 1382 1718
imp 2532 89
imp 2533 89
imp 1896 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2530 2551
imp 2552 89
imp 2526 2553
imp 2554 89
imp 2555 2193
imp 2556 89
imp 2557 89
imp 1382 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 1442
all 2567
all 2568
* 5 584
s 2570
+ 2571 1
= 2572 280
imp 2573 89
all 2574
imp 2575 89
+ 285 2570
= 127 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
imp 273 2584
imp 258 2585
all 2586
all 2587
imp 2588 1430
imp 2589 89
imp 2590 89
imp 254 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 1442
all 2600
all 2601
imp 2214 354
all 2603
all 2604
all 2605
imp 868 1457
imp 2607 89
imp 2608 89
imp 254 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
* 5 762
s 2618
+ 2619 1
= 2620 280
imp 2621 89
all 2622
imp 2623 89
+ 285 2618
= 127 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 273 2632
imp 1472 2633
all 2634
all 2635
imp 2636 1491
imp 2637 89
imp 2638 89
imp 254 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
* 1 112
= 5 2648
imp 2649 89
imp 2647 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2617 2655
all 2656
all 2657
all 2658
imp 2636 1526
imp 2660 89
imp 2661 89
imp 254 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2647 104
imp 2670 2671
all 2672
all 2673
all 2674
all 2675
= 169 1038
imp 2677 89
all 2678
imp 2679 89
imp 2680 2633
all 2681
all 2682
* 1743 5
s 2684
= 737 2685
imp 2686 89
all 2687
imp 2688 89
* 1 2685
+ 2690 112
= 17 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2689 2696
imp 2697 89
imp 2698 89
imp 2683 2699
imp 2700 89
imp 2701 89
imp 254 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
* 5 112
= 1 2711
imp 2710 2712
imp 2670 2713
all 2714
all 2715
all 2716
all 2717
+ 861 1
= 2719 274
imp 2720 89
all 2721
imp 2722 89
imp 2723 191
= 2355 584
imp 2725 89
all 2726
imp 2727 89
+ 762 112
= 2729 795
= 1002 1259
imp 2731 89
all 2732
imp 2733 89
+ 1264 274
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
imp 2742 89
imp 1255 2743
imp 2744 89
imp 2745 89
imp 254 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
= 634 1578
imp 2755 89
all 2756
imp 2757 89
+ 1583 127
= 17 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
imp 2766 89
imp 1575 2767
imp 2768 89
imp 2769 89
imp 254 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 1718
imp 2779 89
imp 2780 89
imp 2754 2781
imp 2782 89
imp 2783 89
imp 2730 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2728 2798
imp 2799 89
imp 2724 2800
imp 2801 89
= 112 59
imp 2803 89
imp 2802 2804
imp 2805 89
imp 2806 89
imp 1065 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2647 108
imp 2815 2816
all 2817
all 2818
all 2819
all 2820
s 146
+ 2822 1
= 2823 148
imp 2824 89
all 2825
imp 2826 89
imp 108 2827
imp 319 2828
imp 1865 2829
all 2830
all 2831
all 2832
all 2833
s 133
+ 2835 1
= 2836 135
imp 2837 89
all 2838
imp 2839 89
imp 108 2840
imp 1865 2841
all 2842
all 2843
all 2844
all 2845
imp 860 235
all 2847
all 2848
imp 235 2849
all 2850
= 169 1143
imp 2852 89
all 2853
imp 2854 89
imp 2855 924
all 2856
all 2857
s 1038
* 2859 5
s 2860
= 634 2861
imp 2862 89
all 2863
imp 2864 89
* 1 2861
+ 2866 127
= 17 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2865 2872
imp 2873 89
imp 2874 89
imp 2858 2875
imp 2876 89
imp 2877 89
imp 254 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
= 2719 635
imp 2887 89
all 2888
imp 2889 89
imp 2890 191
= 1002 584
imp 2892 89
all 2893
imp 2894 89
+ 1003 112
= 2896 795
= 634 1760
imp 2898 89
all 2899
imp 2900 89
+ 1765 127
= 17 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2901 2907
imp 2908 89
imp 2909 89
imp 1757 2910
imp 2911 89
imp 2912 89
imp 254 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 1718
imp 2922 89
imp 2923 89
imp 2754 2924
imp 2925 89
imp 2926 89
imp 2897 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2895 2941
imp 2942 89
imp 2891 2943
imp 2944 89
imp 2945 2804
imp 2946 89
imp 2947 89
imp 2886 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2710 186
imp 2956 2957
imp 565 2958
imp 432 2959
all 2960
all 2961
all 2962
all 2963
= 112 193
imp 2965 89
all 2966
hyp
spec 236 17 2968
= 239 112
imp 2970 89
all 2971
imp 2972 89
= 231 238
imp 2974 89
all 2975
imp 2976 89
= 239 5
imp 2978 89
all 2979
imp 2980 89
imp 2981 235
imp 2977 2982
imp 108 235
imp 319 2984
all 2985
spec 125 51 2968
spec 2986 238 2987
spec 2983 17 2988
spec 102 51 2968
mp 2977 2989 2990
mp 2973 2991 2968
mp 565 2969 2992
= 169 635
imp 2994 89
all 2995
imp 2996 89
* 5 795
s 2998
+ 2999 1
= 3000 280
imp 3001 89
all 3002
imp 3003 89
+ 285 2998
= 127 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
imp 273 3012
imp 2997 3013
all 3014
all 3015
s 373
* 3017 5
s 3018
= 634 3019
imp 3020 89
all 3021
imp 3022 89
* 1 3019
+ 3024 127
= 17 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3023 3030
imp 3031 89
imp 3032 89
imp 3016 3033
imp 3034 89
imp 3035 89
imp 254 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 2680 924
all 3045
all 3046
= 634 2685
imp 3048 89
all 3049
imp 3050 89
+ 2690 127
= 17 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3051 3057
imp 3058 89
imp 3059 89
imp 3047 3060
imp 3061 89
imp 3062 89
imp 254 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
= 1197 373
imp 3072 89
all 3073
imp 3074 89
imp 3075 191
= 737 591
imp 3077 89
all 3078
imp 3079 89
= 2012 994
imp 1247 2051
imp 3082 89
imp 3083 89
imp 3081 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3080 3098
imp 3099 89
imp 3076 3100
imp 3101 89
imp 3102 2246
imp 3103 89
imp 3104 89
imp 3071 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
= 231 274
imp 3114 89
all 3115
imp 3116 89
= 231 584
imp 3118 89
all 3119
imp 3120 89
= 169 1003
imp 3122 89
all 3123
imp 3124 89
imp 3125 924
all 3126
all 3127
s 861
* 3129 5
s 3130
= 634 3131
imp 3132 89
all 3133
imp 3134 89
* 1 3131
+ 3136 127
= 17 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3135 3142
imp 3143 89
imp 3144 89
imp 3128 3145
imp 3146 89
imp 3147 89
imp 254 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
+ 1003 1
= 3157 633
imp 3158 89
all 3159
imp 3160 89
imp 3161 191
= 634 762
imp 3163 89
all 3164
imp 3165 89
= 1678 1135
v n16
= 169 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 924
all 3173
all 3174
s 1248
* 3176 5
s 3177
= 1002 3178
imp 3179 89
all 3180
imp 3181 89
* 1 3178
+ 3183 274
= 17 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3182 3189
imp 3190 89
imp 3191 89
imp 3175 3192
imp 3193 89
imp 3194 89
imp 254 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 1721
imp 3204 89
imp 3205 89
imp 3167 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3166 3220
imp 3221 89
imp 3162 3222
imp 3223 89
= 274 59
imp 3225 89
imp 3224 3226
imp 3227 89
imp 3228 89
imp 3156 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
* 5 994
s 3238
+ 3239 1
= 3240 280
imp 3241 89
all 3242
imp 3243 89
+ 285 3238
= 127 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3244 3250
imp 3251 89
imp 273 3252
imp 865 3253
all 3254
all 3255
imp 3256 1457
imp 3257 89
imp 3258 89
imp 254 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
= 634 5
imp 3268 89
all 3269
imp 3270 89
imp 3267 3271
imp 3237 3272
imp 319 3273
imp 3121 3274
= 231 591
imp 3276 89
all 3277
imp 3278 89
+ 1143 1
= 3280 635
imp 3281 89
all 3282
imp 3283 89
imp 3284 191
= 1002 795
imp 3286 89
all 3287
imp 3288 89
= 2896 1256
v n17
= 169 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 924
all 3296
all 3297
s 1211
* 3299 5
s 3300
= 1002 3301
imp 3302 89
all 3303
imp 3304 89
* 1 3301
+ 3306 274
= 17 3307
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 3305 3312
imp 3313 89
imp 3314 89
imp 3298 3315
imp 3316 89
imp 3317 89
imp 254 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 2924
imp 3327 89
imp 3328 89
imp 3290 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3289 3343
imp 3344 89
imp 3285 3345
imp 3346 89
imp 3347 2804
imp 3348 89
imp 3349 89
imp 2886 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
* 5 1135
s 3359
+ 3360 1
= 3361 280
imp 3362 89
all 3363
imp 3364 89
+ 285 3359
= 127 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3365 3371
imp 3372 89
imp 273 3373
imp 2680 3374
all 3375
all 3376
imp 3377 2699
imp 3378 89
imp 3379 89
imp 254 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 186
imp 3358 3389
imp 565 3390
imp 3279 3391
all 3392
= 231 762
imp 3394 89
all 3395
imp 3396 89
+ 1611 1
= 3398 635
imp 3399 89
all 3400
imp 3401 89
imp 3402 191
= 1002 994
imp 3404 89
all 3405
imp 3406 89
= 2896 1219
v n18
= 169 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 924
all 3414
all 3415
s 3168
* 3417 5
s 3418
= 1002 3419
imp 3420 89
all 3421
imp 3422 89
* 1 3419
+ 3424 274
= 17 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3423 3430
imp 3431 89
imp 3432 89
imp 3416 3433
imp 3434 89
imp 3435 89
imp 254 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 2924
imp 3445 89
imp 3446 89
imp 3408 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3407 3461
imp 3462 89
imp 3403 3463
imp 3464 89
imp 3465 2804
imp 3466 89
imp 3467 89
imp 2886 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
* 5 1256
s 3477
+ 3478 1
= 3479 280
imp 3480 89
all 3481
imp 3482 89
+ 285 3477
= 127 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3483 3489
imp 3490 89
imp 273 3491
imp 2680 3492
all 3493
all 3494
imp 3495 2699
imp 3496 89
imp 3497 89
imp 254 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 186
imp 3476 3507
imp 565 3508
imp 3397 3509
all 3510
all 3511
spec 2963 127 2968
spec 3512 1 3513
spec 3393 17 3514
spec 3275 5 3515
mp 3117 3516 2968
= 239 6
imp 3518 89
all 3519
imp 3520 89
imp 3521 235
spec 342 51 2968
spec 3522 1 3523
subst 2981 112 193 2968 2968
mp 3521 3524 3525
mp 235 3517 3526
= 3157 112
imp 3528 89
all 3529
imp 3530 89
imp 3531 191
= 113 762
imp 3533 89
all 3534
imp 3535 89
= 1871 1135
imp 3203 1948
imp 3538 89
imp 3539 89
imp 3537 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3536 3554
imp 3555 89
imp 3532 3556
imp 3557 89
imp 3558 3226
imp 3559 89
imp 3560 89
imp 1537 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
subst 3569 112 193 2968 2968
mp 3113 3527 3570
imp 583 3253
all 3572
all 3573
s 2288
= 1002 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 274
= 17 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
imp 3588 89
imp 3574 3589
imp 3590 89
imp 3591 89
imp 254 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
subst 3600 112 193 2968 2968
mp 3044 3571 3601
mp 1831 2968 3602
intro 3603
gen 3604
mp 2967 2993 3605
intro 3606
dne 3607
intro 3608
intro 3609
intro 3610
intro 3611
gen 3612
gen 3613
gen 3614
gen 3615
intro 3616
imp 1069 3013
all 3618
all 3619
imp 3620 1088
imp 3621 89
imp 3622 89
imp 254 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 755 3253
all 3634
all 3635
imp 3636 849
imp 3637 89
imp 3638 89
imp 254 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
spec 907 112 2968
spec 3650 17 3651
= 3157 591
imp 3653 89
all 3654
imp 3655 89
imp 3656 191
+ 591 1
= 3658 762
imp 3659 89
all 3660
imp 3661 89
+ 994 112
= 3663 1135
= 634 1222
imp 3665 89
all 3666
imp 3667 89
+ 1227 127
= 17 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3668 3674
imp 3675 89
imp 3676 89
imp 1218 3677
imp 3678 89
imp 3679 89
imp 254 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 1718
imp 3689 89
imp 3690 89
imp 3203 3691
imp 3692 89
imp 3693 89
imp 3664 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3662 3708
imp 3709 89
imp 3657 3710
imp 3711 89
imp 3712 2193
imp 3713 89
imp 3714 89
imp 1920 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
= 3280 127
imp 3726 89
all 3727
imp 3728 89
imp 3729 191
= 128 795
imp 3731 89
all 3732
imp 3733 89
= 1567 1256
imp 3326 2170
imp 3736 89
imp 3737 89
imp 3735 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3734 3752
imp 3753 89
imp 3730 3754
imp 3755 89
imp 3756 2193
imp 3757 89
imp 3758 89
imp 2166 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
spec 2208 127 2968
spec 3770 112 3771
imp 1208 2725
= 3658 584
imp 3774 89
all 3775
imp 3776 89
imp 3777 191
imp 3778 89
imp 3773 3779
imp 3780 89
imp 3781 89
all 3782
= 25 762
imp 3784 89
all 3785
imp 3786 89
= 8 591
imp 3787 3788
+ 762 1
= 3790 17
imp 3791 89
all 3792
imp 3793 89
imp 3794 191
imp 3795 89
imp 3789 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
spec 2218 274 2968
spec 3801 127 3802
* 5 17
s 3804
+ 3805 1
= 3806 127
imp 3807 89
all 3808
imp 3809 89
= 1002 3805
imp 3811 89
all 3812
imp 3813 89
* 17 112
s 3815
= 2719 3816
imp 3817 89
all 3818
imp 3819 89
+ 3816 1
= 3821 5
imp 3822 89
all 3823
imp 3824 89
= 2719 5
imp 3826 89
all 3827
imp 3828 89
imp 3825 3829
imp 3820 3830
= 1197 17
imp 3832 89
all 3833
imp 3834 89
= 1197 5
imp 3836 89
all 3837
imp 3838 89
imp 108 3839
imp 3835 3840
all 3841
s 64
spec 125 633 2968
spec 3842 3843 3844
spec 3831 112 3845
= 633 3843
= 635 1
imp 3848 3829
spec 110 633 2968
spec 3849 3843 3850
= 635 193
= 3280 762
imp 3853 89
all 3854
imp 3855 89
imp 3856 191
= 3790 795
imp 3858 89
all 3859
imp 3860 89
+ 1135 112
= 3862 1256
= 634 3178
imp 3864 89
all 3865
imp 3866 89
+ 3183 127
= 17 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3867 3873
imp 3874 89
imp 3875 89
imp 3175 3876
imp 3877 89
imp 3878 89
imp 254 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 1718
imp 3888 89
imp 3889 89
imp 3326 3890
imp 3891 89
imp 3892 89
imp 3863 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3861 3907
imp 3908 89
imp 3857 3909
imp 3910 89
imp 3911 2804
imp 3912 89
imp 3913 89
imp 1638 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
= 169 2433
imp 3923 89
all 3924
imp 3925 89
imp 3926 924
all 3927
all 3928
s 2374
* 3930 5
s 3931
= 634 3932
imp 3933 89
all 3934
imp 3935 89
* 1 3932
+ 3937 127
= 17 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3936 3943
imp 3944 89
imp 3945 89
imp 3929 3946
imp 3947 89
imp 3948 89
imp 254 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
= 3280 2382
imp 3958 89
all 3959
imp 3960 89
imp 3961 191
+ 2382 1
= 3963 795
imp 3964 89
all 3965
imp 3966 89
+ 1135 51
+ 3968 112
= 3969 1256
+ 3168 51
= 169 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 924
all 3976
all 3977
s 2425
* 3979 5
s 3980
= 634 3981
imp 3982 89
all 3983
imp 3984 89
* 1 3981
+ 3986 127
= 17 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3985 3992
imp 3993 89
imp 3994 89
imp 3978 3995
imp 3996 89
imp 3997 89
imp 254 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 1718
imp 4007 89
imp 4008 89
imp 3326 4009
imp 4010 89
imp 4011 89
imp 3970 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 3967 4026
imp 4027 89
imp 3962 4028
imp 4029 89
= 584 59
imp 4031 89
imp 4030 4032
imp 4033 89
imp 4034 89
imp 3957 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
+ 1219 51
= 169 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 924
all 4049
all 4050
s 3968
* 4052 5
s 4053
= 634 4054
imp 4055 89
all 4056
imp 4057 89
* 1 4054
+ 4059 127
= 17 4060
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 4058 4065
imp 4066 89
imp 4067 89
imp 4051 4068
imp 4069 89
imp 4070 89
imp 254 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
= 3398 2422
imp 4080 89
all 4081
imp 4082 89
imp 4083 191
+ 2422 1
= 4085 994
imp 4086 89
all 4087
imp 4088 89
+ 2433 112
= 4090 1219
+ 3291 51
= 169 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 924
all 4097
all 4098
+ 1211 51
s 4100
* 4101 5
s 4102
= 634 4103
imp 4104 89
all 4105
imp 4106 89
* 1 4103
+ 4108 127
= 17 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4107 4114
imp 4115 89
imp 4116 89
imp 4099 4117
imp 4118 89
imp 4119 89
imp 254 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 1718
imp 4129 89
imp 4130 89
imp 3444 4131
imp 4132 89
imp 4133 89
imp 4091 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4089 4148
imp 4149 89
imp 4084 4150
imp 4151 89
= 591 59
imp 4153 89
imp 4152 4154
imp 4155 89
imp 4156 89
imp 4079 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
+ 584 5
= 4166 591
imp 3662 4167
= 3790 591
imp 4169 89
all 4170
imp 4171 89
imp 4172 1561
imp 4173 89
imp 4168 4174
imp 4175 89
= 3398 795
imp 4177 89
all 4178
imp 4179 89
imp 4180 191
+ 795 1
= 4182 994
imp 4183 89
all 4184
imp 4185 89
+ 1256 112
= 4187 1219
= 634 3301
imp 4189 89
all 4190
imp 4191 89
+ 3306 127
= 17 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4192 4198
imp 4199 89
imp 4200 89
imp 3298 4201
imp 4202 89
imp 4203 89
imp 254 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 1718
imp 4213 89
imp 4214 89
imp 3444 4215
imp 4216 89
imp 4217 89
imp 4188 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4186 4232
imp 4233 89
imp 4181 4234
imp 4235 89
imp 4236 2193
imp 4237 89
imp 4238 89
imp 2778 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 3225
imp 4176 4248
imp 4165 4249
+ 1576 1
= 4251 2374
imp 4252 89
all 4253
imp 4254 89
imp 4255 191
+ 2374 1
= 4257 1135
imp 4258 89
all 4259
imp 4260 89
+ 4044 112
= 4262 1248
v n19
= 169 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 924
all 4269
all 4270
s 3291
* 4272 5
s 4273
= 1002 4274
imp 4275 89
all 4276
imp 4277 89
* 1 4274
+ 4279 274
= 17 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
imp 4287 89
imp 4271 4288
imp 4289 89
imp 4290 89
imp 254 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
+ 3409 51
= 169 4300
imp 4301 89
all 4302
imp 4303 89
imp 4304 924
all 4305
all 4306
s 3971
* 4308 5
s 4309
= 634 4310
imp 4311 89
all 4312
imp 4313 89
* 1 4310
+ 4315 127
= 17 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4314 4321
imp 4322 89
imp 4323 89
imp 4307 4324
imp 4325 89
imp 4326 89
imp 254 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 1718
imp 4336 89
imp 4337 89
imp 4299 4338
imp 4339 89
imp 4340 89
imp 4263 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4261 4355
imp 4356 89
imp 4256 4357
imp 4358 89
= 762 59
imp 4360 89
imp 4359 4361
imp 4362 89
imp 4363 89
imp 2461 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
+ 591 5
= 4373 762
imp 3861 4374
= 4182 762
imp 4376 89
all 4377
imp 4378 89
imp 4379 1561
imp 4380 89
imp 4375 4381
imp 4382 89
= 4251 994
imp 4384 89
all 4385
imp 4386 89
imp 4387 191
+ 994 1
= 4389 1135
imp 4390 89
all 4391
imp 4392 89
+ 1219 112
= 4394 1248
= 634 3419
imp 4396 89
all 4397
imp 4398 89
+ 3424 127
= 17 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 4399 4405
imp 4406 89
imp 4407 89
imp 3416 4408
imp 4409 89
imp 4410 89
imp 254 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 1718
imp 4420 89
imp 4421 89
imp 4299 4422
imp 4423 89
imp 4424 89
imp 4395 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4393 4439
imp 4440 89
imp 4388 4441
imp 4442 89
imp 4443 2193
imp 4444 89
imp 4445 89
imp 1284 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 4031
imp 4383 4455
imp 4372 4456
all 4457
= 169 4100
imp 4459 89
all 4460
imp 4461 89
imp 4462 924
all 4463
all 4464
s 4044
* 4466 5
s 4467
= 634 4468
imp 4469 89
all 4470
imp 4471 89
* 1 4468
+ 4473 127
= 17 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4472 4479
imp 4480 89
imp 4481 89
imp 4465 4482
imp 4483 89
imp 4484 89
imp 254 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
+ 1257 1
= 4494 3968
imp 4495 89
all 4496
imp 4497 89
imp 4498 191
+ 3968 1
= 4500 1256
imp 4501 89
all 4502
imp 4503 89
+ 2425 112
= 4505 1211
v n20
= 169 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 924
all 4512
all 4513
s 3409
* 4515 5
s 4516
= 1002 4517
imp 4518 89
all 4519
imp 4520 89
* 1 4517
+ 4522 274
= 17 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4521 4528
imp 4529 89
imp 4530 89
imp 4514 4531
imp 4532 89
imp 4533 89
imp 254 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
+ 4264 51
= 169 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 924
all 4548
all 4549
s 4092
* 4551 5
s 4552
= 634 4553
imp 4554 89
all 4555
imp 4556 89
* 1 4553
+ 4558 127
= 17 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4557 4564
imp 4565 89
imp 4566 89
imp 4550 4567
imp 4568 89
imp 4569 89
imp 254 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 1718
imp 4579 89
imp 4580 89
imp 4542 4581
imp 4582 89
imp 4583 89
imp 4506 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4504 4598
imp 4599 89
imp 4499 4600
imp 4601 89
imp 4602 2246
imp 4603 89
imp 4604 89
imp 4493 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
+ 762 5
= 4614 795
imp 4186 4615
= 4389 795
imp 4617 89
all 4618
imp 4619 89
imp 4620 1561
imp 4621 89
imp 4616 4622
imp 4623 89
= 4494 1135
imp 4625 89
all 4626
imp 4627 89
imp 4628 191
+ 1135 1
= 4630 1256
imp 4631 89
all 4632
imp 4633 89
+ 1248 112
= 4635 1211
= 634 4274
imp 4637 89
all 4638
imp 4639 89
+ 4279 127
= 17 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4640 4646
imp 4647 89
imp 4648 89
imp 4271 4649
imp 4650 89
imp 4651 89
imp 254 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 1718
imp 4661 89
imp 4662 89
imp 4542 4663
imp 4664 89
imp 4665 89
imp 4636 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4634 4680
imp 4681 89
imp 4629 4682
imp 4683 89
imp 4684 2193
imp 4685 89
imp 4686 89
imp 3688 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 2192
imp 4624 4696
imp 4613 4697
all 4698
all 4699
+ 1220 1
= 4701 2411
imp 4702 89
all 4703
imp 4704 89
imp 4705 191
= 2417 1219
imp 4707 89
all 4708
imp 4709 89
= 2423 3168
v n21
= 169 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 924
all 4717
all 4718
s 4264
* 4720 5
s 4721
= 1002 4722
imp 4723 89
all 4724
imp 4725 89
* 1 4722
+ 4727 274
= 17 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4726 4733
imp 4734 89
imp 4735 89
imp 4719 4736
imp 4737 89
imp 4738 89
imp 254 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 2464
imp 4748 89
imp 4749 89
imp 4711 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4710 4764
imp 4765 89
imp 4706 4766
imp 4767 89
imp 4768 2246
imp 4769 89
imp 4770 89
imp 2410 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
= 128 1135
imp 4780 89
all 4781
imp 4782 89
= 135 994
imp 4783 4784
= 4630 127
imp 4786 89
all 4787
imp 4788 89
imp 4789 1561
imp 4790 89
imp 4785 4791
imp 4792 89
= 4701 584
imp 4794 89
all 4795
imp 4796 89
imp 4797 191
= 1204 1219
imp 4799 89
all 4800
imp 4801 89
= 1209 3168
imp 4747 2223
imp 4804 89
imp 4805 89
imp 4803 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4802 4820
imp 4821 89
imp 4798 4822
imp 4823 89
imp 4824 2193
imp 4825 89
imp 4826 89
imp 1194 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 2192
imp 4793 4836
imp 4779 4837
all 4838
all 4839
all 4840
spec 2520 584 2968
spec 4841 274 4842
spec 4700 127 4843
spec 4458 1 4844
spec 4250 5 4845
= 3398 112
imp 4847 89
all 4848
imp 4849 89
imp 4850 191
= 113 994
imp 4852 89
all 4853
imp 4854 89
= 1871 1219
imp 3444 1948
imp 4857 89
imp 4858 89
imp 4856 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4855 4873
imp 4874 89
imp 4851 4875
imp 4876 89
imp 4877 4154
imp 4878 89
imp 4879 89
imp 1537 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
+ 274 51
= 861 1
+ 51 274
= 1 2411
+ 1 584
= 1204 4893
spec 15 274 2968
spec 4894 51 4895
refl 4889
law 4897
subst 4892 4889 4891 4896 4898
= 2411 1
+ 274 0
s 4901
+ 584 0
s 4903
= 4904 193
add0 274
law 4906
refl 4902
law 4908
subst 4905 4901 274 4907 4909
addS 274 0
law 4911
subst 4900 4902 635 4910 4912
subst 4892 4889 635 4913 4898
subst 4890 4889 4891 4896 4914
subst 4890 4891 4889 4899 4915
subst 4888 635 4889 4916 2968
mp 4043 4846 4917
mp 3781 4918 2968
mp 3922 4919 2968
refl 633
law 4921
subst 3852 127 64 4920 4922
mp 3847 3851 4923
mp 3814 3846 4924
* 591 112
+ 4926 1
= 4927 127
imp 4928 89
all 4929
imp 4930 89
= 3806 4926
imp 4932 89
all 4933
imp 4934 89
* 762 127
= 3821 4936
imp 4937 89
all 4938
imp 4939 89
+ 4936 1
= 4941 5
imp 4942 89
all 4943
imp 4944 89
imp 4945 3825
imp 4940 4946
* 112 127
s 4948
+ 4949 1
= 4950 17
imp 4951 89
all 4952
imp 4953 89
= 4950 5
imp 4955 89
all 4956
imp 4957 89
imp 108 4958
imp 4954 4959
all 4960
* 584 17
spec 125 3843 2968
spec 4961 4962 4963
spec 4947 112 4964
s 2711
+ 4966 1
= 4967 4926
imp 4968 89
all 4969
imp 4970 89
= 3806 4966
imp 4972 89
all 4973
imp 4974 89
* 17 127
s 4976
= 3821 4977
imp 4978 89
all 4979
imp 4980 89
+ 4977 1
= 4982 5
imp 4983 89
all 4984
imp 4985 89
imp 4986 3825
imp 4981 4987
* 1 17
s 4989
spec 4961 4990 4963
spec 4988 4962 4991
+ 3804 1
= 4993 2711
imp 4994 89
all 4995
imp 4996 89
+ 3815 1
= 4998 5
imp 4999 89
all 5000
imp 5001 89
= 3821 6
imp 5003 89
all 5004
imp 5005 89
imp 5002 5006
spec 175 64 2968
spec 5007 4989 5008
= 25 17
imp 5010 89
all 5011
imp 5012 89
= 4998 69
imp 5014 89
all 5015
imp 5016 89
imp 121 5017
imp 5013 5018
= 113 112
imp 5020 89
all 5021
imp 5022 89
+ 421 1
= 5024 148
imp 5025 89
all 5026
imp 5027 89
imp 108 5028
imp 5023 5029
all 5030
spec 157 1 2968
spec 156 1 5032
spec 5031 5 5033
spec 5019 17 5034
spec 92 1 2968
mp 92 5035 5036
imp 998 3374
all 5038
all 5039
imp 5040 1019
imp 5041 89
imp 5042 89
imp 254 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 4236 2246
imp 5052 89
imp 5053 89
imp 2778 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 1139 3492
all 5063
all 5064
= 737 1145
imp 5066 89
all 5067
imp 5068 89
+ 1150 112
= 17 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5069 5075
imp 5076 89
imp 5077 89
imp 5065 5078
imp 5079 89
imp 5080 89
imp 254 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 121
imp 5062 5090
imp 4443 2804
imp 5092 89
imp 5093 89
imp 1284 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
* 5 1219
s 5103
+ 5104 1
= 5105 280
imp 5106 89
all 5107
imp 5108 89
+ 285 5103
= 127 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5109 5115
imp 5116 89
imp 273 5117
imp 1607 5118
all 5119
all 5120
= 737 1613
imp 5122 89
all 5123
imp 5124 89
+ 1618 112
= 17 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5125 5131
imp 5132 89
imp 5133 89
imp 5121 5134
imp 5135 89
imp 5136 89
imp 254 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 108
imp 5102 5146
all 5147
= 4494 274
imp 5149 89
all 5150
imp 5151 89
imp 5152 191
= 2355 1256
imp 5154 89
all 5155
imp 5156 89
= 2729 1211
imp 4542 2781
imp 5159 89
imp 5160 89
imp 5158 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5157 5175
imp 5176 89
imp 5153 5177
imp 5178 89
imp 5179 2804
imp 5180 89
imp 5181 89
imp 1065 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
* 5 1248
s 5191
+ 5192 1
= 5193 280
imp 5194 89
all 5195
imp 5196 89
+ 285 5191
= 127 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5197 5203
imp 5204 89
imp 273 5205
imp 1472 5206
all 5207
all 5208
imp 5209 1491
imp 5210 89
imp 5211 89
imp 254 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 108
imp 5190 5221
all 5222
all 5223
spec 2820 584 2968
spec 5224 274 5225
spec 5148 5 5226
spec 5091 17 5227
mp 3922 5228 2968
mp 5051 5229 2968
mp 447 5037 5230
mp 4997 5009 5231
mp 4975 4992 5232
= 7 591
imp 5234 89
all 5235
imp 5236 89
* 762 5
= 4982 5238
imp 5239 89
all 5240
imp 5241 89
imp 707 5242
imp 432 5243
imp 1069 5244
= 737 795
imp 5246 89
all 5247
imp 5248 89
s 421
+ 5250 1
* 795 5
= 5251 5252
imp 5253 89
all 5254
imp 5255 89
imp 108 5256
imp 319 5257
imp 5249 5258
all 5259
spec 2833 1 2968
spec 2832 584 5261
spec 5260 17 5262
spec 5245 17 5263
imp 1208 89
= 7 762
imp 5266 89
all 5267
imp 5268 89
= 1 5
mp 3778 2968 2968
intro 5271
intro 5272
mp 3780 2968 5273
intro 5274
dne 5275
= 3658 5
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 3788 89
all 5282
imp 5283 89
imp 5281 5284
spec 206 274 2968
spec 5285 584 5286
mp 5265 5287 2968
mp 3777 5276 5288
refl 1
law 5290
subst 5270 1 0 5289 5291
subst 5269 0 1 5292 2968
mp 5237 2968 5293
intro 5294
+ 0 5
s 5296
+ 5297 1
= 5298 591
imp 5299 89
all 5300
imp 5301 89
= 7 5297
imp 5303 89
all 5304
imp 5305 89
+ 0 17
s 5307
= 169 5308
imp 5309 89
all 5310
imp 5311 89
+ 5308 1
= 5313 5
imp 5314 89
all 5315
imp 5316 89
imp 5317 186
imp 5312 5318
= 737 5
imp 5320 89
all 5321
imp 5322 89
imp 108 5323
imp 1831 5324
all 5325
s 2
spec 125 193 2968
spec 5326 5327 5328
spec 5319 584 5329
= 193 5327
= 6 1
imp 5332 186
spec 110 193 2968
spec 5333 5327 5334
= 1 5297
= 5297 1
+ 1 51
spec 15 1 2968
spec 14 51 5339
+ 5 51
= 1 5341
= 5341 1
+ 1 0
s 5344
+ 5 0
s 5346
= 5347 193
add0 1
law 5349
refl 5345
law 5351
subst 5348 5344 1 5350 5352
addS 1 0
law 5354
subst 5343 5345 193 5353 5355
refl 5338
law 5357
subst 5342 5338 193 5356 5358
= 5297 193
spec 3 1 2968
refl 5327
law 5362
subst 5360 2 1 5361 5363
subst 5337 193 5338 5359 5364
subst 5337 5338 231 5340 5365
subst 5336 5327 231 5366 5363
subst 5332 5338 231 5340 5359
subst 5332 231 5327 5367 5368
mp 5331 5335 5369
mp 5306 5330 5370
+ 4166 1
= 5372 591
imp 5373 89
all 5374
imp 5375 89
= 5298 4166
imp 5377 89
all 5378
imp 5379 89
+ 591 17
= 5313 5381
imp 5382 89
all 5383
imp 5384 89
+ 5381 1
= 5386 5
imp 5387 89
all 5388
imp 5389 89
imp 5390 5317
imp 5385 5391
s 1333
+ 5393 1
= 5394 17
imp 5395 89
all 5396
imp 5397 89
= 5394 5
imp 5399 89
all 5400
imp 5401 89
imp 108 5402
imp 5398 5403
all 5404
spec 125 5327 2968
spec 5405 2355 5406
spec 5392 584 5407
= 5313 4373
imp 5409 89
all 5410
imp 5411 89
imp 108 5412
imp 3279 5413
= 5313 4614
imp 5415 89
all 5416
imp 5417 89
imp 108 5418
imp 3397 5419
all 5420
= 5313 135
imp 5422 89
all 5423
imp 5424 89
imp 108 5425
imp 565 5426
all 5427
all 5428
spec 2845 0 2968
spec 5429 274 5430
spec 5421 1 5431
spec 5414 1 5432
mp 3121 5433 2968
mp 92 5434 5036
mp 5380 5408 5435
= 4166 1
imp 5437 5390
spec 110 2355 2968
spec 5438 584 5439
mp 3773 2968 2968
intro 5441
intro 5442
mp 3780 2968 5443
intro 5444
dne 5445
mp 1208 5446 2968
mp 2725 5440 5447
mp 5376 5436 5448
mp 5302 5371 5449
mp 5237 2968 5450
intro 5451
mp 5265 5295 5452
intro 5453
dne 5454
mp 5237 5264 5455
imp 5089 235
imp 755 5118
all 5458
all 5459
imp 5460 849
imp 5461 89
imp 5462 89
imp 254 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 235
all 5472
spec 2850 584 2968
mp 3279 5474 2968
spec 5473 274 5475
spec 5457 17 5476
mp 5051 5477 2968
mp 565 5456 5478
spec 92 17 2968
mp 5023 5479 5480
mp 4971 5233 5481
mp 4935 4965 5482
= 4962 112
= 4926 1
imp 5485 4945
spec 110 4962 2968
spec 5486 112 5487
= 1 127
= 127 1
* 17 584
= 1 4926
* 591 1
* 1 591
= 5493 5494
spec 66 584 2968
spec 5495 17 5496
refl 4962
law 5498
subst 5492 4962 5491 5497 5499
= 169 1611
imp 5501 89
all 5502
imp 5503 89
imp 5504 3374
all 5505
all 5506
s 1003
* 5508 5
s 5509
= 2719 5510
imp 5511 89
all 5512
imp 5513 89
* 1 5510
+ 5515 584
= 17 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5514 5521
imp 5522 89
imp 5523 89
imp 5507 5524
imp 5525 89
imp 5526 89
imp 254 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
= 2719 1145
imp 5536 89
all 5537
imp 5538 89
+ 1150 584
= 17 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5539 5545
imp 5546 89
imp 5547 89
imp 5065 5548
imp 5549 89
imp 5550 89
imp 254 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 2017 3492
all 5560
all 5561
= 737 2023
imp 5563 89
all 5564
imp 5565 89
+ 2028 112
= 17 5567
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 5566 5572
imp 5573 89
imp 5574 89
imp 5562 5575
imp 5576 89
imp 5577 89
imp 254 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
* 112 591
= 1 5587
imp 5586 5588
imp 5559 5589
imp 5121 1627
imp 5591 89
imp 5592 89
imp 254 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 1683 5118
all 5602
all 5603
= 737 1689
imp 5605 89
all 5606
imp 5607 89
+ 1694 112
= 17 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5608 5614
imp 5615 89
imp 5616 89
imp 5604 5617
imp 5618 89
imp 5619 89
imp 254 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
= 1 2618
imp 5628 5629
imp 5601 5630
all 5631
imp 5209 1526
imp 5633 89
imp 5634 89
imp 254 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 2680 5206
all 5644
all 5645
imp 5646 2699
imp 5647 89
imp 5648 89
imp 254 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
= 1 2998
imp 5657 5658
imp 5643 5659
all 5660
all 5661
spec 2717 584 2968
spec 5662 274 5663
spec 5632 17 5664
spec 5590 112 5665
mp 5051 5666 2968
mp 5535 5667 2968
subst 5490 5491 4962 5500 5668
refl 112
law 5670
subst 5489 112 4962 5669 5671
mp 5484 5488 5672
mp 4931 5483 5673
mp 3810 4925 5674
mp 1560 2968 5675
intro 5676
gen 5677
mp 3783 3803 5678
intro 5679
dne 5680
mp 1865 2968 5681
intro 5682
gen 5683
mp 3725 3772 5684
intro 5685
dne 5686
mp 1831 2968 5687
intro 5688
gen 5689
mp 3633 3652 5690
intro 5691
dne 5692
intro 5693
intro 5694
intro 5695
intro 5696
gen 5697
gen 5698
gen 5699
gen 5700
mp 2964 3617 5701
intro 5702
imp 2617 235
all 5704
imp 2848 5705
all 5706
imp 2599 235
all 5708
ind 2848
imp 258 845
all 5711
all 5712
imp 5713 1430
imp 5714 89
imp 5715 89
imp 254 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 1442
spec 2601 5 2968
spec 5725 1 5726
mp 2599 5727 2968
subst 5270 1 51 5728 5291
spec 92 51 2968
subst 235 51 1 5729 5730
intro 5731
gen 5732
mp 5709 5710 5733
* 1 127
= 5 5735
imp 5736 89
imp 3631 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 2710 5742
imp 865 3013
all 5744
all 5745
imp 5746 1457
imp 5747 89
imp 5748 89
imp 254 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 1472 3253
all 5758
all 5759
imp 5760 1491
imp 5761 89
imp 5762 89
imp 254 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
* 1 274
= 5 5772
imp 5773 89
imp 5771 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5757 5779
all 5780
spec 2658 17 2968
spec 5781 5 5782
spec 5743 1 5783
mp 2617 5784 2968
= 1 17
mp 2649 2968 2968
intro 5787
intro 5788
mp 2651 2968 5789
intro 5790
dne 5791
refl 5
law 5793
subst 5786 5 2648 5792 5794
spec 326 1 2968
spec 325 112 5796
imp 3631 235
spec 5798 1 2968
mp 2647 2968 2968
intro 5800
intro 5801
mp 2651 2968 5802
intro 5803
dne 5804
mp 2647 5799 5805
mp 235 5797 5806
mp 432 5807 2968
subst 235 2648 5 5795 5808
mp 319 2968 5809
intro 5810
gen 5811
mp 2654 5785 5812
intro 5813
dne 5814
intro 5815
gen 5816
intro 5817
gen 5818
mp 5707 5734 5819
intro 5820
gen 5821
mp 2851 5703 5822
intro 5823
+ 633 17
+ 5825 1
= 5826 135
imp 5827 89
all 5828
imp 5829 89
= 2836 5825
imp 5831 89
all 5832
imp 5833 89
s 1133
+ 5835 1
+ 635 112
= 5836 5837
imp 5838 89
all 5839
imp 5840 89
+ 5837 1
= 5842 5
imp 5843 89
all 5844
imp 5845 89
= 5836 5
imp 5847 89
all 5848
imp 5849 89
imp 5846 5850
imp 5841 5851
+ 584 127
s 5853
+ 5854 1
= 5855 17
imp 5856 89
all 5857
imp 5858 89
= 5855 5
imp 5860 89
all 5861
imp 5862 89
imp 108 5863
imp 5859 5864
all 5865
+ 373 5
s 135
spec 125 5868 2968
spec 5866 5867 5869
spec 5852 25 5870
= 5868 5867
= 2835 1
imp 5873 5850
spec 110 5868 2968
spec 5874 5867 5875
= 1 5825
s 128
= 634 5878
spec 11 112 2968
spec 5879 5 5880
refl 5867
law 5882
subst 5877 5867 5868 5881 5883
mp 5872 5876 5884
mp 5834 5871 5885
+ 127 5
= 5842 5887
imp 5888 89
all 5889
imp 5890 89
imp 121 5891
imp 1560 5892
+ 861 17
+ 5894 1
= 5895 547
imp 5896 89
all 5897
imp 5898 89
imp 108 5899
imp 2723 5900
all 5901
= 1197 112
imp 5903 89
all 5904
imp 5905 89
+ 1038 17
+ 5907 1
= 5908 135
imp 5909 89
all 5910
imp 5911 89
imp 108 5912
imp 5906 5913
all 5914
all 5915
spec 144 373 2968
spec 5916 17 5917
spec 5902 5 5918
spec 5893 1 5919
mp 1865 5920 2968
mp 108 5921 2968
mp 5830 5886 5922
intro 5923
intro 5924
gen 5925
gen 5926
gen 5927
gen 5928
mp 2846 5824 5929
intro 5930
* 633 17
+ 5932 1
= 5933 148
imp 5934 89
all 5935
imp 5936 89
= 2823 5932
imp 5938 89
all 5939
imp 5940 89
* 274 112
s 5942
+ 5943 1
* 635 112
= 5944 5945
imp 5946 89
all 5947
imp 5948 89
+ 5945 1
= 5950 5
imp 5951 89
all 5952
imp 5953 89
= 5944 5
imp 5955 89
all 5956
imp 5957 89
imp 5954 5958
imp 5949 5959
* 584 127
s 5961
+ 5962 1
= 5963 17
imp 5964 89
all 5965
imp 5966 89
= 5963 5
imp 5968 89
all 5969
imp 5970 89
imp 108 5971
imp 5967 5972
all 5973
s 148
spec 125 5975 2968
spec 5974 2288 5976
spec 5960 70 5977
+ 146 51
+ 5979 1
= 5980 5932
imp 5981 89
all 5982
imp 5983 89
= 2823 5979
imp 5985 89
all 5986
imp 5987 89
+ 5942 51
= 5944 5989
imp 5990 89
all 5991
imp 5992 89
+ 5989 1
= 5994 5
imp 5995 89
all 5996
imp 5997 89
imp 5998 5958
imp 5993 5999
+ 148 51
spec 5974 6001 5976
spec 6000 2288 6002
= 5975 6001
= 2822 1
imp 6005 5958
spec 110 5975 2968
spec 6006 6001 6007
+ 51 2711
= 1 5979
= 5979 1
+ 2711 51
+ 4976 1
+ 1 4976
= 6013 6014
spec 15 2711 2968
spec 6015 51 6016
= 5979 5338
* 127 1
= 6019 5735
spec 66 112 2968
spec 6020 5 6021
refl 6001
law 6023
subst 6018 148 2711 6022 6024
subst 6011 6012 6009 6017 6025
subst 6010 6001 6009 6026 6024
+ 4976 51
= 1 6028
= 6028 1
+ 2711 0
s 6031
+ 4976 0
s 6033
= 6034 193
add0 2711
law 6036
refl 6032
law 6038
subst 6035 6031 2711 6037 6039
addS 2711 0
law 6041
subst 6030 6032 4966 6040 6042
refl 6012
law 6044
subst 6029 6012 4966 6043 6045
= 2822 193
refl 5975
law 6048
subst 6047 148 2711 6022 6049
subst 6005 4966 6012 6046 6050
subst 6005 6012 6009 6017 6051
subst 6005 6009 6001 6027 6052
mp 6004 6008 6053
mp 5988 6003 6054
+ 146 17
+ 6056 1
= 6057 5932
imp 6058 89
all 6059
imp 6060 89
= 5980 6056
imp 6062 89
all 6063
imp 6064 89
+ 5942 112
= 5994 6066
imp 6067 89
all 6068
imp 6069 89
+ 6066 1
= 6071 5
imp 6072 89
all 6073
imp 6074 89
imp 6075 5998
imp 6070 6076
+ 5961 51
+ 6078 1
= 6079 17
imp 6080 89
all 6081
imp 6082 89
= 6079 5
imp 6084 89
all 6085
imp 6086 89
imp 108 6087
imp 6083 6088
all 6089
+ 148 5
spec 125 6001 2968
spec 6090 6091 6092
spec 6077 2288 6093
= 147 146
imp 6095 89
all 6096
imp 6097 89
+ 5942 1
= 6099 5942
imp 6100 89
all 6101
imp 6102 89
+ 5942 5
= 5994 6104
imp 6105 89
all 6106
imp 6107 89
imp 235 6108
imp 6103 6109
+ 5961 1
= 6111 5961
imp 6112 89
all 6113
imp 6114 89
+ 5961 17
+ 6116 1
+ 5961 5
= 6117 6118
imp 6119 89
all 6120
imp 6121 89
imp 108 6122
imp 6115 6123
all 6124
* 591 274
+ 6126 1
= 6127 112
imp 6128 89
all 6129
imp 6130 89
+ 6126 17
+ 6132 1
= 6133 135
imp 6134 89
all 6135
imp 6136 89
imp 108 6137
imp 6131 6138
all 6139
all 6140
spec 144 148 2968
spec 6141 148 6142
spec 6125 51 6143
spec 6110 5 6144
spec 92 148 2968
mp 6098 6145 6146
mp 319 6147 2968
mp 6065 6094 6148
= 6091 2288
= 6056 1
imp 6151 6075
spec 110 6091 2968
spec 6152 2288 6153
+ 5 2711
= 1 5932
= 5932 1
+ 51 112
* 6158 5
+ 51 127
* 6160 17
= 6161 1
+ 240 148
* 51 17
+ 6164 146
= 6165 1
+ 5 148
+ 17 146
= 6168 25
refl 6167
law 6170
subst 6169 148 2711 6022 6171
+ 1 146
= 6165 6173
spec 56 5 2968
refl 6163
law 6176
subst 6174 240 5 6175 6177
subst 6166 6167 6155 6172 6178
* 6160 1
+ 55 6019
= 6180 6181
+ 51 5
* 6183 1
+ 55 59
= 6184 6185
all 6186
spec 80 51 2968
spec 6187 112 6188
spec 6182 5 6189
subst 6162 6163 6155 6179 6190
= 5932 4989
= 633 1
+ 112 51
+ 1 127
= 128 6195
spec 15 112 2968
spec 6196 51 6197
+ 127 51
= 1 6199
= 6199 1
+ 112 0
s 6202
+ 127 0
s 6204
= 6205 193
add0 112
law 6207
refl 6203
law 6209
subst 6206 6202 112 6208 6210
addS 112 0
law 6212
subst 6201 6203 373 6211 6213
refl 6194
law 6215
subst 6200 6194 373 6214 6216
subst 6193 6194 6158 6198 6217
refl 2288
law 6219
subst 6192 373 6158 6218 6220
subst 6157 6159 6155 6191 6221
subst 6156 2288 6155 6222 6220
+ 2711 5
spec 6015 5 6016
= 6056 42
refl 6091
law 6227
subst 6226 148 2711 6022 6228
subst 6151 6224 6155 6225 6229
subst 6151 6155 2288 6223 6230
mp 6150 6154 6231
mp 6061 6149 6232
mp 5984 6055 6233
mp 5941 5978 6234
* 127 5
= 5950 6236
imp 6237 89
all 6238
imp 6239 89
imp 121 6240
imp 1560 6241
* 861 17
+ 6243 1
* 274 5
= 6244 6245
imp 6246 89
all 6247
imp 6248 89
imp 108 6249
imp 2723 6250
all 6251
* 1038 17
+ 6253 1
= 6254 148
imp 6255 89
all 6256
imp 6257 89
imp 108 6258
imp 5906 6259
all 6260
all 6261
spec 157 373 2968
spec 6262 17 6263
spec 6252 5 6264
spec 6242 1 6265
mp 1865 6266 2968
mp 108 6267 2968
mp 5937 6235 6268
intro 6269
intro 6270
intro 6271
gen 6272
gen 6273
gen 6274
gen 6275
mp 2834 5931 6276
intro 6277
imp 2710 108
imp 2956 6279
all 6280
all 6281
imp 2819 6282
all 6283
= 1002 0
imp 6285 89
all 6286
imp 6287 89
imp 6288 191
= 2 274
imp 6290 89
all 6291
imp 6292 89
= 1333 762
imp 1603 2534
imp 6295 89
imp 6296 89
imp 6294 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6293 6311
imp 6312 89
imp 6289 6313
imp 6314 89
imp 6315 2804
imp 6316 89
imp 6317 89
imp 1382 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 5724 108
imp 6326 6327
all 6328
all 6329
ind 2819
= 17 1
imp 6332 121
spec 110 5 2968
spec 6333 1 6334
imp 258 2633
all 6336
all 6337
imp 6338 1430
imp 6339 89
imp 6340 89
imp 254 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 1442
spec 2601 17 2968
spec 6350 1 6351
mp 5724 6352 2968
subst 5270 1 51 6353 5291
= 2719 0
imp 6355 89
all 6356
imp 6357 89
imp 6358 191
= 2 584
imp 6360 89
all 6361
imp 6362 89
= 1333 795
imp 2754 2534
imp 6365 89
imp 6366 89
imp 6364 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6363 6381
imp 6382 89
imp 6359 6383
imp 6384 89
imp 6385 2193
imp 6386 89
imp 6387 89
imp 1382 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 1442
spec 2568 17 2968
spec 6397 5 6398
mp 6326 6399 2968
subst 6332 51 1 6354 6400
mp 104 6335 6401
intro 6402
intro 6403
gen 6404
gen 6405
mp 6330 6331 6406
= 4993 127
imp 6408 89
all 6409
imp 6410 89
= 2355 3804
imp 6412 89
all 6413
imp 6414 89
= 1204 3815
imp 6416 89
all 6417
imp 6418 89
= 1204 5
imp 6420 89
all 6421
imp 6422 89
imp 5002 6423
imp 6419 6424
= 3658 17
imp 6426 89
all 6427
imp 6428 89
imp 108 5280
imp 6429 6430
all 6431
spec 125 127 2968
spec 6432 64 6433
spec 6425 112 6434
= 127 64
= 274 1
imp 6437 6423
spec 110 127 2968
spec 6438 64 6439
mp 6436 6440 4920
mp 6415 6435 6441
= 4993 4926
imp 6443 89
all 6444
imp 6445 89
= 4998 4936
imp 6447 89
all 6448
imp 6449 89
imp 4945 5002
imp 6450 6451
+ 4948 1
= 6453 17
imp 6454 89
all 6455
imp 6456 89
= 6453 5
imp 6458 89
all 6459
imp 6460 89
imp 108 6461
imp 6457 6462
all 6463
spec 125 64 2968
spec 6464 4962 6465
spec 6452 112 6466
= 4998 5238
imp 6468 89
all 6469
imp 6470 89
imp 121 6471
imp 3787 6472
= 113 795
imp 6474 89
all 6475
imp 6476 89
= 5024 5252
imp 6478 89
all 6479
imp 6480 89
imp 108 6481
imp 6477 6482
all 6483
spec 156 584 5032
spec 6484 5 6485
spec 6473 17 6486
imp 3662 1205
imp 4172 191
imp 6489 89
imp 6488 6490
imp 6491 89
= 8 762
imp 6493 89
all 6494
imp 6495 89
imp 6492 6496
= 25 795
imp 6498 89
all 6499
imp 6500 89
imp 6501 6493
= 4182 17
imp 6503 89
all 6504
imp 6505 89
imp 6506 191
imp 6507 89
imp 6502 6508
imp 6509 89
= 8 795
imp 6511 89
all 6512
imp 6513 89
imp 6510 6514
all 6515
spec 2605 584 2968
spec 6516 274 6517
spec 6497 1 6518
mp 3781 6519 2968
mp 5284 6487 6520
spec 5148 5 2968
spec 5091 17 6522
mp 3922 6523 2968
mp 5051 6524 2968
mp 447 6521 6525
mp 6446 6467 6526
mp 4931 6527 5673
mp 6411 6442 6528
mp 2359 2968 6529
intro 6530
gen 6531
mp 3783 3803 6532
intro 6533
dne 6534
mp 132 2968 6535
intro 6536
gen 6537
mp 3725 3772 6538
intro 6539
dne 6540
mp 117 2968 6541
intro 6542
gen 6543
mp 3633 3652 6544
intro 6545
dne 6546
intro 6547
intro 6548
gen 6549
gen 6550
intro 6551
gen 6552
mp 6284 6407 6553
gen 6554
mp 2821 6278 6555
intro 6556
* 127 584
s 6558
+ 6559 1
= 6560 2685
imp 6561 89
all 6562
imp 6563 89
+ 2690 6558
= 17 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 6564 6570
imp 6571 89
imp 6572 89
imp 2683 6573
imp 6574 89
imp 6575 89
imp 254 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 3125 3013
all 6585
all 6586
imp 6587 3145
imp 6588 89
imp 6589 89
imp 254 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
= 737 3131
imp 6599 89
all 6600
imp 6601 89
+ 3136 112
= 17 6603
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 6602 6608
imp 6609 89
imp 6610 89
imp 6587 6611
imp 6612 89
imp 6613 89
imp 254 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 104
imp 6598 6623
imp 2855 3253
all 6625
all 6626
imp 6627 2875
imp 6628 89
imp 6629 89
imp 254 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
= 737 2861
imp 6639 89
all 6640
imp 6641 89
+ 2866 112
= 17 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6642 6648
imp 6649 89
imp 6650 89
imp 6627 6651
imp 6652 89
imp 6653 89
imp 254 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 104
imp 6638 6663
all 6664
imp 1472 3374
all 6666
all 6667
imp 6668 1526
imp 6669 89
imp 6670 89
imp 254 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6668 1491
imp 6680 89
imp 6681 89
imp 254 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 104
imp 6679 6691
all 6692
all 6693
spec 2675 112 2968
spec 6694 168 6695
spec 6665 1 6696
spec 6624 2711 6697
mp 2710 6698 2968
s 5587
+ 6700 1
= 6701 3131
imp 6702 89
all 6703
imp 6704 89
+ 3136 5587
= 17 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 6705 6711
imp 6712 89
imp 6713 89
imp 6587 6714
imp 6715 89
imp 6716 89
imp 254 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 3631 6725
* 112 762
s 6727
+ 6728 1
= 6729 874
imp 6730 89
all 6731
imp 6732 89
+ 879 6727
= 17 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6733 6739
imp 6740 89
imp 6741 89
imp 3256 6742
imp 6743 89
imp 6744 89
imp 254 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 3647 6753
all 6754
spec 902 112 2968
spec 6755 17 6756
spec 6726 5 6757
mp 2670 6758 2968
mp 6584 6699 6759
intro 6760
intro 6761
gen 6762
gen 6763
gen 6764
gen 6765
mp 2718 6557 6766
intro 6767
imp 2683 3060
imp 6769 89
imp 6770 89
imp 254 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 2710 104
imp 6779 6780
all 6781
all 6782
imp 2674 6783
all 6784
imp 5713 1371
imp 6786 89
imp 6787 89
imp 254 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 5724 104
imp 6796 6797
all 6798
all 6799
ind 2674
spec 6350 5 6351
mp 6796 6802 2968
subst 6332 51 1 6354 6803
intro 6804
intro 6805
gen 6806
gen 6807
mp 6800 6801 6808
= 17 5735
imp 6810 89
imp 3631 6811
imp 6812 89
imp 6813 89
all 6814
imp 1034 3253
all 6816
all 6817
= 737 1040
imp 6819 89
all 6820
imp 6821 89
+ 1045 112
= 17 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6822 6828
imp 6829 89
imp 6830 89
imp 6818 6831
imp 6832 89
imp 6833 89
imp 254 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 5774
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6622 6847
* 1 584
= 5 6849
imp 6850 89
imp 6690 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 3267 6856
all 6857
spec 2658 112 2968
spec 6858 17 6859
spec 6848 5 6860
mp 6779 6861 2968
= 17 5772
imp 6863 89
imp 6842 6864
imp 6865 89
imp 6866 89
all 6867
= 737 1005
imp 6869 89
all 6870
imp 6871 89
+ 1010 112
= 17 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6872 6878
imp 6879 89
imp 6880 89
imp 5040 6881
imp 6882 89
imp 6883 89
imp 254 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 6851
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6662 6897
imp 865 3374
all 6899
all 6900
imp 6901 1457
imp 6902 89
imp 6903 89
imp 254 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 1472 3492
all 6913
all 6914
imp 6915 1491
imp 6916 89
imp 6917 89
imp 254 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
= 5 5494
imp 6927 89
imp 6926 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6912 6933
all 6934
spec 2658 127 2968
spec 6935 112 6936
spec 6898 5 6937
mp 6598 6938 2968
= 112 17
= 5491 1
= 1 112
mp 6863 2968 2968
intro 6943
intro 6944
mp 6865 2968 6945
intro 6946
dne 6947
refl 17
law 6949
subst 6942 17 5772 6948 6950
= 5491 6849
imp 6818 1054
imp 6953 89
imp 6954 89
imp 254 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6892 6332
imp 5051 6964
imp 5065 1909
imp 6966 89
imp 6967 89
imp 254 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 5089 104
imp 6976 6977
all 6978
spec 6979 5 2968
spec 6965 1 6980
= 112 275
imp 6982 89
imp 6963 6983
mp 6963 2968 2968
intro 6985
intro 6986
mp 6984 2968 6987
intro 6988
dne 6989
mp 6963 6981 6990
mp 6842 2968 2968
intro 6992
intro 6993
mp 6865 2968 6994
intro 6995
dne 6996
mp 6842 6991 6997
refl 275
law 6999
subst 6952 5 1 6998 7000
subst 6941 5772 17 6951 7001
mp 6982 2968 2968
intro 7003
intro 7004
mp 6984 2968 7005
intro 7006
dne 7007
subst 5490 275 17 7002 7008
mp 6940 2968 7009
intro 7010
gen 7011
mp 6868 6939 7012
intro 7013
dne 7014
mp 37 2968 7015
intro 7016
gen 7017
mp 6815 6862 7018
intro 7019
dne 7020
intro 7021
intro 7022
gen 7023
gen 7024
intro 7025
gen 7026
mp 6785 6809 7027
gen 7028
mp 2676 6768 7029
intro 7030
imp 6815 89
= 112 5772
imp 7033 89
imp 6842 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
* 635 17
s 7040
= 7 7041
imp 7042 89
all 7043
imp 7044 89
* 1 7041
+ 7046 5
= 112 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7045 7052
imp 7053 89
imp 7054 89
all 7055
= 274 266
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 264 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
all 7066
spec 410 5 2968
spec 7067 1 7068
spec 408 112 7069
= 127 6849
imp 7071 89
imp 6892 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
spec 7075 1 2968
= 127 247
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 245 7083
imp 7084 89
= 584 266
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 264 7090
imp 7091 89
= 584 3005
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 3004 7097
imp 7098 89
imp 7092 7099
imp 1069 7100
all 7101
all 7102
= 169 1074
imp 7104 89
all 7105
imp 7106 89
+ 1079 17
= 127 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7107 7113
imp 7114 89
imp 7115 89
imp 7103 7116
imp 7117 89
imp 7118 89
imp 7085 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
spec 6840 17 2968
s 6164
= 239 7126
imp 7127 89
all 7128
imp 7129 89
* 1 7126
+ 7131 51
= 112 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7130 7137
imp 7138 89
* 278 127
s 7140
= 2620 7141
imp 7142 89
all 7143
imp 7144 89
* 1 7141
+ 7146 2618
= 274 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7145 7152
imp 7153 89
imp 819 7154
imp 1472 7155
all 7156
all 7157
imp 7158 7055
imp 7159 89
imp 7160 89
imp 7139 7161
imp 7162 89
spec 7122 5 2968
mp 7139 2968 2968
= 737 1003
imp 7166 89
all 7167
imp 7168 89
= 7 456
imp 7170 89
all 7171
imp 7172 89
* 1 456
+ 7174 5
= 584 7175
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 7173 7180
imp 7181 89
* 3017 274
s 7183
= 3000 7184
imp 7185 89
all 7186
imp 7187 89
* 1 7184
+ 7189 2998
= 584 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7188 7195
imp 7196 89
imp 7182 7197
imp 7169 7198
* 278 584
s 7200
= 3240 7201
imp 7202 89
all 7203
imp 7204 89
* 1 7201
+ 7206 3238
= 591 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7205 7212
imp 7213 89
imp 600 7214
imp 2855 7215
all 7216
spec 7217 5 2968
spec 7199 1 7218
= 3658 1038
imp 7220 89
all 7221
imp 7222 89
= 737 762
imp 7224 89
all 7225
imp 7226 89
= 3790 5
imp 7228 89
all 7229
imp 7230 89
imp 7231 5323
imp 7227 7232
= 634 17
imp 7234 89
all 7235
imp 7236 89
imp 108 3271
imp 7237 7238
all 7239
spec 125 6 2968
spec 7240 584 7241
spec 7233 861 7242
mp 1472 7243 2968
spec 102 584 2968
mp 7223 7244 7245
mp 2680 7219 7246
mp 819 7247 2968
intro 7248
intro 7249
gen 7250
gen 7251
mp 7158 2968 7252
mp 7054 7253 2968
intro 7254
mp 7160 7165 7255
intro 7256
mp 7163 7164 7257
intro 7258
mp 7124 7125 7259
intro 7260
mp 6842 2968 7261
* 1743 17
s 7263
= 2572 7264
imp 7265 89
all 7266
imp 7267 89
* 1 7264
+ 7269 2570
= 112 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 7268 7275
imp 7276 89
= 634 7264
imp 7278 89
all 7279
imp 7280 89
+ 7269 127
= 112 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7281 7287
imp 7288 89
* 3129 112
s 7290
= 1002 7291
imp 7292 89
all 7293
imp 7294 89
* 1 7291
+ 7296 274
= 127 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7295 7302
imp 7303 89
= 7 7291
imp 7305 89
all 7306
imp 7307 89
+ 7296 5
= 127 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7308 7314
imp 7315 89
imp 7316 5490
imp 7304 7317
* 2859 127
s 7319
= 169 7320
imp 7321 89
all 7322
imp 7323 89
* 1 7320
+ 7325 17
= 274 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 7324 7331
imp 7332 89
= 7 7320
imp 7334 89
all 7335
imp 7336 89
+ 7325 5
= 274 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7337 7343
imp 7344 89
imp 7345 104
imp 7333 7346
all 7347
= 169 456
imp 7349 89
all 7350
imp 7351 89
+ 7174 17
= 584 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7352 7358
imp 7359 89
imp 7182 104
imp 7360 7361
all 7362
all 7363
= 591 534
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
imp 532 7369
imp 7370 89
= 591 689
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 688 7376
imp 7377 89
imp 7378 104
imp 7371 7379
all 7380
all 7381
all 7382
spec 702 17 2968
spec 7383 5 7384
spec 7364 633 7385
spec 7348 112 7386
spec 7318 5772 7387
mp 7289 7388 2968
= 1002 635
imp 7390 89
all 7391
imp 7392 89
= 2719 861
imp 7394 89
all 7395
imp 7396 89
* 861 112
s 7398
= 7 7399
imp 7400 89
all 7401
imp 7402 89
* 1 7399
+ 7404 5
= 127 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7403 7410
imp 7411 89
= 832 7291
imp 7413 89
all 7414
imp 7415 89
+ 7296 830
= 127 7417
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 7416 7422
imp 7423 89
imp 7412 7424
imp 7397 7425
imp 2680 7155
all 7427
spec 7428 127 2968
spec 7426 1 7429
spec 92 633 2968
mp 7393 7430 7431
mp 7054 7432 2968
mp 7277 7389 7433
mp 7033 7262 7434
intro 7435
mp 7036 7078 7436
intro 7437
mp 7077 2968 7438
intro 7439
gen 7440
mp 7056 7070 7441
intro 7442
dne 7443
intro 7444
mp 1456 2968 2968
intro 7446
intro 7447
mp 2607 2968 7448
intro 7449
dne 7450
mp 1456 7445 7451
intro 7452
mp 868 2968 2968
intro 7454
intro 7455
mp 2607 2968 7456
intro 7457
dne 7458
mp 868 7453 7459
intro 7460
mp 2608 2968 2968
intro 7462
intro 7463
mp 2610 2968 7464
intro 7465
dne 7466
mp 2608 7461 7467
intro 7468
mp 254 2968 2968
intro 7470
intro 7471
mp 2610 2968 7472
intro 7473
dne 7474
mp 254 7469 7475
intro 7476
mp 2611 7477 2968
mp 7039 2968 7478
intro 7479
gen 7480
mp 2613 2968 7481
intro 7482
dne 7483
mp 7032 2968 7484
intro 7485
gen 7486
mp 2616 2968 7487
intro 7488
dne 7489
intro 7490
gen 7491
gen 7492
gen 7493
mp 2659 7031 7494
intro 7495
imp 117 89
= 13 17
spec 352 5 2968
+ 5 17
= 7500 1
mp 2210 2968 2968
intro 7502
intro 7503
mp 2213 2968 7504
intro 7505
dne 7506
imp 707 89
imp 7508 436
spec 206 17 2968
spec 7509 5 7510
mp 7497 7511 2968
mp 447 7507 7512
spec 14 5 5339
subst 7501 8 17 7513 7514
mp 7498 7499 7515
intro 7516
mp 354 2968 7517
intro 7518
mp 2211 2968 2968
intro 7520
intro 7521
mp 2213 2968 7522
intro 7523
dne 7524
mp 117 7525 2968
subst 5270 1 0 7526 5291
spec 97 17 2968
subst 436 0 1 7527 7528
mp 354 2968 7529
intro 7530
mp 7497 7519 7531
intro 7532
dne 7533
intro 7534
gen 7535
gen 7536
gen 7537
mp 2606 7496 7538
intro 7539
= 5 51
= 17 51
= 634 7126
imp 7543 89
all 7544
imp 7545 89
+ 7131 127
= 112 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7546 7552
imp 7553 89
= 7 7126
imp 7555 89
all 7556
imp 7557 89
+ 7131 5
= 112 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7558 7564
imp 7565 89
= 112 1
imp 7566 7567
imp 7554 7568
* 51 112
s 7570
= 169 7571
imp 7572 89
all 7573
imp 7574 89
* 1 7571
+ 7576 17
= 127 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7575 7582
imp 7583 89
= 7 7571
imp 7585 89
all 7586
imp 7587 89
+ 7576 5
= 127 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7588 7594
imp 7595 89
imp 7596 104
imp 7584 7597
all 7598
= 584 534
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 532 7604
imp 7605 89
= 584 689
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 688 7611
imp 7612 89
imp 7613 104
imp 7606 7614
all 7615
all 7616
all 7617
spec 702 5 2968
spec 7618 1 7619
spec 700 0 7620
spec 7599 17 7621
spec 7569 51 7622
mp 1429 7623 2968
mp 254 7624 2968
intro 7625
mp 1429 2968 2968
intro 7627
intro 7628
mp 2589 2968 7629
intro 7630
dne 7631
mp 1429 7626 7632
intro 7633
mp 2588 2968 2968
intro 7635
intro 7636
mp 2589 2968 7637
intro 7638
dne 7639
mp 2588 7634 7640
intro 7641
mp 2590 2968 2968
intro 7643
intro 7644
mp 2592 2968 7645
intro 7646
dne 7647
mp 2590 7642 7648
intro 7649
mp 2592 2968 7472
intro 7651
dne 7652
mp 254 7650 7653
intro 7654
mp 2593 7655 2968
mp 7542 2968 7656
intro 7657
gen 7658
mp 2595 2968 7659
intro 7660
dne 7661
mp 7541 2968 7662
intro 7663
gen 7664
mp 2598 2968 7665
intro 7666
dne 7667
intro 7668
gen 7669
gen 7670
mp 2602 7540 7671
intro 7672
* 51 51
spec 56 51 2968
imp 258 1331
= 2 17
imp 7677 89
all 7678
imp 7679 89
= 1333 274
imp 1030 1391
imp 7682 89
imp 7683 89
imp 7681 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7680 7698
imp 7699 89
imp 7676 7700
imp 7701 89
= 737 0
imp 7703 89
all 7704
imp 7705 89
imp 7706 191
= 2 112
imp 7708 89
all 7709
imp 7710 89
= 1333 584
imp 1170 2534
imp 7713 89
imp 7714 89
imp 7712 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7711 7729
imp 7730 89
imp 7707 7731
imp 7732 89
= 5 55
imp 7733 7734
imp 938 7735
imp 6326 7736
imp 6385 2246
imp 7738 89
imp 7739 89
imp 1382 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 2555 2192
imp 1382 7749
imp 7748 7750
all 7751
= 1197 0
imp 7753 89
all 7754
imp 7755 89
imp 7756 191
= 2 591
imp 7758 89
all 7759
imp 7760 89
= 1333 994
imp 1247 2534
imp 7763 89
imp 7764 89
imp 7762 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7761 7779
imp 7780 89
imp 7757 7781
imp 7782 89
imp 7783 2246
imp 7784 89
imp 7785 89
imp 1382 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 6315 2192
imp 1382 7795
imp 7794 7796
all 7797
all 7798
= 3157 584
imp 7800 89
all 7801
imp 7802 89
imp 7803 191
= 1204 762
imp 7805 89
all 7806
imp 7807 89
= 1209 1135
imp 3203 2223
imp 7810 89
imp 7811 89
imp 7809 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7808 7826
imp 7827 89
imp 7804 7828
imp 7829 89
imp 7830 2246
imp 7831 89
imp 7832 89
imp 1194 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
= 2719 127
imp 7842 89
all 7843
imp 7844 89
imp 7845 191
= 128 584
imp 7847 89
all 7848
imp 7849 89
= 1567 795
imp 2754 2170
imp 7852 89
imp 7853 89
imp 7851 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7850 7868
imp 7869 89
imp 7846 7870
imp 7871 89
imp 7872 2192
imp 2166 7873
imp 7841 7874
all 7875
all 7876
all 7877
spec 2264 5 2968
spec 7878 0 7879
spec 7799 1 7880
spec 7752 51 7881
spec 7737 51 7882
mp 2566 7883 2968
mp 938 7884 2968
spec 1412 5 2968
mp 7702 7885 7886
subst 104 7674 51 7675 7887
intro 7888
gen 7889
gen 7890
mp 2569 7673 7891
intro 7892
imp 1037 6831
imp 7894 89
imp 7895 89
imp 254 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
spec 988 112 2968
= 112 69
imp 2244 89
all 7909
= 3157 17
imp 7911 89
all 7912
imp 7913 89
imp 7914 191
= 1133 1135
imp 3203 1835
imp 7917 89
imp 7918 89
imp 7916 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 3787 7933
imp 7934 89
imp 7915 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
spec 2141 274 2968
spec 7940 127 7941
= 127 421
+ 591 51
= 3157 7944
imp 7945 89
all 7946
imp 7947 89
imp 7948 191
+ 7944 1
= 7950 762
imp 7951 89
all 7952
imp 7953 89
+ 2374 112
= 7955 1135
imp 4493 1718
imp 7957 89
imp 7958 89
imp 3203 7959
imp 7960 89
imp 7961 89
imp 7956 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7954 7976
imp 7977 89
imp 7949 7978
imp 7979 89
imp 7980 89
all 7981
= 3280 17
imp 7983 89
all 7984
imp 7985 89
imp 7986 191
= 1133 1256
imp 3326 1835
imp 7989 89
imp 7990 89
imp 7988 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 6501 8005
imp 8006 89
imp 7987 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
spec 2141 584 2968
spec 8012 4889 8013
* 127 112
= 274 8015
= 584 1
* 6243 1
* 1038 112
* 8019 5
= 8020 1
* 1 861
* 17 8022
* 5 1038
* 112 8024
= 8025 1
* 5 127
* 17 8027
* 274 127
= 1 8029
* 274 1
* 17 274
* 112 8032
= 8031 8033
imp 3656 1561
imp 3688 1644
imp 8036 89
imp 8037 89
imp 3203 8038
imp 8039 89
imp 8040 89
imp 3664 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 3662 8055
imp 8056 89
imp 8035 8057
imp 8058 89
imp 4236 3226
imp 8060 89
imp 8061 89
imp 2778 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 4443 4032
imp 8071 89
imp 8072 89
imp 1284 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
= 2719 1613
imp 8082 89
all 8083
imp 8084 89
+ 1618 584
= 17 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8085 8091
imp 8092 89
imp 8093 89
imp 1610 8094
imp 8095 89
imp 8096 89
imp 254 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
= 127 328
imp 3911 8106
imp 8105 8107
imp 8081 8108
imp 4684 4154
imp 8110 89
imp 8111 89
imp 3688 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 4236 3225
imp 2778 8121
imp 8120 8122
all 8123
= 4701 1256
imp 8125 89
all 8126
imp 8127 89
imp 8128 191
+ 1256 1
= 8130 1219
imp 8131 89
all 8132
imp 8133 89
+ 1211 112
= 8135 3168
= 634 4517
imp 8137 89
all 8138
imp 8139 89
+ 4522 127
= 17 8141
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8140 8146
imp 8147 89
imp 8148 89
imp 4514 8149
imp 8150 89
imp 8151 89
imp 254 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 1718
imp 8161 89
imp 8162 89
imp 4747 8163
imp 8164 89
imp 8165 89
imp 8136 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8134 8180
imp 8181 89
imp 8129 8182
imp 8183 89
imp 8184 2246
imp 8185 89
imp 8186 89
imp 3887 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 4443 2192
imp 1284 8196
imp 8195 8197
all 8198
all 8199
+ 3176 1
= 8201 584
imp 8202 89
all 8203
imp 8204 89
imp 8205 191
= 1204 1248
imp 8207 89
all 8208
imp 8209 89
= 1209 3291
v n22
= 169 8212
imp 8213 89
all 8214
imp 8215 89
imp 8216 924
all 8217
all 8218
s 4507
* 8220 5
s 8221
= 1002 8222
imp 8223 89
all 8224
imp 8225 89
* 1 8222
+ 8227 274
= 17 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8226 8233
imp 8234 89
imp 8235 89
imp 8219 8236
imp 8237 89
imp 8238 89
imp 254 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8247 2223
imp 8248 89
imp 8249 89
imp 8211 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8210 8264
imp 8265 89
imp 8206 8266
imp 8267 89
imp 8268 2246
imp 8269 89
imp 8270 89
imp 1194 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
= 4494 127
imp 8280 89
all 8281
imp 8282 89
imp 8283 191
= 128 1256
imp 8285 89
all 8286
imp 8287 89
= 1567 1211
imp 4542 2170
imp 8290 89
imp 8291 89
imp 8289 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8288 8306
imp 8307 89
imp 8284 8308
imp 8309 89
imp 8310 2192
imp 2166 8311
imp 8279 8312
all 8313
all 8314
all 8315
spec 2264 591 2968
spec 8316 584 8317
spec 8200 112 8318
spec 8124 17 8319
spec 8109 5 8320
mp 8070 8321 2968
mp 1170 8322 2968
mp 8059 8323 2968
subst 5489 112 69 8324 5671
* 274 421
= 8326 1
* 5 4976
= 1 8033
= 8033 1
* 3804 127
* 3815 1
* 17 328
= 8332 8333
* 148 1
* 112 59
= 8335 8336
all 8337
spec 86 5 2968
spec 8338 17 8339
spec 8334 127 8340
* 69 127
* 421 274
= 8343 5772
= 328 2648
spec 66 17 2968
spec 8345 5 8346
refl 8342
law 8348
subst 8344 69 3804 8347 8349
= 1 8343
* 421 1
* 112 70
= 8352 8353
* 6236 1
* 127 59
= 8355 8356
all 8357
spec 86 17 2968
spec 8358 5 8359
spec 8354 127 8360
subst 8351 8342 8028 8361 8349
subst 8330 8342 8331 8350 8362
subst 8330 8331 8328 8341 8363
refl 8028
law 8365
subst 8329 8028 8328 8364 8366
* 127 3804
* 274 3815
= 8369 1
* 5 146
* 17 5942
= 8372 70
= 8031 5772
spec 66 127 2968
spec 8374 17 8375
refl 8371
law 8377
subst 8373 146 4976 8376 8378
* 8027 17
* 8032 1
* 17 8031
= 8381 8382
spec 8338 127 8339
spec 8383 17 8384
* 6236 17
* 274 17
* 8387 112
= 8388 2648
spec 8374 5 8375
refl 8386
law 8391
subst 8389 6236 8027 8390 8392
= 1 8388
* 8387 1
* 274 70
= 8395 8396
* 584 5
* 8398 1
* 584 59
= 8399 8400
all 8401
spec 86 127 2968
spec 8402 5 8403
spec 8397 17 8404
subst 8394 8386 8368 8405 8392
subst 8370 8386 8380 8393 8406
subst 8370 8380 8371 8385 8407
subst 8370 8371 8328 8379 8408
= 8326 8031
* 127 69
refl 8411
law 8412
subst 8410 69 3804 8347 8413
subst 8327 8368 8328 8409 8414
subst 8327 8328 8028 8367 8415
subst 8034 69 112 8325 8416
refl 8015
law 8418
subst 8030 8015 8028 8417 8419
= 8025 328
= 5853 591
imp 3662 8422
imp 4172 1202
imp 8424 89
imp 8423 8425
imp 8426 89
= 3157 1038
imp 8428 89
all 8429
imp 8430 89
imp 8431 191
= 1197 762
imp 8433 89
all 8434
imp 8435 89
+ 1611 112
= 8437 1135
= 169 3299
imp 8439 89
all 8440
imp 8441 89
imp 8442 924
all 8443
all 8444
s 1220
* 8446 5
s 8447
= 634 8448
imp 8449 89
all 8450
imp 8451 89
* 1 8448
+ 8453 127
= 17 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 8452 8459
imp 8460 89
imp 8461 89
imp 8445 8462
imp 8463 89
imp 8464 89
imp 254 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 1718
imp 8474 89
imp 8475 89
imp 3203 8476
imp 8477 89
imp 8478 89
imp 8438 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8436 8493
imp 8494 89
imp 8432 8495
imp 8496 89
imp 3856 2297
imp 3887 2304
imp 8499 89
imp 8500 89
imp 3326 8501
imp 8502 89
imp 8503 89
imp 3863 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 3861 8518
imp 8519 89
imp 8498 8520
imp 8521 89
= 3280 1003
imp 8523 89
all 8524
imp 8525 89
imp 8526 1561
= 3157 795
imp 8528 89
all 8529
imp 8530 89
+ 1576 112
= 8532 1256
= 169 3417
imp 8534 89
all 8535
imp 8536 89
imp 8537 924
all 8538
all 8539
s 3176
* 8541 5
s 8542
= 634 8543
imp 8544 89
all 8545
imp 8546 89
* 1 8543
+ 8548 127
= 17 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8547 8554
imp 8555 89
imp 8556 89
imp 8540 8557
imp 8558 89
imp 8559 89
imp 254 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8568 1644
imp 8569 89
imp 8570 89
imp 3326 8571
imp 8572 89
imp 8573 89
imp 8533 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8531 8588
imp 8589 89
imp 8527 8590
imp 8591 89
imp 3861 3659
imp 4379 191
imp 8594 89
imp 8593 8595
imp 8596 89
= 8024 70
imp 8597 8598
imp 8592 8599
imp 8522 8600
= 112 0
imp 4180 8602
* 59 591
= 8604 17
imp 8605 89
imp 1099 8606
imp 8607 89
imp 8608 89
imp 4212 8609
imp 8610 89
imp 8611 89
imp 3444 8612
imp 8613 89
imp 8614 89
imp 4188 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 4186 8629
imp 8630 89
imp 8603 8631
imp 8632 89
= 3398 1143
imp 8634 89
all 8635
imp 8636 89
imp 8637 1561
= 3280 994
imp 8639 89
all 8640
imp 8641 89
+ 1257 112
= 8643 1219
= 169 4272
imp 8645 89
all 8646
imp 8647 89
imp 8648 924
all 8649
all 8650
s 3299
* 8652 5
s 8653
= 634 8654
imp 8655 89
all 8656
imp 8657 89
* 1 8654
+ 8659 127
= 17 8660
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
imp 8658 8665
imp 8666 89
imp 8667 89
imp 8651 8668
imp 8669 89
imp 8670 89
imp 254 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 1644
imp 8680 89
imp 8681 89
imp 3444 8682
imp 8683 89
imp 8684 89
imp 8644 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 8642 8699
imp 8700 89
imp 8638 8701
imp 8702 89
imp 4186 3858
imp 4620 191
imp 8705 89
imp 8704 8706
imp 8707 89
* 5 1003
= 8709 328
imp 8708 8710
imp 8703 8711
imp 8633 8712
all 8713
imp 4387 2297
imp 4419 2304
imp 8716 89
imp 8717 89
imp 4299 8718
imp 8719 89
imp 8720 89
imp 4395 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 4393 8735
imp 8736 89
imp 8715 8737
imp 8738 89
= 4251 1611
imp 8740 89
all 8741
imp 8742 89
imp 8743 1561
= 3398 1135
imp 8745 89
all 8746
imp 8747 89
+ 1220 112
= 8749 1248
= 169 4515
imp 8751 89
all 8752
imp 8753 89
imp 8754 924
all 8755
all 8756
s 3417
* 8758 5
s 8759
= 634 8760
imp 8761 89
all 8762
imp 8763 89
* 1 8760
+ 8765 127
= 17 8766
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
imp 8764 8771
imp 8772 89
imp 8773 89
imp 8757 8774
imp 8775 89
imp 8776 89
imp 254 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 1644
imp 8786 89
imp 8787 89
imp 4299 8788
imp 8789 89
imp 8790 89
imp 8750 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 8748 8805
imp 8806 89
imp 8744 8807
imp 8808 89
imp 4393 4183
= 4630 994
imp 8811 89
all 8812
imp 8813 89
imp 8814 191
imp 8815 89
imp 8810 8816
imp 8817 89
* 5 1143
= 8819 70
imp 8818 8820
imp 8809 8821
imp 8739 8822
all 8823
all 8824
imp 8283 2297
imp 4542 2307
imp 8827 89
imp 8828 89
imp 8289 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8288 8843
imp 8844 89
imp 8826 8845
imp 8846 89
= 4494 633
imp 8848 89
all 8849
imp 8850 89
imp 8851 1561
= 634 1256
imp 8853 89
all 8854
imp 8855 89
= 1678 1211
imp 4542 2332
imp 8858 89
imp 8859 89
imp 8857 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 8856 8874
imp 8875 89
imp 8852 8876
imp 8877 89
= 113 1135
imp 8288 8879
= 8130 127
imp 8881 89
all 8882
imp 8883 89
imp 8884 191
imp 8885 89
imp 8880 8886
imp 8887 89
imp 8888 2365
imp 8878 8889
imp 8847 8890
all 8891
all 8892
all 8893
spec 2372 591 2968
spec 8894 584 8895
spec 8825 5 8896
spec 8714 1 8897
spec 8601 127 8898
mp 8059 8899 2968
= 3280 5
imp 8901 89
all 8902
imp 8903 89
imp 8904 1561
= 992 1256
imp 1065 1644
imp 8907 89
imp 8908 89
imp 3326 8909
imp 8910 89
imp 8911 89
imp 8906 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 6514 8926
imp 8927 89
imp 8905 8928
imp 8929 89
= 7944 1
+ 51 584
= 1 1038
= 1038 1
+ 1 591
= 3658 8935
spec 15 584 2968
spec 8936 51 8937
= 1 7944
+ 591 0
s 8940
= 8941 193
add0 584
law 8943
refl 4904
law 8945
subst 8942 4903 584 8944 8946
addS 584 0
law 8948
subst 8931 4904 861 8947 8949
refl 2411
law 8951
subst 8939 2411 861 8950 8952
subst 8934 2411 8932 8938 8953
refl 861
law 8955
subst 8933 861 8932 8954 8956
subst 8931 8932 861 8957 8938
subst 8930 2411 861 8958 2968
mp 8497 8900 8959
mp 8427 8960 2968
refl 8023
law 8962
subst 8421 8022 8027 8961 8963
subst 8026 8028 8015 8420 8964
* 1 5491
+ 4989 8966
= 1 8025
+ 1 6849
* 17 8969
+ 5 830
* 112 8971
= 8972 1
* 17 6849
+ 70 8974
* 112 830
+ 148 8976
= 8977 1
+ 4989 8974
+ 2711 8976
+ 2711 1
= 8980 8981
= 8976 1
* 4989 584
* 2711 1
* 5 328
= 8985 8986
spec 86 1 2968
spec 85 17 8988
spec 8987 584 8989
* 70 584
* 148 591
= 8992 5494
spec 8345 1 8346
refl 8991
law 8995
subst 8993 70 4989 8994 8996
= 1 8992
spec 8358 1 8359
spec 8337 584 8999
subst 8998 8991 8974 9000 8996
subst 8983 8991 8984 8997 9001
subst 8983 8984 8966 8990 9002
refl 8979
law 9004
subst 8982 8974 8966 9003 9005
+ 1 8976
= 8977 9007
refl 8975
law 9009
subst 9008 70 4989 8994 9010
subst 8978 8979 8967 9006 9011
* 112 8
+ 148 328
= 9013 9014
* 127 8
+ 6236 6019
= 9016 9017
all 9018
spec 74 17 2968
spec 9019 1 9020
spec 9015 6849 9021
subst 8973 8975 8967 9012 9022
= 8024 1
* 1 8932
+ 51 591
* 5 9026
= 9027 1
+ 52 6849
* 5 51
+ 9030 830
+ 1 830
= 9031 9032
spec 53 1 2968
refl 9029
law 9035
subst 9033 52 1 9034 9036
* 5 231
+ 9030 59
= 9038 9039
spec 74 1 2968
spec 73 51 9041
spec 9040 584 9042
subst 9028 9029 8969 9037 9043
= 8024 59
refl 8022
law 9046
subst 9045 861 8932 8954 9047
subst 9024 9025 8969 9044 9048
subst 8421 8022 8969 9049 8963
subst 8026 8970 8967 9023 9050
subst 8968 8023 8967 9051 8963
+ 17 5491
* 9053 1
+ 112 5587
* 9055 5
= 9056 1
* 5491 1
+ 70 9058
* 5587 5
+ 148 9060
= 9061 1
+ 4989 9058
+ 2711 9060
= 9064 8981
= 9060 1
* 584 1
* 17 9067
* 591 5
* 112 9069
= 9070 328
spec 5495 1 5496
refl 9068
law 9073
subst 9071 9067 6849 9072 9074
* 5587 1
* 112 5493
= 9076 9077
spec 8358 584 8359
spec 9078 1 9079
subst 9066 9068 8974 9075 9080
subst 9066 8974 8966 9003 9081
refl 9063
law 9083
subst 9065 9058 8966 9082 9084
+ 1 9060
= 9061 9086
refl 9059
law 9088
subst 9087 70 4989 8994 9089
subst 9062 9063 8967 9085 9090
* 9055 1
+ 328 9076
= 9092 9093
* 5887 1
+ 6019 59
= 9095 9096
all 9097
spec 80 17 2968
spec 9098 5491 9099
spec 9094 1 9100
subst 9057 9059 8967 9091 9101
= 8020 64
= 8019 1
* 8932 17
* 9026 112
= 9106 1
+ 6164 4962
+ 7570 4926
= 9109 1
+ 17 4962
+ 112 4926
= 9112 113
refl 9111
law 9114
subst 9113 4962 5491 5497 9115
+ 1 4926
= 9109 9117
spec 56 17 2968
refl 9108
law 9120
subst 9118 6164 17 9119 9121
subst 9110 9111 9053 9116 9122
* 9026 1
+ 55 5493
= 9124 9125
spec 6187 584 6188
spec 9126 17 9127
subst 9107 9108 9053 9123 9128
= 8019 2648
refl 6243
law 9131
subst 9130 861 8932 8954 9132
subst 9104 9105 9053 9129 9133
refl 8018
law 9135
subst 9103 6243 9053 9134 9136
subst 8021 9054 8967 9102 9137
subst 8021 8967 8023 9052 9138
subst 8021 8023 8015 8965 9139
= 169 3968
imp 9141 89
all 9142
imp 9143 89
imp 9144 924
all 9145
all 9146
* 1143 274
s 9148
+ 9149 1
s 2422
* 9151 5
s 9152
= 9150 9153
imp 9154 89
all 9155
imp 9156 89
* 1 9153
+ 9158 9148
= 17 9159
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 9157 9164
imp 9165 89
imp 9166 89
imp 9147 9167
imp 9168 89
imp 9169 89
imp 254 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
* 1611 584
s 9179
+ 9180 1
= 9181 3932
imp 9182 89
all 9183
imp 9184 89
+ 3937 9179
= 17 9186
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 9185 9191
imp 9192 89
imp 9193 89
imp 3929 9194
imp 9195 89
imp 9196 89
imp 254 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
* 8019 1
= 584 9206
imp 4030 9207
imp 9205 9208
imp 4372 9209
= 795 59
imp 9211 89
imp 4602 9212
imp 9213 89
imp 9214 89
imp 4493 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 4152 4153
imp 4079 9224
imp 9223 9225
all 9226
= 4701 2433
imp 9228 89
all 9229
imp 9230 89
imp 9231 191
+ 2433 1
= 9233 1219
imp 9234 89
all 9235
imp 9236 89
+ 4100 112
= 9238 3168
+ 4507 51
= 169 9240
imp 9241 89
all 9242
imp 9243 89
imp 9244 924
all 9245
all 9246
s 4300
* 9248 5
s 9249
= 634 9250
imp 9251 89
all 9252
imp 9253 89
* 1 9250
+ 9255 127
= 17 9256
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
imp 9254 9261
imp 9262 89
imp 9263 89
imp 9247 9264
imp 9265 89
imp 9266 89
imp 254 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9275 1718
imp 9276 89
imp 9277 89
imp 4747 9278
imp 9279 89
imp 9280 89
imp 9239 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9237 9295
imp 9296 89
imp 9232 9297
imp 9298 89
imp 9299 2246
imp 9300 89
imp 9301 89
imp 4006 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 4359 2192
imp 2461 9311
imp 9310 9312
all 9313
all 9314
spec 8316 2411 8317
spec 9315 274 9316
spec 9227 6243 9317
spec 9210 1 9318
mp 4165 9319 2968
imp 583 924
all 9321
all 9322
= 9181 3575
imp 9324 89
all 9325
imp 9326 89
+ 3580 9179
= 17 9328
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 9327 9333
imp 9334 89
imp 9335 89
imp 9323 9336
imp 9337 89
imp 9338 89
imp 254 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
subst 8939 2411 8932 8938 8952
subst 8934 8932 2411 9348 8954
imp 1610 5134
imp 9350 89
imp 9351 89
imp 254 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
* 1611 112
s 9361
+ 9362 1
= 9363 1689
imp 9364 89
all 9365
imp 9366 89
+ 1694 9361
= 17 9368
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 9367 9373
imp 9374 89
imp 9375 89
imp 1686 9376
imp 9377 89
imp 9378 89
imp 254 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9360 9387
spec 984 584 2968
spec 9388 17 9389
mp 1170 9390 2968
subst 9347 861 2411 9349 9391
mp 9178 9320 9392
mp 7980 9393 2968
subst 8017 8018 8015 9140 9394
mp 8016 2968 9395
intro 9396
gen 9397
mp 7982 8014 9398
intro 9399
dne 9400
mp 7943 2968 9401
intro 9402
gen 9403
mp 7910 7942 9404
intro 9405
dne 9406
mp 7908 2968 9407
intro 9408
gen 9409
mp 7906 7907 9410
intro 9411
dne 9412
intro 9413
intro 9414
intro 9415
gen 9416
gen 9417
gen 9418
gen 9419
gen 9420
mp 2521 7893 9421
intro 9422
imp 1560 89
* 17 373
+ 2364 9425
+ 70 9425
= 9426 9427
* 17 633
+ 9429 1
+ 148 1
= 9430 9431
= 9429 148
imp 9432 9433
* 112 635
+ 9435 1
= 9436 8
= 9435 5
imp 9437 9438
all 9439
spec 40 2364 2968
spec 9440 70 9441
spec 9434 9425 9442
* 112 633
+ 9429 9444
= 9445 1
* 18 373
+ 112 17
* 9448 633
= 9449 1
* 193 112
+ 148 9444
= 9451 9452
= 1 274
= 1 5887
mp 2354 2968 2968
intro 9456
intro 9457
mp 2362 2968 9458
intro 9459
dne 9460
imp 3829 89
= 8 584
imp 9463 89
all 9464
imp 9465 89
imp 9462 9466
spec 1416 127 2968
spec 9467 112 9468
mp 9424 9469 2968
mp 1566 9461 9470
refl 113
law 9472
subst 9455 113 127 9471 9473
refl 127
law 9475
subst 9454 127 113 9474 9476
s 5887
* 9478 112
= 9479 1
+ 17 3815
+ 4989 9481
= 1 9452
= 9452 1
+ 4989 9425
+ 2711 9444
= 9486 8981
= 9444 1
* 17 6158
* 112 6160
= 9490 1
* 17 51
+ 9492 3815
* 112 51
+ 9494 4948
+ 1 4948
= 9495 9496
spec 53 17 2968
refl 9493
law 9499
subst 9497 9492 17 9498 9500
* 112 231
+ 9494 328
= 9502 9503
spec 9019 51 9020
spec 9504 112 9505
subst 9491 9493 9481 9501 9506
= 9444 328
refl 9425
law 9509
subst 9508 373 6158 6218 9510
subst 9488 9489 9481 9507 9511
refl 9485
law 9513
subst 9487 9425 9481 9512 9514
+ 1 9444
= 9452 9516
refl 9427
law 9518
subst 9517 70 4989 8994 9519
subst 9484 9485 9482 9515 9520
subst 9483 9427 9482 9521 9519
+ 1 112
+ 51 9523
* 9524 17
+ 5 127
+ 51 9526
* 9527 112
= 9528 1
+ 4989 3815
+ 17 9530
+ 112 8981
+ 2711 113
= 9532 9533
+ 127 8
+ 5 128
= 9535 9536
all 9537
spec 34 17 2968
spec 9538 4989 9539
spec 9534 3815 9540
* 9523 17
+ 6164 9542
* 9526 112
+ 7570 9544
= 9545 1
+ 17 9542
+ 112 9544
= 9548 113
= 9544 1
+ 4989 421
+ 2711 8015
= 9552 8981
spec 6020 17 6021
refl 9551
law 9555
subst 9553 421 3815 9554 9556
* 9526 1
+ 59 6019
= 9558 9559
spec 80 1 2968
spec 79 112 9561
spec 9560 17 9562
subst 9550 9551 9530 9557 9563
refl 9547
law 9565
subst 9549 9542 9530 9564 9566
+ 1 9544
= 9545 9568
refl 9543
law 9570
subst 9569 6164 17 9119 9571
subst 9546 9547 9531 9567 9572
* 9527 1
+ 55 9558
= 9574 9575
spec 6187 9523 6188
spec 9576 17 9577
subst 9529 9543 9531 9573 9578
subst 9529 9531 9482 9541 9579
= 9479 2648
s 113
= 9478 1
+ 9523 51
+ 9526 51
= 9585 1
+ 1 6158
+ 5 231
+ 51 8
= 9588 9589
spec 34 1 2968
spec 33 51 9591
spec 9590 112 9592
+ 1 6194
+ 5 6199
= 9595 8
refl 9594
law 9597
subst 9596 6194 6158 6198 9598
+ 9526 1
= 9600 9536
spec 23 1 2968
spec 22 112 9602
spec 9601 51 9603
subst 9586 9594 9587 9599 9604
subst 9586 9587 9524 9593 9605
s 9523
= 1 9585
+ 9523 0
s 9609
+ 9526 0
s 9611
= 9612 193
add0 9523
law 9614
refl 9610
law 9616
subst 9613 9609 9523 9615 9617
addS 9523 0
law 9619
subst 9586 9610 9607 9618 9620
refl 9584
law 9622
subst 9608 9584 9607 9621 9623
= 9478 193
spec 6196 1 6197
refl 9582
law 9627
subst 9625 113 9523 9626 9628
subst 9583 9607 9584 9624 9629
subst 9583 9584 9524 9606 9630
* 9582 17
refl 9632
law 9633
subst 9581 9582 9524 9631 9634
subst 9480 9525 9482 9580 9635
subst 9480 9482 9427 9522 9636
subst 9453 113 127 9477 9637
= 1 5945
= 18 0
imp 1748 9640
+ 584 274
* 59 9642
= 9643 17
imp 9644 89
imp 1099 9645
imp 9646 89
imp 9647 89
imp 1714 9648
imp 9649 89
imp 9650 89
imp 1785 9651
imp 9652 89
imp 9653 89
imp 1750 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 639 9668
imp 9669 89
imp 9641 9670
imp 9671 89
imp 2723 8602
imp 2778 8609
imp 9674 89
imp 9675 89
imp 2754 9676
imp 9677 89
imp 9678 89
imp 2730 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 2728 9693
imp 9694 89
imp 9673 9695
imp 9696 89
+ 3129 1
= 9698 635
imp 9699 89
all 9700
imp 9701 89
imp 9702 191
= 1002 861
imp 9704 89
all 9705
imp 9706 89
= 2896 1143
= 169 3176
imp 9709 89
all 9710
imp 9711 89
imp 9712 924
all 9713
all 9714
s 1257
* 9716 5
s 9717
= 1002 9718
imp 9719 89
all 9720
imp 9721 89
* 1 9718
+ 9723 274
= 17 9724
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 9722 9729
imp 9730 89
imp 9731 89
imp 9715 9732
imp 9733 89
imp 9734 89
imp 254 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 2924
imp 9744 89
imp 9745 89
imp 9708 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9707 9760
imp 9761 89
imp 9703 9762
imp 9763 89
* 1 633
= 5945 9765
imp 9764 9766
imp 9697 9767
imp 1201 1561
imp 1284 1644
imp 9770 89
imp 9771 89
imp 1247 9772
imp 9773 89
imp 9774 89
imp 1210 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 1208 9789
imp 9790 89
imp 9769 9791
imp 9792 89
+ 2859 1
= 9794 861
imp 9795 89
all 9796
imp 9797 89
imp 9798 191
= 2719 1038
imp 9800 89
all 9801
imp 9802 89
+ 1143 112
= 9804 1611
= 1002 8448
imp 9806 89
all 9807
imp 9808 89
+ 8453 274
= 17 9810
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
imp 9809 9815
imp 9816 89
imp 9817 89
imp 8445 9818
imp 9819 89
imp 9820 89
imp 254 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
= 634 9718
imp 9830 89
all 9831
imp 9832 89
+ 9723 127
= 17 9834
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 9833 9839
imp 9840 89
imp 9841 89
imp 9715 9842
imp 9843 89
imp 9844 89
imp 254 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 1718
imp 9854 89
imp 9855 89
imp 9829 9856
imp 9857 89
imp 9858 89
imp 9805 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 9803 9873
imp 9874 89
imp 9799 9875
imp 9876 89
* 1 635
= 1073 9878
imp 9877 9879
imp 9793 9880
all 9881
imp 3531 1561
imp 3203 1923
imp 9884 89
imp 9885 89
imp 3537 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 3536 9900
imp 9901 89
imp 9883 9902
imp 9903 89
+ 5508 1
= 9905 373
imp 9906 89
all 9907
imp 9908 89
imp 9909 191
= 2012 1576
= 1002 8543
imp 9912 89
all 9913
imp 9914 89
+ 8548 274
= 17 9916
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 9915 9921
imp 9922 89
imp 9923 89
imp 8540 9924
imp 9925 89
imp 9926 89
imp 254 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 2051
imp 9936 89
imp 9937 89
imp 9911 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
imp 7169 9952
imp 9953 89
imp 9910 9954
imp 9955 89
= 1039 2289
imp 9956 9957
imp 9904 9958
all 9959
all 9960
spec 2295 127 2968
spec 9961 112 9962
spec 9882 17 9963
spec 9768 18 9964
mp 2328 9965 2968
= 113 0
imp 9702 9967
+ 591 127
* 59 9969
= 9970 17
imp 9971 89
imp 1099 9972
imp 9973 89
imp 9974 89
imp 2921 9975
imp 9976 89
imp 9977 89
imp 9743 9978
imp 9979 89
imp 9980 89
imp 9708 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9707 9995
imp 9996 89
imp 9968 9997
imp 9998 89
imp 2945 9999
imp 9697 10000
= 1197 861
imp 10002 89
all 10003
imp 10004 89
imp 10005 191
= 2719 591
imp 10007 89
all 10008
imp 10009 89
= 9804 994
imp 1247 9856
imp 10012 89
imp 10013 89
imp 10011 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 10010 10028
imp 10029 89
imp 10006 10030
imp 10031 89
imp 9798 216
imp 9853 1792
imp 10034 89
imp 10035 89
imp 9829 10036
imp 10037 89
imp 10038 89
imp 9805 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 9803 10053
imp 10054 89
imp 10033 10055
imp 10056 89
imp 10032 10057
imp 9793 10058
all 10059
= 3157 373
imp 10061 89
all 10062
imp 10063 89
imp 10064 191
= 2012 1135
imp 3203 2051
imp 10067 89
imp 10068 89
imp 10066 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 7227 10083
imp 10084 89
imp 10065 10085
imp 10086 89
imp 9909 216
imp 9935 2110
imp 10089 89
imp 10090 89
imp 9911 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 7169 10105
imp 10106 89
imp 10088 10107
imp 10108 89
imp 10087 10109
imp 9904 10110
all 10111
all 10112
spec 2136 127 2968
spec 10113 112 10114
spec 10060 17 10115
spec 10001 5 10116
mp 2328 10117 2968
mp 2353 10118 2968
mp 9672 9966 10119
refl 5932
law 10121
subst 9639 5932 9447 10120 10122
subst 9450 5932 9427 9638 10123
+ 2711 9481
+ 5 10125
= 1 9449
* 7500 6158
+ 17 112
* 10129 6160
= 10130 1
+ 6155 9481
+ 17 4976
+ 10133 1
+ 17 6013
= 10134 10135
+ 112 8
= 159 10137
all 10138
spec 23 5 2968
spec 10139 2711 10140
spec 10136 9481 10141
* 5 6158
+ 10143 9489
* 17 6160
+ 10145 9490
= 10146 1
+ 6155 9489
+ 10133 9490
= 10149 10134
refl 10148
law 10151
subst 10150 9489 9481 9507 10152
+ 1 9490
= 10146 10154
= 10145 1
+ 9030 2711
+ 9492 4976
= 10158 6014
spec 53 5 2968
refl 10157
law 10161
subst 10159 9030 5 10160 10162
* 17 231
+ 9492 70
= 10164 10165
all 9015
spec 74 5 2968
spec 10167 51 10168
spec 10166 112 10169
subst 10156 10157 6155 10163 10170
refl 10144
law 10172
subst 10155 10143 6155 10171 10173
subst 10147 10148 10132 10153 10174
* 10129 1
+ 70 328
= 10176 10177
* 135 1
+ 328 59
= 10179 10180
all 10181
spec 80 5 2968
spec 10182 17 10183
spec 10178 6158 10184
subst 10131 10144 10132 10175 10185
subst 10131 10132 10126 10142 10186
* 7500 373
* 10129 633
= 10189 10176
refl 10188
law 10191
subst 10190 373 6158 6218 10192
= 9449 9765
= 113 9523
spec 15 17 2968
spec 10195 5 10196
refl 9447
law 10198
subst 10194 18 7500 10197 10199
subst 9450 10188 10128 10193 10200
subst 9450 10128 10126 10187 10201
subst 10127 9447 10126 10202 10199
+ 6155 9425
+ 10133 9444
= 10205 10134
refl 10204
law 10207
subst 10206 9425 9481 9512 10208
= 9445 9516
= 9429 1
= 9429 70
refl 2364
law 10213
subst 10212 373 6158 6218 10214
subst 10211 10143 6155 10171 10215
refl 9426
law 10217
subst 10210 2364 6155 10216 10218
subst 9446 10204 10132 10209 10219
subst 9446 10132 10126 10142 10220
subst 9446 10126 9447 10203 10221
subst 9446 9447 9427 10124 10222
mp 9428 9443 10223
mp 2365 2968 10224
intro 10225
= 9429 64
imp 2802 191
imp 2723 10228
imp 3835 191
= 25 591
imp 10231 89
all 10232
imp 10233 89
= 1133 994
imp 1247 1835
imp 10236 89
imp 10237 89
imp 10235 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10234 10252
imp 10253 89
imp 10230 10254
imp 10255 89
imp 10256 191
imp 3835 10257
all 10258
spec 1860 127 2968
spec 10259 112 10260
spec 10229 17 10261
mp 1560 10262 2968
mp 2328 10263 2968
subst 6942 17 0 10264 6950
* 0 5
= 9765 10266
imp 2945 191
imp 2890 10268
spec 10259 373 10260
spec 10269 5 10270
= 128 633
imp 10272 89
all 10273
imp 10274 89
= 2355 5
imp 10276 89
all 10277
imp 10278 89
imp 10279 3829
imp 2723 10280
spec 3842 112 3844
spec 10281 373 10282
mp 1560 10283 2968
spec 102 112 2968
mp 10275 10284 10285
mp 1672 10271 10286
mp 2353 10287 2968
subst 5786 5 0 10288 5794
* 0 633
= 10290 1
= 1 10266
spec 49 1 2968
refl 48
law 10294
subst 10292 48 0 10293 10295
* 0 6158
spec 49 6158 2968
= 10290 48
* 0 373
refl 10300
law 10301
subst 10299 373 6158 6218 10302
subst 10291 10297 0 10298 10303
subst 10291 0 48 10296 10304
subst 10267 0 5 10289 10305
subst 10227 0 17 10265 10306
mp 2365 2968 10307
intro 10308
mp 9424 10226 10309
intro 10310
dne 10311
intro 10312
intro 10313
intro 10314
gen 10315
gen 10316
gen 10317
gen 10318
gen 10319
mp 2373 9423 10320
intro 10321
imp 1865 89
= 1002 5
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
= 8 274
imp 10329 89
all 10330
imp 10331 89
imp 10328 10332
spec 1416 112 2968
spec 10333 17 10334
mp 10323 10335 2968
= 5932 2364
imp 1001 6881
imp 10338 89
imp 10339 89
imp 254 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
all 10349
spec 988 127 2968
= 5945 9429
* 861 127
= 10353 9435
imp 1099 89
all 10355
spec 988 17 2968
* 1038 274
* 127 861
= 10358 10359
= 69 193
imp 10361 89
all 10362
= 59 0
imp 10364 89
spec 198 59 2968
= 0 59
= 0 1
imp 10368 89
imp 235 10369
spec 189 0 2968
spec 10370 59 10371
= 231 148
imp 10373 89
all 10374
imp 10375 89
imp 235 10376
imp 565 10377
spec 326 5 2968
spec 10378 1 10379
imp 9360 235
spec 1826 584 2968
spec 10381 5 10382
mp 1920 10383 2968
mp 319 10380 10384
imp 7904 235
spec 1826 112 2968
spec 10386 1 10387
mp 1099 10388 2968
mp 235 10385 10389
mp 323 10372 10390
= 1 69
refl 59
law 10393
subst 10392 59 0 2968 10394
mp 10367 10391 10395
intro 10396
mp 10365 10366 10397
* 1003 584
* 274 1038
= 10399 10400
* 10399 193
* 10400 193
= 10402 10403
* 1143 591
* 10405 193
* 584 1003
* 10407 193
= 10406 10408
= 10405 10407
imp 10409 10410
* 1611 762
* 10412 193
= 10413 221
= 10412 5
imp 10414 10415
all 10416
spec 229 10399 2968
spec 10417 10400 10418
spec 10411 1 10419
* 10405 1
* 10407 1
= 10421 10422
* 10405 421
= 10424 1
* 69 584
* 1003 10426
* 10400 69
* 421 591
* 1143 10429
= 10430 1
* 1003 112
* 1143 127
= 10433 1
* 6253 5
* 10435 274
* 10432 17
* 10437 584
= 10438 1
* 5 8032
* 274 591
* 17 10441
* 5 10442
+ 10440 10443
* 10407 421
= 1 10445
= 10445 1
+ 274 10441
* 10448 3804
* 584 762
+ 584 10450
* 10451 3815
= 10452 1
* 274 3804
* 10441 3804
+ 10454 10455
* 584 3815
* 10450 3815
+ 10457 10458
= 10459 1
+ 10440 10455
* 112 584
* 17 10462
+ 10463 10458
+ 10463 1
= 10464 10465
= 10458 1
* 17 591
* 5 10468
* 274 10469
* 17 6727
* 584 10471
= 10472 1
* 274 10468
* 5 10474
* 584 6727
* 17 10476
= 10477 70
= 10476 1
* 8032 591
* 10462 1
* 112 9067
= 10481 10482
spec 8358 274 8359
spec 10483 591 10484
* 8387 591
* 584 112
* 10487 762
* 1 762
= 10488 10489
= 9067 6849
spec 66 274 2968
spec 10491 17 10492
refl 10486
law 10494
subst 10490 8387 8032 10493 10495
= 1 10488
* 10487 1
* 584 328
= 10498 10499
* 9069 1
* 591 59
= 10501 10502
all 10503
spec 86 274 2968
spec 10504 17 10505
spec 10500 591 10506
subst 10497 10486 10474 10507 10495
subst 10479 10486 10480 10496 10508
subst 10479 10480 10442 10485 10509
refl 10475
law 10511
subst 10478 10474 10442 10510 10512
* 275 10468
= 9058 9068
spec 8338 274 8339
spec 10515 10468 10516
* 6245 10468
* 4962 6727
* 1 6727
= 10519 10520
spec 10491 5 10492
refl 10518
law 10523
subst 10521 6245 275 10522 10524
= 1 10519
* 4962 1
* 584 70
= 10527 10528
spec 10504 5 10505
spec 10529 10468 10530
subst 10526 10518 10470 10531 10524
subst 10473 10518 10514 10525 10532
subst 10473 10514 10475 10517 10533
subst 10473 10475 10443 10513 10534
* 591 3804
* 274 10536
* 762 3815
* 584 10538
= 10539 9067
= 10538 1
* 591 17
* 5 10542
* 762 112
* 17 10544
= 10545 70
* 762 1
= 10547 10489
spec 66 591 2968
spec 10548 17 10549
refl 10543
law 10551
subst 10546 10542 10468 10550 10552
* 830 17
* 17 762
* 10555 1
* 17 10547
= 10556 10557
spec 8338 591 8339
spec 10558 17 10559
* 9069 17
* 762 17
* 10562 112
= 10563 2648
spec 10548 5 10549
refl 10561
law 10566
subst 10564 9069 830 10565 10567
= 1 10563
* 10562 1
* 762 70
= 10570 10571
* 5252 1
* 795 59
= 10573 10574
all 10575
spec 86 591 2968
spec 10576 5 10577
spec 10572 17 10578
subst 10569 10561 10536 10579 10567
subst 10541 10561 10554 10568 10580
subst 10541 10554 10543 10560 10581
subst 10541 10543 10469 10553 10582
refl 10537
law 10584
subst 10540 10536 10469 10583 10585
* 10450 1
* 584 10547
= 10587 10588
spec 10504 591 10505
spec 10589 3804 10590
subst 10467 10537 10470 10586 10591
subst 10467 10470 10443 10535 10592
refl 10461
law 10594
subst 10466 10455 10443 10593 10595
+ 1 10458
= 10459 10597
= 10457 1
* 5 8387
* 17 10487
= 10601 70
refl 10600
law 10603
subst 10602 8387 8032 10493 10604
* 275 17
spec 10515 17 10516
* 6245 17
* 4962 112
= 10609 2648
refl 10608
law 10611
subst 10610 6245 275 10522 10612
= 1 10609
spec 10529 17 10530
subst 10614 10608 10454 10615 10612
subst 10599 10608 10606 10613 10616
subst 10599 10606 10600 10607 10617
subst 10599 10600 10440 10605 10618
refl 10456
law 10620
subst 10598 10454 10440 10619 10621
subst 10460 10461 10444 10596 10622
* 10451 1
+ 9067 10587
= 10624 10625
* 4373 1
+ 5493 59
= 10627 10628
all 10629
spec 80 274 2968
spec 10630 10441 10631
spec 10626 3804 10632
subst 10453 10456 10444 10623 10633
* 10448 69
* 10451 421
= 10636 10624
refl 10635
law 10638
subst 10637 69 3804 8347 10639
* 1 421
= 10445 10641
= 10407 1
* 274 9026
+ 51 762
* 584 10645
= 10646 1
* 274 51
+ 10648 10441
* 584 51
+ 10650 10450
+ 1 10450
= 10651 10652
spec 53 274 2968
refl 10649
law 10655
subst 10653 10648 274 10654 10656
* 584 231
+ 10650 9067
= 10658 10659
* 591 8
+ 9069 5493
= 10661 10662
all 10663
spec 74 274 2968
spec 10664 51 10665
spec 10660 591 10666
subst 10647 10649 10448 10657 10667
= 10407 9067
= 1003 1
+ 1 762
= 3790 10671
spec 15 591 2968
spec 10672 51 10673
= 1 2382
= 2382 1
+ 762 0
s 10677
= 10678 193
add0 591
law 10680
refl 8941
law 10682
subst 10679 8940 591 10681 10683
addS 591 0
law 10685
subst 10676 8941 1038 10684 10686
refl 7944
law 10688
subst 10675 7944 1038 10687 10689
subst 10670 7944 9026 10674 10690
refl 10400
law 10692
subst 10669 1038 9026 10691 10693
subst 10643 10644 10448 10668 10694
refl 10428
law 10696
subst 10642 10400 10448 10695 10697
subst 10447 10635 10449 10640 10698
subst 10447 10449 10444 10634 10699
subst 10446 10428 10444 10700 10697
+ 3804 10469
* 10702 274
+ 3815 10471
* 10704 584
= 10705 1
* 3804 274
* 10469 274
+ 10707 10708
* 3815 584
* 10471 584
+ 10710 10711
= 10712 1
+ 10440 10708
+ 10463 10711
= 10715 10465
= 10711 1
* 10468 274
* 5 10718
* 6727 584
* 17 10720
= 10721 70
= 10720 1
* 17 6126
* 762 584
* 112 10725
= 10726 328
spec 10548 274 10549
refl 10724
law 10729
subst 10727 6126 10441 10728 10730
* 6727 1
* 112 10547
= 10732 10733
spec 8358 591 8359
spec 10734 274 10735
subst 10723 10724 10442 10731 10736
refl 10719
law 10738
subst 10722 10718 10442 10737 10739
* 10471 1
* 17 10732
= 10741 10742
spec 8338 10468 8339
spec 10743 274 10744
subst 10717 10719 10443 10740 10745
refl 10714
law 10747
subst 10716 10708 10443 10746 10748
+ 1 10711
= 10712 10750
spec 8334 274 8340
refl 10709
law 10753
subst 10751 10707 10440 10752 10754
subst 10713 10714 10444 10749 10755
* 10704 1
+ 8332 10741
= 10757 10758
+ 4948 5
* 10760 1
* 4948 1
+ 10762 59
= 10761 10763
all 10764
spec 80 3804 2968
spec 10765 10469 10766
spec 10759 274 10767
subst 10706 10709 10444 10756 10768
= 10438 6849
= 10437 1
+ 17 10468
* 10772 5
+ 112 6727
* 10774 17
= 10775 1
* 10468 5
+ 69 10777
* 6727 17
+ 421 10779
= 10780 1
+ 3804 10777
+ 3815 10779
= 10783 4998
= 10779 1
* 17 830
* 112 10555
= 10787 1
* 3804 591
spec 8334 591 8340
* 69 591
* 421 762
= 10792 10489
refl 10791
law 10794
subst 10793 69 3804 8347 10795
= 1 10792
spec 8354 591 8360
subst 10797 10791 10786 10798 10795
subst 10788 10791 10789 10796 10799
subst 10788 10789 10469 10790 10800
* 17 9069
* 112 10562
= 10803 328
refl 10802
law 10805
subst 10804 9069 830 10565 10806
spec 10734 5 10735
subst 10785 10802 10786 10807 10808
subst 10785 10786 10469 10801 10809
refl 10782
law 10811
subst 10784 10777 10469 10810 10812
+ 1 10779
= 10780 10814
refl 10778
law 10816
subst 10815 69 3804 8347 10817
subst 10781 10782 10702 10813 10818
* 10774 1
+ 328 10732
= 10820 10821
spec 9098 10468 9099
spec 10822 5 10823
subst 10776 10778 10702 10819 10824
= 10437 4989
= 10432 1
* 9026 17
* 10645 112
= 10829 1
+ 6164 10542
+ 7570 10544
= 10832 1
+ 17 10542
+ 112 10544
= 10835 113
refl 10834
law 10837
subst 10836 10542 10468 10550 10838
+ 1 10544
= 10832 10840
refl 10831
law 10842
subst 10841 6164 17 9119 10843
subst 10833 10834 10772 10839 10844
* 10645 1
+ 55 10547
= 10846 10847
spec 6187 591 6188
spec 10848 17 10849
subst 10830 10831 10772 10845 10850
= 10432 2648
refl 6253
law 10853
subst 10852 1038 9026 10691 10854
subst 10827 10828 10772 10851 10855
refl 10435
law 10857
subst 10826 6253 10772 10856 10858
subst 10771 10773 10702 10825 10859
refl 10436
law 10861
subst 10770 10435 10702 10860 10862
subst 10439 10703 10444 10769 10863
subst 10439 10444 10428 10701 10864
= 1 10438
* 1611 274
s 10867
+ 10868 1
= 10869 1689
imp 10870 89
all 10871
imp 10872 89
+ 1694 10867
= 17 10874
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 10873 10879
imp 10880 89
imp 10881 89
imp 1686 10882
imp 10883 89
imp 10884 89
imp 254 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
* 1576 584
s 10894
+ 10895 1
= 10896 1760
imp 10897 89
all 10898
imp 10899 89
+ 1765 10894
= 17 10901
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
imp 10900 10906
imp 10907 89
imp 10908 89
imp 1757 10909
imp 10910 89
imp 10911 89
imp 254 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
+ 1038 127
= 10921 1003
+ 2021 1
= 10923 1003
imp 10924 89
all 10925
imp 10926 89
= 274 0
imp 10927 10928
= 3157 1143
imp 10930 89
all 10931
imp 10932 89
= 8532 1257
= 1002 8654
imp 10935 89
all 10936
imp 10937 89
+ 8659 274
= 17 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10938 10944
imp 10945 89
imp 10946 89
imp 8651 10947
imp 10948 89
imp 10949 89
imp 254 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
* 59 795
= 10959 17
imp 10960 89
imp 1099 10961
imp 10962 89
imp 10963 89
imp 8568 10964
imp 10965 89
imp 10966 89
imp 10958 10967
imp 10968 89
imp 10969 89
imp 10934 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10933 10984
imp 10985 89
imp 10929 10986
imp 10987 89
+ 1687 1
= 10989 1143
imp 10990 89
all 10991
imp 10992 89
= 584 0
imp 10993 10994
= 3280 1611
imp 10996 89
all 10997
imp 10998 89
= 8643 1220
= 1002 8760
imp 11001 89
all 11002
imp 11003 89
+ 8765 274
= 17 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 11004 11010
imp 11011 89
imp 11012 89
imp 8757 11013
imp 11014 89
imp 11015 89
imp 254 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
* 59 994
= 11025 17
imp 11026 89
imp 1099 11027
imp 11028 89
imp 11029 89
imp 8679 11030
imp 11031 89
imp 11032 89
imp 11024 11033
imp 11034 89
imp 11035 89
imp 11000 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 10999 11050
imp 11051 89
imp 10995 11052
imp 11053 89
+ 1003 274
= 11055 1143
* 1257 591
s 11057
+ 11058 1
= 11059 9718
imp 11060 89
all 11061
imp 11062 89
+ 9723 11057
= 17 11064
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
imp 11063 11069
imp 11070 89
imp 11071 89
imp 9715 11072
imp 11073 89
imp 11074 89
imp 254 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
* 10432 1
* 11084 584
= 11085 10433
imp 10348 11086
imp 10920 11087
imp 11083 11088
imp 11056 11089
imp 11054 11090
+ 1758 1
= 11092 1611
imp 11093 89
all 11094
imp 11095 89
= 591 0
imp 11096 11097
= 3398 1576
imp 11099 89
all 11100
imp 11101 89
= 8749 3176
= 169 4720
imp 11104 89
all 11105
imp 11106 89
imp 11107 924
all 11108
all 11109
s 4272
* 11111 5
s 11112
= 1002 11113
imp 11114 89
all 11115
imp 11116 89
* 1 11113
+ 11118 274
= 17 11119
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
imp 11117 11124
imp 11125 89
imp 11126 89
imp 11110 11127
imp 11128 89
imp 11129 89
imp 254 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
* 59 1135
= 11139 17
imp 11140 89
imp 1099 11141
imp 11142 89
imp 11143 89
imp 8785 11144
imp 11145 89
imp 11146 89
imp 11138 11147
imp 11148 89
imp 11149 89
imp 11103 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11102 11164
imp 11165 89
imp 11098 11166
imp 11167 89
+ 1143 584
= 11169 1611
* 1220 762
s 11171
+ 11172 1
= 11173 8448
imp 11174 89
all 11175
imp 11176 89
+ 8453 11171
= 17 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11177 11183
imp 11184 89
imp 11185 89
imp 8445 11186
imp 11187 89
imp 11188 89
imp 254 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 1142 5078
imp 11198 89
imp 11199 89
imp 254 11200
imp 11201 89
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
= 8604 10867
imp 11208 11209
imp 9853 11210
imp 11197 11211
imp 11170 11212
imp 11168 11213
all 11214
+ 9716 1
= 11216 1576
imp 11217 89
all 11218
imp 11219 89
= 762 0
imp 11220 11221
= 4251 1257
imp 11223 89
all 11224
imp 11225 89
+ 3176 112
= 11227 3299
= 169 8220
imp 11229 89
all 11230
imp 11231 89
imp 11232 924
all 11233
all 11234
s 4515
* 11236 5
s 11237
= 1002 11238
imp 11239 89
all 11240
imp 11241 89
* 1 11238
+ 11243 274
= 17 11244
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
imp 11242 11249
imp 11250 89
imp 11251 89
imp 11235 11252
imp 11253 89
imp 11254 89
imp 254 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
= 634 11113
imp 11264 89
all 11265
imp 11266 89
+ 11118 127
= 17 11268
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 11267 11273
imp 11274 89
imp 11275 89
imp 11110 11276
imp 11277 89
imp 11278 89
imp 254 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
* 59 1256
= 11288 17
imp 11289 89
imp 1099 11290
imp 11291 89
imp 11292 89
imp 11287 11293
imp 11294 89
imp 11295 89
imp 11263 11296
imp 11297 89
imp 11298 89
imp 11228 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 11226 11313
imp 11314 89
imp 11222 11315
imp 11316 89
+ 1611 591
= 11318 1576
imp 9360 1286
imp 8473 11320
imp 9935 11321
imp 11319 11322
imp 11317 11323
all 11324
all 11325
+ 8446 1
= 11327 1257
imp 11328 89
all 11329
imp 11330 89
= 795 0
imp 11331 11332
= 4494 1220
imp 11334 89
all 11335
imp 11336 89
+ 3299 112
= 11338 3417
s 4712
= 169 11340
imp 11341 89
all 11342
imp 11343 89
imp 11344 924
all 11345
all 11346
s 4720
* 11348 5
s 11349
= 1002 11350
imp 11351 89
all 11352
imp 11353 89
* 1 11350
+ 11355 274
= 17 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 11354 11361
imp 11362 89
imp 11363 89
imp 11347 11364
imp 11365 89
imp 11366 89
imp 254 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
= 634 11238
imp 11376 89
all 11377
imp 11378 89
+ 11243 127
= 17 11380
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
imp 11379 11385
imp 11386 89
imp 11387 89
imp 11235 11388
imp 11389 89
imp 11390 89
imp 254 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
* 59 1219
= 11400 17
imp 11401 89
imp 1099 11402
imp 11403 89
imp 11404 89
imp 11399 11405
imp 11406 89
imp 11407 89
imp 11375 11408
imp 11409 89
imp 11410 89
imp 11339 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11337 11425
imp 11426 89
imp 11333 11427
imp 11428 89
imp 1099 10960
imp 8568 11430
imp 10958 11431
imp 10934 11432
imp 11429 11433
all 11434
all 11435
all 11436
+ 8541 1
= 11438 1220
imp 11439 89
all 11440
imp 11441 89
imp 11442 1202
= 4701 3176
imp 11444 89
all 11445
imp 11446 89
+ 3417 112
= 11448 4272
s 8212
= 169 11450
imp 11451 89
all 11452
imp 11453 89
imp 11454 924
all 11455
all 11456
s 8220
* 11458 5
s 11459
= 1002 11460
imp 11461 89
all 11462
imp 11463 89
* 1 11460
+ 11465 274
= 17 11466
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
imp 11464 11471
imp 11472 89
imp 11473 89
imp 11457 11474
imp 11475 89
imp 11476 89
imp 254 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
= 634 11350
imp 11486 89
all 11487
imp 11488 89
+ 11355 127
= 17 11490
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 11489 11495
imp 11496 89
imp 11497 89
imp 11347 11498
imp 11499 89
imp 11500 89
imp 254 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 11509 1290
imp 11510 89
imp 11511 89
imp 11485 11512
imp 11513 89
imp 11514 89
imp 11449 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 11447 11529
imp 11530 89
imp 11443 11531
imp 11532 89
imp 8679 1543
imp 11024 11534
imp 11000 11535
imp 11533 11536
all 11537
all 11538
all 11539
all 11540
+ 8652 1
= 11542 584
imp 11543 89
all 11544
imp 11545 89
imp 11546 1202
= 1204 3299
imp 11548 89
all 11549
imp 11550 89
= 1209 4515
v n23
s 11553
= 169 11554
imp 11555 89
all 11556
imp 11557 89
imp 11558 924
all 11559
all 11560
s 11340
* 11562 5
s 11563
= 1002 11564
imp 11565 89
all 11566
imp 11567 89
* 1 11564
+ 11569 274
= 17 11570
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
imp 11568 11575
imp 11576 89
imp 11577 89
imp 11561 11578
imp 11579 89
imp 11580 89
imp 254 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
imp 11589 1293
imp 11590 89
imp 11591 89
imp 11552 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11551 11606
imp 11607 89
imp 11547 11608
imp 11609 89
= 1133 3176
imp 11138 1544
imp 11611 11612
imp 11610 11613
all 11614
all 11615
all 11616
all 11617
all 11618
spec 1553 1003 2968
spec 11619 1038 11620
spec 11541 274 11621
spec 11437 127 11622
spec 11326 10432 11623
spec 11215 6253 11624
spec 11091 5 11625
mp 10988 11626 2968
= 11055 1
s 9969
+ 762 274
s 11630
= 11631 193
refl 11629
law 11633
subst 11632 9969 762 2968 11634
+ 127 591
+ 51 11636
= 1 11631
= 11631 1
+ 11636 51
+ 274 762
+ 11641 51
= 11642 1
+ 127 9026
+ 274 231
+ 51 2355
= 11645 11646
+ 584 8
+ 5 1204
= 11648 11649
all 11650
spec 34 127 2968
spec 11651 51 11652
spec 11647 591 11653
+ 127 7944
+ 274 2382
= 11656 2355
refl 11655
law 11658
subst 11657 7944 9026 10674 11659
+ 11641 1
+ 274 3790
= 11661 11662
= 5372 11648
all 11664
spec 23 127 2968
spec 11665 591 11666
spec 11663 51 11667
subst 11643 11655 11644 11660 11668
subst 11643 11644 11637 11654 11669
s 11636
= 1 11642
+ 11636 0
s 11673
+ 11641 0
s 11675
= 11676 193
add0 11636
law 11678
refl 11674
law 11680
subst 11677 11673 11636 11679 11681
addS 11636 0
law 11683
subst 11643 11674 11671 11682 11684
refl 11640
law 11686
subst 11672 11640 11671 11685 11687
spec 10672 127 10673
subst 11632 9969 11636 11689 11634
subst 11639 11671 11640 11688 11690
subst 11639 11640 11637 11670 11691
subst 11638 11629 11637 11692 11634
+ 9026 127
+ 10645 274
= 11695 1
+ 51 9969
+ 51 11630
= 11698 231
refl 11697
law 11700
subst 11699 9969 11636 11689 11701
+ 10645 1
+ 51 3790
= 11703 11704
+ 6183 1
= 11706 9589
all 11707
spec 23 51 2968
spec 11708 591 11709
spec 11705 127 11710
subst 11696 11697 11637 11702 11711
+ 1 274
= 11055 11713
refl 10921
law 11715
subst 11714 1038 9026 10691 11716
subst 11628 11694 11637 11712 11717
subst 11628 11637 11629 11693 11718
subst 11628 11629 1003 11635 11719
mp 10922 11627 11720
= 2719 1578
imp 11722 89
all 11723
imp 11724 89
+ 1583 584
= 17 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 11725 11731
imp 11732 89
imp 11733 89
imp 1575 11734
imp 11735 89
imp 11736 89
imp 254 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
= 737 1259
imp 11746 89
all 11747
imp 11748 89
+ 1264 112
= 17 11750
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 11749 11755
imp 11756 89
imp 11757 89
imp 1255 11758
imp 11759 89
imp 11760 89
imp 254 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
* 1257 112
s 11770
+ 11771 1
= 11772 9718
imp 11773 89
all 11774
imp 11775 89
+ 9723 11770
= 17 11777
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 11776 11782
imp 11783 89
imp 11784 89
imp 9715 11785
imp 11786 89
imp 11787 89
imp 254 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11769 11796
spec 984 762 2968
spec 11797 112 11798
mp 11745 11799 2968
mp 10920 11721 11800
= 737 1578
imp 11802 89
all 11803
imp 11804 89
+ 1583 112
= 17 11806
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 11805 11811
imp 11812 89
imp 11813 89
imp 1575 11814
imp 11815 89
imp 11816 89
imp 254 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
* 1576 112
s 11826
+ 11827 1
= 11828 1760
imp 11829 89
all 11830
imp 11831 89
+ 1765 11826
= 17 11833
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 11832 11838
imp 11839 89
imp 11840 89
imp 1757 11841
imp 11842 89
imp 11843 89
imp 254 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 11825 11852
spec 984 591 2968
spec 11853 17 11854
mp 1896 11855 2968
mp 10893 11801 11856
mp 1065 11857 2968
subst 10866 10436 10432 11858 10862
subst 10434 10436 10428 10865 11859
* 1143 1
= 10430 11861
= 9969 762
imp 3856 10994
imp 3887 11030
imp 11865 89
imp 11866 89
imp 3326 11867
imp 11868 89
imp 11869 89
imp 3863 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
imp 3861 11884
imp 11885 89
imp 11864 11886
imp 11887 89
imp 4180 11097
imp 4212 11144
imp 11890 89
imp 11891 89
imp 3444 11892
imp 11893 89
imp 11894 89
imp 4188 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 4186 11909
imp 11910 89
imp 11889 11911
imp 11912 89
= 11630 795
= 1197 1259
imp 11915 89
all 11916
imp 11917 89
+ 1264 591
= 17 11919
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 11918 11924
imp 11925 89
imp 11926 89
imp 1255 11927
imp 11928 89
imp 11929 89
imp 254 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
* 328 591
= 11939 127
imp 10348 11940
imp 11745 11941
imp 11938 11942
imp 11914 11943
imp 11913 11944
imp 4387 11221
imp 4419 11293
imp 11947 89
imp 11948 89
imp 4299 11949
imp 11950 89
imp 11951 89
imp 4395 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 4393 11966
imp 11967 89
imp 11946 11968
imp 11969 89
+ 795 584
= 11971 994
= 3157 1222
imp 11973 89
all 11974
imp 11975 89
+ 1227 762
= 17 11977
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
imp 11976 11982
imp 11983 89
imp 11984 89
imp 1218 11985
imp 11986 89
imp 11987 89
imp 254 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
= 1285 274
imp 11208 11997
imp 1284 11998
imp 11996 11999
imp 11972 12000
imp 11970 12001
all 12002
imp 4628 11332
imp 4660 11405
imp 12005 89
imp 12006 89
imp 4542 12007
imp 12008 89
imp 12009 89
imp 4636 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 4634 12024
imp 12025 89
imp 12004 12026
imp 12027 89
+ 994 591
= 12029 1135
imp 9360 10960
imp 3688 12031
imp 3203 12032
imp 12030 12033
imp 12028 12034
all 12035
all 12036
= 994 0
imp 8128 12038
* 59 1248
= 12040 17
imp 12041 89
imp 1099 12042
imp 12043 89
imp 12044 89
imp 8160 12045
imp 12046 89
imp 12047 89
imp 4747 12048
imp 12049 89
imp 12050 89
imp 8136 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 8134 12065
imp 12066 89
imp 12039 12067
imp 12068 89
imp 1099 11026
imp 3887 12070
imp 3326 12071
imp 3863 12072
imp 12069 12073
all 12074
all 12075
all 12076
= 8201 1219
imp 12078 89
all 12079
imp 12080 89
imp 12081 1202
+ 1219 1
= 12083 1248
imp 12084 89
all 12085
imp 12086 89
+ 3168 112
= 12088 3291
= 634 4722
imp 12090 89
all 12091
imp 12092 89
+ 4727 127
= 17 12094
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 12093 12099
imp 12100 89
imp 12101 89
imp 4719 12102
imp 12103 89
imp 12104 89
imp 254 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 12113 1290
imp 12114 89
imp 12115 89
imp 8247 12116
imp 12117 89
imp 12118 89
imp 12089 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
imp 12087 12133
imp 12134 89
imp 12082 12135
imp 12136 89
imp 4212 1543
imp 3444 12138
imp 4188 12139
imp 12137 12140
all 12141
all 12142
all 12143
all 12144
+ 3299 1
= 12146 584
imp 12147 89
all 12148
imp 12149 89
imp 12150 1202
= 1204 1211
imp 12152 89
all 12153
imp 12154 89
= 1209 3409
= 169 11553
imp 12157 89
all 12158
imp 12159 89
imp 12160 924
all 12161
all 12162
* 11340 5
s 12164
= 1002 12165
imp 12166 89
all 12167
imp 12168 89
* 1 12165
+ 12170 274
= 17 12171
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
imp 12169 12176
imp 12177 89
imp 12178 89
imp 12163 12179
imp 12180 89
imp 12181 89
imp 254 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12190 1293
imp 12191 89
imp 12192 89
imp 12156 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12155 12207
imp 12208 89
imp 12151 12209
imp 12210 89
= 1133 1248
imp 4299 1544
imp 12212 12213
imp 12211 12214
all 12215
all 12216
all 12217
all 12218
all 12219
spec 1553 762 2968
spec 12220 591 12221
spec 12145 584 12222
spec 12077 127 12223
spec 12037 112 12224
spec 12003 17 12225
spec 11945 5 12226
mp 11888 12227 2968
mp 11863 12228 2968
mp 11745 12229 2968
mp 1896 12230 2968
mp 1065 12231 2968
refl 10427
law 12233
subst 11862 10426 112 12232 12234
subst 10431 10432 10428 11860 12235
* 5 5491
* 17 10450
* 5 12238
+ 12237 12239
= 1 10430
* 10645 12237
+ 51 795
* 17 5587
* 12243 12244
= 12245 1
* 51 12237
* 762 12237
+ 12247 12248
* 51 12244
* 795 12244
+ 12250 12251
= 12252 1
+ 12237 12248
+ 12244 12251
+ 12244 1
= 12255 12256
= 12251 1
* 762 5491
* 5 12259
* 795 5587
* 17 12261
= 12262 70
= 12261 1
* 17 10725
* 795 591
* 112 12266
= 12267 328
* 795 1
* 1 795
= 12269 12270
spec 66 762 2968
spec 12271 584 12272
refl 12265
law 12274
subst 12268 10725 10450 12273 12275
* 10555 584
* 112 795
* 12278 1
* 112 12269
= 12279 12280
spec 8358 762 8359
spec 12281 584 12282
* 10562 584
* 795 112
* 12285 591
= 12286 5494
spec 12271 17 12272
refl 12284
law 12289
subst 12287 10562 10555 12288 12290
= 1 12286
* 12285 1
* 795 328
= 12293 12294
* 994 5
* 12296 1
* 994 59
= 12297 12298
all 12299
spec 86 762 2968
spec 12300 17 12301
spec 12295 584 12302
subst 12292 12284 12259 12303 12290
subst 12264 12284 12277 12291 12304
subst 12264 12277 12265 12283 12305
subst 12264 12265 12238 12276 12306
refl 12260
law 12308
subst 12263 12259 12238 12307 12309
* 2618 5491
* 17 795
* 12312 1
* 17 12269
= 12313 12314
spec 8338 762 8339
spec 12315 5491 12316
* 5238 5491
* 795 17
* 12319 5587
* 1 5587
= 12320 12321
spec 12271 5 12272
refl 12318
law 12324
subst 12322 5238 2618 12323 12325
= 1 12320
* 12319 1
* 795 70
= 12328 12329
spec 12300 5 12301
spec 12330 5491 12331
subst 12327 12318 12248 12332 12325
subst 12258 12318 12311 12326 12333
subst 12258 12311 12260 12317 12334
subst 12258 12260 12239 12310 12335
refl 12254
law 12337
subst 12257 12248 12239 12336 12338
+ 1 12251
= 12252 12340
spec 56 12237 2968
refl 12249
law 12343
subst 12341 12247 12237 12342 12344
subst 12253 12254 12240 12339 12345
* 12243 1
+ 55 12269
= 12347 12348
spec 6187 762 6188
spec 12349 12237 12350
subst 12246 12249 12240 12346 12351
* 10645 10426
* 12243 10429
= 12354 12347
= 10429 1
* 3804 584
spec 8334 584 8340
= 10429 5494
refl 10426
law 12360
subst 12359 69 3804 8347 12361
subst 12356 12357 12237 12358 12362
refl 12353
law 12364
subst 12355 10426 12237 12363 12365
* 1 10429
= 10430 12367
= 1143 1
+ 1 795
= 4182 12370
spec 15 762 2968
spec 12371 51 12372
= 1 2422
= 2422 1
+ 795 0
s 12376
= 12377 193
add0 762
law 12379
refl 10678
law 12381
subst 12378 10677 762 12380 12382
addS 762 0
law 12384
subst 12375 10678 1003 12383 12385
refl 2382
law 12387
subst 12374 2382 1003 12386 12388
subst 12369 2382 10645 12373 12389
subst 12368 1003 10645 12390 12234
subst 10431 12353 12242 12366 12391
subst 10431 12242 12240 12352 12392
subst 12241 10427 12240 12393 12234
* 10451 3804
* 591 795
+ 591 12396
* 12397 3815
= 12398 1
* 584 3804
* 10450 3804
+ 12400 12401
* 591 3815
* 12396 3815
+ 12403 12404
= 12405 1
+ 12237 12401
+ 12244 12404
= 12408 12256
= 12404 1
* 5 10555
* 584 12411
* 17 12278
* 591 12413
= 12414 1
* 584 10555
* 5 12416
* 591 12278
* 17 12418
= 12419 70
= 12418 1
* 5491 762
spec 9078 762 9079
* 4962 762
* 4926 795
= 12425 12270
refl 12424
law 12427
subst 12426 4962 5491 5497 12428
= 1 12425
* 4926 1
* 591 328
= 12431 12432
* 5238 1
* 762 59
= 12434 12435
all 12436
spec 86 584 2968
spec 12437 17 12438
spec 12433 762 12439
subst 12430 12424 12416 12440 12428
subst 12421 12424 12422 12429 12441
subst 12421 12422 12238 12423 12442
refl 12417
law 12444
subst 12420 12416 12238 12443 12445
* 2570 10555
* 10468 1
* 17 5493
= 12448 12449
spec 8338 584 8339
spec 12450 10555 12451
* 8398 10555
* 10542 12278
* 1 12278
= 12454 12455
spec 5495 5 5496
refl 12453
law 12458
subst 12456 8398 2570 12457 12459
= 1 12454
* 10542 1
* 591 70
= 12462 12463
spec 12437 5 12438
spec 12464 10555 12465
subst 12461 12453 12412 12466 12459
subst 12415 12453 12447 12460 12467
subst 12415 12447 12417 12452 12468
subst 12415 12417 12239 12446 12469
* 762 3804
* 584 12471
* 795 3815
* 591 12473
= 12474 5493
= 12473 1
* 5 10562
* 17 12285
= 12478 70
refl 12477
law 12480
subst 12479 10562 10555 12288 12481
* 2618 17
spec 12315 17 12316
* 5238 17
* 12319 112
= 12486 2648
refl 12485
law 12488
subst 12487 5238 2618 12323 12489
= 1 12486
spec 12330 17 12331
subst 12491 12485 12471 12492 12489
subst 12476 12485 12483 12490 12493
subst 12476 12483 12477 12484 12494
subst 12476 12477 12411 12482 12495
refl 12472
law 12497
subst 12475 12471 12411 12496 12498
* 12396 1
* 591 12269
= 12500 12501
spec 12437 762 12438
spec 12502 3804 12503
subst 12410 12472 12412 12499 12504
subst 12410 12412 12239 12470 12505
refl 12407
law 12507
subst 12409 12401 12239 12506 12508
+ 1 12404
= 12405 12510
= 12403 1
* 5 4962
* 17 4926
= 12514 70
refl 12513
law 12516
subst 12515 4962 5491 5497 12517
* 2570 17
spec 12450 17 12451
* 8398 17
* 10542 112
= 12522 2648
refl 12521
law 12524
subst 12523 8398 2570 12457 12525
= 1 12522
spec 12464 17 12465
subst 12527 12521 12400 12528 12525
subst 12512 12521 12519 12526 12529
subst 12512 12519 12513 12520 12530
subst 12512 12513 12237 12518 12531
refl 12402
law 12533
subst 12511 12400 12237 12532 12534
subst 12406 12407 12240 12509 12535
* 12397 1
+ 5493 12500
= 12537 12538
* 4614 1
+ 10547 59
= 12540 12541
all 12542
spec 80 584 2968
spec 12543 10450 12544
spec 12539 3804 12545
subst 12399 12402 12240 12536 12546
* 10451 69
* 12397 421
= 12549 12537
refl 12548
law 12551
subst 12550 69 3804 8347 12552
= 10424 10641
= 10405 1
* 10645 584
* 12243 591
= 12557 1
* 51 584
+ 12559 10725
* 51 591
+ 12561 12266
= 12562 1
+ 584 10725
+ 591 12266
= 12565 3658
refl 12564
law 12567
subst 12566 10725 10450 12273 12568
+ 1 12266
= 12562 12570
spec 56 584 2968
refl 12560
law 12573
subst 12571 12559 584 12572 12574
subst 12563 12564 10451 12569 12575
spec 12349 584 12350
subst 12558 12560 10451 12576 12577
= 10405 5494
refl 10399
law 12580
subst 12579 1003 10645 12390 12581
subst 12555 12556 10451 12578 12582
* 10399 69
refl 12584
law 12585
subst 12554 10399 10451 12583 12586
subst 10425 12548 12395 12553 12587
subst 10425 12395 12240 12547 12588
subst 10425 12240 10427 12394 12589
subst 10425 10427 10428 12236 12590
subst 10423 69 193 2968 12591
mp 10404 10420 12592
mp 10401 2968 12593
intro 12594
gen 12595
mp 10363 10398 12596
intro 12597
dne 12598
mp 10360 2968 12599
intro 12600
gen 12601
mp 10356 10357 12602
intro 12603
dne 12604
mp 10354 2968 12605
intro 12606
gen 12607
mp 10350 10351 12608
intro 12609
dne 12610
mp 10352 2968 12611
intro 12612
gen 12613
mp 10350 10351 12614
intro 12615
dne 12616
mp 10337 2968 12617
intro 12618
gen 12619
mp 1869 10336 12620
intro 12621
dne 12622
mp 2290 2968 12623
intro 12624
= 643 2364
imp 2191 191
imp 1560 12627
= 2719 17
imp 12629 89
all 12630
imp 12631 89
imp 12632 191
= 25 584
imp 12634 89
all 12635
imp 12636 89
= 1133 795
imp 2754 1835
imp 12639 89
imp 12640 89
imp 12638 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12637 12655
imp 12656 89
imp 12633 12657
imp 12658 89
imp 12659 191
imp 12632 12660
all 12661
spec 1860 112 2968
spec 12662 17 12663
spec 12628 5 12664
mp 1865 12665 2968
mp 1944 12666 2968
subst 5786 5 0 12667 5794
* 633 0
* 1 373
= 12669 12670
imp 1748 191
imp 1785 1721
imp 12673 89
imp 12674 89
imp 1750 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 639 12689
imp 12690 89
imp 12672 12691
imp 12692 89
imp 12693 191
imp 1748 12694
= 9698 17
imp 12696 89
all 12697
imp 12698 89
imp 12699 191
= 25 861
imp 12701 89
all 12702
imp 12703 89
= 1133 1143
imp 9743 1835
imp 12706 89
imp 12707 89
imp 12705 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12704 12722
imp 12723 89
imp 12700 12724
imp 12725 89
imp 12726 191
imp 12699 12727
all 12728
spec 1860 373 2968
spec 12729 168 12730
spec 12695 1 12731
= 1744 6
imp 12733 89
all 12734
imp 12735 89
imp 10327 12736
spec 175 373 2968
spec 12737 17 12738
mp 1865 12739 2968
mp 2077 12732 12740
mp 2287 12741 2968
subst 5270 1 0 12742 5291
= 12669 1
* 0 168
= 1 10300
= 10300 1
+ 51 17
* 0 12748
spec 49 12748 2968
= 10300 48
= 373 1
+ 17 51
spec 10195 51 10196
= 1 6194
= 6194 1
+ 17 0
s 12757
= 6203 193
add0 17
law 12760
refl 12758
law 12762
subst 12759 12757 17 12761 12763
addS 17 0
law 12765
subst 12756 12758 168 12764 12766
refl 12753
law 12768
subst 12755 12753 168 12767 12769
subst 12752 12753 12748 12754 12770
refl 12745
law 12772
subst 12751 168 12748 12771 12773
subst 12747 12749 0 12750 12774
subst 12746 12745 0 12775 12773
* 6158 0
mul0 6158
law 12778
* 1 0
= 12669 12780
* 373 0
refl 12782
law 12783
subst 12781 373 6158 6218 12784
subst 12744 12777 0 12779 12785
subst 12744 0 12745 12776 12786
subst 12671 0 1 12743 12787
subst 12626 0 5 12668 12788
mp 2290 2968 12789
intro 12790
mp 10323 12625 12791
intro 12792
dne 12793
intro 12794
intro 12795
gen 12796
gen 12797
gen 12798
gen 12799
mp 2296 10322 12800
intro 12801
= 64 8015
= 2719 1005
imp 12804 89
all 12805
imp 12806 89
+ 1010 584
= 17 12808
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
imp 12807 12813
imp 12814 89
imp 12815 89
imp 1001 12816
imp 12817 89
imp 12818 89
imp 254 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 12824 89
all 12825
imp 12826 89
imp 11208 6332
imp 1170 12828
imp 9360 104
imp 1638 12830
all 12831
spec 1541 274 2968
spec 12832 5 12833
spec 12829 112 12834
mp 1194 12835 2968
mp 12827 12836 2968
subst 5786 5 112 12837 5794
= 6019 8015
imp 1201 2297
imp 1284 2304
imp 12841 89
imp 12842 89
imp 1247 12843
imp 12844 89
imp 12845 89
imp 1210 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
imp 1208 12860
imp 12861 89
imp 12840 12862
imp 12863 89
imp 3712 104
imp 8059 12865
imp 3856 1561
imp 3887 1644
imp 12868 89
imp 12869 89
imp 3326 12870
imp 12871 89
imp 12872 89
imp 3863 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 3861 12887
imp 12888 89
imp 12867 12889
imp 12890 89
imp 3911 104
imp 12891 12892
all 12893
imp 4850 1561
imp 3444 1923
imp 12896 89
imp 12897 89
imp 4856 12898
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 4855 12912
imp 12913 89
imp 12895 12914
imp 12915 89
imp 4877 104
imp 12916 12917
all 12918
all 12919
spec 1974 584 2968
spec 12920 274 12921
spec 12894 1 12922
spec 12866 17 12923
mp 2244 12924 2968
mp 12864 12925 2968
subst 5270 1 17 12926 5291
refl 421
law 12928
subst 12839 17 1 12927 12929
subst 12803 112 5 12838 12930
subst 6437 59 421 12931 2968
intro 12932
mp 2245 2968 2968
intro 12934
intro 12935
mp 2247 2968 12936
intro 12937
dne 12938
mp 2245 12933 12939
intro 12940
mp 2244 2968 2968
intro 12942
intro 12943
mp 2247 2968 12944
intro 12945
dne 12946
mp 2244 12941 12947
intro 12948
mp 2248 2968 2968
intro 12950
intro 12951
mp 2250 2968 12952
intro 12953
dne 12954
mp 2248 12949 12955
intro 12956
mp 1194 2968 2968
intro 12958
intro 12959
mp 2250 2968 12960
intro 12961
dne 12962
mp 1194 12957 12963
intro 12964
mp 2251 12965 2968
mp 7943 2968 12966
intro 12967
gen 12968
mp 2253 2968 12969
intro 12970
dne 12971
mp 7908 2968 12972
intro 12973
gen 12974
mp 2256 2968 12975
intro 12976
dne 12977
intro 12978
intro 12979
intro 12980
gen 12981
gen 12982
gen 12983
gen 12984
gen 12985
mp 2265 12802 12986
intro 12987
imp 362 354
spec 206 5 2968
spec 12989 1 12990
mp 200 12991 2968
imp 1870 444
imp 132 191
imp 12994 89
imp 12993 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
spec 12998 1 2968
intro 2968
mp 2210 2968 13002
mp 117 2968 2968
intro 13004
dne 13005
intro 13006
mp 2211 13003 13007
intro 13008
mp 2214 13001 13009
intro 13010
mp 13000 2968 13011
intro 13012
gen 13013
mp 203 12992 13014
intro 13015
dne 13016
mp 2217 2968 13017
intro 13018
= 5344 5
imp 204 13020
imp 108 990
imp 13022 89
imp 13021 13023
imp 13024 89
spec 2215 0 2968
= 5346 1
spec 214 1 2968
spec 213 5 13028
mp 204 13029 2968
mp 108 13030 2968
subst 13027 1 5 13031 5350
intro 13032
mp 13021 2968 13033
refl 0
law 13035
intro 13036
mp 13022 13034 13037
intro 13038
mp 13025 13026 13039
intro 13040
mp 2217 2968 13041
intro 13042
mp 200 13019 13043
intro 13044
dne 13045
gen 13046
gen 13047
mp 2219 12988 13048
intro 13049
spec 988 1 2968
imp 2802 2193
imp 13052 89
imp 13053 89
imp 1065 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 1969 89
all 13066
= 1002 17
imp 13068 89
all 13069
imp 13070 89
imp 13071 191
= 25 274
imp 13073 89
all 13074
imp 13075 89
= 1133 762
imp 1603 1835
imp 13078 89
imp 13079 89
imp 13077 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 13076 13094
imp 13095 89
imp 13072 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
spec 2141 17 2968
spec 13101 5 13102
imp 2513 89
all 13104
imp 13105 89
= 421 59
imp 13107 89
imp 2802 13108
imp 13109 89
imp 13110 89
imp 1065 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
spec 13104 59 2968
= 1002 1074
imp 13121 89
all 13122
imp 13123 89
+ 1079 274
= 17 13125
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 13124 13130
imp 13131 89
imp 13132 89
imp 1072 13133
imp 13134 89
imp 13135 89
imp 254 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
= 69 70
imp 13145 89
imp 2191 13146
imp 13147 89
imp 13148 89
imp 13144 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
spec 13117 5 2968
= 59 59
imp 13156 89
imp 1969 13157
imp 13158 89
imp 13159 89
imp 1537 13160
imp 13161 89
spec 13152 1 2968
mp 1537 2968 2968
mp 1969 2968 2968
mp 13156 13165 10394
intro 13166
mp 13159 13164 13167
intro 13168
mp 13162 13163 13169
intro 13170
mp 13154 13155 13171
intro 13172
mp 13119 13120 13173
intro 13174
mp 13106 2968 13175
intro 13176
gen 13177
mp 13067 13103 13178
intro 13179
dne 13180
mp 13065 2968 13181
intro 13182
gen 13183
mp 987 13051 13184
intro 13185
dne 13186
gen 13187
gen 13188
mp 2209 13050 13189
intro 13190
+ 3017 1
= 13192 17
imp 13193 89
all 13194
imp 13195 89
imp 13196 191
= 25 373
imp 13198 89
all 13199
imp 13200 89
= 1133 861
= 1002 2023
imp 13203 89
all 13204
imp 13205 89
+ 2028 274
= 17 13207
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
imp 13206 13212
imp 13213 89
imp 13214 89
imp 2020 13215
imp 13216 89
imp 13217 89
imp 254 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
imp 13226 1835
imp 13227 89
imp 13228 89
imp 13202 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13201 13243
imp 13244 89
imp 13197 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
all 13250
imp 2141 13251
all 13252
imp 319 191
= 25 0
imp 13255 89
all 13256
imp 13257 89
= 1133 0
= 1002 241
imp 13260 89
all 13261
imp 13262 89
+ 246 274
= 17 13264
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
imp 13263 13269
imp 13270 89
imp 13271 89
imp 927 13272
imp 13273 89
imp 13274 89
imp 254 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 13283 1835
imp 13284 89
imp 13285 89
imp 13259 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
all 13298
imp 13299 89
imp 13258 13300
imp 13301 89
imp 13254 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
all 13307
ind 2141
imp 235 990
imp 216 89
all 13311
imp 13312 89
= 992 0
imp 13283 1108
imp 13315 89
imp 13316 89
imp 13314 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
imp 13313 13331
imp 13332 89
imp 13310 13333
imp 13334 89
spec 13305 0 2968
imp 235 13335
spec 1131 0 2968
spec 13337 1 13338
imp 10369 235
imp 97 13340
spec 210 0 2968
spec 13341 1 13342
spec 97 1 2968
mp 97 13343 13344
subst 191 0 1 2968 13036
mp 191 2968 13346
intro 13347
mp 10369 13345 13348
mp 235 13339 13349
mp 13335 13336 13350
intro 13351
mp 13307 2968 13352
intro 13353
imp 235 1331
imp 13283 1980
imp 13356 89
imp 13357 89
imp 13314 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 13313 13372
imp 13373 89
imp 13355 13374
imp 13375 89
spec 13305 51 2968
subst 5270 1 0 2968 5291
spec 1412 0 2968
subst 13376 0 1 13378 13379
mp 13376 13377 13380
intro 13381
mp 13307 2968 13382
intro 13383
mp 192 13354 13384
intro 13385
dne 13386
gen 13387
mp 13308 13309 13388
spec 198 1 2968
mp 192 13390 2968
= 2073 112
imp 13392 89
all 13393
imp 13394 89
imp 13395 191
= 113 633
imp 13397 89
all 13398
imp 13399 89
= 1871 1038
imp 2107 1948
imp 13402 89
imp 13403 89
imp 13401 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
imp 13400 13418
imp 13419 89
imp 13396 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 7237 191
= 25 127
imp 13427 89
all 13428
imp 13429 89
= 1133 591
imp 1896 1835
imp 13432 89
imp 13433 89
imp 13431 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
imp 13430 13448
imp 13449 89
imp 13426 13450
imp 13451 89
imp 13452 89
all 13453
spec 13101 1 2968
= 1744 127
imp 13456 89
all 13457
imp 13458 89
imp 13459 191
= 128 635
imp 13461 89
all 13462
imp 13463 89
= 1567 1003
imp 1785 2170
imp 13466 89
imp 13467 89
imp 13465 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 13464 13482
imp 13483 89
imp 13460 13484
imp 13485 89
imp 13486 89
all 13487
imp 13488 89
= 1002 373
imp 13490 89
all 13491
imp 13492 89
imp 13493 191
= 737 274
imp 13495 89
all 13496
imp 13497 89
= 2012 762
imp 1603 2051
imp 13500 89
imp 13501 89
imp 13499 13502
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13498 13516
imp 13517 89
imp 13494 13518
imp 13519 89
imp 13520 89
all 13521
imp 12659 89
all 13523
imp 13524 89
spec 13525 6 2968
= 9698 274
imp 13527 89
all 13528
imp 13529 89
imp 13530 191
= 2355 861
imp 13532 89
all 13533
imp 13534 89
= 2729 1143
imp 9743 2781
imp 13537 89
imp 13538 89
imp 13536 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
imp 13550 89
all 13551
imp 13552 89
imp 13535 13553
imp 13554 89
imp 13531 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 13459 216
imp 1638 1792
imp 13562 89
imp 13563 89
imp 1785 13564
imp 13565 89
imp 13566 89
imp 13465 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 13464 13581
imp 13582 89
imp 13561 13583
imp 13584 89
spec 13558 8 2968
= 9698 5
imp 13587 89
all 13588
imp 13589 89
imp 13590 9640
= 8 861
imp 13592 89
all 13593
imp 13594 89
= 992 1143
imp 1065 9648
imp 13597 89
imp 13598 89
imp 9743 13599
imp 13600 89
imp 13601 89
imp 13596 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 13595 13616
imp 13617 89
imp 13591 13618
imp 13619 89
subst 5489 112 168 2968 5671
= 1002 112
imp 13622 89
all 13623
imp 13624 89
imp 13625 1561
= 113 274
imp 13627 89
all 13628
imp 13629 89
= 1871 762
imp 1603 1923
imp 13632 89
imp 13633 89
imp 13631 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
imp 13630 13648
imp 13649 89
imp 13626 13650
imp 13651 89
imp 7845 2297
imp 2754 2307
imp 13654 89
imp 13655 89
imp 7851 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 7850 13670
imp 13671 89
imp 13653 13672
imp 13673 89
= 2719 633
imp 13675 89
all 13676
imp 13677 89
imp 13678 191
= 634 584
imp 13680 89
all 13681
imp 13682 89
= 1678 795
imp 2754 1721
imp 13685 89
imp 13686 89
imp 13684 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
imp 13683 13701
imp 13702 89
imp 13679 13703
imp 13704 89
= 9698 633
imp 13706 89
all 13707
imp 13708 89
imp 13709 13255
= 634 861
imp 13711 89
all 13712
imp 13713 89
= 1678 1143
* 59 5853
= 13716 17
imp 13717 89
imp 1099 13718
imp 13719 89
imp 13720 89
imp 1714 13721
imp 13722 89
imp 13723 89
imp 9743 13724
imp 13725 89
imp 13726 89
imp 13715 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
all 13739
imp 13740 89
imp 13714 13741
imp 13742 89
imp 13710 13743
imp 13744 89
imp 13705 13745
imp 13674 13746
= 1197 274
imp 13748 89
all 13749
imp 13750 89
imp 13751 1561
= 2355 591
imp 13753 89
all 13754
imp 13755 89
= 2729 994
imp 2778 1644
imp 13758 89
imp 13759 89
imp 1247 13760
imp 13761 89
imp 13762 89
imp 13757 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13756 13777
imp 13778 89
imp 13752 13779
imp 13780 89
= 1197 635
imp 13782 89
all 13783
imp 13784 89
imp 13785 191
= 1002 591
imp 13787 89
all 13788
imp 13789 89
= 2896 994
imp 1247 2924
imp 13792 89
imp 13793 89
imp 13791 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
imp 13790 13808
imp 13809 89
imp 13786 13810
imp 13811 89
= 9794 635
imp 13813 89
all 13814
imp 13815 89
imp 13816 216
= 1002 1038
imp 13818 89
all 13819
imp 13820 89
= 2896 1611
imp 2921 1792
imp 13823 89
imp 13824 89
imp 9829 13825
imp 13826 89
imp 13827 89
imp 13822 13828
imp 13829 89
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
imp 13821 13842
imp 13843 89
imp 13817 13844
imp 13845 89
imp 13812 13846
imp 13781 13847
all 13848
spec 10113 17 10114
spec 13849 5 13850
spec 13747 1 13851
mp 13652 13852 2968
mp 13520 13853 2968
subst 13620 168 112 13621 13854
mp 13585 13586 13855
intro 13856
mp 13560 2968 13857
intro 13858
gen 13859
mp 13522 13526 13860
intro 13861
dne 13862
mp 13489 2968 13863
intro 13864
gen 13865
mp 13454 13455 13866
intro 13867
dne 13868
mp 13425 2968 13869
intro 13870
gen 13871
mp 196 13391 13872
intro 13873
dne 13874
mp 13250 2968 13875
intro 13876
+ 278 1
= 13878 5
imp 13879 89
all 13880
imp 13881 89
imp 13882 1331
= 8 168
imp 13884 89
all 13885
imp 13886 89
= 992 635
imp 5504 924
all 13889
all 13890
= 1002 5510
imp 13892 89
all 13893
imp 13894 89
+ 5515 274
= 17 13896
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
imp 13895 13901
imp 13902 89
imp 13903 89
imp 13891 13904
imp 13905 89
imp 13906 89
imp 254 13907
imp 13908 89
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
all 13913
imp 13914 89
imp 13915 1980
imp 13916 89
imp 13917 89
imp 13888 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
imp 13887 13932
imp 13933 89
imp 13883 13934
imp 13935 89
spec 13248 51 2968
= 13192 5
imp 13938 89
all 13939
imp 13940 89
imp 13941 1331
= 8 373
imp 13943 89
all 13944
imp 13945 89
= 992 861
imp 13226 1980
imp 13948 89
imp 13949 89
imp 13947 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13946 13964
imp 13965 89
imp 13942 13966
imp 13967 89
spec 1412 6 2968
subst 13968 0 1 13378 13969
mp 13936 13937 13970
intro 13971
mp 13250 2968 13972
intro 13973
mp 192 13877 13974
intro 13975
dne 13976
gen 13977
intro 13978
gen 13979
mp 13253 13389 13980
mp 2142 13191 13981
intro 13982
imp 6940 89
= 17 112
imp 13985 89
imp 7567 89
imp 13987 3271
imp 707 13988
spec 210 17 2968
spec 13989 112 13990
mp 1870 13991 10336
subst 6942 17 112 2968 6950
mp 6940 2968 13993
intro 13994
mp 13986 13992 13995
+ 633 5
= 13997 274
imp 13998 10001
+ 635 17
= 14000 584
imp 14001 10059
all 14002
= 5894 591
= 9905 1038
imp 14005 89
all 14006
imp 14007 89
imp 14008 216
= 1197 1003
imp 14010 89
all 14011
imp 14012 89
= 8437 1576
imp 8473 1792
imp 14015 89
imp 14016 89
imp 9935 14017
imp 14018 89
imp 14019 89
imp 14014 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 14013 14034
imp 14035 89
imp 14009 14036
imp 14037 89
imp 8497 14038
imp 8059 14039
imp 14004 14040
all 14041
all 14042
= 1555 762
imp 3729 1561
imp 3326 1647
imp 14046 89
imp 14047 89
imp 3735 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 3734 14062
imp 14063 89
imp 14045 14064
imp 14065 89
= 3280 633
imp 14067 89
all 14068
imp 14069 89
imp 14070 191
= 634 795
imp 14072 89
all 14073
imp 14074 89
= 1678 1256
imp 3326 1721
imp 14077 89
imp 14078 89
imp 14076 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
imp 14075 14093
imp 14094 89
imp 14071 14095
imp 14096 89
= 10923 633
imp 14098 89
all 14099
imp 14100 89
imp 14101 216
= 634 1143
imp 14103 89
all 14104
imp 14105 89
= 1678 1257
imp 10958 1795
imp 14108 89
imp 14109 89
imp 14107 14110
imp 14111 89
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 14106 14124
imp 14125 89
imp 14102 14126
imp 14127 89
imp 14097 14128
imp 14066 14129
imp 14044 14130
all 14131
all 14132
all 14133
spec 1823 127 2968
spec 14134 112 14135
spec 14043 1 14136
spec 14003 17 14137
spec 13999 5 14138
mp 2008 14139 2968
mp 2328 14140 2968
mp 2353 14141 2968
mp 9672 2968 14142
intro 14143
gen 14144
mp 2010 13996 14145
intro 14146
dne 14147
mp 2131 2968 14148
intro 14149
= 1 18
= 13 51
= 737 112
imp 14153 89
all 14154
imp 14155 89
imp 14156 1331
= 1871 584
imp 1920 1388
imp 14159 89
imp 14160 89
imp 1170 14161
imp 14162 89
imp 14163 89
imp 14158 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
all 14176
imp 14177 89
imp 5023 14178
imp 14179 89
imp 14157 14180
imp 14181 89
imp 14156 1561
imp 1170 1923
imp 14184 89
imp 14185 89
imp 14158 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 5023 14200
imp 14201 89
imp 14183 14202
imp 14203 89
= 634 127
imp 14205 89
all 14206
imp 14207 89
imp 14208 2297
= 128 127
imp 14210 89
all 14211
imp 14212 89
= 1567 591
imp 1896 2307
imp 14215 89
imp 14216 89
imp 14214 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
imp 14213 14231
imp 14232 89
imp 14209 14233
imp 14234 89
imp 14208 191
imp 1896 2170
imp 14237 89
imp 14238 89
imp 14214 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
all 14251
imp 14252 89
imp 14213 14253
imp 14254 89
imp 14236 14255
imp 14256 89
imp 14257 6332
imp 14235 14258
= 1002 274
imp 14260 89
all 14261
imp 14262 89
imp 14263 1561
= 2355 274
imp 14265 89
all 14266
imp 14267 89
= 2729 762
imp 1603 13760
imp 14270 89
imp 14271 89
imp 14269 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 14268 14286
imp 14287 89
imp 14264 14288
imp 14289 89
imp 14263 191
imp 1603 2781
imp 14292 89
imp 14293 89
imp 14269 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14268 14308
imp 14309 89
imp 14291 14310
imp 14311 89
imp 14312 104
imp 14290 14313
all 14314
= 2719 112
imp 14316 89
all 14317
imp 14318 89
imp 14319 1561
= 113 584
imp 14321 89
all 14322
imp 14323 89
= 1871 795
imp 2754 1923
imp 14326 89
imp 14327 89
imp 14325 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
imp 14324 14342
imp 14343 89
imp 14320 14344
imp 14345 89
imp 14319 191
imp 2754 1948
imp 14348 89
imp 14349 89
imp 14325 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14324 14364
imp 14365 89
imp 14347 14366
imp 14367 89
imp 14368 104
imp 14346 14369
all 14370
all 14371
spec 1974 17 2968
spec 14372 17 14373
spec 14315 5 14374
spec 14259 51 14375
= 7 127
imp 14377 89
all 14378
imp 14379 89
imp 14380 2297
= 1567 127
imp 1358 2307
imp 14383 89
imp 14384 89
imp 14382 14385
imp 14386 89
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 707 14399
imp 14400 89
imp 14381 14401
imp 14402 89
subst 14403 112 17 2968 2968
mp 14204 14376 14404
spec 2001 17 2968
mp 14182 14405 14406
subst 5786 5 51 14407 5794
= 231 51
imp 1742 191
imp 1672 14410
spec 12662 168 12663
spec 14411 1 14412
= 7 633
imp 14414 89
all 14415
imp 14416 89
subst 5489 112 17 2968 5671
spec 92 168 2968
subst 14417 17 112 14418 14419
mp 2006 14413 14420
mp 2072 14421 2968
subst 5270 1 0 14422 5291
add0 51
law 14424
subst 14409 0 1 14423 14425
subst 14152 51 5 14408 14426
refl 8
law 14428
subst 14151 8 51 14427 14429
imp 14417 1331
= 1678 127
imp 1714 1388
imp 14433 89
imp 14434 89
imp 1358 14435
imp 14436 89
imp 14437 89
imp 14432 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
all 14450
imp 14451 89
imp 3271 14452
imp 14453 89
imp 14431 14454
imp 14455 89
= 373 193
refl 168
law 14458
subst 14457 17 112 14418 14459
spec 2001 168 2968
subst 14456 168 373 14460 14461
subst 12693 51 8 14430 14462
mp 2131 2968 14463
intro 14464
mp 13984 14150 14465
intro 14466
dne 14467
mp 2131 2968 14468
intro 14469
= 13 0
= 2 0
= 113 373
imp 14473 89
all 14474
imp 14475 89
imp 707 10327
imp 1560 14477
imp 108 3829
imp 12632 14479
all 14480
spec 125 373 2968
spec 14481 17 14482
spec 14478 168 14483
mp 1865 14484 2968
spec 102 17 2968
mp 14476 14485 14486
mp 2006 14413 14487
mp 2072 14488 2968
subst 5270 1 0 14489 5291
add0 0
law 14491
subst 14472 0 1 14490 14492
subst 14471 0 5 12668 14493
subst 14151 8 0 14494 14429
= 1744 5
imp 14496 89
all 14497
imp 14498 89
imp 14499 990
= 8 635
imp 14501 89
all 14502
imp 14503 89
= 992 1003
imp 1785 1108
imp 14506 89
imp 14507 89
imp 14505 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 14504 14522
imp 14523 89
imp 14500 14524
imp 14525 89
imp 14499 14526
spec 1131 373 2968
spec 14527 168 14528
mp 2077 14529 12740
subst 12693 0 8 14495 14530
mp 2131 2968 14531
intro 14532
mp 10323 14470 14533
intro 14534
dne 14535
intro 14536
intro 14537
gen 14538
gen 14539
gen 14540
gen 14541
mp 2137 13983 14542
intro 14543
= 169 17
imp 14545 89
all 14546
imp 14547 89
imp 14548 1331
= 1133 274
imp 1194 1388
imp 14551 89
imp 14552 89
imp 1030 14553
imp 14554 89
imp 14555 89
imp 14550 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
imp 5013 14570
imp 14571 89
imp 14549 14572
imp 14573 89
* 52 51
= 14575 1
= 5346 5
= 12757 17
= 1383 5
imp 14579 14182
imp 1441 14580
imp 1537 14581
imp 1537 14582
imp 14578 14583
= 6202 112
imp 14208 1331
imp 1638 1388
imp 14587 89
imp 14588 89
imp 1896 14589
imp 14590 89
imp 14591 89
imp 14214 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 14213 14606
imp 14607 89
imp 14586 14608
imp 14609 89
imp 1384 14610
imp 1441 14611
imp 2166 14612
imp 13144 14613
imp 14585 14614
all 14615
= 6204 127
imp 14263 1331
imp 2778 1388
imp 14619 89
imp 14620 89
imp 1603 14621
imp 14622 89
imp 14623 89
imp 14269 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14268 14638
imp 14639 89
imp 14618 14640
imp 14641 89
imp 1384 14642
imp 1441 14643
imp 1065 14644
imp 1358 14645
imp 14617 14646
all 14647
all 14648
= 2719 584
imp 14650 89
all 14651
imp 14652 89
imp 14653 1331
= 1204 584
imp 14655 89
all 14656
imp 14657 89
= 1209 795
imp 1284 1388
imp 14660 89
imp 14661 89
imp 2754 14662
imp 14663 89
imp 14664 89
imp 14659 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
imp 14658 14679
imp 14680 89
imp 14654 14681
imp 14682 89
imp 1384 14683
imp 1099 14684
imp 1194 14685
imp 1030 14686
imp 14550 14687
all 14688
all 14689
all 14690
= 1197 591
imp 14692 89
all 14693
imp 14694 89
imp 14695 1202
= 3658 591
imp 14697 89
all 14698
imp 14699 89
= 3663 994
imp 3688 1290
imp 14702 89
imp 14703 89
imp 1247 14704
imp 14705 89
imp 14706 89
imp 14701 14707
imp 14708 89
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14700 14721
imp 14722 89
imp 14696 14723
imp 14724 89
imp 1196 14725
imp 1099 14726
imp 1920 14727
imp 1170 14728
imp 14158 14729
all 14730
all 14731
all 14732
all 14733
imp 7803 1202
imp 3203 1293
imp 14736 89
imp 14737 89
imp 7809 14738
imp 14739 89
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
imp 7808 14752
imp 14753 89
imp 14735 14754
imp 14755 89
imp 1196 14756
imp 1099 14757
imp 1194 14758
imp 1896 14759
imp 13431 14760
all 14761
all 14762
all 14763
all 14764
all 14765
spec 1325 5 2968
spec 14766 5 14767
spec 14734 51 14768
spec 14691 0 14769
spec 14649 1 14770
spec 14616 1 14771
spec 14584 51 14772
add0 5
law 14774
mp 14577 14773 14775
mp 952 14776 2968
mp 952 14777 2968
mp 938 14778 2968
* 9030 51
= 14780 1
= 14780 52
refl 14575
law 14783
subst 14782 52 1 9034 14784
subst 14781 52 1 9034 14785
mp 14576 14779 14786
mp 14574 2968 14787
intro 14788
gen 14789
mp 987 13051 14790
intro 14791
dne 14792
gen 14793
mp 2002 14544 14794
intro 14795
= 127 112
= 274 127
= 584 274
* 584 193
* 274 193
= 14800 14801
* 591 193
= 14803 14800
= 591 584
imp 14804 14805
* 762 193
= 14807 221
= 762 5
imp 14808 14809
all 14810
spec 229 584 2968
spec 14811 274 14812
spec 14806 1 14813
= 5493 9067
* 591 421
= 14816 1
* 274 69
* 69 274
* 421 584
= 14820 1
* 584 421
= 1 14822
= 14822 1
= 14822 9067
refl 14818
law 14826
subst 14825 69 3804 8347 14827
subst 14824 10454 10440 10619 14828
subst 14823 14818 10440 14829 14827
= 14820 6849
refl 14819
law 14832
subst 14831 69 3804 8347 14833
subst 14821 10707 10440 10752 14834
subst 14821 10440 14818 14830 14835
= 1 14820
imp 3856 10928
imp 3887 10964
imp 14839 89
imp 14840 89
imp 3326 14841
imp 14842 89
imp 14843 89
imp 3863 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 3861 14858
imp 14859 89
imp 14838 14860
imp 14861 89
imp 4180 10994
imp 4212 11030
imp 14864 89
imp 14865 89
imp 3444 14866
imp 14867 89
imp 14868 89
imp 4188 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
imp 14880 89
all 14881
imp 14882 89
imp 4186 14883
imp 14884 89
imp 14863 14885
imp 14886 89
* 328 584
= 14888 127
imp 10348 14889
imp 11745 14890
imp 11938 14891
imp 11914 14892
imp 14887 14893
imp 4387 11097
imp 4419 11144
imp 14896 89
imp 14897 89
imp 4299 14898
imp 14899 89
imp 14900 89
imp 4395 14901
imp 14902 89
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
all 14907
imp 14908 89
imp 14909 89
all 14910
imp 14911 89
imp 14912 89
all 14913
imp 14914 89
imp 4393 14915
imp 14916 89
imp 14895 14917
imp 14918 89
= 8604 274
imp 11208 14920
imp 1284 14921
imp 11996 14922
imp 11972 14923
imp 14919 14924
all 14925
imp 4628 11221
imp 4660 11293
imp 14928 89
imp 14929 89
imp 4542 14930
imp 14931 89
imp 14932 89
imp 4636 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 4634 14947
imp 14948 89
imp 14927 14949
imp 14950 89
imp 3688 11320
imp 3203 14952
imp 12030 14953
imp 14951 14954
all 14955
all 14956
imp 8128 11332
imp 8160 11405
imp 14959 89
imp 14960 89
imp 4747 14961
imp 14962 89
imp 14963 89
imp 8136 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
imp 8134 14978
imp 14979 89
imp 14958 14980
imp 14981 89
imp 3887 11430
imp 3326 14983
imp 3863 14984
imp 14982 14985
all 14986
all 14987
all 14988
spec 12145 274 12222
spec 14989 127 14990
spec 14957 112 14991
spec 14926 17 14992
spec 14894 5 14993
mp 14862 14994 2968
mp 11863 14995 2968
mp 11745 14996 2968
mp 1896 14997 2968
mp 1065 14998 2968
subst 14837 14819 112 14999 14833
subst 5490 14819 14818 14836 15000
subst 12356 112 14818 15001 12232
= 1 10429
subst 15003 10426 12237 12363 12361
= 14816 5493
* 584 69
refl 15006
law 15007
subst 15005 69 3804 8347 15008
subst 14817 12400 12237 12532 15009
subst 14817 12237 10426 15004 15010
subst 14817 10426 14818 15002 15011
subst 14815 69 193 2968 15012
mp 14802 14814 15013
mp 14799 2968 15014
intro 15015
gen 15016
mp 10363 10398 15017
intro 15018
dne 15019
mp 14798 2968 15020
intro 15021
gen 15022
mp 10356 10357 15023
intro 15024
dne 15025
mp 14797 2968 15026
intro 15027
gen 15028
mp 10350 10351 15029
intro 15030
dne 15031
mp 6940 2968 15032
intro 15033
gen 15034
mp 10350 10351 15035
intro 15036
dne 15037
mp 37 2968 15038
intro 15039
gen 15040
mp 1869 10336 15041
intro 15042
dne 15043
mp 104 2968 15044
intro 15045
spec 12628 1 12664
mp 1865 15047 2968
mp 1969 15048 2968
subst 5270 1 0 15049 5291
subst 6332 0 1 15050 12667
mp 104 2968 15051
intro 15052
mp 10323 15046 15053
intro 15054
dne 15055
intro 15056
intro 15057
gen 15058
gen 15059
gen 15060
gen 15061
mp 1975 14796 15062
intro 15063
mp 1832 2968 2968
intro 15065
intro 15066
mp 1855 2968 15067
intro 15068
dne 15069
mp 1831 15070 2968
intro 15071
intro 15072
gen 15073
gen 15074
gen 15075
mp 1861 15064 15076
intro 15077
imp 1468 235
all 15079
imp 1826 15080
all 15081
imp 1441 235
all 15083
ind 1826
spec 1443 1 2968
mp 1441 15086 2968
subst 5270 1 51 15087 5291
spec 314 0 2968
subst 235 51 1 15088 15089
intro 15090
gen 15091
mp 15084 15085 15092
imp 3047 2699
imp 15094 89
imp 15095 89
imp 254 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
= 5 378
imp 15105 89
imp 1099 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15104 15111
spec 1512 5 2968
spec 15112 1 15113
mp 1468 15114 2968
subst 5786 5 1503 2968 5794
= 231 373
imp 15117 89
all 15118
imp 15119 89
= 231 633
imp 15121 89
all 15122
imp 15123 89
= 231 640
imp 15125 89
all 15126
imp 15127 89
imp 235 15128
imp 15124 15129
spec 326 168 2968
spec 15130 1 15131
spec 314 17 2968
mp 15120 15132 15133
imp 1099 235
spec 15135 1 2968
mp 1502 15136 2968
mp 235 15134 15137
subst 235 1503 5 15116 15138
intro 15139
mp 1504 2968 2968
intro 15141
intro 15142
mp 1506 2968 15143
intro 15144
dne 15145
mp 1504 15140 15146
intro 15147
mp 1502 2968 2968
intro 15149
intro 15150
mp 1506 2968 15151
intro 15152
dne 15153
mp 1502 15148 15154
intro 15155
mp 1507 15156 2968
mp 319 2968 15157
intro 15158
gen 15159
mp 1509 15115 15160
intro 15161
dne 15162
intro 15163
gen 15164
intro 15165
gen 15166
mp 15082 15093 15167
mp 1827 15078 15168
intro 15169
imp 9702 9640
imp 2921 9648
imp 15172 89
imp 15173 89
imp 9743 15174
imp 15175 89
imp 15176 89
imp 9708 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
imp 15182 89
all 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 9707 15191
imp 15192 89
imp 15171 15193
imp 15194 89
= 9448 0
imp 9798 15196
+ 591 584
* 59 15198
= 15199 17
imp 15200 89
imp 1099 15201
imp 15202 89
imp 15203 89
imp 9853 15204
imp 15205 89
imp 15206 89
imp 9829 15207
imp 15208 89
imp 15209 89
imp 9805 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 9803 15224
imp 15225 89
imp 15197 15226
imp 15227 89
imp 14008 13314
+ 762 591
* 59 15230
= 15231 17
imp 15232 89
imp 1099 15233
imp 15234 89
imp 15235 89
imp 8473 15236
imp 15237 89
imp 15238 89
imp 9935 15239
imp 15240 89
imp 15241 89
imp 14014 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
all 15254
imp 15255 89
imp 14013 15256
imp 15257 89
imp 15229 15258
imp 15259 89
* 635 1
* 1073 15261
* 15262 992
= 15263 6253
s 10432
+ 15265 1
= 15266 5510
imp 15267 89
all 15268
imp 15269 89
+ 5515 10432
= 17 15271
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
imp 15270 15276
imp 15277 89
imp 15278 89
imp 13891 15279
imp 15280 89
imp 15281 89
imp 254 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
s 10433
+ 15291 1
= 15292 2023
imp 15293 89
all 15294
imp 15295 89
+ 2028 10433
= 17 15297
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
imp 15296 15302
imp 15303 89
imp 15304 89
imp 2020 15305
imp 15306 89
imp 15307 89
imp 254 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
+ 861 635
= 15317 1038
+ 1038 861
= 15319 1003
imp 2020 5575
imp 15321 89
imp 15322 89
imp 254 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
* 6253 1
* 15332 1786
= 15333 10432
= 1786 0
imp 10927 15335
+ 795 762
* 59 15337
= 15338 17
imp 15339 89
imp 1099 15340
imp 15341 89
imp 15342 89
imp 8568 15343
imp 15344 89
imp 15345 89
imp 10958 15346
imp 15347 89
imp 15348 89
imp 10934 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
all 15361
imp 15362 89
imp 10933 15363
imp 15364 89
imp 15336 15365
imp 15366 89
imp 15334 15367
imp 15331 15368
imp 10893 15369
imp 10920 15370
imp 15320 15371
+ 1003 1038
= 15373 1143
imp 1686 5617
imp 15375 89
imp 15376 89
imp 254 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
= 9643 10433
= 9642 0
imp 10993 15387
+ 994 795
* 59 15389
= 15390 17
imp 15391 89
imp 1099 15392
imp 15393 89
imp 15394 89
imp 8679 15395
imp 15396 89
imp 15397 89
imp 11024 15398
imp 15399 89
imp 15400 89
imp 11000 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 10999 15415
imp 15416 89
imp 15388 15417
imp 15418 89
imp 15386 15419
imp 15385 15420
imp 2921 15421
imp 11083 15422
imp 15374 15423
all 15424
+ 1143 1003
= 15426 1611
= 737 1760
imp 15428 89
all 15429
imp 15430 89
+ 1765 112
= 17 15432
imp 15433 89
all 15434
imp 15435 89
imp 15436 89
imp 15431 15437
imp 15438 89
imp 15439 89
imp 1757 15440
imp 15441 89
imp 15442 89
imp 254 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
= 15198 0
imp 11096 15452
+ 1135 994
* 59 15454
= 15455 17
imp 15456 89
imp 1099 15457
imp 15458 89
imp 15459 89
imp 8785 15460
imp 15461 89
imp 15462 89
imp 11138 15463
imp 15464 89
imp 15465 89
imp 11103 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
imp 11102 15480
imp 15481 89
imp 15453 15482
imp 15483 89
imp 15200 15484
imp 15451 15485
imp 9853 15486
imp 9829 15487
imp 15427 15488
all 15489
all 15490
= 15230 0
imp 11220 15492
+ 1256 1135
* 59 15494
= 15495 17
imp 15496 89
imp 1099 15497
imp 15498 89
imp 15499 89
imp 11287 15500
imp 15501 89
imp 15502 89
imp 11263 15503
imp 15504 89
imp 15505 89
imp 11228 15506
imp 15507 89
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
all 15518
imp 15519 89
imp 11226 15520
imp 15521 89
imp 15493 15522
imp 15523 89
imp 15232 15524
imp 1099 15525
imp 8473 15526
imp 9935 15527
imp 14014 15528
all 15529
all 15530
all 15531
imp 11331 1202
imp 11399 1290
imp 15534 89
imp 15535 89
imp 11375 15536
imp 15537 89
imp 15538 89
imp 11339 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 11337 15553
imp 15554 89
imp 15533 15555
imp 15556 89
imp 1196 15557
imp 1099 15558
imp 8568 15559
imp 10958 15560
imp 10934 15561
all 15562
all 15563
all 15564
all 15565
= 1133 1220
= 11438 584
imp 15568 89
all 15569
imp 15570 89
imp 15571 1202
= 1204 3176
imp 15573 89
all 15574
imp 15575 89
= 1209 4272
imp 11485 1293
imp 15578 89
imp 15579 89
imp 15577 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
all 15589
imp 15590 89
imp 15591 89
all 15592
imp 15593 89
imp 15576 15594
imp 15595 89
imp 15572 15596
imp 15597 89
imp 1196 15598
imp 1099 15599
imp 1194 15600
imp 11024 15601
imp 15567 15602
all 15603
all 15604
all 15605
all 15606
all 15607
spec 1325 1038 2968
spec 15608 861 15609
spec 15566 992 15610
spec 15532 635 15611
spec 15491 6253 15612
spec 15425 1073 15613
spec 15372 15261 15614
= 15319 1
+ 861 274
s 15617
+ 1038 584
s 15619
= 15620 193
refl 15618
law 15622
subst 15621 15617 591 2968 15623
+ 274 584
+ 51 15625
+ 51 15626
= 1 15620
= 15620 1
+ 15626 51
+ 584 591
+ 51 15631
+ 15632 51
= 15633 1
+ 15625 51
+ 51 15635
+ 15631 51
+ 51 15637
= 15638 231
= 15637 1
+ 274 8932
+ 584 231
+ 51 1204
= 15642 15643
+ 591 8
+ 5 3658
= 15645 15646
all 15647
spec 34 274 2968
spec 15648 51 15649
spec 15644 584 15650
+ 274 2411
+ 584 7944
= 15653 1204
refl 15652
law 15655
subst 15654 2411 8932 8938 15656
+ 15631 1
+ 584 3658
= 15658 15659
+ 4373 1
= 15661 15645
all 15662
spec 23 274 2968
spec 15663 584 15664
spec 15660 51 15665
subst 15640 15652 15641 15657 15666
subst 15640 15641 15626 15651 15667
refl 15636
law 15669
subst 15639 15635 15626 15668 15670
+ 15632 1
+ 51 15658
= 15672 15673
spec 11708 15625 11709
spec 15674 51 15675
subst 15634 15636 15627 15671 15676
s 15626
= 1 15633
+ 15626 0
s 15680
+ 15632 0
s 15682
= 15683 193
add0 15626
law 15685
refl 15681
law 15687
subst 15684 15680 15626 15686 15688
addS 15626 0
law 15690
subst 15634 15681 15678 15689 15691
refl 15630
law 15693
subst 15679 15630 15678 15692 15694
= 15619 1
+ 8932 274
+ 9026 584
= 15698 1
+ 51 9642
+ 51 15198
= 15701 231
spec 8936 274 8937
refl 15700
law 15704
subst 15702 9642 15625 15703 15705
+ 9026 1
+ 51 3658
= 15707 15708
spec 11708 584 11709
spec 15709 274 15710
subst 15699 15700 15626 15706 15711
= 15619 4893
refl 15617
law 15714
subst 15713 861 8932 8954 15715
subst 15696 15697 15626 15712 15716
subst 15621 15617 15626 15717 15623
subst 15629 15678 15630 15695 15718
subst 15629 15630 15627 15677 15719
subst 15628 15618 15627 15720 15623
+ 8932 4891
+ 9026 8932
= 15723 1
+ 584 4891
+ 51 15725
+ 591 8932
+ 51 15727
= 15728 231
= 15727 1
+ 591 231
= 15731 15708
+ 762 8
+ 5 3790
= 15733 15734
all 15735
spec 34 584 2968
spec 15736 51 15737
spec 15732 274 15738
subst 15730 15700 15626 15706 15739
refl 15726
law 15741
subst 15729 15725 15626 15740 15742
spec 15709 4891 15710
subst 15724 15726 15627 15743 15744
+ 8932 635
+ 9026 861
= 15747 15707
refl 15746
law 15749
subst 15748 635 4891 4915 15750
+ 1 861
= 15319 15752
refl 15317
law 15754
subst 15753 861 8932 8954 15755
subst 15616 15746 15722 15751 15756
subst 15616 15722 15627 15745 15757
subst 15616 15627 15618 15721 15758
subst 15616 15618 1038 15624 15759
mp 15318 15615 15760
mp 10893 15761 11856
spec 9388 5 9389
mp 1920 15763 2968
mp 15316 15762 15764
* 1143 112
s 15766
+ 15767 1
= 15768 2023
imp 15769 89
all 15770
imp 15771 89
+ 2028 15766
= 17 15773
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
imp 15772 15778
imp 15779 89
imp 15780 89
imp 2020 15781
imp 15782 89
imp 15783 89
imp 254 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
imp 15789 89
all 15790
imp 15791 89
imp 11208 15792
spec 984 274 2968
spec 15793 1 15794
mp 10348 15795 2968
mp 15290 15765 15796
* 6253 1073
* 15798 1786
= 15799 1
* 5 15261
* 15801 127
* 861 15802
* 1073 1
* 15804 112
* 635 15805
+ 15803 15806
* 17 1073
* 15808 274
* 1038 15809
* 10435 127
* 861 15811
+ 15810 15812
= 15813 1
+ 6243 7040
+ 8019 7398
= 15816 9451
= 1 762
= 1 15619
subst 15819 15617 591 2968 15715
refl 591
law 15821
subst 15818 591 15617 15820 15822
= 15816 1
+ 8032 5491
+ 17 15825
+ 17 15826
* 15618 17
* 15620 112
= 1 15829
= 15829 1
* 15627 17
+ 51 15632
* 15833 112
= 15834 1
* 15626 17
+ 6164 15836
* 15632 112
+ 7570 15838
= 15839 1
+ 17 15836
+ 112 15838
= 15842 113
= 15838 1
* 15625 17
+ 6164 15845
* 15631 112
+ 7570 15847
= 15848 1
+ 17 15845
+ 112 15847
= 15851 113
= 15847 1
+ 8387 4962
+ 10487 4926
= 15855 1
+ 8032 4962
+ 10462 4926
+ 10462 1
= 15858 15859
refl 15857
law 15861
subst 15860 4962 5491 5497 15862
= 15855 9117
refl 15854
law 15865
subst 15864 8387 8032 10493 15866
subst 15856 15857 15825 15863 15867
* 15631 1
+ 9067 5493
= 15869 15870
spec 10630 584 10631
spec 15871 17 15872
subst 15853 15854 15825 15868 15873
refl 15850
law 15875
subst 15852 15845 15825 15874 15876
+ 1 15847
= 15848 15878
refl 15846
law 15880
subst 15879 6164 17 9119 15881
subst 15849 15850 15826 15877 15882
* 15632 1
+ 55 15869
= 15884 15885
spec 6187 15625 6188
spec 15886 17 15887
subst 15844 15846 15826 15883 15888
refl 15841
law 15890
subst 15843 15836 15826 15889 15891
+ 1 15838
= 15839 15893
refl 15837
law 15895
subst 15894 6164 17 9119 15896
subst 15840 15841 15827 15892 15897
* 15833 1
+ 55 15884
= 15899 15900
spec 6187 15626 6188
spec 15901 17 15902
subst 15835 15837 15827 15898 15903
= 15829 2648
refl 15828
law 15906
subst 15905 15618 15627 15720 15907
subst 15831 15832 15827 15904 15908
subst 15830 15828 15827 15909 15907
+ 17 8032
+ 9053 15911
+ 112 10462
+ 9055 15913
= 15914 1
+ 5491 15911
+ 17 15916
+ 5587 15913
+ 112 15918
= 15919 113
= 15918 1
+ 5491 8032
+ 17 15922
+ 5587 10462
+ 112 15924
= 15925 113
+ 5587 1
+ 1 5587
= 15927 15928
spec 15 5491 2968
spec 15929 8032 15930
refl 15923
law 15932
subst 15926 15922 15825 15931 15933
+ 5587 113
+ 112 15927
= 15935 15936
* 127 762
+ 15938 8
+ 15938 1
+ 5 15940
= 15939 15941
all 15942
spec 34 5491 2968
spec 15943 17 15944
spec 15937 8032 15945
subst 15921 15923 15826 15934 15946
refl 15917
law 15948
subst 15920 15916 15826 15947 15949
+ 9055 1
= 15951 15936
+ 5887 1
= 15953 9535
all 15954
spec 23 17 2968
spec 15955 5491 15956
spec 15952 15911 15957
subst 15915 15917 15827 15950 15958
+ 9053 7040
+ 9055 7398
= 15961 15951
= 7398 1
* 4891 17
* 8932 112
= 15965 1
+ 6164 8387
+ 7570 10487
= 15968 1
+ 17 8387
+ 112 10487
= 15971 113
refl 15970
law 15973
subst 15972 8387 8032 10493 15974
+ 1 10487
= 15968 15976
refl 15967
law 15978
subst 15977 6164 17 9119 15979
subst 15969 15970 15911 15975 15980
* 8932 1
+ 55 9067
= 15982 15983
spec 6187 274 6188
spec 15984 17 15985
subst 15966 15967 15911 15981 15986
= 7398 2648
refl 7040
law 15989
subst 15988 635 4891 4915 15990
subst 15963 15964 15911 15987 15991
refl 15960
law 15993
subst 15962 7040 15911 15992 15994
+ 1 7398
= 15816 15996
refl 15815
law 15998
subst 15997 6243 9053 9134 15999
subst 15824 15960 15912 15995 16000
subst 15824 15912 15827 15959 16001
subst 15824 15827 15828 15910 16002
subst 15817 15617 591 15823 16003
* 1038 1
+ 16005 15812
= 16006 15816
= 1 15809
+ 584 635
= 16009 591
imp 3656 1202
imp 3203 14704
imp 16012 89
imp 16013 89
imp 3664 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
imp 3662 16028
imp 16029 89
imp 16011 16030
imp 16031 89
+ 591 861
= 16033 762
* 70 274
= 16035 112
imp 15331 16036
imp 1896 16037
imp 11745 16038
imp 16034 16039
imp 14862 16040
+ 762 1038
= 16042 795
= 2299 127
imp 15385 16044
imp 2778 16045
imp 11938 16046
imp 16043 16047
imp 14887 16048
all 16049
+ 795 1003
= 16051 994
imp 15451 8605
imp 1284 16053
imp 1247 16054
imp 16052 16055
imp 14919 16056
all 16057
all 16058
imp 1099 1286
imp 3688 16060
imp 3203 16061
imp 3664 16062
imp 14951 16063
all 16064
all 16065
all 16066
imp 8128 1202
imp 8160 1290
imp 16069 89
imp 16070 89
imp 4747 16071
imp 16072 89
imp 16073 89
imp 8136 16074
imp 16075 89
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
imp 8134 16088
imp 16089 89
imp 16068 16090
imp 16091 89
imp 3887 1543
imp 3326 16093
imp 3863 16094
imp 16092 16095
all 16096
all 16097
all 16098
all 16099
imp 8205 1202
imp 8247 1293
imp 16102 89
imp 16103 89
imp 8211 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
imp 8210 16118
imp 16119 89
imp 16101 16120
imp 16121 89
= 1133 1219
imp 3444 1544
imp 16123 16124
imp 16122 16125
all 16126
all 16127
all 16128
all 16129
all 16130
spec 1553 591 2968
spec 16131 584 16132
spec 16100 127 16133
spec 16067 635 16134
spec 16059 17 16135
spec 16050 5 16136
spec 16041 15261 16137
mp 16032 16138 2968
= 16033 1
subst 15819 15617 15626 15717 15715
= 16033 3658
refl 16009
law 16143
subst 16142 635 4891 4915 16144
subst 16140 15725 15626 15740 16145
subst 16140 15626 15617 16141 16146
subst 16140 15617 591 2968 16147
mp 16010 16139 16148
mp 1896 16149 2968
mp 1920 16150 2968
mp 15290 16151 15796
refl 15802
law 16153
subst 16008 15802 17 16152 16154
* 861 1
+ 8019 16156
= 16157 15816
= 1 15811
= 15617 591
imp 8431 8602
imp 8473 8609
imp 16162 89
imp 16163 89
imp 3203 16164
imp 16165 89
imp 16166 89
imp 8438 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 8436 16181
imp 16182 89
imp 16161 16183
imp 16184 89
imp 8526 1202
imp 8568 1290
imp 16187 89
imp 16188 89
imp 3326 16189
imp 16190 89
imp 16191 89
imp 8533 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
imp 8531 16206
imp 16207 89
imp 16186 16208
imp 16209 89
= 15619 762
* 15332 127
= 16212 112
imp 11208 16213
imp 10893 16214
imp 11745 16215
imp 16211 16216
imp 16210 16217
imp 8637 10928
imp 8679 10964
imp 16220 89
imp 16221 89
imp 3444 16222
imp 16223 89
imp 16224 89
imp 8644 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
all 16234
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
imp 8642 16239
imp 16240 89
imp 16219 16241
imp 16242 89
+ 1003 591
= 16244 795
= 1639 127
imp 9360 16246
imp 2921 16247
imp 11938 16248
imp 16245 16249
imp 16243 16250
all 16251
imp 8743 10994
imp 8785 11030
imp 16254 89
imp 16255 89
imp 4299 16256
imp 16257 89
imp 16258 89
imp 8750 16259
imp 16260 89
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
imp 8748 16273
imp 16274 89
imp 16253 16275
imp 16276 89
+ 1143 762
= 16278 994
imp 11825 2300
imp 9853 16280
imp 1247 16281
imp 16279 16282
imp 16277 16283
all 16284
all 16285
= 4494 1576
imp 16287 89
all 16288
imp 16289 89
imp 16290 11097
= 4251 1256
imp 16292 89
all 16293
imp 16294 89
= 11227 1211
imp 11287 11144
imp 16297 89
imp 16298 89
imp 4542 16299
imp 16300 89
imp 16301 89
imp 16296 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
all 16314
imp 16315 89
imp 16295 16316
imp 16317 89
imp 16291 16318
imp 16319 89
imp 1099 8605
imp 8473 16321
imp 3203 16322
imp 8438 16323
imp 16320 16324
all 16325
all 16326
all 16327
= 4701 1257
imp 16329 89
all 16330
imp 16331 89
imp 16332 1202
= 4494 1219
imp 16334 89
all 16335
imp 16336 89
= 11338 3168
imp 4747 15536
imp 16339 89
imp 16340 89
imp 16338 16341
imp 16342 89
imp 16343 89
all 16344
imp 16345 89
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 16337 16355
imp 16356 89
imp 16333 16357
imp 16358 89
imp 8568 1543
imp 3326 16360
imp 8533 16361
imp 16359 16362
all 16363
all 16364
all 16365
all 16366
spec 16131 861 16132
spec 16367 112 16368
spec 16328 274 16369
spec 16286 17 16370
spec 16252 1073 16371
spec 16218 1 16372
mp 16185 16373 2968
mp 16160 16374 2968
mp 1896 16375 2968
mp 15316 16376 15764
mp 10348 16377 2968
refl 15805
law 16379
subst 16159 15805 17 16378 16380
subst 16158 17 15805 16381 15999
subst 16007 17 15802 16155 16382
subst 15814 15815 6253 16004 16383
* 1 2711
* 5 869
* 1 16386
* 274 584
* 112 16388
* 5 16389
* 1 16390
* 5 10462
* 1 16392
* 1 8027
* 127 274
* 5 16395
* 1 16396
* 127 16388
* 5 16398
* 1 16399
* 5 6558
* 1 16401
+ 16400 16402
+ 16397 16403
+ 16394 16404
+ 16393 16405
+ 16391 16406
+ 16387 16407
+ 16385 16408
= 1 15813
+ 16391 16393
+ 16387 16411
+ 16385 16412
+ 16405 16413
* 17 16388
* 5 16415
* 584 591
* 274 16417
* 17 16418
* 5 16419
+ 16420 10443
+ 16416 16421
+ 10440 16422
* 17 6558
* 5 16424
* 127 16417
* 17 16426
* 5 16427
* 127 591
* 17 16429
* 5 16430
+ 16428 16431
+ 16425 16432
+ 8328 16433
+ 16423 16434
= 16435 1
+ 16393 16404
+ 16391 16437
+ 16387 16438
+ 16385 16439
+ 16394 16440
+ 16431 16422
+ 16428 16442
+ 16425 16443
+ 8328 16444
+ 10440 16445
= 16446 1
+ 16394 16439
+ 16385 16448
+ 10440 16444
+ 8328 16450
+ 8328 1
= 16451 16452
= 16450 1
+ 16394 16438
+ 16387 16455
+ 10440 16443
+ 16425 16457
+ 16425 1
= 16458 16459
= 16457 1
+ 16394 16437
+ 16391 16462
+ 10440 16442
+ 16428 16464
+ 16428 1
= 16465 16466
+ 16431 1
+ 10440 16468
+ 10440 1
+ 16431 16470
= 16469 16471
+ 10463 8
+ 5 10465
= 16473 16474
all 16475
spec 34 16394 2968
spec 16476 16393 16477
spec 16472 16404 16478
refl 16463
law 16480
subst 16467 16462 16406 16479 16481
+ 10440 16466
+ 16428 16470
= 16483 16484
spec 16476 16391 16477
spec 16485 16437 16486
subst 16461 16463 16407 16482 16487
refl 16456
law 16489
subst 16460 16455 16407 16488 16490
+ 10440 16459
+ 16425 16470
= 16492 16493
spec 16476 16387 16477
spec 16494 16438 16495
subst 16454 16456 16408 16491 16496
refl 16449
law 16498
subst 16453 16448 16408 16497 16499
+ 10440 16452
+ 8328 16470
= 16501 16502
spec 16476 16385 16477
spec 16503 16439 16504
subst 16447 16449 16409 16500 16505
+ 16404 16413
+ 16394 16507
+ 16422 16434
+ 10440 16509
= 16510 16470
= 16509 1
+ 16393 16403
+ 16391 16513
+ 16387 16514
+ 16385 16515
+ 16397 16516
+ 16431 16421
+ 16428 16518
+ 16425 16519
+ 8328 16520
+ 16416 16521
= 16522 1
+ 16397 16515
+ 16385 16524
+ 16416 16520
+ 8328 16526
= 16527 16452
= 16526 1
+ 16397 16514
+ 16387 16530
+ 16416 16519
+ 16425 16532
= 16533 16459
= 16532 1
+ 16397 16513
+ 16391 16536
+ 16416 16518
+ 16428 16538
= 16539 16466
+ 16416 16468
+ 16416 1
+ 16431 16542
= 16541 16543
* 112 16417
* 17 16545
+ 16546 8
+ 16546 1
+ 5 16548
= 16547 16549
all 16550
spec 34 16397 2968
spec 16551 16393 16552
spec 16544 16403 16553
refl 16537
law 16555
subst 16540 16536 16437 16554 16556
+ 16416 16466
+ 16428 16542
= 16558 16559
spec 16551 16391 16552
spec 16560 16513 16561
subst 16535 16537 16438 16557 16562
refl 16531
law 16564
subst 16534 16530 16438 16563 16565
+ 16416 16459
+ 16425 16542
= 16567 16568
spec 16551 16387 16552
spec 16569 16514 16570
subst 16529 16531 16439 16566 16571
refl 16525
law 16573
subst 16528 16524 16439 16572 16574
+ 16416 16452
+ 8328 16542
= 16576 16577
spec 16551 16385 16552
spec 16578 16515 16579
subst 16523 16525 16440 16575 16580
+ 16403 16413
+ 16397 16582
+ 16421 16434
+ 16416 16584
= 16585 16542
= 16584 1
+ 16393 16402
+ 16391 16588
+ 16387 16589
+ 16385 16590
+ 16400 16591
+ 16431 10443
+ 16428 16593
+ 16425 16594
+ 8328 16595
+ 16420 16596
= 16597 1
+ 16400 16590
+ 16385 16599
+ 16420 16595
+ 8328 16601
= 16602 16452
= 16601 1
+ 16400 16589
+ 16387 16605
+ 16420 16594
+ 16425 16607
= 16608 16459
= 16607 1
+ 16400 16588
+ 16391 16611
+ 16420 16593
+ 16428 16613
= 16614 16466
+ 16420 16468
+ 16420 1
+ 16431 16617
= 16616 16618
* 591 762
* 584 16620
* 112 16621
* 17 16622
+ 16623 8
+ 16623 1
+ 5 16625
= 16624 16626
all 16627
spec 34 16400 2968
spec 16628 16393 16629
spec 16619 16402 16630
refl 16612
law 16632
subst 16615 16611 16513 16631 16633
+ 16420 16466
+ 16428 16617
= 16635 16636
spec 16628 16391 16629
spec 16637 16588 16638
subst 16610 16612 16514 16634 16639
refl 16606
law 16641
subst 16609 16605 16514 16640 16642
+ 16420 16459
+ 16425 16617
= 16644 16645
spec 16628 16387 16629
spec 16646 16589 16647
subst 16604 16606 16515 16643 16648
refl 16600
law 16650
subst 16603 16599 16515 16649 16651
+ 16420 16452
+ 8328 16617
= 16653 16654
spec 16628 16385 16629
spec 16655 16590 16656
subst 16598 16600 16516 16652 16657
+ 16402 16413
+ 16400 16659
+ 10443 16434
+ 16420 16661
= 16662 16617
= 16661 1
+ 16402 16412
+ 16385 16665
+ 10443 16433
+ 8328 16667
= 16668 16452
= 16667 1
+ 16402 16411
+ 16387 16671
+ 10443 16432
+ 16425 16673
= 16674 16459
= 16673 1
+ 16402 16393
+ 16391 16677
+ 10443 16431
+ 16428 16679
= 16680 16466
+ 10443 1
+ 1 10443
= 16682 16683
spec 15 16402 2968
spec 16684 16393 16685
refl 16678
law 16687
subst 16681 16677 16588 16686 16688
+ 10443 16466
+ 16428 16682
= 16690 16691
* 112 10450
* 17 16693
+ 16694 8
+ 16694 1
+ 5 16696
= 16695 16697
all 16698
spec 34 16402 2968
spec 16699 16391 16700
spec 16692 16393 16701
subst 16676 16678 16589 16689 16702
refl 16672
law 16704
subst 16675 16671 16589 16703 16705
+ 10443 16459
+ 16425 16682
= 16707 16708
spec 16699 16387 16700
spec 16709 16411 16710
subst 16670 16672 16590 16706 16711
refl 16666
law 16713
subst 16669 16665 16590 16712 16714
+ 10443 16452
+ 8328 16682
= 16716 16717
spec 16699 16385 16700
spec 16718 16412 16719
subst 16664 16666 16591 16715 16720
refl 16660
law 16722
subst 16663 16659 16591 16721 16723
+ 16421 1
+ 16420 16682
= 16725 16726
+ 16623 5
+ 16728 1
= 16729 16624
all 16730
spec 23 16400 2968
spec 16731 16402 16732
spec 16727 16413 16733
subst 16587 16660 16592 16724 16734
subst 16587 16592 16516 16658 16735
refl 16583
law 16737
subst 16586 16582 16516 16736 16738
+ 16422 1
+ 16416 16725
= 16740 16741
+ 16546 5
+ 16743 1
= 16744 16547
all 16745
spec 23 16397 2968
spec 16746 16403 16747
spec 16742 16413 16748
subst 16512 16583 16517 16739 16749
subst 16512 16517 16440 16581 16750
refl 16508
law 16752
subst 16511 16507 16440 16751 16753
+ 16423 1
+ 10440 16740
= 16755 16756
+ 10463 5
+ 16758 1
= 16759 16473
all 16760
spec 23 16394 2968
spec 16761 16404 16762
spec 16757 16413 16763
subst 16436 16508 16441 16754 16764
subst 16436 16441 16409 16506 16765
+ 16405 15806
+ 16423 15812
= 16768 16755
= 15812 1
+ 16385 16393
* 4891 16771
+ 8328 16431
* 8932 16773
= 16774 1
+ 16387 16391
+ 16771 16776
+ 16425 16428
+ 16773 16778
= 16779 1
+ 16393 16776
+ 16385 16781
+ 16431 16778
+ 8328 16783
= 16784 16452
= 16783 1
+ 16393 16391
+ 16387 16787
+ 16431 16428
+ 16425 16789
= 16790 16459
+ 1 16431
= 16468 16792
spec 15 16393 2968
spec 16793 16391 16794
refl 16788
law 16796
subst 16791 16787 16411 16795 16797
+ 16431 16459
+ 16425 16468
= 16799 16800
* 274 762
* 112 16802
* 17 16803
+ 16804 8
+ 16804 1
+ 5 16806
= 16805 16807
all 16808
spec 34 16393 2968
spec 16809 16387 16810
spec 16801 16391 16811
subst 16786 16788 16412 16798 16812
refl 16782
law 16814
subst 16785 16781 16412 16813 16815
+ 16773 1
+ 8328 16468
= 16817 16818
* 17 869
+ 16820 5
+ 16821 1
+ 16820 8
= 16822 16823
all 16824
spec 23 16385 2968
spec 16825 16393 16826
spec 16819 16776 16827
subst 16780 16782 16413 16816 16828
* 51 16771
* 274 16771
+ 16830 16831
* 51 16773
* 584 16773
+ 16833 16834
= 16835 1
+ 16771 16831
+ 16773 16834
= 16838 16817
= 16834 1
* 274 16385
* 274 16393
+ 16841 16842
* 584 8328
* 584 16431
+ 16844 16845
= 16846 1
+ 16387 16842
+ 16425 16845
= 16849 16459
= 16845 1
* 274 16392
* 1 16852
* 584 16430
* 5 16854
= 16855 59
= 16854 1
* 274 10462
* 5 16858
* 584 16429
* 17 16860
= 16861 70
= 16860 1
* 869 584
* 6558 1
* 127 9067
= 16865 16866
* 6245 1
* 274 59
= 16868 16869
all 16870
spec 86 112 2968
spec 16871 274 16872
spec 16867 584 16873
* 5942 584
* 5961 591
= 16876 5494
spec 10491 112 10492
refl 16875
law 16879
subst 16877 5942 869 16878 16880
= 1 16876
* 5961 1
* 584 6019
= 16883 16884
spec 10504 112 10505
spec 16885 584 16886
subst 16882 16875 16858 16887 16880
subst 16863 16875 16864 16881 16888
subst 16863 16864 16389 16874 16889
refl 16859
law 16891
subst 16862 16858 16389 16890 16892
* 275 10462
spec 10515 10462 10516
* 6245 10462
* 4962 16429
* 1 16429
= 16897 16898
refl 16896
law 16900
subst 16899 6245 275 10522 16901
= 1 16897
spec 10529 10462 10530
subst 16903 16896 16852 16904 16901
subst 16857 16896 16894 16902 16905
subst 16857 16894 16859 16895 16906
subst 16857 16859 16390 16893 16907
refl 16853
law 16909
subst 16856 16852 16390 16908 16910
* 5772 16392
* 2570 1
* 5 9067
= 16913 16914
spec 85 274 8988
spec 16915 16392 16916
* 8031 16392
* 8398 16430
* 1 16430
= 16919 16920
spec 10491 1 10492
refl 16918
law 16923
subst 16921 8031 5772 16922 16924
= 1 16919
spec 10504 1 10505
spec 8401 16392 16927
subst 16926 16918 16842 16928 16924
subst 16851 16918 16912 16925 16929
subst 16851 16912 16853 16917 16930
subst 16851 16853 16391 16911 16931
refl 16848
law 16933
subst 16850 16842 16391 16932 16934
+ 1 16845
= 16846 16936
= 16844 1
* 274 2711
* 1 16939
* 584 4976
* 5 16941
= 16942 59
= 16941 1
* 5 5942
* 17 5961
= 16946 70
refl 16945
law 16948
subst 16947 5942 869 16878 16949
* 275 112
spec 10515 112 10516
* 6245 112
* 4962 127
= 16954 5735
refl 16953
law 16956
subst 16955 6245 275 10522 16957
= 1 16954
spec 10529 112 10530
subst 16959 16953 16939 16960 16957
subst 16944 16953 16951 16958 16961
subst 16944 16951 16945 16952 16962
subst 16944 16945 16386 16950 16963
refl 16940
law 16965
subst 16943 16939 16386 16964 16966
* 5772 2711
spec 16915 2711 16916
* 8031 2711
* 8398 4976
* 1 4976
= 16971 16972
refl 16970
law 16974
subst 16973 8031 5772 16922 16975
= 1 16971
spec 8401 2711 16927
subst 16977 16970 16841 16978 16975
subst 16938 16970 16968 16976 16979
subst 16938 16968 16940 16969 16980
subst 16938 16940 16387 16967 16981
refl 16843
law 16983
subst 16937 16841 16387 16982 16984
subst 16847 16848 16776 16935 16985
* 584 16452
+ 16844 9067
= 16987 16988
spec 10664 16385 10665
spec 16989 16393 16990
subst 16840 16843 16776 16986 16991
refl 16837
law 16993
subst 16839 16831 16776 16992 16994
+ 1 16834
= 16835 16996
= 16833 1
* 51 16385
* 51 16393
+ 16999 17000
* 51 8328
* 51 16431
+ 17002 17003
= 17004 1
+ 16385 17000
+ 8328 17003
= 17007 16452
spec 56 16393 2968
refl 17006
law 17010
subst 17008 17000 16393 17009 17011
+ 1 17003
= 17004 17013
spec 56 16385 2968
refl 17001
law 17016
subst 17014 16999 16385 17015 17017
subst 17005 17006 16771 17012 17018
* 51 16452
+ 17002 55
= 17020 17021
* 51 8
+ 240 55
= 17023 17024
all 17025
spec 74 51 2968
spec 17026 16385 17027
spec 17022 16393 17028
subst 16998 17001 16771 17019 17029
refl 16832
law 17031
subst 16997 16830 16771 17030 17032
subst 16836 16837 16777 16995 17033
spec 15984 16771 15985
subst 16775 16832 16777 17034 17035
subst 16775 16777 16413 16829 17036
* 4891 15805
* 8932 15811
= 17039 15982
= 15811 1
* 1 2570
+ 64 17042
* 17043 112
* 10702 127
= 17045 1
* 64 112
* 17042 112
+ 17047 17048
* 10469 127
+ 8331 17050
= 17051 1
+ 16385 17048
+ 8328 17050
= 17054 16452
= 17050 1
* 2570 112
* 1 17057
* 10468 127
* 5 17059
= 17060 59
= 17059 1
* 5 10487
* 591 127
* 17 17064
= 17065 70
spec 5495 112 5496
refl 17063
law 17068
subst 17066 10487 10462 17067 17069
spec 12450 112 12451
subst 17062 17063 16392 17070 17071
refl 17058
law 17073
subst 17061 17057 16392 17072 17074
* 10469 1
* 5 12448
= 17076 17077
spec 85 2570 8988
spec 17078 112 17079
subst 17056 17058 16393 17075 17080
refl 17053
law 17082
subst 17055 17048 16393 17081 17083
+ 1 17050
= 17051 17085
* 3804 1
* 5 70
= 17087 17088
spec 85 5 8988
spec 17089 112 17090
refl 17049
law 17092
subst 17086 17047 16385 17091 17093
subst 17052 17053 16771 17084 17094
* 10702 1
+ 17087 17076
= 17096 17097
+ 3815 5
* 17099 1
+ 8332 59
= 17100 17101
all 17102
spec 80 64 2968
spec 17103 17042 17104
spec 17098 112 17105
subst 17046 17049 16771 17095 17106
= 15811 5735
= 10435 1
+ 5 2570
* 17110 1
= 10773 1
+ 59 16913
= 10778 1
+ 64 16913
= 10782 4993
= 10777 1
* 5 6849
= 10786 1
* 64 584
spec 17089 584 17090
= 10791 5494
= 70 4989
spec 66 5 2968
spec 17123 1 17124
refl 2299
law 17126
subst 17122 59 64 17125 17127
= 1 10791
spec 8338 1 8339
spec 84 584 17130
subst 17129 2299 17118 17131 17127
subst 17119 2299 17120 17128 17132
subst 17119 17120 17042 17121 17133
= 10802 70
refl 16914
law 17136
subst 17135 9067 6849 9072 17137
spec 12450 1 12451
subst 17117 16914 17118 17138 17139
subst 17117 17118 17042 17134 17140
refl 17115
law 17142
subst 17116 16913 17042 17141 17143
+ 1 10777
= 10778 17145
refl 17113
law 17147
subst 17146 59 64 17125 17148
subst 17114 17115 17043 17144 17149
* 10772 1
+ 70 12448
= 17151 17152
spec 10182 2570 10183
spec 17153 1 17154
subst 17112 17113 17043 17150 17155
= 10435 64
= 6253 1
* 8932 5
= 10828 1
+ 240 8398
= 10831 1
+ 5 8398
= 10834 25
refl 17163
law 17165
subst 17164 8398 2570 12457 17166
+ 1 10542
= 10831 17168
refl 17161
law 17170
subst 17169 240 5 6175 17171
subst 17162 17163 17110 17167 17172
spec 9126 5 9127
subst 17160 17161 17110 17173 17174
= 6253 4989
refl 1073
law 17177
subst 17176 861 8932 8954 17178
subst 17158 17159 17110 17175 17179
refl 15804
law 17181
subst 17157 1073 17110 17180 17182
subst 17109 17111 17043 17156 17183
subst 17108 15804 17043 17184 16380
subst 17041 17044 16771 17107 17185
refl 17038
law 17187
subst 17040 15805 16771 17186 17188
* 1 15811
= 15812 17190
refl 15806
law 17192
subst 17191 635 4891 4915 17193
subst 16770 17038 16772 17189 17194
subst 16770 16772 16413 17037 17195
refl 16767
law 17197
subst 16769 15806 16413 17196 17198
+ 1 15812
= 15813 17200
= 15810 1
+ 16394 16397
* 8932 17203
+ 10440 16416
* 9026 17205
= 17206 1
+ 17203 16403
+ 17205 1
+ 10440 16542
= 17209 17210
spec 16761 16397 16762
spec 17211 16403 17212
* 51 17203
* 584 17203
+ 17214 17215
* 51 17205
* 591 17205
+ 17217 17218
= 17219 1
+ 17203 17215
+ 17205 17218
= 17222 17209
= 17218 1
+ 16402 16400
spec 16684 16400 16685
* 584 16394
* 584 16397
+ 17227 17228
* 591 10440
* 591 16416
+ 17230 17231
= 17232 1
+ 16402 17228
+ 10443 17231
= 17235 16682
= 17231 1
* 584 16396
* 1 17238
* 591 16415
* 5 17240
= 17241 59
= 17240 1
* 584 16395
* 5 17244
* 591 16388
* 17 17246
= 17247 70
= 17246 1
* 584 274
* 127 17250
* 591 584
* 274 17252
= 17253 8031
spec 5495 274 5496
refl 17251
law 17256
subst 17254 17250 16388 17255 17257
* 6558 274
* 10441 1
* 274 5493
= 17260 17261
spec 8402 584 8403
spec 17262 274 17263
* 5961 274
* 6126 584
= 17266 6849
spec 5495 127 5496
refl 17265
law 17269
subst 17267 5961 6558 17268 17270
= 1 17266
* 6126 1
* 591 8031
= 17273 17274
spec 12437 127 12438
spec 17275 274 17276
subst 17272 17265 17244 17277 17270
subst 17249 17265 17259 17271 17278
subst 17249 17259 17251 17264 17279
subst 17249 17251 16398 17258 17280
refl 17245
law 17282
subst 17248 17244 16398 17281 17283
* 2570 16395
spec 12450 16395 12451
* 8398 16395
* 10542 16388
* 1 16388
= 17288 17289
refl 17287
law 17291
subst 17290 8398 2570 12457 17292
= 1 17288
spec 12464 16395 12465
subst 17294 17287 17238 17295 17292
subst 17243 17287 17285 17293 17296
subst 17243 17285 17245 17286 17297
subst 17243 17245 16399 17284 17298
refl 17239
law 17300
subst 17242 17238 16399 17299 17301
* 6849 16396
* 830 1
* 5 5493
= 17304 17305
spec 85 584 8988
spec 17306 16396 17307
* 9067 16396
* 9069 16415
* 1 16415
= 17310 17311
refl 17309
law 17313
subst 17312 9067 6849 9072 17314
= 1 17310
spec 12437 1 12438
spec 10503 16396 17317
subst 17316 17309 17228 17318 17314
subst 17237 17309 17303 17315 17319
subst 17237 17303 17239 17308 17320
subst 17237 17239 16400 17302 17321
refl 17234
law 17323
subst 17236 17228 16400 17322 17324
+ 1 17231
= 17232 17326
= 17230 1
* 584 8027
* 1 17329
* 591 8032
* 5 17331
= 17332 59
= 17331 1
* 5 5961
= 10724 70
refl 17335
law 17337
subst 17336 5961 6558 17268 17338
* 2570 127
spec 12450 127 12451
* 8398 127
* 10542 274
= 17343 5772
refl 17342
law 17345
subst 17344 8398 2570 12457 17346
= 1 17343
spec 12464 127 12465
subst 17348 17342 17329 17349 17346
subst 17334 17342 17340 17347 17350
subst 17334 17340 17335 17341 17351
subst 17334 17335 16401 17339 17352
refl 17330
law 17354
subst 17333 17329 16401 17353 17355
* 6849 8027
spec 17306 8027 17307
* 9067 8027
* 9069 8032
* 1 8032
= 17360 17361
refl 17359
law 17363
subst 17362 9067 6849 9072 17364
= 1 17360
spec 10503 8027 17317
subst 17366 17359 17227 17367 17364
subst 17328 17359 17357 17365 17368
subst 17328 17357 17330 17358 17369
subst 17328 17330 16402 17356 17370
refl 17229
law 17372
subst 17327 17227 16402 17371 17373
subst 17233 17234 17225 17325 17374
* 591 16470
+ 17230 5493
= 17376 17377
* 762 8
+ 5238 10547
= 17379 17380
all 17381
spec 74 584 2968
spec 17382 16394 17383
spec 17378 16397 17384
subst 17224 17229 17225 17375 17385
subst 17224 17225 16403 17226 17386
refl 17221
law 17388
subst 17223 17215 16403 17387 17389
+ 1 17218
= 17219 17391
= 17217 1
* 51 16394
* 51 16397
+ 17394 17395
* 51 10440
* 51 16416
+ 17397 17398
= 17399 1
+ 16394 17395
+ 10440 17398
= 17402 16470
spec 56 16397 2968
refl 17401
law 17405
subst 17403 17395 16397 17404 17406
+ 1 17398
= 17399 17408
spec 56 16394 2968
refl 17396
law 17411
subst 17409 17394 16394 17410 17412
subst 17400 17401 17203 17407 17413
* 51 16470
+ 17397 55
= 17415 17416
spec 17026 16394 17027
spec 17417 16397 17418
subst 17393 17396 17203 17414 17419
refl 17216
law 17421
subst 17392 17214 17203 17420 17422
subst 17220 17221 17208 17390 17423
spec 9126 17203 9127
subst 17207 17216 17208 17424 17425
subst 17207 17208 16405 17213 17426
* 8932 15802
* 9026 15809
= 17429 9124
= 15809 1
* 1 275
+ 64 17432
* 17433 127
+ 3804 12237
* 17435 274
= 17436 1
* 64 127
* 17432 127
+ 17438 17439
* 12237 274
+ 10707 17441
= 17442 1
+ 16394 17439
+ 10440 17441
= 17445 16470
= 17441 1
* 275 127
* 1 17448
* 5491 274
* 5 17450
= 17451 59
= 17450 1
* 5 8029
* 17 17250
= 17455 70
spec 10491 127 10492
refl 17454
law 17458
subst 17456 8029 16395 17457 17459
spec 10515 127 10516
subst 17453 17454 16396 17460 17461
refl 17449
law 17463
subst 17452 17448 16396 17462 17464
* 12237 1
* 5 9058
= 17466 17467
spec 85 275 8988
spec 17468 127 17469
subst 17447 17449 16397 17465 17470
refl 17444
law 17472
subst 17446 17439 16397 17471 17473
+ 1 17441
= 17442 17475
spec 17089 127 17090
refl 17440
law 17478
subst 17476 17438 16394 17477 17479
subst 17443 17444 17203 17474 17480
* 17435 1
+ 17087 17466
= 17482 17483
spec 17103 17432 17104
spec 17484 127 17485
subst 17437 17440 17203 17481 17486
= 15809 5772
= 15808 1
+ 1 5772
* 5 17490
* 17 17110
= 17492 1
* 5 5772
+ 59 17494
* 17 2570
+ 69 17496
= 17497 1
+ 64 17494
+ 3804 17496
= 17500 4993
= 17496 1
* 64 274
spec 17089 274 17090
= 10426 6849
refl 1639
law 17506
subst 17505 59 64 17125 17507
= 1 10426
spec 84 274 17130
subst 17509 1639 17494 17510 17507
subst 17502 1639 17503 17508 17511
subst 17502 17503 17432 17504 17512
refl 17499
law 17514
subst 17501 17494 17432 17513 17515
+ 1 17496
= 17497 17517
refl 17495
law 17519
subst 17518 59 64 17125 17520
subst 17498 17499 17433 17516 17521
spec 10167 1 10168
spec 72 5772 17523
subst 17493 17495 17433 17522 17524
= 15808 70
= 1073 1
* 4891 1
= 17159 1
+ 55 8031
= 17161 1
+ 1 8031
= 17163 8
refl 17532
law 17534
subst 17533 8031 5772 16922 17535
+ 1 8398
= 17161 17537
spec 56 1 2968
refl 17530
law 17540
subst 17538 55 1 17539 17541
subst 17531 17532 17490 17536 17542
spec 15984 1 15985
subst 17529 17530 17490 17543 17544
= 1073 64
refl 15261
law 17547
subst 17546 635 4891 4915 17548
subst 17527 17528 17490 17545 17549
refl 15801
law 17551
subst 17526 15261 17490 17550 17552
subst 17489 17491 17433 17525 17553
subst 17488 15801 17433 17554 16154
subst 17431 17434 17203 17487 17555
refl 17428
law 17557
subst 17430 15802 17203 17556 17558
* 1 15809
= 15810 17560
refl 15803
law 17562
subst 17561 861 8932 8954 17563
subst 17202 17428 17204 17559 17564
subst 17202 17204 16405 17427 17565
refl 15807
law 17567
subst 17201 15803 16405 17566 17568
subst 15814 16767 16414 17199 17569
subst 15814 16414 16409 16766 17570
subst 16410 15807 16409 17571 17568
* 5 16388
* 1 17573
+ 17574 17042
+ 17432 17575
+ 64 17576
+ 112 127
* 17577 17578
* 17 16417
* 5 17580
+ 17581 10469
+ 12237 17582
+ 3804 17583
+ 127 274
* 17584 17585
= 17586 1
+ 16385 16394
+ 17588 16439
+ 8328 10440
+ 17590 16444
= 17591 1
+ 17590 1
= 17593 16502
spec 16825 16394 16826
spec 17594 16439 17595
subst 17592 16449 16409 16500 17596
* 64 17578
* 17576 17578
+ 17598 17599
* 3804 17585
* 17583 17585
+ 17601 17602
= 17603 1
+ 17588 17599
+ 17590 17602
= 17606 17593
= 17602 1
+ 16387 16397
+ 17609 16514
+ 16425 16416
+ 17611 16519
= 17612 1
+ 17611 1
= 17614 16568
* 112 10441
* 17 17616
+ 17617 5
+ 17618 1
+ 17617 8
= 17619 17620
all 17621
spec 23 16387 2968
spec 17622 16397 17623
spec 17615 16514 17624
subst 17613 16531 16439 16566 17625
* 17432 17578
* 17575 17578
+ 17627 17628
* 12237 17585
* 17582 17585
+ 17630 17631
= 17632 1
+ 17609 17628
+ 17611 17631
= 17635 17614
= 17631 1
+ 16391 16400
+ 17638 16588
+ 16428 16420
+ 17640 16593
= 17641 1
+ 17640 1
= 17643 16636
* 274 16620
* 112 17645
* 17 17646
+ 17647 5
+ 17648 1
+ 17647 8
= 17649 17650
all 17651
spec 23 16391 2968
spec 17652 16400 17653
spec 17644 16588 17654
subst 17642 16612 16514 16634 17655
* 17574 17578
* 17042 17578
+ 17657 17658
* 17581 17585
* 10469 17585
+ 17660 17661
= 17662 1
+ 17638 17658
+ 17640 17661
= 17665 17643
= 17661 1
* 17042 127
+ 17048 17668
+ 17050 10708
= 17670 1
+ 16393 17668
+ 16431 10708
= 17673 16468
= 10708 1
* 1 17340
= 10719 59
= 10718 1
subst 17678 17335 16401 17339 17341
refl 17676
law 17680
subst 17677 17340 16401 17679 17681
spec 17078 127 17079
subst 17675 17676 16402 17682 17683
refl 17672
law 17685
subst 17674 17668 16402 17684 17686
+ 1 10708
= 17670 17688
refl 17669
law 17690
subst 17689 17048 16393 17081 17691
subst 17671 17672 16588 17687 17692
* 10469 128
+ 17050 17076
= 17694 17695
* 10471 8
* 10471 5
+ 17698 10741
= 17697 17699
all 17700
spec 74 17042 2968
spec 17701 112 17702
spec 17696 127 17703
subst 17667 17669 16588 17693 17704
refl 17664
law 17706
subst 17666 17658 16588 17705 17707
+ 1 17661
= 17662 17709
= 17660 1
* 17574 112
* 17574 127
+ 17712 17713
* 17581 127
* 17581 274
+ 17715 17716
= 17717 1
+ 16391 17713
+ 16428 17716
= 17720 16466
= 17716 1
* 17573 127
* 1 17723
* 17580 274
* 5 17725
= 17726 59
= 17725 1
* 16388 127
* 5 17729
* 16417 274
* 17 17731
= 17732 70
= 17731 1
* 274 6558
* 584 10441
= 17736 1
* 16395 584
* 16388 1
* 274 9067
= 17739 17740
spec 8402 274 8403
spec 17741 584 17742
* 8029 584
* 17250 591
= 17745 5494
refl 17744
law 17747
subst 17746 8029 16395 17457 17748
= 1 17745
* 17250 1
* 584 8031
= 17751 17752
spec 10504 127 10505
spec 17753 584 17754
subst 17750 17744 17735 17755 17748
subst 17737 17744 17738 17749 17756
subst 17737 17738 16398 17743 17757
* 274 5961
* 584 6126
= 17760 9067
refl 17759
law 17762
subst 17761 5961 6558 17268 17763
* 16417 1
* 584 5493
= 17765 17766
spec 10504 584 10505
spec 17767 127 17768
subst 17734 17759 17735 17764 17769
subst 17734 17735 16398 17758 17770
refl 17730
law 17772
subst 17733 17729 16398 17771 17773
* 17580 1
* 17 17765
= 17775 17776
spec 8338 16388 8339
spec 17777 127 17778
subst 17728 17730 16399 17774 17779
refl 17724
law 17781
subst 17727 17723 16399 17780 17782
* 17581 1
* 5 17775
= 17784 17785
spec 85 17573 8988
spec 17786 127 17787
subst 17722 17724 16400 17783 17788
refl 17719
law 17790
subst 17721 17713 16400 17789 17791
+ 1 17716
= 17717 17793
= 17715 1
* 17573 112
* 1 17796
* 17580 127
* 5 17798
= 17799 59
= 17798 1
* 16388 112
* 5 17802
* 16417 127
* 17 17804
= 17805 70
= 17804 1
* 274 10487
* 584 17064
= 17809 9067
refl 17808
law 17811
subst 17810 10487 10462 17067 17812
spec 17767 112 17768
subst 17807 17808 16858 17813 17814
subst 17807 16858 16389 16890 17815
refl 17803
law 17817
subst 17806 17802 16389 17816 17818
spec 17777 112 17778
subst 17801 17803 16390 17819 17820
refl 17797
law 17822
subst 17800 17796 16390 17821 17823
spec 17786 112 17787
subst 17795 17797 16391 17824 17825
refl 17714
law 17827
subst 17794 17712 16391 17826 17828
subst 17718 17719 17638 17792 17829
* 17581 128
+ 17715 17784
= 17831 17832
* 112 16620
* 17 17834
* 17835 8
* 17835 5
* 17835 1
+ 17837 17838
= 17836 17839
all 17840
spec 74 17574 2968
spec 17841 112 17842
spec 17833 127 17843
subst 17711 17714 17638 17830 17844
refl 17659
law 17846
subst 17710 17657 17638 17845 17847
subst 17663 17664 17639 17708 17848
* 17582 1
+ 17784 17076
= 17850 17851
+ 17835 5
* 17853 1
+ 17838 59
= 17854 17855
all 17856
spec 80 17574 2968
spec 17857 17042 17858
spec 17852 17578 17859
subst 17637 17659 17639 17849 17860
subst 17637 17639 16514 17656 17861
refl 17634
law 17863
subst 17636 17628 16514 17862 17864
+ 1 17631
= 17632 17866
= 17630 1
* 17432 112
+ 17869 17439
* 12237 127
+ 17871 17441
= 17872 1
+ 16387 17439
+ 16425 17441
= 17875 16459
refl 17874
law 17877
subst 17876 17439 16397 17471 17878
= 17872 17475
= 17871 1
* 1 16951
* 5491 127
* 5 17883
= 17884 59
= 17883 1
subst 17886 16945 16386 16950 16952
refl 17882
law 17888
subst 17885 16951 16386 17887 17889
spec 17468 112 17469
subst 17881 17882 16387 17890 17891
refl 17870
law 17893
subst 17880 17869 16387 17892 17894
subst 17873 17874 17609 17879 17895
* 12237 128
+ 17871 17466
= 17897 17898
* 12244 8
* 12244 5
* 12244 1
+ 17901 17902
= 17900 17903
all 17904
spec 74 17432 2968
spec 17905 112 17906
spec 17899 127 17907
subst 17868 17870 17609 17896 17908
refl 17629
law 17910
subst 17867 17627 17609 17909 17911
subst 17633 17634 17610 17865 17912
* 17583 1
+ 17466 17850
= 17914 17915
+ 12244 5
* 17917 1
+ 17902 59
= 17918 17919
all 17920
spec 80 17432 2968
spec 17921 17575 17922
spec 17916 17578 17923
subst 17608 17629 17610 17913 17924
subst 17608 17610 16439 17626 17925
refl 17605
law 17927
subst 17607 17599 16439 17926 17928
+ 1 17602
= 17603 17930
= 17601 1
+ 17047 17438
+ 8331 10707
= 17934 1
+ 16385 17438
+ 8328 10707
= 17937 16452
refl 17936
law 17939
subst 17938 17438 16394 17477 17940
+ 1 10707
= 17934 17942
refl 17933
law 17944
subst 17943 17047 16385 17091 17945
subst 17935 17936 17588 17941 17946
* 3804 128
+ 8331 17087
= 17948 17949
* 3815 8
* 3815 5
+ 17952 8332
= 17951 17953
all 17954
spec 74 64 2968
spec 17955 112 17956
spec 17950 127 17957
subst 17932 17933 17588 17947 17958
refl 17600
law 17960
subst 17931 17598 17588 17959 17961
subst 17604 17605 17589 17929 17962
* 17584 1
+ 17087 17914
= 17964 17965
spec 17103 17576 17104
spec 17966 17578 17967
subst 17587 17600 17589 17963 17968
subst 17587 17589 16409 17597 17969
* 17577 992
* 17584 1786
= 17972 17964
= 2355 11713
spec 15 127 2968
spec 17974 112 17975
refl 17971
law 17977
subst 17973 992 17578 17976 17978
* 1 1786
= 15799 17980
= 15798 1
* 17110 17490
* 10772 17110
= 17984 1
+ 17433 17575
+ 17435 1
+ 12237 1
+ 3804 17988
= 17987 17989
+ 17099 1
+ 3815 8
= 17991 17992
all 17993
spec 23 64 2968
spec 17994 17432 17995
spec 17990 17575 17996
* 2570 17490
+ 17491 17998
* 10468 17110
+ 17492 18000
= 18001 1
+ 17433 17998
+ 17435 18000
= 18004 17987
= 18000 1
+ 17042 17574
+ 10469 1
+ 1 10469
= 18008 18009
spec 15 17042 2968
spec 18010 17574 18011
* 2570 5772
+ 16913 18013
* 10468 2570
+ 10777 18015
= 18016 1
+ 17042 18013
+ 10469 18015
= 18019 18008
= 18015 1
* 5 17289
* 5 16417
* 17 18023
= 18024 1
* 64 16388
spec 17089 16388 17090
* 59 16388
* 69 16417
* 1 16417
= 18029 18030
refl 18028
law 18032
subst 18031 59 64 17125 18033
= 1 18029
spec 84 16388 17130
subst 18035 18028 18022 18036 18033
subst 18025 18028 18026 18034 18037
subst 18025 18026 17574 18027 18038
* 584 5772
* 5 18040
* 591 2570
* 17 18042
= 18043 70
= 18042 1
* 1 17250
* 5 17252
= 18047 59
refl 18046
law 18049
subst 18048 17250 16388 17255 18050
* 6849 274
spec 17306 274 17307
* 9067 274
* 9069 584
= 18055 6849
refl 18054
law 18057
subst 18056 9067 6849 9072 18058
= 1 18055
spec 10503 274 17317
subst 18060 18054 18040 18061 18058
subst 18045 18054 18052 18059 18062
subst 18045 18052 18046 18053 18063
subst 18045 18046 17289 18051 18064
refl 18041
law 18066
subst 18044 18040 17289 18065 18067
spec 12450 5772 12451
subst 18021 18041 18022 18068 18069
subst 18021 18022 17574 18039 18070
refl 18018
law 18072
subst 18020 18013 17574 18071 18073
+ 1 18015
= 18016 18075
refl 18014
law 18077
subst 18076 16913 17042 17141 18078
subst 18017 18018 18007 18074 18079
* 10468 8
+ 10777 12448
= 18081 18082
* 6727 8
* 6727 5
+ 18085 10732
= 18084 18086
all 18087
spec 74 2570 2968
spec 18088 1 18089
spec 18083 5772 18090
subst 18006 18014 18007 18080 18091
subst 18006 18007 17575 18012 18092
refl 18003
law 18094
subst 18005 17998 17575 18093 18095
+ 1 18000
= 18001 18097
refl 17999
law 18099
subst 18098 17491 17433 17525 18100
subst 18002 18003 17986 18096 18101
spec 17153 17490 17154
subst 17985 17999 17986 18102 18103
subst 17985 17986 17577 17997 18104
* 17110 15261
* 10772 1073
= 18107 17151
refl 18106
law 18109
subst 18108 15261 17490 17550 18110
* 1 1073
= 15798 18112
refl 15262
law 18114
subst 18113 1073 17110 17180 18115
subst 17982 18106 17983 18111 18116
subst 17982 17983 17577 18105 18117
refl 15263
law 18119
subst 17981 15262 17577 18118 18120
subst 15800 17971 17579 17979 18121
subst 15800 17579 16409 17970 18122
subst 15800 16409 15807 17572 18123
subst 15800 15807 6253 16384 18124
mp 15264 15797 18125
mp 15260 2968 18126
intro 18127
gen 18128
mp 10350 10351 18129
intro 18130
dne 18131
mp 15228 2968 18132
intro 18133
gen 18134
mp 10350 10351 18135
intro 18136
dne 18137
mp 15195 2968 18138
intro 18139
gen 18140
mp 10350 10351 18141
intro 18142
dne 18143
intro 18144
intro 18145
intro 18146
gen 18147
gen 18148
gen 18149
gen 18150
gen 18151
mp 1824 15170 18152
intro 18153
mp 1311 2968 2968
intro 18155
intro 18156
mp 1313 2968 18157
intro 18158
dne 18159
spec 1206 112 2968
mp 1134 18161 2968
intro 18162
mp 1208 18160 18163
= 14819 112
= 14820 127
* 8015 591
= 18167 274
* 8029 762
= 18169 584
* 17250 795
= 18171 1
= 1 591
= 3280 1222
imp 18174 89
all 18175
imp 18176 89
+ 1227 795
= 17 18178
imp 18179 89
all 18180
imp 18181 89
imp 18182 89
imp 18177 18183
imp 18184 89
imp 18185 89
imp 1218 18186
imp 18187 89
imp 18188 89
imp 254 18189
imp 18190 89
imp 18191 89
all 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
= 3398 3178
imp 18198 89
all 18199
imp 18200 89
+ 3183 994
= 17 18202
imp 18203 89
all 18204
imp 18205 89
imp 18206 89
imp 18201 18207
imp 18208 89
imp 18209 89
imp 3175 18210
imp 18211 89
imp 18212 89
imp 254 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
= 737 3178
imp 18222 89
all 18223
imp 18224 89
+ 3183 112
= 17 18226
imp 18227 89
all 18228
imp 18229 89
imp 18230 89
imp 18225 18231
imp 18232 89
imp 18233 89
imp 3175 18234
imp 18235 89
imp 18236 89
imp 254 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
= 591 1
imp 18245 18246
imp 18221 18247
= 737 3301
imp 18249 89
all 18250
imp 18251 89
+ 3306 112
= 17 18253
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
imp 18252 18258
imp 18259 89
imp 18260 89
imp 3298 18261
imp 18262 89
imp 18263 89
imp 254 18264
imp 18265 89
imp 18266 89
all 18267
imp 18268 89
imp 18269 89
all 18270
imp 18271 89
imp 18272 104
imp 4212 18273
all 18274
spec 1541 994 2968
spec 18275 584 18276
spec 18248 17 18277
mp 18197 18278 2968
mp 1247 18279 2968
refl 584
law 18281
subst 18173 584 17 18280 18282
* 5772 795
= 18284 112
= 1 584
= 3157 1259
imp 18287 89
all 18288
imp 18289 89
+ 1264 762
= 17 18291
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
imp 18290 18296
imp 18297 89
imp 18298 89
imp 1255 18299
imp 18300 89
imp 18301 89
imp 254 18302
imp 18303 89
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
= 737 1222
imp 18311 89
all 18312
imp 18313 89
+ 1227 112
= 17 18315
imp 18316 89
all 18317
imp 18318 89
imp 18319 89
imp 18314 18320
imp 18321 89
imp 18322 89
imp 1218 18323
imp 18324 89
imp 18325 89
imp 254 18326
imp 18327 89
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
all 18332
imp 18333 89
imp 18334 8017
imp 18197 18335
imp 18245 104
imp 3887 18337
all 18338
spec 1541 795 2968
spec 18339 274 18340
spec 18336 5 18341
mp 18310 18342 2968
mp 1284 18343 2968
refl 274
law 18345
subst 18286 274 5 18344 18346
* 70 795
= 18348 112
= 1197 1613
imp 18350 89
all 18351
imp 18352 89
+ 1618 591
= 17 18354
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
imp 18353 18359
imp 18360 89
imp 18361 89
imp 1610 18362
imp 18363 89
imp 18364 89
imp 254 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 18370 89
all 18371
imp 18372 89
= 3157 1578
imp 18374 89
all 18375
imp 18376 89
+ 1583 762
= 17 18378
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
imp 18377 18383
imp 18384 89
imp 18385 89
imp 1575 18386
imp 18387 89
imp 18388 89
imp 254 18389
imp 18390 89
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
all 18395
imp 18396 89
imp 11825 6437
imp 18397 18398
imp 11769 104
imp 1284 18400
all 18401
spec 1541 591 2968
spec 18402 127 18403
spec 18399 1 18404
mp 18373 18405 2968
= 634 3575
imp 18407 89
all 18408
imp 18409 89
+ 3580 127
= 17 18411
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
imp 18410 18416
imp 18417 89
imp 18418 89
imp 9323 18419
imp 18420 89
imp 18421 89
imp 254 18422
imp 18423 89
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
+ 795 591
= 1209 18431
= 6195 10671
= 127 762
imp 18433 18434
= 11713 13
= 274 5
imp 18436 18437
all 18438
spec 46 112 2968
spec 18439 591 18440
spec 18435 795 18441
+ 994 127
= 18443 1
+ 994 762
= 1 18445
refl 18431
law 18447
subst 18446 18431 994 2968 18448
subst 18444 994 18431 18449 2968
mp 18432 18442 18450
subst 18430 112 591 18451 2968
mp 9360 18406 18452
subst 9454 127 1 18453 9476
subst 18349 1 127 18454 2968
subst 18285 5 274 18347 18455
subst 18172 17 584 18283 18456
intro 18457
mp 1286 2968 2968
intro 18459
intro 18460
mp 1288 2968 18461
intro 18462
dne 18463
mp 1286 18458 18464
intro 18465
mp 1099 2968 2968
intro 18467
intro 18468
mp 1288 2968 18469
intro 18470
dne 18471
mp 1099 18466 18472
intro 18473
mp 1289 2968 2968
intro 18475
intro 18476
mp 1291 2968 18477
intro 18478
dne 18479
mp 1289 18474 18480
intro 18481
mp 1284 2968 2968
intro 18483
intro 18484
mp 1291 2968 18485
intro 18486
dne 18487
mp 1284 18482 18488
intro 18489
mp 1292 2968 2968
intro 18491
intro 18492
mp 1294 2968 18493
intro 18494
dne 18495
mp 1292 18490 18496
intro 18497
mp 1247 2968 2968
intro 18499
intro 18500
mp 1294 2968 18501
intro 18502
dne 18503
mp 1247 18498 18504
intro 18505
mp 1295 2968 2968
intro 18507
intro 18508
mp 1297 2968 18509
intro 18510
dne 18511
mp 1295 18506 18512
intro 18513
mp 1210 2968 2968
intro 18515
intro 18516
mp 1297 2968 18517
intro 18518
dne 18519
mp 1210 18514 18520
intro 18521
mp 1298 18522 2968
mp 18170 2968 18523
intro 18524
gen 18525
mp 1300 2968 18526
intro 18527
dne 18528
mp 18168 2968 18529
intro 18530
gen 18531
mp 1303 2968 18532
intro 18533
dne 18534
mp 18166 2968 18535
intro 18536
gen 18537
mp 1306 2968 18538
intro 18539
dne 18540
mp 18165 2968 18541
intro 18542
gen 18543
mp 1309 18164 18544
intro 18545
dne 18546
intro 18547
intro 18548
intro 18549
intro 18550
intro 18551
gen 18552
gen 18553
gen 18554
gen 18555
gen 18556
gen 18557
gen 18558
mp 1554 18154 18559
intro 18560
imp 15104 104
imp 3071 18562
all 18563
all 18564
imp 1541 18565
all 18566
imp 1441 104
imp 1382 18568
all 18569
all 18570
ind 1541
spec 1443 5 2968
mp 1382 18573 2968
subst 6332 51 1 15088 18574
intro 18575
intro 18576
gen 18577
gen 18578
mp 18571 18572 18579
= 17 378
imp 18581 89
imp 1099 18582
imp 18583 89
imp 18584 89
all 18585
imp 3128 6611
imp 18587 89
imp 18588 89
imp 254 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
all 18595
imp 18596 89
= 5 643
imp 18598 89
imp 7904 18599
imp 18600 89
imp 18601 89
all 18602
imp 18603 89
imp 18597 18604
spec 1512 17 2968
spec 18605 5 18606
mp 3071 18607 2968
= 17 643
imp 18609 89
imp 7904 18610
imp 18611 89
imp 18612 89
all 18613
imp 2858 6651
imp 18615 89
imp 18616 89
imp 254 18617
imp 18618 89
imp 18619 89
all 18620
imp 18621 89
imp 18622 89
all 18623
imp 18624 89
= 5 15261
imp 18626 89
imp 10348 18627
imp 18628 89
imp 18629 89
all 18630
imp 18631 89
imp 18625 18632
spec 1512 112 2968
spec 18633 5 18634
mp 3156 18635 2968
= 7040 1
mp 18609 2968 2968
intro 18638
intro 18639
mp 18611 2968 18640
intro 18641
dne 18642
subst 6942 17 643 18643 6950
= 7040 15261
imp 10348 6332
imp 1030 18646
imp 11208 104
imp 1920 18648
all 18649
spec 18650 5 2968
spec 18647 1 18651
= 112 640
imp 18653 89
imp 1065 18654
mp 1065 2968 2968
intro 18656
intro 18657
mp 18655 2968 18658
intro 18659
dne 18660
mp 1065 18652 18661
mp 7904 2968 2968
intro 18663
intro 18664
mp 18611 2968 18665
intro 18666
dne 18667
mp 7904 18662 18668
refl 640
law 18670
subst 18645 5 1 18669 18671
subst 18637 643 17 18644 18672
mp 18653 2968 2968
intro 18674
intro 18675
mp 18655 2968 18676
intro 18677
dne 18678
subst 5490 640 17 18673 18679
mp 6940 2968 18680
intro 18681
gen 18682
mp 18614 18636 18683
intro 18684
dne 18685
mp 37 2968 18686
intro 18687
gen 18688
mp 18586 18608 18689
intro 18690
dne 18691
intro 18692
intro 18693
gen 18694
gen 18695
intro 18696
gen 18697
mp 18567 18580 18698
mp 1542 18561 18699
intro 18700
imp 18586 89
= 112 643
imp 18703 89
imp 7904 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
= 127 15261
imp 18710 89
imp 10348 18711
imp 18712 89
imp 18713 89
all 18714
imp 18715 89
spec 18714 1 2968
= 584 916
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
imp 915 18722
imp 18723 89
imp 7092 18724
imp 1069 18725
all 18726
all 18727
imp 18728 7116
imp 18729 89
imp 18730 89
imp 7085 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
spec 7902 17 2968
= 911 7141
imp 18738 89
all 18739
imp 18740 89
+ 7146 909
= 274 18742
imp 18743 89
all 18744
imp 18745 89
imp 18746 89
imp 18741 18747
imp 18748 89
imp 819 18749
imp 1472 18750
all 18751
all 18752
imp 18753 7055
imp 18754 89
imp 18755 89
imp 7139 18756
imp 18757 89
spec 18734 5 2968
+ 3575 1
= 18760 7184
imp 18761 89
all 18762
imp 18763 89
+ 7189 2288
= 584 18765
imp 18766 89
all 18767
imp 18768 89
imp 18769 89
imp 18764 18770
imp 18771 89
imp 7182 18772
imp 7169 18773
= 911 7201
imp 18775 89
all 18776
imp 18777 89
+ 7206 909
= 591 18779
imp 18780 89
all 18781
imp 18782 89
imp 18783 89
imp 18778 18784
imp 18785 89
imp 600 18786
imp 2855 18787
all 18788
spec 18789 5 2968
spec 18774 1 18790
mp 2680 18791 7246
mp 819 18792 2968
intro 18793
intro 18794
gen 18795
gen 18796
mp 18753 2968 18797
mp 7054 18798 2968
intro 18799
mp 18755 7165 18800
intro 18801
mp 18758 18759 18802
intro 18803
mp 18736 18737 18804
intro 18805
mp 7904 2968 18806
+ 1477 1
= 18808 7264
imp 18809 89
all 18810
imp 18811 89
+ 7269 1476
= 112 18813
imp 18814 89
all 18815
imp 18816 89
imp 18817 89
imp 18812 18818
imp 18819 89
spec 7318 643 7387
mp 7289 18821 2968
+ 1074 1
= 18823 7291
imp 18824 89
all 18825
imp 18826 89
+ 7296 1073
= 127 18828
imp 18829 89
all 18830
imp 18831 89
imp 18832 89
imp 18827 18833
imp 18834 89
imp 7412 18835
imp 7397 18836
imp 2680 18750
all 18838
spec 18839 127 2968
spec 18837 1 18840
mp 7393 18841 7431
mp 7054 18842 2968
mp 18820 18822 18843
mp 18703 18807 18844
intro 18845
mp 18706 18717 18846
intro 18847
mp 18716 2968 18848
intro 18849
gen 18850
mp 7056 7070 18851
intro 18852
dne 18853
intro 18854
mp 1458 2968 7448
intro 18856
dne 18857
mp 1456 18855 18858
intro 18859
mp 955 2968 2968
intro 18861
intro 18862
mp 1458 2968 18863
intro 18864
dne 18865
mp 955 18860 18866
intro 18867
mp 1459 2968 2968
intro 18869
intro 18870
mp 1461 2968 18871
intro 18872
dne 18873
mp 1459 18868 18874
intro 18875
mp 1461 2968 7472
intro 18877
dne 18878
mp 254 18876 18879
intro 18880
mp 1462 18881 2968
mp 18709 2968 18882
intro 18883
gen 18884
mp 1464 2968 18885
intro 18886
dne 18887
mp 18702 2968 18888
intro 18889
gen 18890
mp 1467 2968 18891
intro 18892
dne 18893
intro 18894
gen 18895
gen 18896
mp 1513 18701 18897
intro 18898
mp 1431 2968 7629
intro 18900
dne 18901
mp 1429 7626 18902
intro 18903
mp 927 2968 2968
intro 18905
intro 18906
mp 1431 2968 18907
intro 18908
dne 18909
mp 927 18904 18910
intro 18911
mp 1432 2968 2968
intro 18913
intro 18914
mp 1434 2968 18915
intro 18916
dne 18917
mp 1432 18912 18918
intro 18919
mp 1434 2968 7472
intro 18921
dne 18922
mp 254 18920 18923
intro 18924
mp 1435 18925 2968
mp 7542 2968 18926
intro 18927
gen 18928
mp 1437 2968 18929
intro 18930
dne 18931
mp 7541 2968 18932
intro 18933
gen 18934
mp 1440 2968 18935
intro 18936
dne 18937
intro 18938
gen 18939
mp 1444 18899 18940
intro 18941
imp 204 89
spec 631 1 2968
spec 630 5 18944
mp 18943 18945 2968
mp 186 2968 18946
intro 18947
dne 18948
intro 18949
gen 18950
gen 18951
mp 1417 18942 18952
intro 18953
* 55 51
= 18955 1
= 5296 5
= 5307 17
= 18955 5
imp 7706 1331
imp 1170 1391
imp 18961 89
imp 18962 89
imp 7712 18963
imp 18964 89
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
all 18972
imp 18973 89
imp 18974 89
all 18975
imp 18976 89
imp 7711 18977
imp 18978 89
imp 18960 18979
imp 18980 89
imp 18959 18981
imp 1502 18982
imp 938 18983
imp 1537 18984
imp 18958 18985
= 1333 112
imp 2525 1331
imp 1896 1391
imp 18989 89
imp 18990 89
imp 2531 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
all 19003
imp 19004 89
imp 2530 19005
imp 19006 89
imp 18988 19007
imp 19008 89
imp 1384 19009
imp 1099 19010
imp 1382 19011
imp 13144 19012
imp 18987 19013
all 19014
+ 0 127
= 19016 127
imp 6288 1331
imp 1603 1391
imp 19019 89
imp 19020 89
imp 6294 19021
imp 19022 89
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
all 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 6293 19035
imp 19036 89
imp 19018 19037
imp 19038 89
imp 1384 19039
imp 7904 19040
imp 1382 19041
imp 1358 19042
imp 19017 19043
all 19044
all 19045
imp 6358 1331
imp 2754 1391
imp 19048 89
imp 19049 89
imp 6364 19050
imp 19051 89
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
all 19056
imp 19057 89
imp 19058 89
all 19059
imp 19060 89
imp 19061 89
all 19062
imp 19063 89
imp 6363 19064
imp 19065 89
imp 19047 19066
imp 19067 89
imp 1384 19068
imp 1099 19069
imp 1382 19070
imp 1030 19071
imp 7681 19072
all 19073
all 19074
all 19075
imp 7756 1202
imp 1382 1290
imp 19078 89
imp 19079 89
imp 1247 19080
imp 19081 89
imp 19082 89
imp 7762 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
imp 19088 89
all 19089
imp 19090 89
imp 19091 89
all 19092
imp 19093 89
imp 19094 89
all 19095
imp 19096 89
imp 7761 19097
imp 19098 89
imp 19077 19099
imp 19100 89
imp 1196 19101
imp 1099 19102
imp 1382 19103
imp 1170 19104
imp 7712 19105
all 19106
all 19107
all 19108
all 19109
spec 14766 0 14767
spec 19110 51 19111
spec 19076 5 19112
spec 19046 1 19113
spec 19015 51 19114
spec 18986 1 19115
spec 3 5 2968
mp 18957 19116 19117
mp 952 19118 2968
mp 938 19119 2968
mp 952 19120 2968
* 240 51
= 19122 1
= 19122 52
refl 18955
law 19125
subst 19124 55 1 17539 19126
subst 19123 52 1 9034 19127
mp 18956 19121 19128
mp 7702 2968 19129
intro 19130
gen 19131
mp 987 13051 19132
intro 19133
dne 19134
gen 19135
mp 1413 18954 19136
intro 19137
spec 181 584 2968
= 3157 5
imp 19140 89
all 19141
imp 19142 89
imp 5280 19143
imp 3656 19144
imp 108 8904
imp 7986 19146
all 19147
spec 125 861 2968
spec 19148 274 19149
spec 19145 584 19150
mp 1201 19151 2968
mp 1208 19152 18163
mp 14695 19139 19153
intro 19154
dne 19155
intro 19156
mp 1203 2968 19157
+ 762 584
= 19159 795
imp 11208 8606
imp 19161 89
imp 19162 89
imp 2778 19163
imp 19164 89
imp 19165 89
imp 2754 19166
imp 19167 89
imp 19168 89
imp 19160 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
imp 19174 89
all 19175
imp 19176 89
imp 19177 89
all 19178
imp 19179 89
spec 1308 112 2968
+ 591 274
= 19182 762
= 1197 1578
imp 19184 89
all 19185
imp 19186 89
+ 1583 591
= 17 19188
imp 19189 89
all 19190
imp 19191 89
imp 19192 89
imp 19187 19193
imp 19194 89
imp 19195 89
imp 1575 19196
imp 19197 89
imp 19198 89
imp 254 19199
imp 19200 89
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
imp 16044 89
imp 10348 19208
imp 19209 89
imp 19210 89
imp 1638 19211
imp 19212 89
imp 19213 89
imp 19207 19214
imp 19215 89
imp 19216 89
imp 19183 19217
imp 19218 89
imp 19219 89
all 19220
imp 19221 89
imp 19222 89
all 19223
imp 19224 89
spec 19178 17 2968
imp 16036 89
imp 7904 19227
imp 19228 89
imp 19229 89
imp 1170 19230
imp 19231 89
imp 19232 89
imp 8105 19233
imp 19234 89
imp 19235 89
imp 8422 19236
imp 19237 89
imp 19238 89
all 19239
imp 19240 89
spec 19223 5 2968
spec 19239 1 2968
mp 1134 2968 2968
mp 1170 2968 2968
mp 1196 18467 2968
intro 19246
mp 1717 12958 19247
intro 19248
mp 1834 19245 19249
intro 19250
mp 1837 19244 19251
intro 19252
mp 1840 19243 19253
intro 19254
mp 19241 19242 19255
intro 19256
mp 19225 19226 19257
intro 19258
mp 19180 19181 19259
intro 19260
intro 19261
mp 1311 19158 19262
intro 19263
intro 19264
intro 19265
intro 19266
intro 19267
intro 19268
gen 19269
gen 19270
gen 19271
gen 19272
gen 19273
gen 19274
gen 19275
mp 1326 19138 19276
intro 19277
mp 991 2968 13037
spec 181 5 2968
spec 7240 1 7241
spec 5325 5 19281
mp 186 19282 2968
mp 204 19283 2968
mp 14548 19280 19284
intro 19285
dne 19286
intro 19287
mp 1126 19279 19288
intro 19289
intro 19290
gen 19291
gen 19292
mp 1132 19278 19293
intro 19294
imp 1468 89
all 19296
imp 19297 89
imp 988 19298
all 19299
imp 1441 89
all 19301
imp 19302 89
ind 988
spec 19301 51 2968
mp 938 19305 2968
intro 19306
mp 19303 19304 19307
imp 15104 89
all 19309
imp 19310 89
spec 19309 58 2968
s 5945
+ 19313 1
= 19314 2685
imp 19315 89
all 19316
imp 19317 89
+ 2690 5945
= 17 19319
imp 19320 89
all 19321
imp 19322 89
imp 19323 89
imp 19318 19324
imp 19325 89
imp 19326 89
imp 3047 19327
imp 19328 89
imp 19329 89
imp 254 19330
imp 19331 89
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
imp 1502 19338
spec 984 5 2968
spec 19339 1 19340
mp 952 19341 2968
mp 982 19312 19342
intro 19343
mp 19311 2968 19344
intro 19345
gen 19346
mp 987 2968 19347
intro 19348
dne 19349
intro 19350
gen 19351
mp 19300 19308 19352
mp 989 19295 19353
intro 19354
* 635 127
s 19356
+ 19357 1
= 19358 2685
imp 19359 89
all 19360
imp 19361 89
+ 2690 19356
= 17 19363
imp 19364 89
all 19365
imp 19366 89
imp 19367 89
imp 19362 19368
imp 19369 89
imp 19370 89
imp 3047 19371
imp 19372 89
imp 19373 89
imp 254 19374
imp 19375 89
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
* 861 274
s 19383
+ 19384 1
= 19385 3131
imp 19386 89
all 19387
imp 19388 89
+ 3136 19383
= 17 19390
imp 19391 89
all 19392
imp 19393 89
imp 19394 89
imp 19389 19395
imp 19396 89
imp 19397 89
imp 3128 19398
imp 19399 89
imp 19400 89
imp 254 19401
imp 19402 89
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
= 7 453
imp 19410 89
all 19411
imp 19412 89
* 1 453
+ 19414 5
= 584 19415
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
imp 19413 19420
imp 19421 89
imp 19422 273
imp 3125 19423
all 19424
all 19425
imp 19426 89
imp 19397 19427
imp 19428 89
imp 19429 89
all 19430
imp 19431 89
imp 19432 89
all 19433
imp 600 273
imp 2855 19435
all 19436
all 19437
imp 19438 89
imp 6650 19439
imp 19440 89
imp 19441 89
all 19442
imp 19443 89
imp 19444 89
all 19445
imp 19446 89
* 373 17
= 795 764
imp 19449 89
all 19450
imp 19451 89
imp 19452 89
imp 761 19453
imp 19454 89
imp 19455 273
imp 755 19456
all 19457
all 19458
imp 19459 89
imp 751 19460
imp 19461 89
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
all 19466
imp 19467 89
all 19468
all 19469
spec 787 5 2968
spec 19470 1 19471
spec 785 373 19472
spec 19447 19448 19473
* 1038 584
s 19475
+ 19476 1
= 19477 2861
imp 19478 89
all 19479
imp 19480 89
+ 2866 19475
= 17 19482
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
imp 19481 19487
imp 19488 89
imp 19489 89
imp 2858 19490
imp 19491 89
imp 19492 89
imp 254 19493
imp 19494 89
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
* 1003 591
s 19502
+ 19503 1
= 19504 5510
imp 19505 89
all 19506
imp 19507 89
+ 5515 19502
= 17 19509
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
imp 19508 19514
imp 19515 89
imp 19516 89
imp 13891 19517
imp 19518 89
imp 19519 89
imp 254 19520
imp 19521 89
imp 19522 89
all 19523
imp 19524 89
imp 19525 89
all 19526
imp 19527 89
= 112 247
imp 19529 89
all 19530
imp 19531 89
imp 19532 89
imp 245 19533
imp 19534 89
= 274 916
imp 19536 89
all 19537
imp 19538 89
imp 19539 89
imp 915 19540
imp 19541 89
imp 7063 19542
imp 2855 19543
all 19544
all 19545
= 112 19482
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
imp 19481 19551
imp 19552 89
imp 19553 89
imp 19546 19554
imp 19555 89
imp 19556 89
imp 19535 19557
imp 19558 89
imp 19559 89
all 19560
imp 19561 89
spec 19526 5 2968
spec 19560 1 2968
= 239 7571
imp 19565 89
all 19566
imp 19567 89
+ 7576 51
= 127 19569
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
imp 19568 19574
imp 19575 89
= 231 861
imp 19577 89
all 19578
imp 19579 89
= 231 1038
imp 19581 89
all 19582
imp 19583 89
* 51 127
s 19585
= 7 19586
imp 19587 89
all 19588
imp 19589 89
* 1 19586
+ 19591 5
= 274 19592
imp 19593 89
all 19594
imp 19595 89
imp 19596 89
imp 19590 19597
imp 19598 89
imp 19599 7566
imp 19584 19600
spec 19425 0 2968
spec 19601 51 19602
spec 314 274 2968
mp 19580 19603 19604
mp 19576 19605 2968
mp 254 2968 19606
= 5 591
imp 19608 89
* 278 274
s 19610
= 911 19611
imp 19612 89
all 19613
imp 19614 89
* 1 19611
+ 19616 909
= 584 19617
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
imp 19615 19622
imp 19623 89
= 13878 1003
imp 19625 89
all 19626
imp 19627 89
= 13192 1143
imp 19629 89
all 19630
imp 19631 89
* 3017 584
s 19633
= 7 19634
imp 19635 89
all 19636
imp 19637 89
* 1 19634
+ 19639 5
= 591 19640
imp 19641 89
all 19642
imp 19643 89
imp 19644 89
imp 19638 19645
imp 19646 89
* 3017 127
s 19648
= 7 19649
imp 19650 89
all 19651
imp 19652 89
* 1 19649
+ 19654 5
= 274 19655
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
imp 19653 19660
imp 19661 89
imp 19647 19662
imp 19632 19663
imp 771 19422
imp 5504 19665
all 19666
spec 19667 6 2968
spec 19664 58 19668
= 13192 6
imp 19670 89
all 19671
imp 19672 89
imp 5323 19673
spec 175 6 2968
spec 19674 591 19675
mp 1069 19676 2968
mp 19628 19669 19677
* 373 584
s 19679
= 7 19680
imp 19681 89
all 19682
imp 19683 89
* 1 19680
+ 19685 5
= 591 19686
imp 19687 89
all 19688
imp 19689 89
imp 19690 89
imp 19684 19691
imp 19692 89
= 18760 19634
imp 19694 89
all 19695
imp 19696 89
+ 19639 2288
= 591 19698
imp 19699 89
all 19700
imp 19701 89
imp 19702 89
imp 19697 19703
imp 19704 89
imp 19693 19705
imp 5249 19706
* 278 591
s 19708
= 911 19709
imp 19710 89
all 19711
imp 19712 89
* 1 19709
+ 19714 909
= 762 19715
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
imp 19713 19720
imp 19721 89
imp 771 19722
imp 998 19723
all 19724
spec 19725 5 2968
spec 19707 1 19726
mp 1069 19727 2968
all 19667
imp 2017 805
all 19730
all 19731
= 737 1143
imp 19733 89
all 19734
imp 19735 89
imp 696 19693
imp 19736 19737
imp 19732 19738
* 168 795
s 19740
= 7 19741
imp 19742 89
all 19743
imp 19744 89
* 1 19741
+ 19746 5
= 994 19747
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
imp 19745 19752
imp 19753 89
imp 19754 771
imp 1683 19755
all 19756
all 19757
imp 19422 771
imp 5504 19759
imp 19758 19760
all 19761
* 168 994
s 19763
= 7 19764
imp 19765 89
all 19766
imp 19767 89
* 1 19764
+ 19769 5
= 1135 19770
imp 19771 89
all 19772
imp 19773 89
imp 19774 89
imp 19768 19775
imp 19776 89
imp 19777 804
imp 583 19778
all 19779
all 19780
imp 600 804
imp 812 19782
imp 19781 19783
all 19784
all 19785
* 168 1135
s 19787
= 7 19788
imp 19789 89
all 19790
imp 19791 89
* 1 19788
+ 19793 5
= 1256 19794
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
imp 19792 19799
imp 19800 89
= 994 593
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
imp 590 19806
imp 19807 89
imp 19801 19808
imp 583 19809
all 19810
all 19811
= 762 715
imp 19813 89
all 19814
imp 19815 89
imp 19816 89
imp 713 19817
imp 19818 89
imp 19819 19754
imp 812 19820
imp 19812 19821
all 19822
all 19823
all 19824
* 168 1256
s 19826
= 7 19827
imp 19828 89
all 19829
imp 19830 89
* 1 19827
+ 19832 5
= 1219 19833
imp 19834 89
all 19835
imp 19836 89
imp 19837 89
imp 19831 19838
imp 19839 89
imp 19840 600
imp 583 19841
all 19842
all 19843
imp 819 19777
imp 812 19845
imp 19844 19846
all 19847
all 19848
all 19849
all 19850
= 1248 797
imp 19852 89
all 19853
imp 19854 89
imp 19855 89
imp 794 19856
imp 19857 89
imp 19858 600
imp 583 19859
all 19860
all 19861
= 1256 593
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
imp 590 19867
imp 19868 89
imp 819 19869
imp 812 19870
imp 19862 19871
all 19872
all 19873
all 19874
all 19875
all 19876
spec 828 274 2968
spec 19877 127 19878
spec 19851 112 19879
spec 19825 17 19880
spec 19786 1038 19881
spec 19762 5 19882
spec 19739 1 19883
mp 19729 19884 2968
mp 3125 19885 2968
mp 273 19886 2968
mp 19422 19728 19887
mp 19624 19678 19888
intro 19889
imp 6332 89
imp 19891 5323
imp 121 19892
spec 210 5 2968
spec 19893 591 19894
= 737 6
imp 19896 89
all 19897
imp 19898 89
imp 19899 121
spec 342 5 2968
spec 19900 591 19901
mp 3125 19902 2968
mp 3787 19895 19903
mp 19609 19904 2968
mp 1069 19890 19905
mp 923 2968 19906
intro 19907
* 6 17
s 19909
+ 19910 1
s 6
* 19912 127
s 19913
= 19911 19914
imp 19915 89
all 19916
imp 19917 89
* 1 19914
+ 19919 19909
= 274 19920
imp 19921 89
all 19922
imp 19923 89
imp 19924 89
imp 19918 19925
imp 19926 89
subst 5786 5 591 2968 5794
+ 1145 1
* 2021 127
s 19930
= 19929 19931
imp 19932 89
all 19933
imp 19934 89
* 1 19931
+ 19936 1144
= 274 19937
imp 19938 89
all 19939
imp 19940 89
imp 19941 89
imp 19935 19942
imp 19943 89
= 7 15265
imp 19945 89
all 19946
imp 19947 89
* 1 15265
+ 19949 5
= 127 19950
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
imp 19948 19955
imp 19956 89
= 1197 15265
imp 19958 89
all 19959
imp 19960 89
+ 19949 591
= 127 19962
imp 19963 89
all 19964
imp 19965 89
imp 19966 89
imp 19961 19967
imp 19968 89
= 3157 15291
imp 19970 89
all 19971
imp 19972 89
* 1 15291
+ 19974 762
= 274 19975
imp 19976 89
all 19977
imp 19978 89
imp 19979 89
imp 19973 19980
imp 19981 89
= 7 15291
imp 19983 89
all 19984
imp 19985 89
+ 19974 5
= 274 19987
imp 19988 89
all 19989
imp 19990 89
imp 19991 89
imp 19986 19992
imp 19993 89
imp 19994 18246
imp 19982 19995
= 169 10868
imp 19997 89
all 19998
imp 19999 89
* 1 10868
+ 20001 17
= 584 20002
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
imp 20000 20007
imp 20008 89
= 7 10868
imp 20010 89
all 20011
imp 20012 89
+ 20001 5
= 584 20014
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
imp 20013 20019
imp 20020 89
imp 20021 104
imp 20009 20022
all 20023
= 169 19680
imp 20025 89
all 20026
imp 20027 89
+ 19685 17
= 591 20029
imp 20030 89
all 20031
imp 20032 89
imp 20033 89
imp 20028 20034
imp 20035 89
imp 19693 104
imp 20036 20037
all 20038
all 20039
= 762 534
imp 20041 89
all 20042
imp 20043 89
imp 20044 89
imp 532 20045
imp 20046 89
= 762 689
imp 20048 89
all 20049
imp 20050 89
imp 20051 89
imp 688 20052
imp 20053 89
imp 20054 104
imp 20047 20055
all 20056
all 20057
all 20058
spec 702 112 2968
spec 20059 17 20060
spec 20040 591 20061
spec 20024 584 20062
spec 19996 1 20063
* 1003 274
s 20065
= 1197 20066
imp 20067 89
all 20068
imp 20069 89
* 1 20066
+ 20071 591
= 584 20072
imp 20073 89
all 20074
imp 20075 89
imp 20076 89
imp 20070 20077
imp 20078 89
= 3157 1003
imp 20080 89
all 20081
imp 20082 89
= 3280 1143
imp 20084 89
all 20085
imp 20086 89
* 1143 584
s 20088
= 7 20089
imp 20090 89
all 20091
imp 20092 89
* 1 20089
+ 20094 5
= 591 20095
imp 20096 89
all 20097
imp 20098 89
imp 20099 89
imp 20093 20100
imp 20101 89
imp 20102 19994
imp 20087 20103
spec 19667 591 2968
spec 20104 584 20105
spec 92 1038 2968
mp 20083 20106 20107
mp 20079 20108 2968
mp 19969 20064 20109
= 169 497
imp 20111 89
all 20112
imp 20113 89
* 1 497
+ 20115 17
= 274 20116
imp 20117 89
all 20118
imp 20119 89
imp 20120 89
imp 20114 20121
imp 20122 89
subst 20123 5 591 2968 2968
mp 19957 20110 20124
subst 19944 584 1 20125 2968
subst 19927 591 5 19928 20126
mp 923 2968 20127
intro 20128
mp 19609 19908 20129
intro 20130
dne 20131
intro 20132
intro 20133
gen 20134
gen 20135
mp 3128 2968 20136
mp 19397 20137 2968
intro 20138
mp 19400 19607 20139
intro 20140
mp 19403 19564 20141
intro 20142
mp 19562 19563 20143
intro 20144
intro 20145
mp 19426 2968 2968
intro 20147
intro 20148
mp 19428 2968 20149
intro 20150
dne 20151
mp 19426 20146 20152
intro 20153
mp 19397 2968 2968
intro 20155
intro 20156
mp 19428 2968 20157
intro 20158
dne 20159
mp 19397 20154 20160
intro 20161
mp 19429 20162 2968
mp 19528 2968 20163
intro 20164
gen 20165
mp 19431 2968 20166
intro 20167
dne 20168
mp 19501 2968 20169
intro 20170
gen 20171
mp 19434 19474 20172
intro 20173
dne 20174
intro 20175
mp 751 2968 2968
intro 20177
intro 20178
mp 942 2968 20179
intro 20180
dne 20181
mp 751 20176 20182
intro 20183
mp 941 2968 2968
intro 20185
intro 20186
mp 942 2968 20187
intro 20188
dne 20189
mp 941 20184 20190
intro 20191
mp 943 2968 2968
intro 20193
intro 20194
mp 945 2968 20195
intro 20196
dne 20197
mp 943 20192 20198
intro 20199
mp 945 2968 7472
intro 20201
dne 20202
mp 254 20200 20203
intro 20204
mp 946 20205 2968
mp 19409 2968 20206
intro 20207
gen 20208
mp 948 2968 20209
intro 20210
dne 20211
mp 19382 2968 20212
intro 20213
gen 20214
mp 951 2968 20215
intro 20216
dne 20217
intro 20218
gen 20219
gen 20220
mp 985 19355 20221
intro 20222
= 51 247
imp 20224 89
all 20225
imp 20226 89
imp 20227 89
imp 245 20228
imp 20229 89
= 51 266
imp 20231 89
all 20232
imp 20233 89
imp 20234 89
imp 264 20235
imp 20236 89
= 51 916
imp 20238 89
all 20239
imp 20240 89
imp 20241 89
imp 915 20242
imp 20243 89
imp 20237 20244
imp 258 20245
all 20246
all 20247
imp 20230 89
imp 20248 20249
imp 20250 89
imp 20251 89
imp 20230 20252
imp 20253 89
imp 20254 89
all 20255
imp 20256 89
spec 936 51 2968
s 7674
= 239 20259
imp 20260 89
all 20261
imp 20262 89
* 1 20259
+ 20264 51
= 51 20265
imp 20266 89
all 20267
imp 20268 89
imp 20269 89
imp 20263 20270
imp 20271 89
* 168 51
s 20273
= 7 20274
imp 20275 89
all 20276
imp 20277 89
* 1 20274
+ 20279 5
= 51 20280
imp 20281 89
all 20282
imp 20283 89
imp 20284 89
imp 20278 20285
imp 20286 89
* 278 51
s 20288
= 911 20289
imp 20290 89
all 20291
imp 20292 89
* 1 20289
+ 20294 909
= 51 20295
imp 20296 89
all 20297
imp 20298 89
imp 20299 89
imp 20293 20300
imp 20301 89
imp 20287 20302
imp 258 20303
all 20304
all 20305
imp 20272 89
imp 20306 20307
imp 20308 89
imp 20309 89
imp 20272 20310
imp 20311 89
spec 20255 51 2968
+ 238 0
= 20314 20259
spec 20261 0 2968
= 20314 1
+ 51 51
= 1 20259
= 20259 1
= 1 20318
= 20318 1
+ 51 0
s 20323
= 20324 193
refl 20324
law 20326
subst 20325 20323 51 14425 20327
addS 51 0
law 20329
subst 20322 20324 238 20328 20330
refl 20318
law 20332
subst 20321 20318 238 20331 20333
= 20259 193
refl 20259
law 20336
subst 20335 7674 51 7675 20337
subst 20320 238 20318 20334 20338
subst 20319 20259 20318 20339 20337
+ 20318 0
add0 20318
law 20342
= 20314 5344
refl 20314
law 20345
subst 20344 238 20318 20334 20346
subst 20317 20341 20318 20343 20347
subst 20317 20318 20259 20340 20348
mp 20315 20316 20349
intro 20350
mp 20263 2968 20351
* 0 20259
+ 20353 51
= 51 20354
spec 20267 0 2968
= 1 20354
= 20354 1
+ 0 51
spec 3 51 2968
= 20354 5338
= 20353 1
* 0 20318
spec 49 20318 2968
= 20353 48
refl 20353
law 20366
subst 20365 20259 20318 20339 20367
subst 20362 20363 0 20364 20368
refl 20354
law 20370
subst 20361 20353 0 20369 20371
subst 20358 20359 51 20360 20372
subst 20357 20354 51 20373 20371
mp 20355 20356 20374
intro 20375
mp 20269 20352 20376
intro 20377
mp 20272 2968 20378
imp 97 5323
imp 7706 20380
spec 7240 0 7241
spec 20381 5 20382
mp 258 20383 2968
spec 97 5 2968
mp 7680 20384 20385
mp 14548 19280 20386
intro 20387
dne 20388
intro 20389
intro 20390
gen 20391
gen 20392
mp 20306 2968 20393
mp 20272 20394 20378
intro 20395
mp 20309 20379 20396
intro 20397
mp 20312 20313 20398
intro 20399
mp 20257 20258 20400
intro 20401
mp 938 20223 20402
intro 20403
imp 2617 89
all 20405
imp 20406 89
imp 906 20407
all 20408
imp 2599 89
all 20410
imp 20411 89
ind 906
spec 20410 51 2968
spec 309 1 2968
mp 309 20414 20415
intro 20416
mp 20412 20413 20417
imp 2710 89
all 20419
imp 20420 89
spec 20419 4989 2968
s 10462
+ 20423 1
= 20424 2685
imp 20425 89
all 20426
imp 20427 89
+ 2690 10462
= 17 20429
imp 20430 89
all 20431
imp 20432 89
imp 20433 89
imp 20428 20434
imp 20435 89
imp 20436 89
imp 2683 20437
imp 20438 89
imp 20439 89
imp 254 20440
imp 20441 89
imp 20442 89
all 20443
imp 20444 89
imp 20445 89
all 20446
imp 20447 89
imp 2647 20448
imp 755 3013
all 20450
all 20451
imp 20452 849
imp 20453 89
imp 20454 89
imp 254 20455
imp 20456 89
imp 20457 89
all 20458
imp 20459 89
imp 20460 89
all 20461
imp 20462 89
= 6701 874
imp 20464 89
all 20465
imp 20466 89
+ 879 5587
= 17 20468
imp 20469 89
all 20470
imp 20471 89
imp 20472 89
imp 20467 20473
imp 20474 89
imp 20475 89
imp 5746 20476
imp 20477 89
imp 20478 89
imp 254 20479
imp 20480 89
imp 20481 89
all 20482
imp 20483 89
imp 20484 89
all 20485
imp 20486 89
imp 20463 20487
all 20488
spec 902 17 2968
spec 20489 5 20490
spec 20449 1 20491
mp 860 20492 2968
mp 899 20422 20493
intro 20494
mp 20421 2968 20495
intro 20496
gen 20497
mp 905 2968 20498
intro 20499
dne 20500
intro 20501
gen 20502
mp 20409 20418 20503
gen 20504
mp 908 20404 20505
intro 20506
s 10441
+ 20508 1
= 20509 3131
imp 20510 89
all 20511
imp 20512 89
+ 3136 10441
= 17 20514
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
imp 20513 20519
imp 20520 89
imp 20521 89
imp 6587 20522
imp 20523 89
imp 20524 89
imp 254 20525
imp 20526 89
imp 20527 89
all 20528
imp 20529 89
imp 20530 89
all 20531
imp 20532 89
imp 20521 19427
imp 20534 89
imp 20535 89
all 20536
imp 20537 89
imp 20538 89
all 20539
spec 19447 4976 19473
s 10450
+ 20542 1
= 20543 2861
imp 20544 89
all 20545
imp 20546 89
+ 2866 10450
= 17 20548
imp 20549 89
all 20550
imp 20551 89
imp 20552 89
imp 20547 20553
imp 20554 89
imp 20555 89
imp 6627 20556
imp 20557 89
imp 20558 89
imp 254 20559
imp 20560 89
imp 20561 89
all 20562
imp 20563 89
imp 20564 89
all 20565
imp 20566 89
s 12396
+ 20568 1
= 20569 5510
imp 20570 89
all 20571
imp 20572 89
+ 5515 12396
= 17 20574
imp 20575 89
all 20576
imp 20577 89
imp 20578 89
imp 20573 20579
imp 20580 89
imp 20581 89
imp 5507 20582
imp 20583 89
imp 20584 89
imp 254 20585
imp 20586 89
imp 20587 89
all 20588
imp 20589 89
imp 20590 89
all 20591
imp 20592 89
= 274 3245
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
imp 3244 20598
imp 20599 89
imp 7063 20600
imp 2855 20601
all 20602
all 20603
= 112 20548
imp 20605 89
all 20606
imp 20607 89
imp 20608 89
imp 20547 20609
imp 20610 89
imp 20611 89
imp 20604 20612
imp 20613 89
imp 20614 89
imp 19535 20615
imp 20616 89
imp 20617 89
all 20618
imp 20619 89
spec 20591 5 2968
spec 20618 1 2968
= 3000 19611
imp 20623 89
all 20624
imp 20625 89
+ 19616 2998
= 584 20627
imp 20628 89
all 20629
imp 20630 89
imp 20631 89
imp 20626 20632
imp 20633 89
spec 19664 10489 19668
mp 19628 20635 19677
= 3240 19634
imp 20637 89
all 20638
imp 20639 89
+ 19639 3238
= 591 20641
imp 20642 89
all 20643
imp 20644 89
imp 20645 89
imp 20640 20646
imp 20647 89
imp 19693 20648
imp 5249 20649
= 3361 19709
imp 20651 89
all 20652
imp 20653 89
+ 19714 3359
= 762 20655
imp 20656 89
all 20657
imp 20658 89
imp 20659 89
imp 20654 20660
imp 20661 89
imp 771 20662
imp 998 20663
all 20664
spec 20665 5 2968
spec 20650 1 20666
mp 1069 20667 2968
mp 19422 20668 19887
mp 20634 20636 20669
intro 20670
mp 1069 20671 19905
mp 3012 2968 20672
intro 20673
* 17 994
s 20675
+ 20676 1
= 20677 19914
imp 20678 89
all 20679
imp 20680 89
+ 19919 20675
= 274 20682
imp 20683 89
all 20684
imp 20685 89
imp 20686 89
imp 20681 20687
imp 20688 89
= 3240 19931
imp 20690 89
all 20691
imp 20692 89
+ 19936 3238
= 274 20694
imp 20695 89
all 20696
imp 20697 89
imp 20698 89
imp 20693 20699
imp 20700 89
subst 20701 584 1 20125 2968
subst 20689 591 5 19928 20702
mp 3012 2968 20703
intro 20704
mp 19609 20674 20705
intro 20706
dne 20707
intro 20708
intro 20709
gen 20710
gen 20711
mp 6587 2968 20712
mp 20521 20713 2968
intro 20714
mp 20524 19607 20715
intro 20716
mp 20527 20622 20717
intro 20718
mp 20620 20621 20719
intro 20720
intro 20721
mp 20534 2968 20149
intro 20723
dne 20724
mp 19426 20722 20725
intro 20726
mp 20521 2968 2968
intro 20728
intro 20729
mp 20534 2968 20730
intro 20731
dne 20732
mp 20521 20727 20733
intro 20734
mp 20535 20735 2968
mp 20593 2968 20736
intro 20737
gen 20738
mp 20537 2968 20739
intro 20740
dne 20741
mp 20567 2968 20742
intro 20743
gen 20744
mp 20540 20541 20745
intro 20746
dne 20747
intro 20748
mp 850 2968 20179
intro 20750
dne 20751
mp 751 20749 20752
intro 20753
mp 848 2968 2968
intro 20755
intro 20756
mp 850 2968 20757
intro 20758
dne 20759
mp 848 20754 20760
intro 20761
mp 851 2968 2968
intro 20763
intro 20764
mp 853 2968 20765
intro 20766
dne 20767
mp 851 20762 20768
intro 20769
mp 853 2968 7472
intro 20771
dne 20772
mp 254 20770 20773
intro 20774
mp 854 20775 2968
mp 20533 2968 20776
intro 20777
gen 20778
mp 856 2968 20779
intro 20780
dne 20781
mp 6584 2968 20782
intro 20783
gen 20784
mp 859 2968 20785
intro 20786
dne 20787
intro 20788
gen 20789
gen 20790
gen 20791
mp 903 20507 20792
intro 20793
* 373 591
s 20795
= 7 20796
imp 20797 89
all 20798
imp 20799 89
* 1 20796
+ 20801 5
= 762 20802
imp 20803 89
all 20804
imp 20805 89
imp 20806 89
imp 20800 20807
imp 20808 89
imp 20809 89
all 20810
imp 804 89
all 20812
imp 20813 89
= 994 266
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
imp 264 20819
imp 20820 89
imp 20821 89
all 20822
imp 20823 89
all 20824
spec 410 584 2968
spec 20825 274 20826
spec 20814 5 20827
= 169 20796
imp 20829 89
all 20830
imp 20831 89
+ 20801 17
= 762 20833
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
imp 20832 20838
imp 20839 89
* 633 762
s 20841
= 7 20842
imp 20843 89
all 20844
imp 20845 89
* 1 20842
+ 20847 5
= 795 20848
imp 20849 89
all 20850
imp 20851 89
imp 20852 89
imp 20846 20853
imp 20854 89
* 633 584
s 20856
= 169 20857
imp 20858 89
all 20859
imp 20860 89
* 1 20857
+ 20862 17
= 591 20863
imp 20864 89
all 20865
imp 20866 89
imp 20867 89
imp 20861 20868
imp 20869 89
= 7 20857
imp 20871 89
all 20872
imp 20873 89
+ 20862 5
= 591 20875
imp 20876 89
all 20877
imp 20878 89
imp 20879 89
imp 20874 20880
imp 20881 89
imp 20882 104
imp 20870 20883
* 635 591
s 20885
= 169 20886
imp 20887 89
all 20888
imp 20889 89
* 1 20886
+ 20891 17
= 762 20892
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
imp 20890 20897
imp 20898 89
= 7 20886
imp 20900 89
all 20901
imp 20902 89
+ 20891 5
= 762 20904
imp 20905 89
all 20906
imp 20907 89
imp 20908 89
imp 20903 20909
imp 20910 89
imp 20911 104
imp 20899 20912
all 20913
* 373 762
s 20915
= 169 20916
imp 20917 89
all 20918
imp 20919 89
* 1 20916
+ 20921 17
= 795 20922
imp 20923 89
all 20924
imp 20925 89
imp 20926 89
imp 20920 20927
imp 20928 89
= 7 20916
imp 20930 89
all 20931
imp 20932 89
+ 20921 5
= 795 20934
imp 20935 89
all 20936
imp 20937 89
imp 20938 89
imp 20933 20939
imp 20940 89
imp 20941 104
imp 20929 20942
all 20943
all 20944
= 994 534
imp 20946 89
all 20947
imp 20948 89
imp 20949 89
imp 532 20950
imp 20951 89
= 994 689
imp 20953 89
all 20954
imp 20955 89
imp 20956 89
imp 688 20957
imp 20958 89
imp 20959 104
imp 20952 20960
all 20961
all 20962
all 20963
spec 702 274 2968
spec 20964 127 20965
spec 20945 17 20966
spec 20914 1 20967
spec 20884 5 20968
imp 20855 20882
imp 1677 20970
imp 755 19755
all 20972
spec 20973 17 2968
spec 20971 1 20974
mp 2011 20975 2968
mp 20809 20976 2968
mp 7182 20969 20977
mp 7360 20978 2968
subst 20855 1 5 20979 2968
mp 20840 2968 20980
intro 20981
gen 20982
mp 20811 20828 20983
intro 20984
dne 20985
intro 20986
intro 20987
intro 20988
gen 20989
gen 20990
gen 20991
gen 20992
gen 20993
gen 20994
gen 20995
mp 829 20794 20996
intro 20997
imp 436 358
imp 235 20999
all 21000
+ 274 17
+ 21002 1
= 21003 5
imp 21004 89
all 21005
imp 21006 89
imp 21007 89
imp 21001 21008
imp 21009 89
imp 21010 89
imp 235 21011
imp 21012 89
imp 21013 89
all 21014
+ 1871 1
= 21016 5
imp 21017 89
all 21018
imp 21019 89
imp 21020 89
imp 361 21021
imp 21022 89
imp 21023 89
imp 235 21024
imp 21025 89
imp 21026 89
all 21027
imp 21028 89
spec 371 113 2968
spec 21029 5 21030
imp 804 273
imp 1472 21032
all 21033
all 21034
imp 21035 89
imp 1525 21036
imp 21037 89
imp 21038 89
all 21039
imp 21040 89
imp 21041 89
all 21042
imp 21043 89
imp 771 722
imp 755 21045
all 21046
all 21047
imp 21048 89
all 21049
imp 10332 358
imp 235 21051
all 21052
imp 804 722
imp 1472 21054
all 21055
all 21056
imp 21057 89
all 21058
imp 21059 89
imp 6423 21060
imp 21053 21061
imp 235 21062
imp 19754 722
imp 583 21064
all 21065
all 21066
imp 21067 89
all 21068
imp 21069 89
imp 5280 21070
imp 361 21071
imp 235 21072
all 21073
= 1135 593
imp 21075 89
all 21076
imp 21077 89
imp 21078 89
imp 590 21079
imp 21080 89
imp 21081 722
imp 583 21082
all 21083
all 21084
imp 21085 89
all 21086
imp 21087 89
imp 7231 21088
imp 361 21089
imp 235 21090
all 21091
all 21092
spec 735 127 2968
spec 21093 112 21094
spec 21074 17 21095
spec 21063 1 21096
mp 235 21097 2968
mp 21001 21098 2968
= 2355 21002
imp 21100 89
all 21101
imp 21102 89
= 1204 1871
imp 21104 89
all 21105
imp 21106 89
imp 21020 6423
imp 21107 21108
spec 6432 5887 6433
spec 21109 1 21110
= 5887 5887
spec 21101 5 2968
refl 5887
law 21114
mp 21112 21113 21115
intro 21116
mp 21103 21111 21117
mp 21007 21118 2968
mp 10279 21099 21119
imp 19754 273
imp 1069 21121
all 21122
all 21123
imp 21124 89
imp 13132 21125
imp 21126 89
imp 21127 89
all 21128
imp 21129 89
imp 21130 89
all 21131
imp 21132 89
= 634 19313
imp 21134 89
all 21135
imp 21136 89
* 1 19313
+ 21138 127
= 5 21139
imp 21140 89
all 21141
imp 21142 89
imp 21143 89
imp 21137 21144
imp 21145 89
= 127 19415
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
imp 19413 21151
imp 21152 89
= 112 19415
imp 21154 89
all 21155
imp 21156 89
imp 21157 89
imp 19413 21158
imp 21159 89
imp 21153 21160
imp 1472 21161
all 21162
all 21163
imp 21164 89
imp 21146 21165
imp 21166 89
imp 21167 89
all 21168
imp 10332 488
imp 235 21170
all 21171
imp 9466 569
imp 235 21173
all 21174
s 10353
= 169 21176
imp 21177 89
all 21178
imp 21179 89
* 1 21176
+ 21181 17
= 5 21182
imp 21183 89
all 21184
imp 21185 89
imp 21186 89
imp 21180 21187
imp 21188 89
= 274 593
imp 21190 89
all 21191
imp 21192 89
imp 21193 89
imp 590 21194
imp 21195 89
imp 21196 607
imp 1069 21197
all 21198
all 21199
imp 21200 89
imp 21189 21201
imp 21202 89
imp 21203 89
all 21204
imp 21205 89
imp 354 21206
imp 21175 21207
imp 565 21208
imp 354 440
imp 235 21210
all 21211
= 5 7353
imp 21213 89
all 21214
imp 21215 89
imp 21216 89
imp 7352 21217
imp 21218 89
= 584 764
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
imp 761 21224
imp 21225 89
= 112 764
imp 21227 89
all 21228
imp 21229 89
imp 21230 89
imp 761 21231
imp 21232 89
imp 21226 21233
imp 583 21234
all 21235
all 21236
imp 21237 89
imp 21219 21238
imp 21239 89
imp 21240 89
all 21241
imp 21242 89
imp 436 21243
imp 21212 21244
imp 432 21245
all 21246
spec 623 1 2968
spec 622 5 21248
spec 21247 112 21249
spec 21209 17 21250
mp 319 21251 2968
mp 21172 21252 2968
= 21016 17
imp 21254 89
all 21255
imp 21256 89
= 113 1871
imp 21258 89
all 21259
imp 21260 89
= 128 9969
imp 21262 89
all 21263
imp 21264 89
+ 9969 1
= 21266 5
imp 21267 89
all 21268
imp 21269 89
imp 21270 707
imp 21265 21271
= 2355 17
imp 21273 89
all 21274
imp 21275 89
imp 108 10279
imp 21276 21277
all 21278
spec 125 17 2968
spec 21279 21002 21280
spec 21272 5 21281
+ 17 274
= 21283 21002
spec 21259 274 2968
spec 10195 274 10196
mp 21284 21285 21286
intro 21287
mp 21261 21282 21288
mp 21257 21289 2968
mp 117 21253 21290
= 2719 1040
imp 21292 89
all 21293
imp 21294 89
+ 1045 584
= 17 21296
imp 21297 89
all 21298
imp 21299 89
imp 21300 89
imp 21295 21301
imp 21302 89
imp 19777 273
imp 1034 21304
all 21305
all 21306
imp 21307 89
imp 21303 21308
imp 21309 89
imp 21310 89
all 21311
imp 21312 89
imp 21313 89
all 21314
imp 21315 89
spec 21314 1 2968
imp 804 21160
imp 1472 21318
all 21319
all 21320
imp 21321 89
imp 21146 21322
imp 21323 89
spec 21128 17 2968
mp 21146 2968 2968
= 274 19686
imp 21327 89
all 21328
imp 21329 89
imp 21330 89
imp 19684 21331
imp 21332 89
= 127 19686
imp 21334 89
all 21335
imp 21336 89
imp 21337 89
imp 19684 21338
imp 21339 89
imp 21333 21340
imp 7227 21341
= 274 764
imp 21343 89
all 21344
imp 21345 89
imp 21346 89
imp 761 21347
imp 21348 89
imp 21226 21349
imp 1034 21350
all 21351
spec 21352 5 2968
spec 21342 1 21353
mp 1472 21354 2968
* 373 795
s 21356
= 7 21357
imp 21358 89
all 21359
imp 21360 89
* 1 21357
+ 21362 5
= 994 21363
imp 21364 89
all 21365
imp 21366 89
imp 21367 89
imp 21361 21368
imp 21369 89
imp 21370 21333
imp 7227 21371
imp 19777 21226
imp 1034 21373
all 21374
spec 21375 5 2968
spec 21372 1 21376
mp 1472 21377 2968
mp 804 21378 2968
mp 21153 21355 21379
intro 21380
intro 21381
gen 21382
gen 21383
mp 21321 21326 21384
intro 21385
mp 21324 21325 21386
intro 21387
mp 21130 21317 21388
intro 21389
intro 21390
mp 21164 2968 2968
intro 21392
intro 21393
mp 21166 2968 21394
intro 21395
dne 21396
mp 21164 21391 21397
intro 21398
intro 21326
intro 21400
mp 21166 2968 21401
intro 21402
dne 21403
mp 21146 21399 21404
intro 21405
mp 21167 21406 2968
mp 21316 2968 21407
intro 21408
gen 21409
mp 21169 21291 21410
intro 21411
dne 21412
mp 21133 2968 21413
intro 21414
gen 21415
mp 21050 21120 21416
intro 21417
dne 21418
intro 21419
mp 21007 2968 2968
intro 21421
intro 21422
mp 21009 2968 21423
intro 21424
dne 21425
mp 21007 21420 21426
intro 21427
mp 21001 2968 2968
intro 21429
intro 21430
mp 21009 2968 21431
intro 21432
dne 21433
mp 21001 21428 21434
intro 21435
mp 21010 2968 2968
intro 21437
intro 21438
mp 21012 2968 21439
intro 21440
dne 21441
mp 21010 21436 21442
intro 21443
mp 235 2968 2968
intro 21445
intro 21446
mp 21012 2968 21447
intro 21448
dne 21449
mp 235 21444 21450
intro 21451
mp 21013 21452 2968
mp 21044 2968 21453
intro 21454
gen 21455
mp 21015 21031 21456
intro 21457
dne 21458
gen 21459
gen 21460
gen 21461
gen 21462
mp 788 20998 21463
intro 21464
= 169 127
imp 21466 89
all 21467
imp 21468 89
imp 771 21160
imp 21469 21470
all 21471
all 21472
imp 21473 89
all 21474
imp 21475 89
imp 354 21476
all 21477
spec 21477 5 2968
spec 92 5 2968
mp 5013 21479 21480
intro 21481
= 169 633
imp 21483 89
all 21484
imp 21485 89
imp 21486 21470
all 21487
all 21488
imp 21489 89
all 21490
imp 21491 89
imp 495 21492
imp 21477 21493
all 21494
imp 258 723
all 21496
all 21497
imp 21498 89
all 21499
imp 21500 89
imp 7680 21501
ind 21477
= 0 266
imp 21504 89
all 21505
imp 21506 89
imp 21507 89
imp 264 21508
imp 21509 89
imp 19422 21510
imp 258 21511
all 21512
all 21513
spec 21499 0 2968
mp 21514 21515 20393
intro 21516
intro 21517
mp 21502 21503 21518
mp 354 2968 2968
imp 804 607
imp 2997 21521
all 21522
all 21523
imp 21524 89
all 21525
imp 21526 89
imp 19693 89
all 21528
imp 771 89
all 21530
imp 21531 89
= 795 266
imp 21533 89
all 21534
imp 21535 89
imp 21536 89
imp 264 21537
imp 21538 89
imp 21539 89
all 21540
imp 21541 89
all 21542
spec 410 274 2968
spec 21543 127 21544
spec 21532 5 21545
imp 19754 21233
imp 865 21547
all 21548
all 21549
imp 21550 89
all 21551
imp 21552 89
* 633 274
s 21554
= 169 21555
imp 21556 89
all 21557
imp 21558 89
* 1 21555
+ 21560 17
= 5 21561
imp 21562 89
all 21563
imp 21564 89
imp 21565 89
imp 21559 21566
imp 21567 89
imp 21349 21233
imp 755 21569
all 21570
all 21571
imp 21572 89
imp 21568 21573
imp 21574 89
imp 21575 89
all 21576
= 59 584
imp 21578 89
all 21579
imp 21580 89
imp 10332 21581
imp 235 21582
all 21583
* 635 584
s 21585
= 169 21586
imp 21587 89
all 21588
imp 21589 89
* 1 21586
+ 21591 17
= 5 21592
imp 21593 89
all 21594
imp 21595 89
imp 21596 89
imp 21590 21597
imp 21598 89
= 584 797
imp 21600 89
all 21601
imp 21602 89
imp 21603 89
imp 794 21604
imp 21605 89
= 112 797
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
imp 794 21611
imp 21612 89
imp 21606 21613
imp 1472 21614
all 21615
all 21616
imp 21617 89
imp 21599 21618
imp 21619 89
imp 21620 89
all 21621
imp 21622 89
imp 10332 21623
imp 21584 21624
imp 3117 21625
= 59 591
imp 21627 89
all 21628
imp 21629 89
imp 354 21630
imp 235 21631
all 21632
= 5 20833
imp 21634 89
all 21635
imp 21636 89
imp 21637 89
imp 20832 21638
imp 21639 89
= 591 19747
imp 21641 89
all 21642
imp 21643 89
imp 21644 89
imp 19745 21645
imp 21646 89
= 112 19747
imp 21648 89
all 21649
imp 21650 89
imp 21651 89
imp 19745 21652
imp 21653 89
imp 21647 21654
imp 583 21655
all 21656
all 21657
imp 21658 89
imp 21640 21659
imp 21660 89
imp 21661 89
all 21662
imp 21663 89
imp 9466 21664
imp 21633 21665
imp 3121 21666
all 21667
= 762 593
imp 21669 89
all 21670
imp 21671 89
imp 21672 89
imp 590 21673
imp 21674 89
imp 21675 607
imp 583 21676
all 21677
all 21678
imp 21679 89
imp 579 21680
imp 21681 89
imp 21682 89
all 21683
imp 21684 89
imp 354 21685
imp 572 21686
imp 565 21687
all 21688
all 21689
spec 623 5 2968
spec 21690 112 21691
spec 21668 17 21692
spec 21626 1 21693
mp 432 21694 2968
imp 5284 21581
imp 235 21696
spec 21697 1 2968
mp 235 21698 2968
imp 10279 108
imp 13076 21700
spec 125 1 2968
spec 124 112 21702
spec 21701 274 21703
mp 436 21704 2968
mp 7850 21705 2968
mp 9466 21699 21706
intro 21707
intro 21708
gen 21709
mp 443 21695 21710
= 3658 127
imp 21712 89
all 21713
imp 21714 89
imp 7231 108
imp 3787 21716
spec 124 584 21702
spec 21717 112 21718
* 633 591
s 21720
= 7 21721
imp 21722 89
all 21723
imp 21724 89
* 1 21721
+ 21726 5
= 762 21727
imp 21728 89
all 21729
imp 21730 89
imp 21731 89
imp 21725 21732
imp 21733 89
imp 21734 6496
imp 804 6514
all 21736
= 8 994
imp 21738 89
all 21739
imp 21740 89
imp 20821 21741
all 21742
all 21743
spec 628 584 2968
spec 21744 274 21745
spec 21737 17 21746
spec 21735 1 21747
mp 19693 21748 2968
mp 5284 21719 21749
mp 21715 21750 2968
mp 436 21711 21751
imp 19777 21613
imp 2680 21753
all 21754
all 21755
imp 21756 89
all 21757
imp 21758 89
spec 21757 1 2968
= 5 274
imp 21761 89
= 584 20934
imp 21763 89
all 21764
imp 21765 89
imp 21766 89
imp 20933 21767
imp 21768 89
= 127 20934
imp 21770 89
all 21771
imp 21772 89
imp 21773 89
imp 20933 21774
imp 21775 89
imp 21769 21776
imp 3080 21777
= 274 19747
imp 21779 89
all 21780
imp 21781 89
imp 21782 89
imp 19745 21783
imp 21784 89
imp 21647 21785
imp 1069 21786
all 21787
spec 21788 5 2968
spec 21778 1 21789
mp 755 21790 2968
* 373 994
s 21792
= 7 21793
imp 21794 89
all 21795
imp 21796 89
* 1 21793
+ 21798 5
= 1135 21799
imp 21800 89
all 21801
imp 21802 89
imp 21803 89
imp 21797 21804
imp 21805 89
imp 21806 21769
imp 3080 21807
imp 19801 21647
imp 1069 21809
all 21810
spec 21811 5 2968
spec 21808 1 21812
mp 755 21813 2968
mp 19754 21814 2968
mp 21349 21791 21815
intro 21816
spec 19893 274 19894
spec 19900 274 19901
mp 865 21819 2968
mp 12637 21818 21820
mp 21762 21821 2968
mp 755 21817 21822
mp 21233 2968 21823
intro 21824
* 6 762
s 21826
= 169 21827
imp 21828 89
all 21829
imp 21830 89
* 1 21827
+ 21832 17
= 127 21833
imp 21834 89
all 21835
imp 21836 89
imp 21837 89
imp 21831 21838
imp 21839 89
subst 5786 5 274 2968 5794
* 861 795
s 21842
= 7 21843
imp 21844 89
all 21845
imp 21846 89
* 1 21843
+ 21848 5
= 994 21849
imp 21850 89
all 21851
imp 21852 89
imp 21853 89
imp 21847 21854
imp 21855 89
* 1038 762
s 21857
= 7 21858
imp 21859 89
all 21860
imp 21861 89
* 1 21858
+ 21863 5
= 127 21864
imp 21865 89
all 21866
imp 21867 89
imp 21868 89
imp 21862 21869
imp 21870 89
= 634 21843
imp 21872 89
all 21873
imp 21874 89
+ 21848 127
= 994 21876
imp 21877 89
all 21878
imp 21879 89
imp 21880 89
imp 21875 21881
imp 21882 89
* 1038 994
s 21884
= 1002 21885
imp 21886 89
all 21887
imp 21888 89
* 1 21885
+ 21890 274
= 1135 21891
imp 21892 89
all 21893
imp 21894 89
imp 21895 89
imp 21889 21896
imp 21897 89
= 7 21885
imp 21899 89
all 21900
imp 21901 89
+ 21890 5
= 1135 21903
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
imp 21902 21908
imp 21909 89
imp 21910 5490
imp 21898 21911
* 1003 1135
s 21913
= 169 21914
imp 21915 89
all 21916
imp 21917 89
* 1 21914
+ 21919 17
= 1256 21920
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
imp 21918 21925
imp 21926 89
= 7 21914
imp 21928 89
all 21929
imp 21930 89
+ 21919 5
= 1256 21932
imp 21933 89
all 21934
imp 21935 89
imp 21936 89
imp 21931 21937
imp 21938 89
imp 21939 104
imp 21927 21940
all 21941
* 373 1256
s 21943
= 169 21944
imp 21945 89
all 21946
imp 21947 89
* 1 21944
+ 21949 17
= 1219 21950
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
imp 21948 21955
imp 21956 89
= 7 21944
imp 21958 89
all 21959
imp 21960 89
+ 21949 5
= 1219 21962
imp 21963 89
all 21964
imp 21965 89
imp 21966 89
imp 21961 21967
imp 21968 89
imp 21969 104
imp 21957 21970
all 21971
all 21972
= 1248 534
imp 21974 89
all 21975
imp 21976 89
imp 21977 89
imp 532 21978
imp 21979 89
= 1248 689
imp 21981 89
all 21982
imp 21983 89
imp 21984 89
imp 688 21985
imp 21986 89
imp 21987 104
imp 21980 21988
all 21989
all 21990
all 21991
spec 702 795 2968
spec 21992 762 21993
spec 21973 274 21994
spec 21942 112 21995
spec 21912 1 21996
mp 21883 21997 2968
mp 21856 21998 2968
subst 21871 112 1 21999 2968
intro 22000
* 6 994
s 22002
= 169 22003
imp 22004 89
all 22005
imp 22006 89
* 1 22003
+ 22008 17
= 1135 22009
imp 22010 89
all 22011
imp 22012 89
imp 22013 89
imp 22007 22014
imp 22015 89
subst 18286 274 5 21841 18346
subst 22016 5 274 22017 2968
mp 21856 22001 22018
subst 21840 274 5 21841 22019
mp 21233 2968 22020
intro 22021
mp 21762 21825 22022
intro 22023
dne 22024
intro 22025
intro 22026
gen 22027
gen 22028
mp 21550 21760 22029
intro 22030
intro 22031
mp 21572 2968 2968
intro 22033
intro 22034
mp 21574 2968 22035
intro 22036
dne 22037
mp 21572 22032 22038
intro 22039
mp 21568 2968 2968
intro 22041
intro 22042
mp 21574 2968 22043
intro 22044
dne 22045
mp 21568 22040 22046
intro 22047
mp 21575 22048 2968
mp 21759 2968 22049
intro 22050
gen 22051
mp 21577 21752 22052
intro 22053
dne 22054
mp 21553 2968 22055
intro 22056
gen 22057
mp 21529 21546 22058
intro 22059
dne 22060
mp 21527 2968 22061
intro 22062
gen 22063
mp 21475 21520 22064
intro 22065
dne 22066
intro 22067
= 25 168
imp 22069 89
all 22070
imp 22071 89
imp 186 108
imp 22072 22073
spec 124 193 21702
spec 22074 17 22075
spec 102 1 2968
mp 102 22076 22077
mp 495 22078 2968
mp 354 22068 22079
intro 22080
intro 22081
gen 22082
mp 21495 21519 22083
mp 21478 21482 22084
intro 22085
intro 22086
intro 22087
gen 22088
gen 22089
gen 22090
gen 22091
mp 736 21465 22092
intro 22093
+ 542 5
= 22095 274
imp 22096 89
all 22097
imp 22098 89
imp 22099 89
imp 688 22100
imp 22101 89
+ 542 17
= 22103 274
imp 22104 89
all 22105
imp 22106 89
imp 22107 89
imp 532 22108
imp 22109 89
= 737 21555
imp 22111 89
all 22112
imp 22113 89
* 21555 1
+ 22115 112
= 22116 584
imp 22117 89
all 22118
imp 22119 89
imp 22120 89
imp 22114 22121
imp 22122 89
= 7 21555
imp 22124 89
all 22125
imp 22126 89
+ 22115 5
= 22128 584
imp 22129 89
all 22130
imp 22131 89
imp 22132 89
imp 22127 22133
imp 22134 89
imp 22135 6332
imp 22123 22136
* 21586 1
+ 22138 17
= 22139 591
imp 22140 89
all 22141
imp 22142 89
imp 22143 89
imp 21590 22144
imp 22145 89
= 7 21586
imp 22147 89
all 22148
imp 22149 89
+ 22138 5
= 22151 591
imp 22152 89
all 22153
imp 22154 89
imp 22155 89
imp 22150 22156
imp 22157 89
imp 22158 104
imp 22146 22159
all 22160
= 659 762
imp 22162 89
all 22163
imp 22164 89
imp 22165 89
imp 658 22166
imp 22167 89
= 379 762
imp 22169 89
all 22170
imp 22171 89
imp 22172 89
imp 377 22173
imp 22174 89
imp 22175 104
imp 22168 22176
all 22177
all 22178
spec 678 127 2968
spec 22179 259 22180
spec 22161 5 22181
spec 22137 1 22182
+ 21560 5
= 584 22184
imp 22185 89
all 22186
imp 22187 89
imp 22188 89
imp 22127 22189
imp 22190 89
imp 22191 22135
* 586 1
+ 22193 5
= 22194 591
imp 22195 89
all 22196
imp 22197 89
imp 22198 89
imp 590 22199
imp 22200 89
imp 600 22201
all 22202
= 762 266
imp 22204 89
all 22205
imp 22206 89
imp 22207 89
imp 264 22208
imp 22209 89
= 393 762
imp 22211 89
all 22212
imp 22213 89
imp 22214 89
imp 264 22215
imp 22216 89
imp 22210 22217
all 22218
all 22219
spec 683 127 2968
spec 22220 112 22221
spec 22203 17 22222
spec 22192 5 22223
mp 541 22224 2968
mp 22110 22183 22225
spec 22192 1 22223
mp 696 22227 2968
mp 22102 22226 22228
intro 22229
intro 22230
gen 22231
gen 22232
gen 22233
gen 22234
gen 22235
mp 703 22094 22236
intro 22237
mp 264 2968 2968
intro 22239
intro 22240
mp 272 2968 22241
intro 22242
dne 22243
mp 264 2968 22244
mp 270 2968 2968
intro 22246
intro 22247
mp 272 2968 22248
intro 22249
dne 22250
spec 22105 1 2968
* 500 5
+ 22253 17
= 22254 1
subst 9454 127 266 2968 9476
= 22254 42
= 542 533
spec 66 260 2968
spec 22258 1 22259
refl 393
law 22261
subst 22257 392 265 22260 22262
subst 22255 266 127 22256 22263
mp 394 22252 22264
intro 22265
mp 22107 2968 22266
intro 22267
gen 22268
mp 269 22251 22269
intro 22270
dne 22271
mp 397 22245 22272
intro 22273
intro 22274
gen 22275
gen 22276
gen 22277
gen 22278
mp 684 22238 22279
intro 22280
imp 645 89
all 22282
+ 640 17
= 641 22284
= 6195 9523
imp 22286 14797
spec 18439 17 18440
spec 22287 640 22288
+ 7040 127
= 22290 1
+ 15261 112
+ 7040 112
= 22292 22293
imp 354 6332
imp 121 22295
spec 214 5 2968
spec 22296 1 22297
= 737 635
imp 22299 89
all 22300
imp 22301 89
+ 1476 112
= 22303 584
+ 15261 127
= 22305 584
imp 22306 204
imp 22304 22307
imp 13714 22308
+ 1073 127
= 22310 591
+ 16156 274
= 22312 591
imp 22313 204
imp 22311 22314
imp 13821 22315
all 22316
= 2719 1003
imp 22318 89
all 22319
imp 22320 89
+ 1039 274
= 22322 762
+ 16005 17
= 22324 762
imp 22325 204
imp 22323 22326
imp 22321 22327
all 22328
all 22329
+ 1004 112
= 22331 795
* 1003 1
+ 22333 17
= 22334 795
imp 22335 204
imp 22332 22336
imp 14106 22337
all 22338
all 22339
all 22340
= 641 994
= 644 994
imp 22343 204
imp 22342 22344
imp 639 22345
all 22346
all 22347
all 22348
all 22349
spec 653 274 2968
spec 22350 127 22351
spec 22341 17 22352
spec 22330 112 22353
spec 22317 1 22354
spec 22309 5 22355
mp 22302 22356 2968
mp 645 22357 2968
mp 642 22358 2968
mp 108 22298 22359
= 22290 584
= 22292 584
imp 22362 354
imp 22361 22363
imp 9707 22364
+ 1073 274
= 22366 591
+ 16156 127
= 22368 591
imp 22369 204
imp 22367 22370
imp 9803 22371
all 22372
+ 1039 584
= 22374 762
imp 22375 22326
imp 14013 22376
all 22377
all 22378
spec 22341 112 22352
spec 22379 17 22380
spec 22373 5 22381
spec 22365 1 22382
mp 639 22383 2968
mp 642 22384 2968
mp 645 22385 2968
mp 204 22360 22386
subst 5786 5 1 22387 5794
subst 5270 1 5 22388 5291
refl 22284
law 22390
subst 22294 5 1 22389 22391
= 1 22303
refl 644
law 22394
subst 22393 644 274 2968 22395
subst 8017 644 22284 22392 22396
subst 22291 274 22284 22397 2968
mp 22285 22289 22398
mp 6940 2968 22399
intro 22400
gen 22401
mp 22283 2968 22402
intro 22403
dne 22404
mp 37 2968 22405
intro 22406
gen 22407
mp 662 2968 22408
intro 22409
dne 22410
intro 22411
mp 670 2968 2968
intro 22413
intro 22414
mp 672 2968 22415
intro 22416
dne 22417
mp 670 22412 22418
intro 22419
mp 377 2968 2968
intro 22421
intro 22422
mp 672 2968 22423
intro 22424
dne 22425
mp 377 22420 22426
intro 22427
mp 673 22428 2968
intro 22429
mp 663 2968 2968
intro 22431
intro 22432
mp 665 2968 22433
intro 22434
dne 22435
mp 663 22430 22436
intro 22437
mp 658 2968 2968
intro 22439
intro 22440
mp 665 2968 22441
intro 22442
dne 22443
mp 658 22438 22444
intro 22445
mp 666 22446 2968
intro 22447
intro 22448
gen 22449
gen 22450
gen 22451
gen 22452
mp 679 22281 22453
intro 22454
s 22290
+ 22456 1
= 22457 22290
imp 22458 89
all 22459
imp 22460 89
spec 181 641 2968
+ 22303 1
= 22463 22290
imp 22464 89
all 22465
imp 22466 89
= 22457 22303
imp 22468 89
all 22469
imp 22470 89
+ 7398 274
s 22472
+ 22473 1
+ 6243 127
= 22474 22475
imp 22476 89
all 22477
imp 22478 89
+ 22475 1
= 22480 5
imp 22481 89
all 22482
imp 22483 89
= 22474 5
imp 22485 89
all 22486
imp 22487 89
imp 22484 22488
imp 22479 22489
* 1038 127
+ 22491 584
s 22492
+ 22493 1
= 22494 17
imp 22495 89
all 22496
imp 22497 89
= 22494 5
imp 22499 89
all 22500
imp 22501 89
imp 108 22502
imp 22498 22503
all 22504
s 641
spec 125 22506 2968
spec 22505 644 22507
spec 22490 641 22508
+ 7040 635
+ 22510 1
= 22511 22303
imp 22512 89
all 22513
imp 22514 89
= 22457 22510
imp 22516 89
all 22517
imp 22518 89
+ 7398 861
= 22474 22520
imp 22521 89
all 22522
imp 22523 89
+ 22520 1
= 22525 5
imp 22526 89
all 22527
imp 22528 89
imp 22529 22488
imp 22524 22530
+ 640 633
spec 22505 22532 22507
spec 22531 644 22533
+ 7040 633
+ 22535 1
= 22536 22510
imp 22537 89
all 22538
imp 22539 89
= 22457 22535
imp 22541 89
all 22542
imp 22543 89
+ 7398 635
= 22474 22545
imp 22546 89
all 22547
imp 22548 89
+ 22545 1
= 22550 5
imp 22551 89
all 22552
imp 22553 89
imp 22554 22488
imp 22549 22555
+ 640 373
spec 22505 22557 22507
spec 22556 22532 22558
= 22506 22557
= 22456 1
imp 22561 22488
spec 110 22506 2968
spec 22562 22557 22563
= 1 22535
addS 640 112
law 22566
refl 22557
law 22568
subst 22565 22557 22506 22567 22569
mp 22560 22564 22570
mp 22544 22559 22571
+ 7040 1
= 22573 7040
imp 22574 89
all 22575
imp 22576 89
+ 7398 1
= 22578 7398
imp 22579 89
all 22580
imp 22581 89
+ 7398 5
= 22550 22583
imp 22584 89
all 22585
imp 22586 89
imp 10327 22587
imp 22582 22588
+ 22491 1
= 22590 22491
imp 22591 89
all 22592
imp 22593 89
+ 22491 17
+ 22595 1
+ 22491 5
= 22596 22597
imp 22598 89
all 22599
imp 22600 89
imp 108 22601
imp 22594 22602
all 22603
+ 20065 1
= 22605 112
imp 22606 89
all 22607
imp 22608 89
+ 20065 17
+ 22610 1
= 22611 135
imp 22612 89
all 22613
imp 22614 89
imp 108 22615
imp 22609 22616
all 22617
all 22618
spec 144 640 2968
spec 22619 640 22620
spec 22604 373 22621
spec 22589 633 22622
spec 92 640 2968
mp 22577 22623 22624
mp 639 22625 2968
mp 22540 22572 22626
mp 22519 22534 22627
+ 1476 1
= 22629 22303
imp 22630 89
all 22631
imp 22632 89
= 22511 1476
imp 22634 89
all 22635
imp 22636 89
= 22525 6243
imp 22638 89
all 22639
imp 22640 89
= 6244 5
imp 22642 89
all 22643
imp 22644 89
imp 22645 22529
imp 22641 22646
+ 22491 1038
+ 22648 1
= 22649 17
imp 22650 89
all 22651
imp 22652 89
= 22649 5
imp 22654 89
all 22655
imp 22656 89
imp 108 22657
imp 22653 22658
all 22659
spec 125 22532 2968
spec 22660 643 22661
spec 22647 644 22662
* 635 168
+ 22664 1
= 22665 1476
imp 22666 89
all 22667
imp 22668 89
= 22511 22664
imp 22670 89
all 22671
imp 22672 89
* 861 373
= 22525 22674
imp 22675 89
all 22676
imp 22677 89
+ 22674 1
= 22679 5
imp 22680 89
all 22681
imp 22682 89
imp 22683 22529
imp 22678 22684
* 633 6
spec 22660 22686 22661
spec 22685 643 22687
= 22532 22686
= 22510 1
imp 22690 22529
spec 110 22532 2968
spec 22691 22686 22692
= 1 22664
mulS 633 5
law 22695
refl 22686
law 22697
subst 22694 22686 22532 22696 22698
mp 22689 22693 22699
mp 22673 22688 22700
= 22679 1073
imp 22702 89
all 22703
imp 22704 89
imp 5323 22705
imp 7397 22706
= 1197 1038
imp 22708 89
all 22709
imp 22710 89
= 6254 1039
imp 22712 89
all 22713
imp 22714 89
imp 108 22715
imp 22711 22716
all 22717
* 1003 17
+ 22719 1
= 22720 148
imp 22721 89
all 22722
imp 22723 89
imp 108 22724
imp 3531 22725
all 22726
all 22727
spec 157 633 2968
spec 22728 633 22729
spec 22718 6 22730
spec 22707 1 22731
mp 7393 22732 7431
mp 186 22733 2968
mp 22669 22701 22734
mp 22637 22663 22735
= 644 644
spec 22631 17 2968
mp 22737 22738 22395
intro 22739
mp 22633 22736 22740
mp 22515 22628 22741
mp 22471 22509 22742
= 644 641
= 22303 1
imp 22745 22484
spec 110 644 2968
spec 22746 641 22747
= 1 22290
refl 641
law 22750
subst 22749 641 274 2968 22751
subst 22745 274 641 22752 2968
mp 22744 22748 22753
mp 22467 22743 22754
mp 22461 22462 22755
intro 22756
mp 186 22757 18946
intro 22758
dne 22759
intro 22760
intro 22761
intro 22762
gen 22763
gen 22764
gen 22765
gen 22766
gen 22767
gen 22768
mp 654 22455 22769
intro 22770
imp 5270 89
spec 210 1 2968
spec 209 5 22773
mp 204 22774 12992
subst 5270 1 5 2968 5291
mp 104 6335 22776
mp 108 2968 22777
intro 22778
mp 22772 22775 22779
intro 22780
gen 22781
gen 22782
mp 632 22771 22783
intro 22784
+ 5 265
= 22786 127
spec 13074 265 2968
* 5 500
+ 17 22789
= 22790 1
= 25 42
spec 15 5 2968
spec 22792 265 22793
subst 22791 266 127 22256 22794
mp 22787 22788 22795
intro 22796
mp 13076 2968 22797
intro 22798
gen 22799
mp 269 22251 22800
intro 22801
dne 22802
intro 22803
gen 22804
gen 22805
gen 22806
gen 22807
mp 629 22785 22808
intro 22809
* 6 274
s 22811
* 22812 1
* 21555 17
s 22814
= 22813 22815
imp 22816 89
all 22817
imp 22818 89
imp 14380 22819
all 22820
imp 22821 89
all 22822
imp 204 440
imp 235 22824
all 22825
* 6 584
s 22827
* 22828 1
* 19680 17
s 22830
= 22829 22831
imp 22832 89
all 22833
imp 22834 89
imp 495 22835
all 22836
imp 22837 89
all 22838
imp 22839 89
imp 22826 22840
imp 432 22841
spec 514 17 2968
spec 22842 5 22843
mp 565 22844 2968
mp 572 22845 2968
+ 21560 112
= 5 22847
imp 22848 89
all 22849
imp 22850 89
imp 22851 89
imp 22114 22852
imp 22853 89
imp 771 21233
imp 755 22855
all 22856
all 22857
imp 22858 89
imp 22854 22859
imp 22860 89
imp 22861 89
all 22862
imp 22863 89
s 22253
* 499 274
+ 22866 17
* 22865 22867
+ 274 22868
= 22869 534
imp 22870 89
all 22871
imp 22872 89
imp 22873 89
imp 532 22874
imp 22875 89
* 21586 112
s 22877
* 21585 591
+ 22879 127
* 22878 22880
+ 591 22881
= 22882 593
imp 22883 89
all 22884
imp 22885 89
imp 22886 89
imp 590 22887
imp 22888 89
imp 600 22889
imp 583 22890
all 22891
all 22892
imp 22893 89
imp 22876 22894
imp 22895 89
s 392
* 259 127
+ 22898 5
* 22897 22899
+ 127 22900
spec 22862 22901 2968
= 25 499
imp 22903 89
all 22904
imp 22905 89
imp 121 19899
spec 175 5 2968
spec 22907 259 22908
= 128 499
imp 22910 89
all 22911
imp 22912 89
imp 10279 121
imp 13630 22914
= 128 17
imp 22916 89
all 22917
imp 22918 89
imp 108 707
imp 22919 22920
all 22921
spec 125 5 2968
spec 22922 112 22923
spec 22915 259 22924
mp 13430 22925 2968
+ 19585 1
= 22927 499
imp 22928 89
all 22929
imp 22930 89
= 128 19585
imp 22932 89
all 22933
imp 22934 89
* 51 274
= 2355 22936
imp 22937 89
all 22938
imp 22939 89
+ 22936 1
= 22941 5
imp 22942 89
all 22943
imp 22944 89
imp 22945 10279
imp 22940 22946
= 1204 17
imp 22948 89
all 22949
imp 22950 89
imp 108 6423
imp 22951 22952
all 22953
spec 125 112 2968
spec 22954 7570 22955
spec 22947 259 22956
= 112 7570
imp 5490 10279
spec 110 112 2968
spec 22959 7570 22960
= 1 19585
spec 56 112 2968
refl 7570
law 22964
subst 22962 7570 112 22963 22965
mp 22958 22961 22966
mp 22935 22957 22967
= 22941 640
imp 22969 89
all 22970
imp 22971 89
imp 10279 22972
imp 15124 22973
= 231 635
imp 22975 89
all 22976
imp 22977 89
+ 6164 1
= 22979 1476
imp 22980 89
all 22981
imp 22982 89
imp 108 22983
imp 22978 22984
all 22985
= 22979 148
imp 22987 89
all 22988
imp 22989 89
imp 108 22990
imp 565 22991
all 22992
all 22993
spec 157 51 2968
spec 22994 168 22995
spec 22986 112 22996
spec 22974 112 22997
mp 15120 22998 15133
spec 92 112 2968
mp 14213 22999 23000
mp 22931 22968 23001
mp 22913 22926 23002
mp 22906 22909 23003
mp 532 2968 23004
* 1 22899
+ 23006 127
* 23007 260
+ 23008 5
= 22901 23009
spec 22871 23007 2968
s 542
* 23012 22867
+ 274 23013
* 1 22867
+ 23015 274
* 23016 500
+ 23017 17
= 23014 23018
s 22115
* 21554 584
+ 23021 5
* 23020 23022
+ 584 23023
* 1 23022
+ 23025 584
* 23026 21555
+ 23027 5
= 23024 23028
all 23029
s 22138
* 21585 17
+ 23032 5
* 23031 23033
+ 17 23034
* 1 23033
+ 23036 17
* 23037 21586
+ 23038 5
= 23035 23039
all 23040
all 23041
spec 527 259 2968
spec 23042 127 23043
spec 23030 5 23044
spec 23019 1 23045
mp 23010 23011 23046
intro 23047
mp 22873 23005 23048
intro 23049
mp 22876 2968 23050
= 22193 22881
imp 23052 89
all 23053
imp 23054 89
* 20796 1
= 23056 5
imp 23057 89
all 23058
imp 23059 89
= 4614 20833
imp 23061 89
all 23062
imp 23063 89
imp 23064 89
imp 20832 23065
imp 23066 89
imp 23060 23067
imp 20840 23068
+ 23021 112
* 22815 23070
= 169 20842
imp 23072 89
all 23073
imp 23074 89
+ 20847 17
= 795 23076
imp 23077 89
all 23078
imp 23079 89
imp 23080 89
imp 23075 23081
imp 23082 89
* 20842 1
= 23084 5
imp 23085 89
all 23086
imp 23087 89
+ 795 5
= 23089 23076
imp 23090 89
all 23091
imp 23092 89
imp 23093 89
imp 23075 23094
imp 23095 89
imp 23088 23096
imp 23083 23097
all 23098
= 169 21357
imp 23100 89
all 23101
imp 23102 89
+ 21362 17
= 994 23104
imp 23105 89
all 23106
imp 23107 89
imp 23108 89
imp 23103 23109
imp 23110 89
* 21357 1
= 23112 5
imp 23113 89
all 23114
imp 23115 89
+ 994 5
= 23117 23104
imp 23118 89
all 23119
imp 23120 89
imp 23121 89
imp 23103 23122
imp 23123 89
imp 23116 23124
imp 23111 23125
all 23126
all 23127
= 1135 534
imp 23129 89
all 23130
imp 23131 89
imp 23132 89
imp 532 23133
imp 23134 89
+ 1135 5
= 23136 534
imp 23137 89
all 23138
imp 23139 89
imp 23140 89
imp 532 23141
imp 23142 89
imp 546 23143
imp 23135 23144
all 23145
all 23146
all 23147
spec 560 584 2968
spec 23148 274 23149
spec 23128 5 23150
spec 23099 1 23151
spec 23069 23071 23152
mp 600 23153 2968
= 22193 22878
imp 23155 89
all 23156
imp 23157 89
* 861 591
s 23159
* 23160 127
s 23161
= 23056 23162
imp 23163 89
all 23164
imp 23165 89
* 23162 5
= 23056 23167
imp 23168 89
all 23169
imp 23170 89
imp 23166 23171
= 23084 17
imp 23173 89
all 23174
imp 23175 89
= 23084 69
imp 23177 89
all 23178
imp 23179 89
imp 23176 23180
all 23181
spec 339 22812 2968
spec 23182 22815 23183
spec 23172 23070 23184
= 7 584
imp 23186 89
all 23187
imp 23188 89
* 6 591
s 23190
* 23191 1
= 23192 23162
imp 23193 89
all 23194
imp 23195 89
imp 23189 23196
spec 23197 5 2968
mp 583 23198 2968
mp 23158 23185 23199
mp 23055 23154 23200
intro 23201
intro 23202
gen 23203
gen 23204
mp 22893 23051 23205
intro 23206
mp 22896 22902 23207
intro 23208
mp 22864 2968 23209
intro 23210
gen 23211
mp 22823 22846 23212
intro 23213
dne 23214
intro 23215
intro 23216
intro 23217
gen 23218
gen 23219
gen 23220
gen 23221
mp 624 22810 23222
intro 23223
mp 532 2968 2968
intro 23225
intro 23226
mp 540 2968 23227
intro 23228
dne 23229
mp 532 2968 23230
mp 538 2968 2968
intro 23232
intro 23233
mp 540 2968 23234
intro 23235
dne 23236
+ 584 17
= 23238 22847
imp 23239 89
all 23240
imp 23241 89
= 22115 17
imp 23243 89
all 23244
+ 21591 127
= 1567 23246
imp 23247 89
all 23248
imp 23249 89
* 8 21555
+ 23251 112
= 23238 23252
spec 23248 8 2968
* 18 21586
+ 23255 127
= 9523 23256
* 5 21555
+ 23258 112
subst 18173 584 23259 2968 18282
* 17 21586
+ 23261 127
+ 23262 1
= 23263 23256
* 21586 5
= 1 23265
refl 22115
law 23267
subst 23266 22115 17 2968 23268
subst 6942 17 22115 23269 6950
+ 23262 23265
= 23271 1
* 1 16395
+ 275 112
+ 16396 23274
+ 5 23275
+ 5772 23276
+ 23273 23277
+ 1 23278
= 1 23256
= 23256 1
+ 16396 275
+ 5 23282
+ 5772 23283
+ 23273 23284
+ 1 23285
+ 23286 112
+ 16415 5491
+ 17 23288
+ 2570 23289
+ 17573 23290
+ 5 23291
+ 23292 127
= 23293 1
+ 23285 112
+ 1 23295
+ 23291 127
+ 5 23297
= 23298 8
= 23297 1
+ 23284 112
+ 23273 23301
+ 23290 127
+ 17573 23303
+ 17573 1
= 23304 23305
= 23303 1
+ 23283 112
+ 5772 23308
+ 23289 127
+ 2570 23310
+ 2570 1
= 23311 23312
= 23310 1
+ 23282 112
+ 5 23315
+ 23288 127
+ 17 23317
= 23318 25
+ 23288 1
+ 5491 1
+ 16415 23321
= 23320 23322
+ 16545 5
+ 23324 1
+ 16545 8
= 23325 23326
all 23327
spec 23 16396 2968
spec 23328 275 23329
spec 23323 112 23330
refl 23316
law 23332
subst 23319 23315 23275 23331 23333
+ 23289 1
+ 17 23320
= 23335 23336
spec 10139 23282 10140
spec 23337 112 23338
subst 23314 23316 23276 23334 23339
refl 23309
law 23341
subst 23313 23308 23276 23340 23342
+ 23290 1
+ 2570 23335
= 23344 23345
+ 10468 5
+ 23347 1
+ 10468 8
= 23348 23349
all 23350
spec 23 5772 2968
spec 23351 23283 23352
spec 23346 112 23353
subst 23307 23309 23277 23343 23354
refl 23302
law 23356
subst 23306 23301 23277 23355 23357
+ 23291 1
+ 17573 23344
= 23359 23360
+ 17580 5
+ 23362 1
+ 17580 8
= 23363 23364
all 23365
spec 23 23273 2968
spec 23366 23284 23367
spec 23361 112 23368
subst 23300 23302 23278 23358 23369
refl 23296
law 23371
subst 23299 23295 23278 23370 23372
+ 23292 1
+ 5 23359
= 23374 23375
spec 22 23285 9602
spec 23376 112 23377
subst 23294 23296 23279 23373 23378
= 23256 6195
= 23255 1
+ 16395 274
+ 51 23382
* 13 23383
+ 16388 584
+ 51 23385
* 7500 23386
= 23387 1
+ 23273 5772
+ 1 23389
+ 23390 23283
+ 17573 2570
+ 5 23392
+ 23393 23289
= 23394 1
+ 23389 23283
+ 1 23396
+ 23392 23289
+ 5 23398
= 23399 8
+ 23392 1
+ 17573 23312
= 23401 23402
spec 23366 5772 23367
spec 23403 23283 23404
refl 23397
law 23406
subst 23400 23396 23285 23405 23407
+ 23393 1
+ 5 23401
= 23409 23410
spec 22 23389 9602
spec 23411 23283 23412
subst 23395 23397 23286 23408 23413
* 1 23383
* 5 23383
+ 23415 23416
* 5 23386
* 17 23386
+ 23418 23419
= 23420 1
+ 23390 23416
+ 23393 23419
= 23423 23409
= 23419 1
* 5 23382
+ 9030 23426
* 17 23385
+ 9492 23428
= 23429 1
+ 5 23426
+ 17 23428
= 23432 25
+ 16388 1
* 17 23434
+ 16415 70
= 23435 23436
spec 10167 16395 10168
spec 23437 274 23438
refl 23431
law 23440
subst 23433 23426 23282 23439 23441
+ 1 23428
= 23429 23443
refl 23427
law 23445
subst 23444 9030 5 10160 23446
subst 23430 23431 23283 23442 23447
spec 10166 23382 10169
subst 23425 23427 23283 23448 23449
refl 23422
law 23451
subst 23424 23416 23283 23450 23452
+ 1 23419
= 23420 23454
= 23418 1
* 1 23382
+ 52 23457
* 5 23385
+ 9030 23459
= 23460 1
+ 1 23457
+ 5 23459
= 23463 8
* 5 23434
+ 17573 59
= 23465 23466
spec 73 16395 9041
spec 23467 274 23468
refl 23462
law 23470
subst 23464 23457 23389 23469 23471
+ 1 23459
= 23460 23473
refl 23458
law 23475
subst 23474 52 1 9034 23476
subst 23461 23462 23390 23472 23477
spec 9040 23382 9042
subst 23456 23458 23390 23478 23479
refl 23417
law 23481
subst 23455 23415 23390 23480 23482
subst 23421 23422 23391 23453 23483
* 7500 1
+ 59 70
= 23485 23486
spec 79 5 9561
spec 23487 23383 23488
subst 23388 23417 23391 23484 23489
subst 23388 23391 23286 23414 23490
* 13 21555
* 7500 21586
= 23493 23485
= 21586 1
+ 23382 51
+ 23385 51
= 23497 1
+ 16395 4891
+ 16388 231
+ 51 23434
= 23500 23501
+ 16417 8
+ 16417 1
+ 5 23504
= 23503 23505
all 23506
spec 34 16395 2968
spec 23507 51 23508
spec 23502 274 23509
+ 16395 4889
+ 16388 2411
= 23512 23434
refl 23511
law 23514
subst 23513 4889 4891 4896 23515
+ 23385 1
+ 16388 1204
= 23517 23518
+ 16417 5
+ 23520 1
= 23521 23503
all 23522
spec 23 16395 2968
spec 23523 274 23524
spec 23519 51 23525
subst 23498 23511 23499 23516 23526
subst 23498 23499 23383 23510 23527
s 23382
= 1 23497
+ 23382 0
s 23531
+ 23385 0
s 23533
= 23534 193
add0 23382
law 23536
refl 23532
law 23538
subst 23535 23531 23382 23537 23539
addS 23382 0
law 23541
subst 23498 23532 23529 23540 23542
refl 23496
law 23544
subst 23530 23496 23529 23543 23545
= 21586 193
= 21585 1
* 6160 274
* 4891 584
= 23550 1
+ 274 16395
spec 4894 16395 4895
+ 22936 16395
+ 12559 16388
+ 1 16388
= 23555 23556
spec 56 274 2968
refl 23554
law 23559
subst 23557 22936 274 23558 23560
= 17528 17530
spec 6187 127 6188
spec 23562 274 23563
subst 23551 23554 23552 23561 23564
subst 23551 23552 23382 23553 23565
= 21585 6849
spec 17974 51 17975
= 1 4889
= 4889 1
= 4902 193
add0 127
law 23572
refl 6205
law 23574
subst 23571 6204 127 23573 23575
addS 127 0
law 23577
subst 23570 6205 633 23576 23578
refl 6199
law 23580
subst 23569 6199 633 23579 23581
subst 3848 6199 6160 23568 23582
refl 21554
law 23584
subst 23567 633 6160 23583 23585
subst 23548 23549 23382 23566 23586
refl 21555
law 23588
subst 23547 21554 23382 23587 23589
subst 23495 23529 23496 23546 23590
subst 23495 23496 23383 23528 23591
refl 23492
law 23593
subst 23494 21555 23383 23592 23594
= 23255 21591
spec 22792 1 22793
refl 23251
law 23598
subst 23596 8 13 23597 23599
subst 23381 23492 23384 23595 23600
subst 23381 23384 23286 23491 23601
refl 23252
law 23603
subst 23380 23251 23286 23602 23604
subst 23281 23287 23279 23379 23605
subst 23280 23252 23279 23606 23604
+ 23276 23390
+ 5491 127
+ 16415 23609
+ 17 23610
+ 23611 23393
= 23612 1
+ 5772 23275
+ 23273 23614
+ 1 23615
+ 5 23616
+ 2570 23610
+ 17573 23618
+ 5 23619
+ 17 23620
= 23621 1
+ 5 23615
+ 1 23623
+ 17 23619
+ 5 23625
= 23626 8
= 23625 1
+ 5 23614
+ 23273 23629
+ 17 23618
+ 17573 23631
= 23632 23305
+ 17 23312
+ 2570 25
= 23634 23635
+ 5 113
= 10137 23637
all 23638
spec 34 5 2968
spec 23639 5772 23640
spec 23636 23275 23641
refl 23630
law 23643
subst 23633 23629 23277 23642 23644
+ 17 23305
+ 17573 25
= 23646 23647
spec 23639 23273 23640
spec 23648 23614 23649
subst 23628 23630 23278 23645 23650
refl 23624
law 23652
subst 23627 23623 23278 23651 23653
spec 23639 1 23640
spec 32 23615 23655
subst 23622 23624 23279 23654 23656
+ 23275 23390
+ 5 23658
+ 23610 23393
+ 17 23660
= 23661 25
= 23660 1
+ 5772 23274
+ 23273 23664
+ 1 23665
+ 16396 23666
+ 2570 23609
+ 17573 23668
+ 5 23669
+ 16415 23670
= 23671 1
+ 16396 23665
+ 1 23673
+ 16415 23669
+ 5 23675
= 23676 8
= 23675 1
+ 16396 23664
+ 23273 23679
+ 16415 23668
+ 17573 23681
= 23682 23305
+ 16415 23312
+ 16415 1
+ 2570 23685
= 23684 23686
+ 16545 1
+ 5 23688
= 23326 23689
all 23690
spec 34 16396 2968
spec 23691 5772 23692
spec 23687 23274 23693
refl 23680
law 23695
subst 23683 23679 23614 23694 23696
+ 16415 23305
+ 17573 23685
= 23698 23699
spec 23691 23273 23692
spec 23700 23664 23701
subst 23678 23680 23615 23697 23702
refl 23674
law 23704
subst 23677 23673 23615 23703 23705
+ 16415 8
+ 5 23685
= 23707 23708
spec 23691 1 23692
spec 23709 23665 23710
subst 23672 23674 23616 23706 23711
+ 23274 23390
+ 16396 23713
+ 23609 23393
+ 16415 23715
= 23716 23685
= 23715 1
+ 5772 112
+ 23273 23719
+ 1 23720
+ 275 23721
+ 2570 127
+ 17573 23723
+ 5 23724
+ 5491 23725
= 23726 1
+ 275 23720
+ 1 23728
+ 5491 23724
+ 5 23730
= 23731 8
= 23730 1
+ 275 23719
+ 23273 23734
+ 5491 23723
+ 17573 23736
= 23737 23305
+ 5491 23312
+ 2570 23321
= 23739 23740
+ 5587 8
+ 5 15927
= 23742 23743
all 23744
spec 34 275 2968
spec 23745 5772 23746
spec 23741 112 23747
refl 23735
law 23749
subst 23738 23734 23664 23748 23750
+ 5491 23305
+ 17573 23321
= 23752 23753
spec 23745 23273 23746
spec 23754 23719 23755
subst 23733 23735 23665 23751 23756
refl 23729
law 23758
subst 23732 23728 23665 23757 23759
+ 5491 8
+ 5 23321
= 23761 23762
spec 23745 1 23746
spec 23763 23720 23764
subst 23727 23729 23666 23760 23765
+ 112 23390
+ 275 23767
+ 127 23393
+ 5491 23769
= 23770 23321
= 23769 1
+ 112 23389
+ 1 23773
+ 127 23392
+ 5 23775
= 23776 8
= 23775 1
+ 112 5772
+ 23273 23779
+ 127 2570
+ 17573 23781
= 23782 23305
spec 6196 5772 6197
refl 23780
law 23785
subst 23783 23779 23719 23784 23786
+ 127 23305
+ 17573 128
= 23788 23789
+ 274 8
+ 5 2355
= 23791 23792
all 23793
spec 34 112 2968
spec 23794 23273 23795
spec 23790 5772 23796
subst 23778 23780 23720 23787 23797
refl 23774
law 23799
subst 23777 23773 23720 23798 23800
spec 23794 1 23795
spec 9537 23389 23802
subst 23772 23774 23721 23801 23803
refl 23768
law 23805
subst 23771 23767 23721 23804 23806
+ 23609 1
+ 5491 128
= 23808 23809
+ 5587 5
+ 23811 1
= 23812 23742
all 23813
spec 23 275 2968
spec 23814 112 23815
spec 23810 23390 23816
subst 23718 23768 23722 23807 23817
subst 23718 23722 23666 23766 23818
refl 23714
law 23820
subst 23717 23713 23666 23819 23821
+ 23610 1
+ 16415 23808
= 23823 23824
spec 23328 23274 23329
spec 23825 23390 23826
subst 23663 23714 23667 23822 23827
subst 23663 23667 23616 23712 23828
refl 23659
law 23830
subst 23662 23658 23616 23829 23831
+ 23611 1
+ 17 23823
= 23833 23834
spec 10139 23275 10140
spec 23835 23390 23836
subst 23613 23659 23617 23832 23837
subst 23613 23617 23279 23657 23838
+ 23276 22115
+ 23611 23265
= 23841 23833
= 23265 1
* 23383 1
* 23386 5
= 23845 1
* 23382 1
+ 55 23847
* 23385 5
+ 240 23849
= 23850 1
+ 1 23847
+ 5 23849
= 23853 8
= 23849 1
* 16395 1
+ 23856 8031
* 16388 5
+ 23858 8398
= 23859 1
+ 23273 8031
+ 17573 8398
= 23862 23305
refl 23861
law 23864
subst 23863 8031 5772 16922 23865
= 23859 17537
= 23858 1
* 127 5772
* 274 2570
= 23870 1
* 5735 274
* 275 1
* 5 8031
= 23873 23874
spec 85 127 8988
spec 23875 274 23876
* 6019 274
* 6245 584
= 23879 6849
spec 8374 1 8375
refl 23878
law 23882
subst 23880 6019 5735 23881 23883
= 1 23879
spec 8402 1 8403
spec 16870 274 23886
subst 23885 23878 23869 23887 23883
subst 23871 23878 23872 23884 23888
subst 23871 23872 23273 23877 23889
* 127 8031
* 274 8398
= 23892 8031
refl 23891
law 23894
subst 23893 8031 5772 16922 23895
spec 17741 1 17742
subst 23868 23891 23869 23896 23897
subst 23868 23869 23273 23890 23898
refl 23857
law 23900
subst 23867 23856 23273 23899 23901
subst 23860 23861 23389 23866 23902
* 23385 1
+ 17739 9067
= 23904 23905
* 23520 1
+ 17765 59
= 23907 23908
all 23909
spec 80 16395 2968
spec 23910 274 23911
spec 23906 1 23912
subst 23855 23857 23389 23903 23913
refl 23852
law 23915
subst 23854 23847 23389 23914 23916
+ 1 23849
= 23850 23918
refl 23848
law 23920
subst 23919 55 1 17539 23921
subst 23851 23852 23390 23917 23922
* 23386 1
+ 55 23904
= 23924 23925
spec 6187 23382 6188
spec 23926 1 23927
subst 23846 23848 23390 23923 23928
= 23265 64
subst 23930 21555 23383 23592 23268
subst 23843 23844 23390 23929 23931
refl 23840
law 23933
subst 23842 22115 23390 23932 23934
+ 1 23265
= 23271 23936
= 23262 1
= 23262 6195
= 23261 1
= 23261 70
refl 23258
law 23942
subst 23941 21555 23383 23592 23943
subst 23940 23416 23283 23450 23944
refl 23259
law 23946
subst 23939 23258 23283 23945 23947
subst 23938 23308 23276 23340 23948
+ 23259 22115
refl 23950
law 23951
subst 23937 23259 23276 23949 23952
subst 23272 23840 23608 23935 23953
subst 23272 23608 23279 23839 23954
subst 23272 23279 23252 23607 23955
subst 23264 22115 17 23270 23956
subst 23257 23259 584 23260 23957
mp 23253 23254 23958
intro 23959
mp 23250 2968 23960
intro 23961
gen 23962
mp 23245 2968 23963
intro 23964
dne 23965
mp 23242 2968 23966
intro 23967
gen 23968
mp 537 23237 23969
intro 23970
dne 23971
mp 551 23231 23972
intro 23973
intro 23974
intro 23975
gen 23976
gen 23977
gen 23978
gen 23979
gen 23980
mp 561 23224 23981
intro 23982
+ 8015 17
* 738 23984
+ 112 23985
= 23986 1
* 1 3815
* 112 112
* 17 23989
* 1 23990
+ 5 9481
+ 23991 23992
+ 23988 23993
+ 16385 23994
+ 64 23995
* 5 23984
+ 23997 112
* 23998 633
+ 23999 17
= 1 24000
= 24000 1
+ 23991 9481
+ 23988 24003
+ 16385 24004
+ 64 24005
+ 24006 5
* 5 4948
* 127 127
* 112 24009
* 5 24010
+ 112 4948
+ 24011 24012
+ 24008 24013
+ 8328 24014
+ 3804 24015
+ 24016 17
= 24017 1
+ 24005 5
+ 64 24019
+ 24015 17
+ 3804 24021
= 24022 4993
= 24021 1
+ 24004 5
+ 16385 24025
+ 24014 17
+ 8328 24027
= 24028 16452
= 24027 1
+ 24003 5
+ 23988 24031
+ 24013 17
+ 24008 24033
+ 24008 1
= 24034 24035
= 24033 1
+ 9481 5
+ 23991 24038
+ 24012 17
+ 24011 24040
+ 24011 1
= 24041 24042
= 24040 1
+ 5 3815
+ 17 24045
+ 112 25
+ 17 113
= 24047 24048
spec 9538 5 9539
spec 24049 3815 24050
+ 17 17099
+ 4948 17
+ 112 24053
= 24054 113
= 6453 9496
spec 15 3815 2968
spec 24056 5 24057
refl 24052
law 24059
subst 24055 17099 24045 24058 24060
+ 24012 1
+ 112 6453
= 24062 24063
spec 15955 3815 15956
spec 24064 5 24065
subst 24044 24052 24046 24061 24066
subst 24044 24046 23992 24051 24067
refl 24039
law 24069
subst 24043 24038 23992 24068 24070
+ 24013 1
+ 24011 24062
= 24072 24073
* 274 274
* 127 24075
* 17 24076
+ 24077 5
+ 24078 1
+ 24077 8
= 24079 24080
all 24081
spec 23 23991 2968
spec 24082 9481 24083
spec 24074 5 24084
subst 24037 24039 23993 24071 24085
refl 24032
law 24087
subst 24036 24031 23993 24086 24088
+ 24014 1
+ 24008 24072
= 24090 24091
* 17 16395
+ 24093 5
+ 24094 1
+ 24093 8
= 24095 24096
all 24097
spec 23 23988 2968
spec 24098 24003 24099
spec 24092 5 24100
subst 24030 24032 23994 24089 24101
refl 24026
law 24103
subst 24029 24025 23994 24102 24104
+ 24015 1
+ 8328 24090
= 24106 24107
spec 16825 24004 16826
spec 24108 5 24109
subst 24024 24026 23995 24105 24110
refl 24020
law 24112
subst 24023 24019 23995 24111 24113
+ 24016 1
+ 3804 24106
= 24115 24116
spec 17994 24005 17995
spec 24117 5 24118
subst 24018 24020 23996 24114 24119
= 24000 42
= 23999 1
+ 23988 17
+ 64 24123
* 24124 6158
+ 24008 112
+ 3804 24126
* 24127 6160
= 24128 1
+ 64 16385
+ 24130 24004
+ 3804 8328
+ 24132 1
+ 3804 16452
= 24133 24134
spec 17994 16385 17995
spec 24135 24004 24136
* 64 6158
* 24123 6158
+ 24138 24139
* 3804 6160
* 24126 6160
+ 24141 24142
= 24143 1
+ 24130 24139
+ 24132 24142
= 24146 24133
= 24142 1
+ 23988 23991
+ 24149 9481
+ 24008 24011
+ 24151 1
+ 24008 24042
= 24152 24153
spec 24098 23991 24099
spec 24154 9481 24155
* 23988 6158
+ 24157 9489
* 24008 6160
+ 24159 9490
= 24160 1
+ 24149 9489
+ 24151 9490
= 24163 24152
refl 24162
law 24165
subst 24164 9489 9481 9507 24166
= 24160 10154
= 24159 1
* 23988 51
* 23988 112
+ 24170 24171
* 24008 51
* 24008 127
+ 24173 24174
= 24175 1
+ 23988 24171
+ 24008 24174
= 24178 24035
= 24174 1
* 3815 112
* 1 24181
* 4948 127
* 5 24183
= 24184 59
* 112 6019
= 10762 24186
spec 8358 112 8359
spec 24187 112 24188
refl 24182
law 24190
subst 24185 24181 23990 24189 24191
* 24008 1
* 5 10762
= 24193 24194
spec 85 3815 8988
spec 24195 112 24196
subst 24180 24182 23991 24192 24197
refl 24177
law 24199
subst 24179 24171 23991 24198 24200
+ 1 24174
= 24175 24202
spec 53 23988 2968
refl 24172
law 24205
subst 24203 24170 23988 24204 24206
subst 24176 24177 24149 24201 24207
* 24008 231
+ 24173 24193
= 24209 24210
* 24093 8
* 24093 5
* 24093 1
+ 24213 24214
= 24212 24215
all 24216
spec 74 23988 2968
spec 24217 51 24218
spec 24211 112 24219
subst 24169 24172 24149 24208 24220
refl 24158
law 24222
subst 24168 24157 24149 24221 24223
subst 24161 24162 24150 24167 24224
* 24126 1
+ 24193 328
= 24226 24227
* 24094 1
+ 24214 59
= 24229 24230
all 24231
spec 80 23988 2968
spec 24232 17 24233
spec 24228 6158 24234
subst 24148 24158 24150 24225 24235
subst 24148 24150 24004 24156 24236
refl 24145
law 24238
subst 24147 24139 24004 24237 24239
+ 1 24142
= 24143 24241
= 24141 1
* 64 51
+ 24244 17047
* 3804 51
+ 24246 8331
= 24247 1
+ 64 17047
+ 3804 8331
= 24250 4993
refl 24249
law 24252
subst 24251 17047 16385 17091 24253
+ 1 8331
= 24247 24255
spec 53 64 2968
refl 24245
law 24258
subst 24256 24244 64 24257 24259
subst 24248 24249 24130 24254 24260
* 3804 231
+ 24246 17087
= 24262 24263
spec 17955 51 17956
spec 24264 112 24265
subst 24243 24245 24130 24261 24266
refl 24140
law 24268
subst 24242 24138 24130 24267 24269
subst 24144 24145 24131 24240 24270
* 24127 1
+ 17087 24226
= 24272 24273
spec 17103 24123 17104
spec 24274 6158 24275
subst 24129 24140 24131 24271 24276
subst 24129 24131 24006 24137 24277
* 24124 373
* 24127 633
= 24280 24272
refl 24279
law 24282
subst 24281 373 6158 6218 24283
= 23999 9765
= 23998 1
+ 64 23988
+ 24287 17
+ 3804 24008
+ 24289 1
+ 3804 24035
= 24290 24291
spec 17994 23988 17995
spec 24292 17 24293
= 23998 9523
= 23997 1
* 1 24045
* 5 25
+ 3804 59
= 24298 24299
spec 73 5 9041
spec 24300 3815 24301
= 23997 59
= 23984 1
= 23984 42
refl 517
law 24306
subst 24305 421 3815 9554 24307
subst 24304 17099 24045 24058 24308
refl 520
law 24310
subst 24303 517 24045 24309 24311
subst 24296 24297 24287 24302 24312
refl 521
law 24314
subst 24295 520 24287 24313 24315
subst 24286 24288 24124 24294 24316
refl 522
law 24318
subst 24285 521 24124 24317 24319
subst 24122 24279 24125 24284 24320
subst 24122 24125 24006 24278 24321
refl 523
law 24323
subst 24121 522 24006 24322 24324
subst 24002 24007 23996 24120 24325
subst 24001 523 23996 24326 24324
+ 23991 24045
+ 23988 24328
+ 16385 24329
+ 64 24330
+ 17 24331
+ 17 4948
+ 24011 24333
+ 24008 24334
+ 8328 24335
+ 3804 24336
+ 112 24337
= 24338 1
+ 17 24330
+ 64 24340
+ 112 24336
+ 3804 24342
= 24343 4993
= 24342 1
+ 17 24329
+ 16385 24346
+ 112 24335
+ 8328 24348
= 24349 16452
= 24348 1
+ 17 24328
+ 23988 24352
+ 112 24334
+ 24008 24354
= 24355 24035
= 24354 1
+ 23991 24046
+ 112 24333
+ 24011 24359
= 24360 24042
refl 24358
law 24362
subst 24361 24046 23992 24051 24363
+ 112 24042
+ 24011 113
= 24365 24366
spec 9538 23991 9539
spec 24367 24045 24368
subst 24357 24358 23993 24364 24369
refl 24353
law 24371
subst 24356 24352 23993 24370 24372
+ 112 24035
+ 24008 113
= 24374 24375
spec 9538 23988 9539
spec 24376 24328 24377
subst 24351 24353 23994 24373 24378
refl 24347
law 24380
subst 24350 24346 23994 24379 24381
+ 112 16452
+ 8328 113
= 24383 24384
spec 9538 16385 9539
spec 24385 24329 24386
subst 24345 24347 23995 24382 24387
refl 24341
law 24389
subst 24344 24340 23995 24388 24390
+ 112 4993
+ 3804 113
= 24392 24393
spec 9538 64 9539
spec 24394 24330 24395
subst 24339 24341 23996 24391 24396
= 23986 113
= 23985 1
+ 1 2648
+ 51 24400
* 24401 24045
+ 5 8027
+ 51 24403
* 24404 24333
= 24405 1
+ 16385 24149
+ 64 24407
+ 24045 24408
+ 8328 24151
+ 3804 24410
+ 24333 24411
= 24412 1
+ 23991 3815
+ 23988 24414
+ 16385 24415
+ 64 24416
+ 5 24417
+ 24011 4948
+ 24008 24419
+ 8328 24420
+ 3804 24421
+ 17 24422
= 24423 1
+ 5 24416
+ 64 24425
+ 17 24421
+ 3804 24427
= 24428 4993
= 24427 1
+ 5 24415
+ 16385 24431
+ 17 24420
+ 8328 24433
= 24434 16452
= 24433 1
+ 5 24414
+ 23988 24437
+ 17 24419
+ 24008 24439
= 24440 24035
+ 17 24042
+ 24011 25
= 24442 24443
spec 23639 23991 23640
spec 24444 3815 24445
refl 24438
law 24447
subst 24441 24437 24328 24446 24448
+ 17 24035
+ 24008 25
= 24450 24451
spec 23639 23988 23640
spec 24452 24414 24453
subst 24436 24438 24329 24449 24454
refl 24432
law 24456
subst 24435 24431 24329 24455 24457
+ 17 16452
+ 8328 25
= 24459 24460
spec 23639 16385 23640
spec 24461 24415 24462
subst 24430 24432 24330 24458 24463
refl 24426
law 24465
subst 24429 24425 24330 24464 24466
+ 17 4993
+ 3804 25
= 24468 24469
spec 23639 64 23640
spec 24470 24416 24471
subst 24424 24426 24331 24467 24472
+ 3815 24408
+ 5 24474
+ 4948 24411
+ 17 24476
= 24477 25
= 24476 1
+ 3815 24407
+ 64 24480
+ 4948 24410
+ 3804 24482
= 24483 4993
= 24482 1
+ 3815 24149
+ 16385 24486
+ 4948 24151
+ 8328 24488
= 24489 16452
= 24488 1
+ 3815 23991
+ 23988 24492
+ 4948 24011
+ 24008 24494
= 24495 24035
spec 24056 23991 24057
refl 24493
law 24498
subst 24496 24492 24414 24497 24499
+ 4948 24035
+ 24008 6453
= 24501 24502
+ 16395 8
+ 16395 1
+ 5 24505
= 24504 24506
all 24507
spec 34 3815 2968
spec 24508 23988 24509
spec 24503 23991 24510
subst 24491 24493 24415 24500 24511
refl 24487
law 24513
subst 24490 24486 24415 24512 24514
+ 4948 16452
+ 8328 6453
= 24516 24517
spec 24508 16385 24509
spec 24518 24149 24519
subst 24485 24487 24416 24515 24520
refl 24481
law 24522
subst 24484 24480 24416 24521 24523
+ 4948 4993
+ 3804 6453
= 24525 24526
spec 24508 64 24509
spec 24527 24407 24528
subst 24479 24481 24417 24524 24529
refl 24475
law 24531
subst 24478 24474 24417 24530 24532
+ 24333 1
+ 17 6453
= 24534 24535
spec 10139 3815 10140
spec 24536 24408 24537
subst 24413 24475 24418 24533 24538
subst 24413 24418 24331 24473 24539
* 51 24045
* 24400 24045
+ 24541 24542
* 51 24333
* 24403 24333
+ 24544 24545
= 24546 1
+ 24045 24542
+ 24333 24545
= 24549 24534
= 24545 1
+ 16385 23991
+ 24287 24552
+ 8328 24011
+ 24289 24554
= 24555 1
+ 23988 24552
+ 64 24557
+ 24008 24554
+ 3804 24559
= 24560 4993
+ 24008 16452
+ 8328 24035
= 24562 24563
+ 24093 1
+ 5 24565
= 24096 24566
all 24567
spec 34 23988 2968
spec 24568 16385 24569
spec 24564 23991 24570
refl 24558
law 24572
subst 24561 24557 24407 24571 24573
spec 24292 24552 24293
subst 24556 24558 24408 24574 24575
* 2648 24045
+ 24297 24577
* 5 24333
* 8027 24333
+ 24579 24580
= 24581 1
+ 24287 24577
+ 24289 24580
= 24584 24290
= 24580 1
* 2648 5
* 2648 3815
+ 24587 24588
* 8027 4948
+ 8380 24590
= 24591 1
+ 16385 24588
+ 8328 24590
= 24594 16452
= 24590 1
* 112 3815
* 1 24597
* 127 4948
* 5 24599
= 24600 59
= 24599 1
* 421 112
* 8015 127
= 24604 5735
refl 24603
law 24606
subst 24605 421 3815 9554 24607
= 1 24604
* 8015 1
* 127 328
= 24610 24611
spec 16871 17 16872
spec 24612 112 24613
subst 24609 24603 24597 24614 24607
subst 24602 24603 24181 24608 24615
subst 24602 24181 23990 24189 24616
refl 24598
law 24618
subst 24601 24597 23990 24617 24619
* 8027 1
* 5 6019
= 24621 24622
spec 85 112 8988
spec 24623 3815 24624
subst 24596 24598 23991 24620 24625
refl 24593
law 24627
subst 24595 24588 23991 24626 24628
+ 1 24590
= 24591 24630
= 8380 1
* 1 148
= 8371 59
refl 24633
law 24635
subst 24634 148 2711 6022 24636
spec 24623 5 24624
subst 24632 24633 16385 24637 24638
refl 24589
law 24640
subst 24631 24587 16385 24639 24641
subst 24592 24593 24552 24629 24642
* 8027 25
+ 8380 24621
= 24644 24645
* 8032 8
* 8032 5
+ 24648 8381
= 24647 24649
all 24650
spec 74 2648 2968
spec 24651 5 24652
spec 24646 3815 24653
subst 24586 24589 24552 24643 24654
refl 24583
law 24656
subst 24585 24577 24552 24655 24657
+ 1 24580
= 24581 24659
refl 24578
law 24661
subst 24660 24297 24287 24302 24662
subst 24582 24583 24553 24658 24663
* 24403 1
+ 59 24621
= 24665 24666
spec 79 2648 9561
spec 24667 24045 24668
subst 24551 24578 24553 24664 24669
subst 24551 24553 24408 24576 24670
refl 24548
law 24672
subst 24550 24542 24408 24671 24673
+ 1 24545
= 24546 24675
= 24544 1
* 51 3815
+ 240 24678
* 51 4948
+ 6164 24680
= 24681 1
+ 5 24678
+ 17 24680
= 24684 25
spec 56 3815 2968
refl 24683
law 24687
subst 24685 24678 3815 24686 24688
+ 1 24680
= 24681 24690
refl 24679
law 24692
subst 24691 240 5 6175 24693
subst 24682 24683 24045 24689 24694
* 51 25
+ 6164 55
= 24696 24697
spec 17026 5 17027
spec 24698 3815 24699
subst 24677 24679 24045 24695 24700
refl 24543
law 24702
subst 24676 24541 24045 24701 24703
subst 24547 24548 24409 24674 24704
* 24404 1
+ 55 24665
= 24706 24707
spec 6187 24400 6188
spec 24708 24045 24709
subst 24406 24543 24409 24705 24710
subst 24406 24409 24331 24540 24711
* 24401 517
* 24404 23984
= 24714 24706
refl 24713
law 24716
subst 24715 517 24045 24309 24717
* 1 23984
= 23985 24719
= 738 1
+ 24400 51
+ 24403 51
= 24723 1
+ 51 2648
+ 1 24725
spec 9590 2648 9592
+ 2648 51
+ 1 24728
+ 8027 51
+ 5 24730
= 24731 8
+ 8027 1
+ 1 8027
= 24733 24734
spec 15 2648 2968
spec 24735 51 24736
refl 24729
law 24738
subst 24732 24728 24725 24737 24739
+ 24403 1
+ 5 24733
= 24741 24742
spec 22 2648 9602
spec 24743 51 24744
subst 24724 24729 24726 24740 24745
subst 24724 24726 24401 24727 24746
s 24400
= 1 24723
+ 24400 0
s 24750
+ 24403 0
s 24752
= 24753 193
add0 24400
law 24755
refl 24751
law 24757
subst 24754 24750 24400 24756 24758
addS 24400 0
law 24760
subst 24724 24751 24748 24759 24761
refl 24722
law 24763
subst 24749 24722 24748 24762 24764
= 738 193
= 640 1
* 6158 1
* 6160 5
= 24769 1
+ 55 328
+ 240 6236
= 24772 1
+ 1 328
+ 5 6236
= 24775 8
spec 6020 1 6021
refl 24774
law 24778
subst 24776 328 2648 24777 24779
+ 1 6236
= 24772 24781
refl 24771
law 24783
subst 24782 55 1 17539 24784
subst 24773 24774 24400 24780 24785
spec 6182 1 6189
subst 24770 24771 24400 24786 24787
= 640 64
refl 378
law 24790
subst 24789 373 6158 6218 24791
subst 24767 24768 24400 24788 24792
refl 516
law 24794
subst 24766 378 24400 24793 24795
subst 24721 24748 24722 24765 24796
subst 24721 24722 24401 24747 24797
refl 518
law 24799
subst 24720 516 24401 24798 24800
subst 24399 24713 24402 24718 24801
subst 24399 24402 24331 24712 24802
refl 519
law 24804
subst 24398 518 24331 24803 24805
subst 23987 24332 23996 24397 24806
subst 23987 23996 523 24327 24807
gen 24808
gen 24809
gen 24810
gen 24811
mp 528 23983 24812
intro 24813
imp 495 22819
all 24815
imp 24816 89
all 24817
imp 24818 89
imp 204 24819
all 24820
spec 24820 1 2968
mp 92 24822 5036
intro 24823
imp 377 22819
all 24825
imp 24826 89
all 24827
imp 24828 89
imp 451 24829
imp 24820 24830
all 24831
imp 1330 506
all 24833
imp 24834 89
all 24835
imp 24836 89
imp 97 24837
ind 24820
* 6 112
s 24840
* 24841 1
* 260 0
s 24843
= 24842 24844
imp 24845 89
all 24846
imp 24847 89
imp 1330 24848
all 24849
spec 24835 0 2968
spec 181 1 2968
imp 97 186
imp 258 24853
spec 5326 0 5328
spec 24854 1 24855
mp 1330 24856 2968
mp 97 24857 13344
mp 180 24852 24858
intro 24859
dne 24860
intro 24861
gen 24862
mp 24850 24851 24863
intro 24864
intro 24865
mp 24838 24839 24866
spec 22074 5 22075
mp 102 24868 22077
mp 451 24869 2968
mp 204 2968 24870
* 21586 17
s 24872
= 22829 24873
imp 24874 89
all 24875
imp 24876 89
imp 14417 24877
all 24878
imp 24879 89
all 24880
imp 24881 89
* 456 5
= 24883 23020
imp 24884 89
all 24885
imp 24886 89
imp 24887 89
all 24888
* 586 5
= 24890 23031
imp 24891 89
all 24892
imp 24893 89
imp 24894 89
all 24895
imp 24896 89
imp 14380 24897
imp 14213 24898
imp 21584 24899
imp 3117 24900
imp 9466 21630
imp 235 24902
all 24903
* 757 5
s 23056
= 24905 24906
imp 24907 89
all 24908
imp 24909 89
imp 24910 89
all 24911
imp 24912 89
imp 451 24913
imp 13076 24914
imp 24904 24915
imp 3121 24916
all 24917
= 59 762
imp 24919 89
all 24920
imp 24921 89
imp 436 24922
imp 235 24923
all 24924
* 790 5
* 20916 1
s 24927
= 24926 24928
imp 24929 89
all 24930
imp 24931 89
imp 24932 89
all 24933
imp 24934 89
imp 451 24935
imp 447 24936
imp 24925 24937
imp 3279 24938
all 24939
all 24940
spec 472 112 2968
spec 24941 17 24942
spec 24918 17 24943
spec 24901 5 24944
mp 432 24945 2968
mp 443 24946 2968
mp 5023 24947 5480
mp 812 24948 2968
= 7 635
imp 24950 89
all 24951
imp 24952 89
* 23160 17
s 24954
= 23192 24955
imp 24956 89
all 24957
imp 24958 89
imp 24953 24959
all 24960
imp 24961 89
all 24962
imp 24963 89
= 7 861
imp 24965 89
all 24966
imp 24967 89
* 21827 1
* 21858 17
s 24970
= 24969 24971
imp 24972 89
all 24973
imp 24974 89
imp 24968 24975
all 24976
imp 24977 89
all 24978
imp 24979 89
* 127 24955
+ 24981 17
* 23160 24982
s 24983
= 23192 24984
imp 24985 89
all 24986
imp 24987 89
imp 24953 24988
all 24989
* 17 23020
+ 24991 1
spec 24978 24992 2968
* 790 1
= 24994 5
imp 24995 89
all 24996
imp 24997 89
s 23265
* 22878 24999
* 112 24999
+ 25001 5
* 21586 25002
s 25003
= 1 24984
* 23160 1
s 25006
* 127 25007
+ 25008 1
* 23160 25009
s 25010
* 23162 25007
= 25011 25012
* 21858 1
s 25014
* 5 25015
+ 25016 1
* 21858 25017
s 25018
* 21858 5
s 25020
* 25021 25015
= 25019 25022
all 25023
spec 483 21586 2968
spec 25024 112 25025
spec 25013 5 25026
refl 25004
law 25028
subst 25005 25004 25000 25027 25029
imp 5489 89
* 23162 24955
= 23192 25032
imp 25033 89
all 25034
imp 25035 89
* 21858 274
s 25037
= 24994 25038
imp 25039 89
all 25040
imp 25041 89
* 25038 5
= 24994 25043
imp 25044 89
all 25045
imp 25046 89
imp 25042 25047
= 23112 17
imp 25049 89
all 25050
imp 25051 89
= 23112 69
imp 25053 89
all 25054
imp 25055 89
imp 25052 25056
all 25057
* 193 584
s 25059
spec 339 25060 2968
spec 25058 22878 25061
spec 25048 24999 25062
= 7 274
imp 25064 89
all 25065
imp 25066 89
= 24969 25038
imp 25068 89
all 25069
imp 25070 89
imp 23189 25071
spec 25072 1 2968
spec 209 127 22773
spec 342 1 2968
spec 341 127 25075
mp 24953 25076 2968
mp 10332 25074 25077
mp 25031 25078 2968
mp 25067 25073 25079
mp 23196 25063 25080
mp 25036 2968 25081
intro 25082
* 21858 112
s 25084
* 25038 25085
= 24969 25086
imp 25087 89
all 25088
imp 25089 89
subst 5270 1 127 2968 5291
* 861 762
s 25092
* 25093 1
= 25094 5
imp 25095 89
all 25096
imp 25097 89
* 24999 22878
= 1 25032
* 23162 1
* 1 23162
= 25101 25102
spec 66 22878 2968
spec 25103 24999 25104
refl 25000
law 25106
subst 25100 25000 25099 25105 25107
* 20886 1
= 25109 24955
imp 25110 89
all 25111
imp 25112 89
= 25094 25085
imp 25114 89
all 25115
imp 25116 89
* 25085 5
= 25094 25118
imp 25119 89
all 25120
imp 25121 89
imp 25117 25122
* 1038 795
s 25124
* 25125 1
= 25126 17
imp 25127 89
all 25128
imp 25129 89
= 25126 69
imp 25131 89
all 25132
imp 25133 89
imp 25130 25134
all 25135
spec 339 20857 2968
spec 25136 24999 25137
spec 25123 22878 25138
* 20857 17
= 25140 24999
spec 25111 17 2968
mp 25141 25142 2968
intro 25143
mp 25113 25139 25144
subst 25098 25099 25000 25108 25145
subst 25090 127 1 25091 25146
mp 25036 2968 25147
intro 25148
mp 25031 25083 25149
intro 25150
dne 25151
subst 24998 25000 25004 25030 25152
intro 25153
gen 25154
mp 24990 24993 25155
intro 25156
mp 24980 2968 25157
intro 25158
gen 25159
mp 24886 2968 25160
intro 25161
dne 25162
mp 24964 2968 25163
intro 25164
gen 25165
mp 24889 24949 25166
intro 25167
dne 25168
mp 24882 2968 25169
intro 25170
gen 25171
mp 24818 24871 25172
intro 25173
dne 25174
intro 25175
intro 25176
gen 25177
mp 24832 24867 25178
mp 24821 24824 25179
intro 25180
intro 25181
gen 25182
gen 25183
mp 515 24814 25184
intro 25185
* 17 5975
+ 25187 5
* 112 25188
s 25189
= 25190 1
* 17 17
* 5 25192
* 1 25193
+ 4989 3804
+ 25194 25195
+ 51 25196
* 5250 5975
= 1 25198
= 25198 1
+ 51 3804
+ 51 4989
* 25201 25202
+ 51 3815
* 25204 6009
= 25205 1
+ 25194 3804
+ 25202 25207
* 5 23990
+ 25209 3815
+ 6009 25210
= 25211 1
+ 4989 25207
+ 51 25213
+ 2711 25210
+ 51 25215
= 25216 231
+ 25209 1
+ 2711 25218
+ 25209 8981
= 25219 25220
+ 4976 8
+ 5 6013
= 25222 25223
all 25224
spec 34 4989 2968
spec 25225 25194 25226
spec 25221 3804 25227
refl 25214
law 25229
subst 25217 25213 25196 25228 25230
+ 6009 1
+ 51 8981
= 25232 25233
spec 11708 4989 11709
spec 25234 25207 25235
subst 25212 25214 25197 25231 25236
* 51 25202
* 3804 25202
+ 25238 25239
* 51 6009
* 3815 6009
+ 25241 25242
= 25243 1
+ 25202 25239
+ 6009 25242
= 25246 25232
= 25242 1
+ 3804 25194
+ 1 3815
= 4998 25250
spec 15 3804 2968
spec 25251 25194 25252
* 3804 4989
+ 24246 25254
* 3815 51
* 3815 2711
+ 25256 25257
= 25258 1
+ 3804 25254
+ 3815 25257
= 25261 4998
= 25257 1
* 1 25192
* 5 25264
* 5 23989
* 17 25266
= 25267 1
* 64 25192
spec 17089 25192 17090
* 59 25192
* 69 23989
* 1 23989
= 25272 25273
refl 25271
law 25275
subst 25274 59 64 17125 25276
= 1 25272
spec 84 25192 17130
subst 25278 25271 25265 25279 25276
subst 25268 25271 25269 25277 25280
subst 25268 25269 25194 25270 25281
* 17 4989
* 5 25283
* 112 2711
* 17 25285
= 25286 70
= 25285 1
* 4989 17
spec 8987 17 8989
* 70 17
* 148 112
= 25292 2648
refl 25291
law 25294
subst 25293 70 4989 8994 25295
= 1 25292
spec 8337 17 8999
subst 25297 25291 25283 25298 25295
subst 25288 25291 25289 25296 25299
subst 25288 25289 25264 25290 25300
refl 25284
law 25302
subst 25287 25283 25264 25301 25303
spec 8334 4989 8340
subst 25263 25284 25265 25304 25305
subst 25263 25265 25194 25282 25306
refl 25260
law 25308
subst 25262 25254 25194 25307 25309
+ 1 25257
= 25258 25311
spec 53 3804 2968
refl 25255
law 25314
subst 25312 24246 3804 25313 25315
subst 25259 25260 25249 25310 25316
* 3815 231
+ 25256 8332
= 25318 25319
* 4948 8
* 4948 5
+ 25322 10762
= 25321 25323
all 25324
spec 74 3804 2968
spec 25325 51 25326
spec 25320 4989 25327
subst 25248 25255 25249 25317 25328
subst 25248 25249 25207 25253 25329
refl 25245
law 25331
subst 25247 25239 25207 25330 25332
+ 1 25242
= 25243 25334
= 25241 1
* 51 4989
+ 7674 25337
* 51 2711
+ 7674 25339
= 25340 1
+ 51 25337
+ 51 25339
= 25343 231
spec 56 4989 2968
refl 25342
law 25346
subst 25344 25337 4989 25345 25347
+ 1 25339
= 25340 25349
refl 25338
law 25351
subst 25350 7674 51 7675 25352
subst 25341 25342 25202 25348 25353
* 51 231
+ 7674 55
= 25355 25356
spec 17026 51 17027
spec 25357 4989 25358
subst 25336 25338 25202 25354 25359
refl 25240
law 25361
subst 25335 25238 25202 25360 25362
subst 25244 25245 25208 25333 25363
* 25204 1
+ 55 8332
= 25365 25366
spec 6187 3804 6188
spec 25367 25202 25368
subst 25206 25240 25208 25364 25369
subst 25206 25208 25197 25237 25370
* 25201 474
* 25204 5975
= 25373 25365
= 5975 1
+ 4989 51
+ 1 2711
= 8981 25377
spec 15 4989 2968
spec 25378 51 25379
= 1 6012
= 6012 1
+ 4989 0
s 25383
= 6032 193
add0 4989
law 25386
refl 25384
law 25388
subst 25385 25383 4989 25387 25389
addS 4989 0
law 25391
subst 25382 25384 4990 25390 25392
refl 25376
law 25394
subst 25381 25376 4990 25393 25395
= 5975 193
refl 474
law 25398
subst 25397 70 4989 8994 25399
subst 25375 4990 25376 25396 25400
subst 25375 25376 25202 25380 25401
refl 25372
law 25403
subst 25374 474 25202 25402 25404
* 1 5975
= 25198 25406
= 5250 1
+ 3804 51
spec 25251 51 25252
+ 3815 51
= 1 25411
= 25411 1
+ 3804 0
s 25414
+ 3815 0
s 25416
= 25417 193
add0 3804
law 25419
refl 25415
law 25421
subst 25418 25414 3804 25420 25422
addS 3804 0
law 25424
subst 25413 25415 3805 25423 25425
refl 25409
law 25427
subst 25412 25409 3805 25426 25428
= 5250 193
refl 479
law 25431
subst 25430 69 3804 8347 25432
subst 25408 3805 25409 25429 25433
subst 25408 25409 25201 25410 25434
refl 480
law 25436
subst 25407 479 25201 25435 25437
subst 25200 25372 25203 25405 25438
subst 25200 25203 25197 25371 25439
subst 25199 480 25197 25440 25437
+ 25196 51
+ 2711 3815
+ 25209 25443
+ 25444 51
= 25445 1
+ 51 25195
+ 25194 25447
+ 25209 231
+ 51 25218
= 25449 25450
* 17 24010
+ 25452 8
+ 25452 1
+ 5 25454
= 25453 25455
all 25456
spec 34 25194 2968
spec 25457 51 25458
spec 25451 25195 25459
+ 25195 51
+ 25194 25461
+ 25443 51
+ 25209 25463
= 25464 25218
= 25463 1
+ 4989 25201
+ 2711 231
= 25468 25233
spec 25225 51 25226
spec 25469 3804 25470
+ 4989 25409
+ 2711 25411
= 25473 8981
refl 25472
law 25475
subst 25474 25409 25201 25410 25476
+ 25443 1
+ 2711 4998
= 25478 25479
+ 4976 5
+ 25481 1
= 25482 25222
all 25483
spec 23 4989 2968
spec 25484 3804 25485
spec 25480 51 25486
subst 25466 25472 25467 25477 25487
subst 25466 25467 25447 25471 25488
refl 25462
law 25490
subst 25465 25461 25447 25489 25491
+ 25444 1
+ 25209 25478
= 25493 25494
+ 25452 5
+ 25496 1
= 25497 25453
all 25498
spec 23 25194 2968
spec 25499 25195 25500
spec 25495 51 25501
subst 25446 25462 25448 25492 25502
subst 25446 25448 25197 25460 25503
s 25196
= 1 25445
+ 25196 0
s 25507
+ 25444 0
s 25509
= 25510 193
add0 25196
law 25512
refl 25508
law 25514
subst 25511 25507 25196 25513 25515
addS 25196 0
law 25517
subst 25446 25508 25505 25516 25518
refl 25442
law 25520
subst 25506 25442 25505 25519 25521
= 25190 193
= 25189 1
* 1 3804
+ 25525 5
+ 1 25526
* 17 25527
* 5 3815
+ 25529 17
+ 5 25530
* 112 25531
= 25532 1
* 17 25526
+ 70 25534
* 112 25530
+ 148 25536
= 25537 1
+ 4989 25534
+ 2711 25536
= 25540 8981
= 25536 1
* 17 25525
+ 25543 69
* 112 25529
+ 25545 421
= 25546 1
+ 25194 69
+ 25209 421
= 25549 25218
refl 25548
law 25551
subst 25550 69 3804 8347 25552
+ 1 421
= 25546 25554
= 25545 1
* 17 3804
* 1 25557
* 5 24597
= 25559 59
= 24597 1
* 3804 17
spec 8334 17 8340
* 69 17
= 24603 2648
refl 25564
law 25566
subst 25565 69 3804 8347 25567
= 1 24603
spec 8354 17 8360
subst 25569 25564 25557 25570 25567
subst 25561 25564 25562 25568 25571
subst 25561 25562 25193 25563 25572
refl 25558
law 25574
subst 25560 25557 25193 25573 25575
* 4989 3804
spec 8987 3804 8989
* 70 3804
* 148 3815
= 25580 23988
refl 25579
law 25582
subst 25581 70 4989 8994 25583
= 1 25580
spec 8337 3804 8999
subst 25585 25579 25543 25586 25583
subst 25556 25579 25577 25584 25587
subst 25556 25577 25558 25578 25588
subst 25556 25558 25194 25576 25589
refl 25544
law 25591
subst 25555 25543 25194 25590 25592
subst 25547 25548 25207 25553 25593
+ 25529 1
* 112 25595
+ 25545 328
= 25596 25597
spec 9019 25525 9020
spec 25598 5 25599
subst 25542 25544 25207 25594 25600
refl 25539
law 25602
subst 25541 25534 25207 25601 25603
+ 1 25536
= 25537 25605
refl 25535
law 25607
subst 25606 70 4989 8994 25608
subst 25538 25539 25213 25604 25609
spec 9015 25526 9021
subst 25533 25535 25213 25610 25611
subst 25533 25213 25196 25228 25612
= 25189 328
= 25188 1
+ 25526 1
+ 25530 5
= 25617 1
+ 25525 13
+ 25529 8
+ 5 25595
= 25620 25621
* 17 4948
+ 25623 8
+ 25623 1
+ 5 25625
= 25624 25626
all 25627
spec 34 25525 2968
spec 25628 1 25629
spec 25622 5 25630
+ 25525 8
+ 25529 18
= 25633 25595
refl 25632
law 25635
subst 25634 8 13 23597 25636
+ 25530 1
+ 25529 25
= 25638 25639
+ 25623 5
+ 25641 1
= 25642 25624
all 25643
spec 23 25525 2968
spec 25644 5 25645
spec 25640 1 25646
subst 25618 25632 25619 25637 25647
subst 25618 25619 25527 25631 25648
= 25188 13
= 25187 1
* 5 25202
* 17 6009
= 25653 1
+ 5 25525
spec 22792 25525 22793
* 5 4989
+ 9030 25657
* 17 2711
+ 9492 25659
= 25660 1
+ 5 25657
+ 17 25659
= 25663 25
= 25659 1
* 64 17
spec 17089 17 17090
* 59 17
* 69 112
= 25669 2648
refl 25668
law 25671
subst 25670 59 64 17125 25672
= 1 25669
spec 84 17 17130
subst 25674 25668 25657 25675 25672
subst 25665 25668 25666 25673 25676
subst 25665 25666 25525 25667 25677
refl 25662
law 25679
subst 25664 25657 25525 25678 25680
+ 1 25659
= 25660 25682
refl 25658
law 25684
subst 25683 9030 5 10160 25685
subst 25661 25662 25655 25681 25686
spec 10166 4989 10169
subst 25654 25658 25655 25687 25688
subst 25654 25655 25526 25656 25689
= 25187 70
refl 475
law 25692
subst 25691 474 25202 25402 25693
subst 25651 25652 25526 25690 25694
refl 476
law 25696
subst 25650 475 25526 25695 25697
subst 25615 25616 25527 25649 25698
refl 477
law 25700
subst 25614 476 25527 25699 25701
subst 25524 25528 25196 25613 25702
refl 478
law 25704
subst 25523 477 25196 25703 25705
subst 25191 25505 25442 25522 25706
subst 25191 25442 25197 25504 25707
subst 25191 25197 480 25441 25708
gen 25709
gen 25710
gen 25711
mp 484 25186 25712
intro 25713
* 19680 5
* 20857 1
s 25716
= 25715 25717
imp 25718 89
all 25719
imp 25720 89
imp 25721 89
all 25722
imp 25723 89
= 58 274
imp 25725 89
all 25726
spec 21583 193 2968
spec 314 1 2968
mp 314 25728 25729
imp 707 186
imp 21469 25731
spec 5326 17 5328
spec 25732 112 25733
+ 193 5
= 25735 17
spec 493 5 2968
+ 6 17
= 25738 1
+ 51 13
+ 168 5
= 1 25741
= 25741 1
+ 12748 5
= 25744 1
+ 51 18
= 25746 231
refl 9589
law 25748
subst 25747 8 13 23597 25749
+ 12748 1
+ 51 25
= 25751 25752
spec 11708 5 11709
spec 25753 1 25754
subst 25745 9589 25740 25750 25755
= 25741 13
= 168 1
spec 22792 51 22793
= 1 12753
= 12753 1
= 12758 193
refl 5347
law 25763
subst 25762 5346 5 14775 25764
addS 5 0
law 25766
subst 25761 5347 6 25765 25767
refl 5341
law 25769
subst 25760 5341 6 25768 25770
subst 25758 5341 6183 25759 25771
refl 7
law 25773
subst 25757 6 6183 25772 25774
subst 25743 11706 25740 25756 25775
subst 25742 7 25740 25776 25774
+ 231 5
spec 11708 1 11709
spec 11707 5 25779
= 25738 42
refl 25735
law 25782
subst 25781 193 231 5368 25783
subst 25739 25778 25740 25780 25784
subst 25739 25740 7 25777 25785
subst 25739 7 17 2968 25786
mp 25736 25737 25787
intro 25788
mp 495 25734 25789
mp 1870 25790 2968
mp 14380 25730 25791
* 21721 5
s 25109
= 25793 25794
imp 25795 89
all 25796
imp 25797 89
imp 25798 89
all 25799
imp 25800 89
* 19680 1
* 19679 19679
* 19679 25803
s 25804
= 25802 25805
imp 25806 89
all 25807
= 231 19679
imp 25809 89
all 25810
imp 25811 89
spec 419 452 2968
spec 15130 274 15131
mp 15120 25814 15133
mp 3121 25815 2968
mp 25812 25813 25816
* 635 762
s 25818
* 25819 5
s 25094
= 25820 25821
imp 25822 89
all 25823
imp 25824 89
imp 25825 89
all 25826
imp 25827 89
* 633 21720
* 5932 25829
+ 25830 5
* 21721 25831
= 25832 25794
imp 25833 89
all 25834
imp 25835 89
* 373 19679
* 2288 25837
+ 25838 1
spec 25826 25839 2968
* 19680 25839
* 20857 25838
s 25842
= 25841 25843
spec 25834 25838 2968
= 25832 1
* 19680 25838
+ 25847 25802
* 21721 25830
+ 25849 25793
= 25850 1
+ 25847 25805
* 21720 21720
* 21720 25853
s 25854
+ 25849 25855
= 25856 1
* 585 25838
s 25858
+ 25847 25859
* 20795 25830
s 25861
+ 25849 25862
= 25863 1
+ 19680 585
* 25865 25838
s 25866
+ 21721 20795
* 25868 25830
s 25869
* 1 25830
s 25871
= 25870 25872
= 1 20886
= 20886 1
+ 373 168
* 25876 584
s 25877
+ 633 373
* 25879 591
s 25880
= 25881 1
+ 19679 585
s 25883
= 1 25868
+ 21721 1
+ 21720 1
s 25887
= 25886 25888
spec 11 19679 2968
spec 25889 585 25890
refl 25865
law 25892
subst 25885 25865 25884 25891 25893
= 25881 193
* 25879 1
+ 643 378
= 25896 25897
+ 635 5
* 25899 1
+ 15261 59
= 25900 25901
all 25902
spec 80 373 2968
spec 25903 168 25904
spec 25898 584 25905
refl 25878
law 25907
subst 25895 25877 25883 25906 25908
subst 25882 25884 25865 25894 25909
s 5494
= 20886 25911
s 1555
= 1 25879
addS 373 17
law 25915
refl 25876
law 25917
subst 25914 25876 25913 25916 25918
+ 633 112
= 1 25920
refl 1555
law 25922
subst 25921 1555 127 2968 25923
subst 3852 127 1555 25924 4922
subst 3848 25913 25876 25919 25925
refl 20857
law 25927
subst 25912 633 25876 25926 25928
subst 25875 25878 25865 25910 25929
subst 25874 20857 25865 25930 25928
refl 25867
law 25932
subst 25873 25865 20857 25931 25933
+ 25847 25858
s 25935
+ 25849 25861
s 25937
= 25938 193
= 1 25869
* 25868 1
* 21721 1
* 20795 1
+ 25942 25943
= 25941 25944
+ 25819 5
* 25946 1
* 25819 1
+ 25948 59
= 25947 25949
all 25950
spec 80 19680 2968
spec 25951 585 25952
spec 25945 25838 25953
refl 25866
law 25955
subst 25940 25866 25935 25954 25956
refl 25936
law 25958
subst 25939 25935 25866 25957 25959
addS 25847 25858
law 25961
subst 25864 25936 25867 25960 25962
subst 25864 25867 25843 25934 25963
+ 25849 193
= 25856 25965
= 1 25861
= 25861 1
* 168 2288
* 584 25837
* 25969 25970
* 591 25829
* 1 25972
= 25973 25854
* 373 5932
= 1 25975
= 25975 1
* 373 909
* 633 19448
= 25979 643
refl 25978
law 25981
subst 25980 909 584 2968 25982
+ 25529 2711
+ 3804 25984
+ 5 25985
= 1 25979
= 25979 1
+ 5 3804
* 6158 25989
* 6160 9481
= 25991 1
+ 25989 25984
+ 9481 1
+ 17 4998
= 25994 25995
spec 10139 3804 10140
spec 25996 25984 25997
* 51 25989
* 112 25989
+ 25999 26000
* 51 9481
* 127 9481
+ 26002 26003
= 26004 1
+ 25989 26000
+ 9481 26003
= 26007 25994
= 26003 1
+ 2711 25529
spec 6015 25529 6016
* 112 3804
+ 148 26012
* 127 3815
+ 146 26014
= 26015 1
+ 2711 26012
+ 4976 26014
= 26018 6013
= 26014 1
* 5 421
* 17 8015
= 26022 70
refl 26021
law 26024
subst 26023 421 3815 9554 26025
* 2711 17
* 4976 1
* 17 6019
= 26028 26029
spec 8338 112 8339
spec 26030 17 26031
* 148 17
* 146 112
= 26034 2648
refl 26033
law 26036
subst 26035 148 2711 6022 26037
= 1 26034
* 146 1
* 127 70
= 26040 26041
spec 16871 5 16872
spec 26042 17 26043
subst 26039 26033 26012 26044 26037
subst 26020 26033 26027 26038 26045
subst 26020 26027 26021 26032 26046
subst 26020 26021 25529 26026 26047
refl 26017
law 26049
subst 26019 26012 25529 26048 26050
+ 1 26014
= 26015 26052
refl 26013
law 26054
subst 26053 148 2711 6022 26055
subst 26016 26017 26010 26051 26056
* 127 25
+ 146 6019
= 26058 26059
* 274 8
+ 6245 8031
= 26061 26062
all 26063
spec 74 112 2968
spec 26064 5 26065
spec 26060 3804 26066
subst 26009 26013 26010 26057 26067
subst 26009 26010 25984 26011 26068
refl 26006
law 26070
subst 26008 26000 25984 26069 26071
+ 1 26003
= 26004 26073
= 26002 1
* 51 3804
+ 240 26076
+ 6164 24678
= 26078 1
+ 5 26076
+ 17 24678
= 26081 25
spec 56 3804 2968
refl 26080
law 26084
subst 26082 26076 3804 26083 26085
+ 1 24678
= 26078 26087
refl 26077
law 26089
subst 26088 240 5 6175 26090
subst 26079 26080 25989 26086 26091
spec 24698 3804 24699
subst 26075 26077 25989 26092 26093
refl 26001
law 26095
subst 26074 25999 25989 26094 26096
subst 26005 26006 25993 26072 26097
spec 6182 25989 6189
subst 25992 26001 25993 26098 26099
subst 25992 25993 25986 25998 26100
* 6158 909
* 6160 19448
= 26103 6180
= 19448 1
* 12748 5
* 6158 17
= 26107 1
+ 240 69
+ 6164 421
= 26110 1
+ 5 69
+ 17 421
= 26113 25
refl 26112
law 26115
subst 26114 69 3804 8347 26116
= 26110 25554
refl 26109
law 26119
subst 26118 240 5 6175 26120
subst 26111 26112 25989 26117 26121
= 24768 24771
spec 6187 17 6188
spec 26123 5 26124
subst 26108 26109 25989 26122 26125
= 19448 4989
refl 909
law 26128
subst 26127 168 12748 12771 26129
subst 26105 26106 25989 26126 26130
refl 26102
law 26132
subst 26104 909 25989 26131 26133
* 1 19448
= 25979 26135
subst 26136 373 6158 6218 25982
subst 25988 26102 25990 26134 26137
subst 25988 25990 25986 26101 26138
subst 25987 25978 25986 26139 25982
* 12748 6155
* 6158 10133
= 26142 1
+ 3804 25529
+ 6155 26144
+ 3815 25623
+ 10133 26146
= 26147 1
+ 2711 26144
+ 5 26149
+ 4976 26146
+ 17 26151
= 26152 25
= 26151 1
+ 3804 26010
+ 4976 25623
+ 3815 26156
= 26157 4998
refl 26155
law 26159
subst 26158 26010 25984 26011 26160
+ 4976 4998
+ 3815 6013
= 26162 26163
+ 869 8
+ 869 1
+ 5 26166
= 26165 26167
all 26168
spec 34 2711 2968
spec 26169 3804 26170
spec 26164 25529 26171
subst 26154 26155 25985 26161 26172
refl 26150
law 26174
subst 26153 26149 25985 26173 26175
spec 10136 26144 10141
subst 26148 26150 25986 26176 26177
* 51 6155
* 17 6155
+ 26179 26180
* 51 10133
* 112 10133
+ 26182 26183
= 26184 1
+ 6155 26180
+ 10133 26183
= 26187 10134
= 26183 1
+ 69 25659
* 112 4976
+ 421 26191
= 26192 1
+ 3804 25659
+ 3815 26191
= 26195 4998
= 26191 1
* 3804 112
spec 8334 112 8340
* 421 127
= 26200 5735
refl 25669
law 26202
subst 26201 69 3804 8347 26203
= 1 26200
spec 8354 112 8360
subst 26205 25669 25659 26206 26203
subst 26197 25669 26198 26204 26207
subst 26197 26198 25529 26199 26208
refl 26194
law 26210
subst 26196 25659 25529 26209 26211
+ 1 26191
= 26192 26213
refl 26190
law 26215
subst 26214 69 3804 8347 26216
subst 26193 26194 26144 26212 26217
* 112 25
+ 421 328
= 26219 26220
spec 9019 5 9020
spec 26221 2711 26222
subst 26189 26190 26144 26218 26223
refl 26186
law 26225
subst 26188 26180 26144 26224 26226
+ 1 26183
= 26184 26228
= 26182 1
+ 240 25339
* 51 4976
+ 6164 26232
= 26233 1
+ 5 25339
+ 17 26232
= 26236 25
spec 56 2711 2968
refl 26235
law 26239
subst 26237 25339 2711 26238 26240
+ 1 26232
= 26233 26242
refl 26231
law 26244
subst 26243 240 5 6175 26245
subst 26234 26235 6155 26241 26246
spec 24698 2711 24699
subst 26230 26231 6155 26247 26248
refl 26181
law 26250
subst 26229 26179 6155 26249 26251
subst 26185 26186 26145 26227 26252
spec 26123 6155 26124
subst 26143 26181 26145 26253 26254
subst 26143 26145 25986 26178 26255
* 12748 2288
* 6158 5932
= 26258 24768
refl 26257
law 26260
subst 26259 2288 6155 6222 26261
* 1 5932
= 25975 26263
refl 25969
law 26265
subst 26264 168 12748 12771 26266
subst 25977 26257 26141 26262 26267
subst 25977 26141 25986 26256 26268
subst 25977 25986 25978 26140 26269
subst 25977 25978 19679 25983 26270
subst 25976 25969 19679 26271 26266
* 21720 1
= 26273 25854
= 1 25972
= 25972 1
* 584 373
* 26277 19679
* 591 633
* 26279 21720
* 1 21720
= 26280 26281
spec 5495 373 5496
refl 26278
law 26284
subst 26282 26277 19679 26283 26285
= 1 26280
* 26279 1
* 591 643
= 26288 26289
spec 12437 373 12438
spec 26290 19679 26291
subst 26287 26278 25970 26292 26285
subst 26276 26278 25803 26286 26293
refl 25970
law 26295
subst 26275 25970 25803 26294 26296
refl 25804
law 26298
subst 26274 25803 25970 26297 26299
subst 25974 19679 25969 26272 26300
* 5932 1
* 20795 26302
* 25975 5493
= 26303 26304
* 20841 59
* 640 10547
= 26306 26307
all 26308
* 7040 59
* 1476 70
= 26310 26311
all 26312
all 26313
spec 427 168 2968
spec 26314 584 26315
spec 26309 2288 26316
spec 26305 25837 26317
subst 25968 25971 25804 26301 26318
refl 25858
law 26320
subst 25967 25858 25804 26319 26321
refl 25852
law 26323
subst 25966 25804 25858 26322 26324
subst 25857 25860 25843 25964 26325
+ 25849 1
= 25850 26327
refl 25848
law 26329
subst 26328 25802 25805 2968 26330
subst 25851 25852 25843 26326 26331
+ 25830 1
* 21721 26333
+ 25849 25942
= 26334 26335
* 25819 8
+ 25820 25948
= 26337 26338
all 26339
spec 74 19680 2968
spec 26340 25838 26341
spec 26336 1 26342
subst 25846 25848 25843 26332 26343
mp 25844 25845 26344
intro 26345
mp 25836 25840 26346
intro 26347
mp 25828 2968 26348
intro 26349
gen 26350
mp 25808 25817 26351
intro 26352
dne 26353
mp 25801 2968 26354
intro 26355
gen 26356
mp 25727 25792 26357
intro 26358
dne 26359
mp 25724 2968 26360
intro 26361
gen 26362
mp 450 2968 26363
intro 26364
dne 26365
intro 26366
intro 26367
intro 26368
intro 26369
gen 26370
gen 26371
gen 26372
gen 26373
mp 473 25714 26374
intro 26375
* 8015 69
= 26377 1
* 112 83
* 112 69
* 127 26380
= 26381 1
* 112 17088
* 146 148
= 1 26384
spec 26042 70 26043
refl 423
law 26387
subst 26385 423 26383 26386 26388
= 26381 6019
= 26380 1
* 17 148
= 1 26392
= 26392 1
= 26392 70
refl 17088
law 26396
subst 26395 70 4989 8994 26397
subst 26394 25657 25525 25678 26398
subst 26393 17088 25525 26399 26397
* 17 64
= 26012 1
* 1 69
= 26021 59
refl 26403
law 26405
subst 26404 69 3804 8347 26406
* 4989 5
spec 8987 5 8989
* 70 5
= 26033 4989
refl 26410
law 26412
subst 26411 70 4989 8994 26413
= 1 26033
spec 8337 5 8999
subst 26415 26410 26401 26416 26413
subst 26402 26410 26408 26414 26417
subst 26402 26408 26403 26409 26418
subst 26402 26403 25525 26407 26419
= 26380 328
refl 83
law 26422
subst 26421 59 64 17125 26423
subst 26391 26401 25525 26420 26424
subst 26391 25525 17088 26400 26425
refl 26379
law 26427
subst 26390 83 17088 26426 26428
subst 26382 26383 423 26389 26429
spec 24612 59 24613
subst 26378 26379 423 26430 26431
gen 26432
gen 26433
gen 26434
gen 26435
mp 428 26376 26436
intro 26437
spec 236 1 2968
mp 235 26439 2968
* 17 25192
s 26441
= 1503 26442
imp 26443 89
all 26444
imp 26445 89
s 59
* 6 26447
= 26448 414
spec 26444 26447 2968
* 193 3843
* 1 1
* 1 26452
s 26453
= 26451 26454
subst 5786 5 193 2968 5794
* 6 5
s 26457
* 19912 26458
= 26459 1
+ 26452 26453
+ 26452 26461
+ 26452 26462
+ 1 26463
+ 1 26464
+ 1 26465
+ 51 26466
+ 51 26467
* 193 193
* 193 26469
s 26470
* 6 6
* 6 26472
s 26473
= 1 26474
= 26474 1
+ 26467 51
+ 412 413
+ 412 26478
+ 412 26479
+ 5 26480
+ 5 26481
+ 5 26482
+ 51 26483
+ 26484 51
= 26485 1
+ 26466 51
+ 51 26487
+ 26483 51
+ 51 26489
= 26490 231
= 26489 1
+ 51 26465
+ 1 26493
spec 9590 26465 9592
+ 26465 51
+ 1 26496
+ 26482 51
+ 5 26498
= 26499 8
= 26498 1
+ 51 26464
+ 1 26502
spec 9590 26464 9592
+ 26464 51
+ 1 26505
+ 26481 51
+ 5 26507
= 26508 8
= 26507 1
+ 51 26463
+ 1 26511
spec 9590 26463 9592
+ 26463 51
+ 1 26514
+ 26480 51
+ 5 26516
= 26517 8
= 26516 1
+ 51 26462
+ 26452 26520
+ 412 231
+ 412 1
+ 51 26523
= 26522 26524
+ 25192 8
+ 25192 1
+ 5 26527
= 26526 26528
all 26529
spec 34 26452 2968
spec 26530 51 26531
spec 26525 26462 26532
+ 26462 51
+ 26452 26534
+ 26479 51
+ 412 26536
= 26537 26523
= 26536 1
+ 51 26461
+ 26452 26540
spec 26525 26461 26532
+ 26461 51
+ 26452 26543
+ 26478 51
+ 412 26545
= 26546 26523
= 26545 1
+ 51 26453
+ 26452 26549
spec 26525 26453 26532
+ 26453 51
+ 26452 26552
+ 413 51
+ 412 26554
= 26555 26523
+ 413 1
+ 1 413
= 26557 26558
spec 15 26453 2968
spec 26559 51 26560
refl 26553
law 26562
subst 26556 26552 26549 26561 26563
+ 26478 1
+ 412 26557
= 26565 26566
+ 25192 5
+ 26568 1
= 26569 26526
all 26570
spec 23 26452 2968
spec 26571 26453 26572
spec 26567 51 26573
subst 26548 26553 26550 26564 26574
subst 26548 26550 26540 26551 26575
refl 26544
law 26577
subst 26547 26543 26540 26576 26578
+ 26479 1
+ 412 26565
= 26580 26581
spec 26571 26461 26572
spec 26582 51 26583
subst 26539 26544 26541 26579 26584
subst 26539 26541 26520 26542 26585
refl 26535
law 26587
subst 26538 26534 26520 26586 26588
+ 26480 1
+ 412 26580
= 26590 26591
spec 26571 26462 26572
spec 26592 51 26593
subst 26519 26535 26521 26589 26594
subst 26519 26521 26511 26533 26595
refl 26515
law 26597
subst 26518 26514 26511 26596 26598
+ 26481 1
+ 5 26590
= 26600 26601
spec 22 26463 9602
spec 26602 51 26603
subst 26510 26515 26512 26599 26604
subst 26510 26512 26502 26513 26605
refl 26506
law 26607
subst 26509 26505 26502 26606 26608
+ 26482 1
+ 5 26600
= 26610 26611
spec 22 26464 9602
spec 26612 51 26613
subst 26501 26506 26503 26609 26614
subst 26501 26503 26493 26504 26615
refl 26497
law 26617
subst 26500 26496 26493 26616 26618
+ 26483 1
+ 5 26610
= 26620 26621
spec 22 26465 9602
spec 26622 51 26623
subst 26492 26497 26494 26619 26624
subst 26492 26494 26467 26495 26625
refl 26488
law 26627
subst 26491 26487 26467 26626 26628
+ 26484 1
+ 51 26620
= 26630 26631
spec 11708 26466 11709
spec 26632 51 26633
subst 26486 26488 26468 26629 26634
s 26467
= 1 26485
+ 26467 0
s 26638
+ 26484 0
s 26640
= 26641 193
add0 26467
law 26643
refl 26639
law 26645
subst 26642 26638 26467 26644 26646
addS 26467 0
law 26648
subst 26486 26639 26636 26647 26649
refl 26477
law 26651
subst 26637 26477 26636 26650 26652
= 26474 193
= 26473 1
+ 1 26452
+ 1 26656
+ 51 26657
* 231 26658
+ 5 412
+ 5 26660
+ 51 26661
* 6183 26662
= 26663 1
+ 1 26462
+ 26658 26665
+ 5 26479
+ 26662 26667
= 26668 1
+ 26657 26665
+ 51 26670
+ 26661 26667
+ 51 26672
= 26673 231
= 26672 1
+ 26656 26665
+ 1 26676
+ 26660 26667
+ 5 26678
= 26679 8
= 26678 1
+ 26452 26665
+ 1 26682
+ 412 26667
+ 5 26684
= 26685 8
+ 412 8
+ 5 26523
= 26687 26688
spec 26530 1 26531
spec 26689 26462 26690
refl 26683
law 26692
subst 26686 26682 26464 26691 26693
+ 26660 1
= 26695 26688
spec 22 26452 9602
spec 26696 26665 26697
subst 26681 26683 26465 26694 26698
refl 26677
law 26700
subst 26680 26676 26465 26699 26701
+ 26661 1
+ 5 26695
= 26703 26704
spec 22 26656 9602
spec 26705 26665 26706
subst 26675 26677 26466 26702 26707
refl 26671
law 26709
subst 26674 26670 26466 26708 26710
+ 26662 1
+ 51 26703
= 26712 26713
spec 11708 26657 11709
spec 26714 26665 26715
subst 26669 26671 26467 26711 26716
* 51 26658
* 1 26658
+ 26718 26719
* 51 26662
* 5 26662
+ 26721 26722
= 26723 1
+ 26658 26719
+ 26662 26722
= 26726 26712
= 26722 1
* 1 26657
+ 52 26729
* 5 26661
+ 9030 26731
= 26732 1
+ 1 26729
+ 5 26731
= 26735 8
= 26731 1
* 1 26656
+ 26452 26738
* 5 26660
+ 412 26740
= 26741 26523
* 5 8
+ 412 59
= 26743 26744
spec 73 1 9041
spec 26745 26452 26746
refl 26739
law 26748
subst 26742 26738 26461 26747 26749
spec 26745 26656 26746
subst 26737 26739 26462 26750 26751
refl 26734
law 26753
subst 26736 26729 26462 26752 26754
+ 1 26731
= 26732 26756
refl 26730
law 26758
subst 26757 52 1 9034 26759
subst 26733 26734 26665 26755 26760
spec 9040 26657 9042
subst 26728 26730 26665 26761 26762
refl 26725
law 26764
subst 26727 26719 26665 26763 26765
+ 1 26722
= 26723 26767
= 26721 1
* 51 26657
+ 7674 26770
* 51 26661
+ 7674 26772
= 26773 1
+ 51 26770
+ 51 26772
= 26776 231
= 26772 1
* 51 26656
+ 55 26779
* 51 26660
+ 240 26781
= 26782 1
+ 1 26779
+ 5 26781
= 26785 8
= 26781 1
* 51 26452
+ 55 26788
* 51 412
+ 240 26790
= 26791 1
+ 1 26788
+ 5 26790
= 26794 8
spec 56 26452 2968
refl 26793
law 26797
subst 26795 26788 26452 26796 26798
+ 1 26790
= 26791 26800
refl 26789
law 26802
subst 26801 55 1 17539 26803
subst 26792 26793 26656 26799 26804
spec 17026 1 17027
spec 17025 26452 26806
subst 26787 26789 26656 26805 26807
refl 26784
law 26809
subst 26786 26779 26656 26808 26810
+ 1 26781
= 26782 26812
refl 26780
law 26814
subst 26813 55 1 17539 26815
subst 26783 26784 26657 26811 26816
spec 17025 26656 26806
subst 26778 26780 26657 26817 26818
refl 26775
law 26820
subst 26777 26770 26657 26819 26821
+ 1 26772
= 26773 26823
refl 26771
law 26825
subst 26824 7674 51 7675 26826
subst 26774 26775 26658 26822 26827
spec 25357 26657 25358
subst 26769 26771 26658 26828 26829
refl 26720
law 26831
subst 26768 26718 26658 26830 26832
subst 26724 26725 26666 26766 26833
spec 6187 1 6188
spec 6186 26658 26835
subst 26664 26720 26666 26834 26836
subst 26664 26666 26467 26717 26837
* 231 26469
* 6183 26472
= 26840 6184
= 26472 1
* 231 231
* 6183 6183
= 26844 1
+ 231 26656
spec 11707 26656 25779
* 1 231
+ 25355 26848
* 51 6183
* 5 6183
+ 26850 26851
= 26852 1
+ 231 26848
+ 6183 26851
= 26855 11706
= 26851 1
+ 52 26452
+ 9030 412
+ 1 412
= 26859 26860
refl 26858
law 26862
subst 26861 52 1 9034 26863
spec 9040 1 9042
subst 26857 26858 26656 26864 26865
refl 26854
law 26867
subst 26856 26848 26656 26866 26868
+ 1 26851
= 26852 26870
= 26850 1
+ 7674 240
= 26873 1
+ 51 55
+ 51 240
= 26876 231
refl 26875
law 26878
subst 26877 55 1 17539 26879
+ 1 240
= 26873 26881
refl 25356
law 26883
subst 26882 7674 51 7675 26884
subst 26874 26875 231 26880 26885
spec 25357 1 25358
subst 26872 25356 231 26886 26887
refl 26849
law 26889
subst 26871 25355 231 26888 26890
subst 26853 26854 26846 26869 26891
spec 6186 231 26835
subst 26845 26849 26846 26892 26893
subst 26845 26846 26658 26847 26894
* 231 193
* 6183 6
= 26897 6184
refl 26896
law 26899
subst 26898 193 231 5368 26900
* 1 6
= 26472 26902
refl 26469
law 26904
subst 26903 193 231 5368 26905
subst 26842 26896 26843 26901 26906
subst 26842 26843 26658 26895 26907
refl 26839
law 26909
subst 26841 26469 26658 26908 26910
* 1 26472
= 26473 26912
refl 26470
law 26914
subst 26913 193 231 5368 26915
subst 26655 26839 26659 26911 26916
subst 26655 26659 26467 26838 26917
refl 26471
law 26919
subst 26654 26470 26467 26918 26920
subst 26476 26636 26477 26653 26921
subst 26476 26477 26468 26635 26922
subst 26475 26471 26468 26923 26920
+ 51 231
+ 51 26656
* 26925 26926
+ 51 6183
+ 51 26660
* 26928 26929
= 26930 1
+ 1 26665
+ 51 26932
+ 26926 26933
+ 5 26667
+ 51 26935
+ 26929 26936
= 26937 1
+ 26656 26933
+ 51 26939
+ 26660 26936
+ 51 26941
= 26942 231
= 26941 1
+ 26452 26933
+ 1 26945
+ 412 26936
+ 5 26947
= 26948 8
= 26947 1
+ 26452 26932
+ 51 26951
+ 412 26935
+ 51 26953
= 26954 231
= 26953 1
spec 26689 26665 26690
subst 26956 26683 26465 26694 26957
refl 26952
law 26959
subst 26955 26951 26465 26958 26960
spec 26525 26932 26532
subst 26950 26952 26493 26961 26962
refl 26946
law 26964
subst 26949 26945 26493 26963 26965
spec 26696 26933 26697
subst 26944 26946 26494 26966 26967
subst 26944 26494 26467 26495 26968
refl 26940
law 26970
subst 26943 26939 26467 26969 26971
+ 26929 1
+ 51 26695
= 26973 26974
spec 11708 26656 11709
spec 26975 26933 26976
subst 26938 26940 26468 26972 26977
* 51 26926
* 231 26926
+ 26979 26980
* 51 26929
* 6183 26929
+ 26982 26983
= 26984 1
+ 26926 26980
+ 26929 26983
= 26987 26973
= 26983 1
+ 1 26461
+ 26926 26990
+ 5 26478
+ 26929 26992
= 26993 1
+ 26656 26990
+ 51 26995
+ 26660 26992
+ 51 26997
= 26998 231
= 26997 1
+ 26452 26990
+ 1 27001
+ 412 26992
+ 5 27003
= 27004 8
spec 26689 26461 26690
refl 27002
law 27007
subst 27005 27001 26665 27006 27008
spec 26696 26990 26697
subst 27000 27002 26932 27009 27010
refl 26996
law 27012
subst 26999 26995 26932 27011 27013
spec 26975 26990 26976
subst 26994 26996 26933 27014 27015
* 1 26926
+ 26979 27017
* 5 26929
+ 26982 27019
= 27020 1
+ 26926 27017
+ 26929 27019
= 27023 26973
= 27019 1
+ 52 26738
+ 9030 26740
= 27027 1
+ 1 26738
+ 5 26740
= 27030 8
refl 27029
law 27032
subst 27031 26738 26461 26747 27033
+ 1 26740
= 27027 27035
refl 27026
law 27037
subst 27036 52 1 9034 27038
subst 27028 27029 26990 27034 27039
spec 9040 26656 9042
subst 27025 27026 26990 27040 27041
refl 27022
law 27043
subst 27024 27017 26990 27042 27044
+ 1 27019
= 27020 27046
= 26982 1
+ 7674 26779
+ 7674 26781
= 27050 1
+ 51 26779
+ 51 26781
= 27053 231
refl 27052
law 27055
subst 27054 26779 26656 26808 27056
= 27050 26812
refl 27049
law 27059
subst 27058 7674 51 7675 27060
subst 27051 27052 26926 27057 27061
spec 25357 26656 25358
subst 27048 27049 26926 27062 27063
refl 27018
law 27065
subst 27047 26979 26926 27064 27066
subst 27021 27022 26991 27045 27067
spec 6186 26926 26835
subst 26989 27018 26991 27068 27069
subst 26989 26991 26933 27016 27070
refl 26986
law 27072
subst 26988 26980 26933 27071 27073
+ 1 26983
= 26984 27075
refl 26981
law 27077
subst 27076 26979 26926 27064 27078
subst 26985 26986 26934 27074 27079
* 26928 1
+ 55 6184
= 27081 27082
spec 6187 231 6188
spec 27083 26926 27084
subst 26931 26981 26934 27080 27085
subst 26931 26934 26468 26978 27086
* 193 1
s 27088
* 26925 27089
* 26928 26458
= 27091 27081
= 26458 1
+ 26656 51
+ 26660 51
= 27095 1
+ 51 26452
+ 1 27097
spec 9590 26452 9592
+ 26452 51
+ 1 27100
+ 412 51
+ 5 27102
= 27103 8
= 26523 26860
spec 15 26452 2968
spec 27105 51 27106
refl 27101
law 27108
subst 27104 27100 27097 27107 27109
spec 26696 51 26697
subst 27096 27101 27098 27110 27111
subst 27096 27098 26926 27099 27112
s 26656
= 1 27095
+ 26656 0
s 27116
+ 26660 0
s 27118
= 27119 193
add0 26656
law 27121
refl 27117
law 27123
subst 27120 27116 26656 27122 27124
addS 26656 0
law 27126
subst 27096 27117 27114 27125 27127
refl 27094
law 27129
subst 27115 27094 27114 27128 27130
= 26458 193
= 26457 1
* 231 1
* 6183 5
= 27135 1
+ 55 26452
+ 240 412
= 27138 26860
refl 27137
law 27140
subst 27139 55 1 17539 27141
spec 6186 1 26835
subst 27136 27137 26656 27142 27143
= 26457 64
refl 27088
law 27146
subst 27145 193 231 5368 27147
subst 27133 27134 26656 27144 27148
refl 27089
law 27150
subst 27132 27088 26656 27149 27151
subst 27093 27114 27094 27131 27152
subst 27093 27094 26926 27113 27153
refl 27090
law 27155
subst 27092 27089 26926 27154 27156
* 1 26458
= 26459 27158
s 193
= 19912 1
+ 231 51
+ 6183 51
= 27163 1
+ 51 5338
+ 51 5341
= 27166 231
refl 27165
law 27168
subst 27167 5338 231 5340 27169
spec 11707 51 25779
subst 27164 27165 26925 27170 27171
s 231
= 1 27163
+ 231 0
s 27175
+ 6183 0
s 27177
= 27178 193
add0 231
law 27180
refl 27176
law 27182
subst 27179 27175 231 27181 27183
addS 231 0
law 27185
subst 27164 27176 27173 27184 27186
refl 27162
law 27188
subst 27174 27162 27173 27187 27189
= 19912 193
refl 27160
law 27192
subst 27191 193 231 5368 27193
subst 27161 27173 27162 27190 27194
subst 27161 27162 26925 27172 27195
* 27160 27089
refl 27197
law 27198
subst 27159 27160 26925 27196 27199
subst 26460 27090 26927 27157 27200
subst 26460 26927 26468 27087 27201
subst 26460 26468 26471 26924 27202
subst 26455 193 5 26456 27203
mp 26449 26450 27204
intro 27205
mp 26446 2968 27206
intro 27207
gen 27208
mp 196 26440 27209
intro 27210
dne 27211
intro 27212
gen 27213
mp 420 26438 27214
intro 27215
imp 400 89
all 27217
= 22095 17
imp 27219 89
all 27220
imp 27221 89
imp 27222 89
imp 688 27223
imp 27224 89
imp 27225 89
all 27226
imp 27227 89
* 193 5
spec 390 27229 2968
spec 27228 17 27230
imp 696 89
all 27232
imp 27233 89
spec 27232 1 2968
imp 22102 696
* 453 1
+ 27237 5
= 27238 584
imp 27239 89
all 27240
imp 27241 89
imp 27242 89
imp 19413 27243
imp 27244 89
imp 27245 19422
all 27246
= 393 591
imp 27248 89
all 27249
imp 27250 89
imp 27251 89
imp 264 27252
imp 27253 89
= 591 266
imp 27255 89
all 27256
imp 27257 89
imp 27258 89
imp 264 27259
imp 27260 89
imp 27254 27261
all 27262
all 27263
spec 404 112 2968
spec 27264 17 27265
spec 27247 5 27266
spec 27236 1 27267
mp 400 27268 2968
mp 273 27235 27269
intro 27270
mp 27234 2968 27271
intro 27272
gen 27273
mp 27218 27231 27274
intro 27275
dne 27276
gen 27277
gen 27278
gen 27279
mp 411 27216 27280
intro 27281
mp 399 2968 22241
intro 27283
dne 27284
mp 264 2968 27285
mp 397 2968 2968
intro 27287
intro 27288
mp 399 2968 27289
intro 27290
dne 27291
spec 536 1 2968
= 1 22254
subst 27294 393 127 2968 22262
subst 6437 393 266 22263 27295
mp 267 27293 27296
intro 27297
mp 538 2968 27298
intro 27299
gen 27300
mp 396 27292 27301
intro 27302
dne 27303
mp 270 27286 27304
intro 27305
intro 27306
gen 27307
gen 27308
gen 27309
gen 27310
mp 405 27282 27311
intro 27312
= 379 168
imp 27314 89
all 27315
imp 27316 89
imp 27317 89
imp 377 27318
imp 27319 89
imp 27320 89
all 27321
imp 27322 89
imp 389 27323
all 27324
= 7 168
imp 27326 89
all 27327
imp 27328 89
+ 1503 5
= 27330 0
imp 27331 89
all 27332
imp 27333 89
imp 27334 89
imp 27329 27335
imp 27336 89
imp 27337 89
all 27338
imp 27339 89
ind 389
+ 58 0
= 27342 0
imp 27343 89
all 27344
imp 27345 89
imp 27346 89
imp 314 27347
imp 27348 89
spec 27338 0 2968
mp 314 2968 25729
* 193 0
+ 27352 0
= 27353 0
spec 27344 0 2968
* 6 0
+ 27356 0
= 27357 1
mul0 193
law 27359
add0 27352
law 27361
subst 27358 27352 0 27360 27362
mp 27354 27355 27363
intro 27364
mp 27346 27351 27365
intro 27366
mp 27349 27350 27367
intro 27368
mp 27340 27341 27369
+ 643 5
= 27371 373
imp 27372 89
all 27373
imp 27374 89
imp 27375 89
imp 14417 27376
imp 27377 89
imp 27378 89
all 27379
imp 27380 89
mp 383 2968 2968
intro 27382
intro 27383
mp 385 2968 27384
intro 27385
dne 27386
+ 15261 5
= 27388 633
imp 27389 89
all 27390
imp 27391 89
imp 27392 89
imp 24953 27393
imp 27394 89
imp 27395 89
all 27396
imp 27397 89
= 6 373
imp 27399 89
= 13878 633
imp 27401 89
all 27402
imp 27403 89
+ 643 168
= 27405 373
imp 27406 89
all 27407
imp 27408 89
imp 27409 89
imp 27404 27410
imp 27411 89
spec 27396 6 2968
imp 25758 89
imp 27414 13941
imp 5323 27415
spec 210 6 2968
spec 27416 373 27417
mp 21486 27418 2968
mp 27400 27419 2968
mp 27404 2968 27420
+ 378 6
= 27422 168
spec 27407 1 2968
+ 640 168
= 27425 1
s 379
s 22284
= 27428 193
refl 27427
law 27430
subst 27429 379 17 2968 27431
addS 378 5
law 27433
subst 27426 27427 168 27432 27434
mp 27423 27424 27435
intro 27436
mp 27409 27421 27437
intro 27438
mp 27412 27413 27439
intro 27440
mp 27398 2968 27441
intro 27442
+ 643 0
= 27444 373
imp 27445 89
all 27446
imp 27447 89
imp 27448 89
imp 15124 27449
imp 27450 89
spec 27396 0 2968
spec 314 112 2968
mp 15124 2968 27453
* 373 193
+ 27455 0
= 27456 168
spec 27446 193 2968
+ 22686 0
= 27459 1
+ 378 373
= 22532 1
+ 64 1
+ 64 168
= 27463 27464
= 1 633
= 1 168
refl 6
law 27468
subst 27467 6 373 2968 27469
refl 373
law 27471
subst 27466 373 6 27470 27472
+ 58 6
refl 27474
law 27475
subst 27465 6 373 27473 27476
subst 27462 27422 168 27435 27477
mulS 373 1
law 27479
add0 27455
law 27481
subst 27460 27455 27461 27480 27482
subst 27460 27461 168 27478 27483
mp 27457 27458 27484
intro 27485
mp 27448 27454 27486
intro 27487
mp 27451 27452 27488
intro 27489
mp 27398 2968 27490
intro 27491
mp 27400 27443 27492
intro 27493
dne 27494
mp 27398 2968 27495
intro 27496
gen 27497
mp 382 27387 27498
intro 27499
dne 27500
intro 27501
mp 385 2968 22423
intro 27503
dne 27504
mp 377 27502 27505
mp 27381 2968 27506
intro 27507
gen 27508
mp 388 2968 27509
intro 27510
dne 27511
intro 27512
gen 27513
mp 27325 27370 27514
gen 27515
mp 391 27313 27516
intro 27517
imp 13946 358
imp 235 27519
all 27520
imp 27521 362
imp 27522 89
imp 27523 89
imp 235 27524
imp 27525 89
imp 27526 89
all 27527
imp 27528 89
imp 370 27529
all 27530
imp 13313 358
imp 235 27532
all 27533
imp 27534 200
imp 27535 89
imp 27536 89
imp 235 27537
imp 27538 89
imp 27539 89
all 27540
imp 27541 89
ind 370
= 59 168
imp 27544 89
all 27545
imp 27546 89
imp 13313 27547
imp 235 27548
all 27549
imp 102 89
imp 27550 27551
imp 27552 89
imp 27553 89
imp 314 27554
imp 27555 89
spec 27540 193 2968
= 231 0
imp 27558 89
all 27559
imp 27560 89
spec 181 0 2968
spec 2986 1 2987
spec 2985 0 27563
mp 235 27564 2968
mp 13313 27565 2968
mp 27561 27562 27566
intro 27567
dne 27568
intro 27569
intro 27570
gen 27571
mp 27550 2968 27572
mp 102 27573 22077
intro 27574
mp 27553 27351 27575
intro 27576
mp 27556 27557 27577
intro 27578
mp 27542 27543 27579
= 8 633
imp 27581 89
all 27582
imp 27583 89
imp 27584 358
imp 235 27585
all 27586
imp 27587 7508
imp 27588 89
imp 27589 89
imp 235 27590
imp 27591 89
imp 27592 89
all 27593
imp 27594 89
* 5 168
= 231 27596
imp 27597 89
all 27598
imp 27599 89
= 59 9425
imp 27601 89
all 27602
imp 27603 89
imp 13946 27604
imp 235 27605
all 27606
= 113 27596
imp 27608 89
all 27609
imp 27610 89
imp 27611 89
imp 27607 27612
imp 27613 89
imp 27614 89
imp 27600 27615
imp 27616 89
spec 27593 26902 2968
= 231 168
imp 27619 89
all 27620
imp 27621 89
spec 325 6 5796
mp 235 27623 2968
spec 314 5 2968
mp 27622 27624 27625
mp 27600 2968 27626
imp 27467 89
= 70 112
imp 27629 89
all 27630
imp 27631 89
= 70 148
imp 27633 89
all 27634
imp 27635 89
imp 27632 27636
spec 339 1 2968
spec 338 5 27638
spec 27637 168 27639
imp 436 488
imp 235 27641
spec 27642 1 2968
mp 235 27643 2968
spec 341 17 25075
spec 209 168 22773
mp 13946 27646 2968
mp 27628 27647 2968
mp 377 27645 27648
mp 354 27644 27649
mp 358 27640 27650
mp 27604 2968 27651
intro 27652
= 64 27596
spec 27602 5 2968
= 4989 9425
subst 5270 1 168 2968 5291
= 378 12670
spec 66 168 2968
spec 27658 5 27659
subst 27656 168 1 27657 27660
mp 27654 27655 27661
intro 27662
mp 27604 2968 27663
intro 27664
mp 27628 27653 27665
intro 27666
dne 27667
intro 27668
intro 27669
gen 27670
mp 27607 2968 27671
= 8 27596
imp 27673 89
all 27674
imp 27675 89
spec 21279 1 21280
spec 22921 26902 27677
mp 121 27678 2968
spec 349 1 2968
spec 348 6 27680
mp 27622 27681 27625
mp 27676 27679 27682
mp 27611 27672 27683
intro 27684
mp 27614 27627 27685
intro 27686
mp 27617 27618 27687
intro 27688
intro 27689
mp 121 2968 2968
intro 27691
intro 27692
mp 363 2968 27693
intro 27694
dne 27695
mp 121 27690 27696
intro 27697
mp 361 2968 2968
intro 27699
intro 27700
mp 363 2968 27701
intro 27702
dne 27703
mp 361 27698 27704
intro 27705
mp 364 2968 2968
intro 27707
intro 27708
mp 366 2968 27709
intro 27710
dne 27711
mp 364 27706 27712
intro 27713
mp 366 2968 21447
intro 27715
dne 27716
mp 235 27714 27717
intro 27718
mp 367 27719 2968
mp 27595 2968 27720
intro 27721
gen 27722
mp 369 2968 27723
intro 27724
dne 27725
intro 27726
gen 27727
mp 27531 27580 27728
gen 27729
mp 372 27518 27730
intro 27731
+ 9492 1
= 27733 69
imp 27734 89
all 27735
imp 27736 89
= 25 9492
imp 27738 89
all 27739
imp 27740 89
= 113 9494
imp 27742 89
all 27743
imp 27744 89
+ 9494 1
= 27746 5
imp 27747 89
all 27748
imp 27749 89
imp 27750 121
imp 27745 27751
spec 22922 9030 22923
spec 27752 59 27753
= 5 9030
spec 6333 9030 6334
= 1 9492
refl 9030
law 27758
subst 27757 9030 5 10160 27759
mp 27755 27756 27760
mp 27741 27754 27761
= 27746 148
imp 27763 89
all 27764
imp 27765 89
imp 235 27766
imp 5023 27767
= 147 6236
imp 27769 89
all 27770
imp 27771 89
imp 108 27772
imp 14213 27773
all 27774
= 2355 112
imp 27776 89
all 27777
imp 27778 89
+ 8387 1
= 27780 148
imp 27781 89
all 27782
imp 27783 89
imp 108 27784
imp 27779 27785
all 27786
all 27787
spec 157 5 2968
spec 27788 5 27789
spec 27775 51 27790
spec 27768 1 27791
mp 5013 27792 21480
mp 235 27793 2968
mp 27737 27762 27794
intro 27795
gen 27796
gen 27797
mp 350 27732 27798
intro 27799
+ 12753 1
= 27801 5341
imp 27802 89
all 27803
imp 27804 89
= 15953 18
imp 27806 89
all 27807
imp 27808 89
imp 27809 22919
all 27810
spec 166 5 2968
spec 27811 1 27812
spec 164 51 27813
= 169 5341
imp 27815 89
all 27816
imp 27817 89
= 27801 168
imp 27819 89
all 27820
imp 27821 89
+ 6194 1
= 27823 373
imp 27824 89
all 27825
imp 27826 89
= 27823 5
imp 27828 89
all 27829
imp 27830 89
imp 5323 27831
imp 27827 27832
+ 6199 1
= 27834 17
imp 27835 89
all 27836
imp 27837 89
= 27834 5
imp 27839 89
all 27840
imp 27841 89
imp 108 27842
imp 27838 27843
all 27844
spec 125 5341 2968
spec 27845 6 27846
spec 27833 5338 27847
= 5341 6
imp 25761 27831
spec 110 5341 2968
spec 27850 6 27851
subst 27467 6 6183 25772 27469
subst 25761 6183 6 27853 25759
mp 27849 27852 27854
mp 27822 27848 27855
= 7 5341
imp 27857 89
all 27858
imp 27859 89
= 737 168
imp 27861 89
all 27862
imp 27863 89
imp 186 5323
imp 27864 27865
spec 7240 193 7241
spec 27866 5338 27867
mp 173 27868 2968
= 193 5338
spec 5333 5338 5334
subst 5342 5338 231 5340 5358
subst 5332 231 5338 27872 5368
mp 27870 27871 27873
mp 27860 27869 27874
mp 27818 27856 27875
mp 27805 27814 27876
intro 27877
gen 27878
gen 27879
mp 343 27800 27880
intro 27881
= 6019 421
imp 27883 89
all 27884
imp 27885 89
* 112 64
= 27887 69
spec 27884 64 2968
= 8368 1
* 328 5
= 8386 4989
refl 27891
law 27893
subst 27892 328 17 2968 27894
= 1 8386
spec 16871 1 16872
spec 8357 5 27897
subst 27896 27891 27887 27898 27894
subst 27890 27891 69 27895 27899
mp 27888 27889 27900
intro 27901
mp 27886 2968 27902
intro 27903
gen 27904
mp 331 2968 27905
intro 27906
dne 27907
intro 27908
gen 27909
gen 27910
gen 27911
mp 340 27882 27912
intro 27913
+ 7674 1
= 27915 69
imp 27916 89
all 27917
imp 27918 89
= 231 7674
imp 27920 89
all 27921
imp 27922 89
= 27915 5
imp 27924 89
all 27925
imp 27926 89
imp 27927 235
imp 27923 27928
spec 2986 7674 2987
spec 27929 59 27930
= 51 7674
= 51 1
imp 27933 235
spec 110 51 2968
spec 27934 7674 27935
= 1 7674
refl 7674
law 27938
subst 27937 7674 51 7675 27939
mp 27932 27936 27940
mp 27923 27931 27941
= 27915 148
imp 27943 89
all 27944
imp 27945 89
imp 235 27946
imp 565 27947
= 22979 6236
imp 27949 89
all 27950
imp 27951 89
imp 108 27952
imp 432 27953
all 27954
spec 22994 5 22995
spec 27955 51 27956
spec 27948 1 27957
mp 319 27958 2968
mp 235 27959 2968
mp 27919 27942 27960
intro 27961
intro 27962
gen 27963
gen 27964
mp 327 27914 27965
intro 27966
imp 97 314
spec 175 0 2968
spec 27968 1 27969
mp 97 27970 13344
gen 27971
mp 315 27967 27972
intro 27973
s 8027
+ 27975 1
= 27976 280
imp 27977 89
all 27978
imp 27979 89
+ 285 8027
= 51 27981
imp 27982 89
all 27983
imp 27984 89
imp 27985 89
imp 27980 27986
imp 27987 89
imp 20237 27988
imp 258 27989
all 27990
all 27991
imp 27992 20249
imp 27993 89
imp 27994 89
imp 20230 27995
imp 27996 89
imp 27997 89
all 27998
imp 27999 89
spec 307 51 2968
= 4967 20289
imp 28002 89
all 28003
imp 28004 89
+ 20294 2711
= 51 28006
imp 28007 89
all 28008
imp 28009 89
imp 28010 89
imp 28005 28011
imp 28012 89
imp 20287 28013
imp 258 28014
all 28015
all 28016
imp 28017 20307
imp 28018 89
imp 28019 89
imp 20272 28020
imp 28021 89
spec 27998 51 2968
mp 28017 2968 20393
mp 20272 28024 20378
intro 28025
mp 28019 20379 28026
intro 28027
mp 28022 28023 28028
intro 28029
mp 28000 28001 28030
intro 28031
gen 28032
mp 310 27974 28033
intro 28034
spec 10370 1 10371
mp 235 28036 2968
mp 10368 28037 13378
intro 28038
mp 192 13390 28039
intro 28040
gen 28041
mp 237 28035 28042
intro 28043
= 221 220
* 112 193
= 220 28046
imp 28047 13985
imp 1870 28048
= 28046 221
= 112 5
imp 28050 28051
imp 22919 28052
all 28053
spec 226 5 2968
spec 28054 17 28055
spec 28049 1 28056
mp 447 28057 7512
* 112 6
= 1 28059
refl 220
law 28061
subst 28060 220 221 2968 28062
mp 28045 28058 28063
subst 5786 5 17 28064 5794
mp 37 2968 28065
intro 28066
= 28046 220
imp 28068 6940
imp 132 28069
* 127 193
= 28071 221
= 127 5
imp 28072 28073
imp 21276 28074
all 28075
spec 226 17 2968
spec 28076 5 28077
spec 28070 1 28078
mp 117 28079 2968
mp 222 28080 2968
mp 37 2968 28081
intro 28082
mp 7497 28067 28083
intro 28084
dne 28085
intro 28086
gen 28087
gen 28088
gen 28089
mp 230 28044 28090
intro 28091
= 26902 0
= 127 128
= 1 6204
refl 6202
law 28096
subst 28095 6202 112 6208 28097
subst 28094 0 1 13378 28098
subst 5490 113 17 2968 28099
intro 28100
= 27463 0
= 4993 0
imp 28103 191
spec 218 64 2968
spec 28104 1 28105
+ 3804 5
= 28107 1
= 1 27596
mulS 1 5
law 28110
refl 26902
law 28112
subst 28109 26902 27463 28111 28113
subst 28108 26902 0 2968 28114
mp 28102 28106 28115
mp 191 28101 28116
intro 28117
+ 28059 26902
+ 28059 0
= 28119 28120
+ 1 27596
= 28122 5344
= 27596 0
imp 28123 28124
+ 1 9425
= 28126 13
= 9425 5
imp 28127 28128
all 28129
spec 46 26902 2968
spec 28130 0 28131
spec 28125 28059 28132
* 127 168
+ 28134 27596
= 28135 1
* 113 6
* 5887 168
= 28138 1
* 17 6
* 112 168
= 28141 1
+ 28134 0
= 1 28143
add0 28059
law 28145
refl 28120
law 28147
subst 28144 28120 28059 28146 28148
= 1 28134
refl 28059
law 28151
subst 28150 28059 28140 2968 28152
subst 28142 28059 28120 28149 28153
= 28138 2289
refl 28137
law 28156
subst 28155 113 17 2968 28157
subst 28139 28140 28120 28154 28158
+ 2711 112
+ 64 28160
+ 1 28161
= 1 28138
* 9523 6183
* 9526 12748
= 28165 1
+ 1 64
+ 28167 28160
+ 25989 1
+ 5 4993
= 28169 28170
spec 22 64 9602
spec 28171 28160 28172
* 1 6183
* 112 6183
+ 28174 28175
* 5 12748
* 127 12748
+ 28177 28178
= 28179 1
+ 28167 28175
+ 25989 28178
= 28182 28169
= 28178 1
+ 112 2711
spec 6196 2711 6197
+ 9494 148
* 127 51
+ 28188 146
= 28189 1
+ 112 148
+ 127 146
= 28192 128
refl 28191
law 28194
subst 28193 148 2711 6022 28195
= 28189 6173
spec 53 112 2968
refl 28187
law 28199
subst 28197 9494 112 28198 28200
subst 28190 28191 28185 28196 28201
* 127 231
+ 28188 6019
= 28203 28204
spec 26064 51 26065
spec 28205 5 28206
subst 28184 28187 28185 28202 28207
subst 28184 28185 28160 28186 28208
refl 28181
law 28210
subst 28183 28175 28160 28209 28211
+ 1 28178
= 28179 28213
= 28177 1
+ 52 64
+ 9030 3804
+ 1 3804
= 28217 28218
refl 28216
law 28220
subst 28219 52 1 9034 28221
spec 9040 5 9042
subst 28215 28216 28167 28222 28223
refl 28176
law 28225
subst 28214 28174 28167 28224 28226
subst 28180 28181 28168 28212 28227
spec 9560 6183 9562
subst 28166 28176 28168 28228 28229
subst 28166 28168 28162 28173 28230
* 9523 6
* 9526 168
= 28233 9558
refl 28232
law 28235
subst 28234 6 6183 25772 28236
subst 28155 113 9523 9626 28157
subst 28139 28232 28164 28237 28238
subst 28139 28164 28162 28231 28239
subst 28163 28137 28162 28240 28157
+ 28160 28167
+ 4976 127
+ 28243 25989
= 28244 1
+ 64 112
+ 1 28246
+ 2711 28247
+ 3804 127
+ 5 28249
+ 4976 28250
= 28251 1
+ 2711 28246
+ 1 28253
+ 4976 28249
+ 5 28255
= 28256 8
+ 4976 4993
+ 3804 6013
= 28258 28259
spec 26169 64 26170
spec 28260 112 28261
refl 28254
law 28263
subst 28257 28253 28161 28262 28264
spec 26169 1 26170
spec 25224 28246 28266
subst 28252 28254 28162 28265 28267
+ 112 28167
+ 2711 28269
+ 127 25989
+ 4976 28271
= 28272 6013
= 28271 1
+ 112 64
+ 1 28275
+ 127 3804
+ 5 28277
= 28278 8
spec 6196 64 6197
refl 28276
law 28281
subst 28279 28275 28246 28280 28282
spec 9537 64 23802
subst 28274 28276 28247 28283 28284
refl 28270
law 28286
subst 28273 28269 28247 28285 28287
+ 28243 1
+ 4976 128
= 28289 28290
+ 869 5
+ 28292 1
= 28293 26165
all 28294
spec 23 2711 2968
spec 28295 112 28296
spec 28291 28167 28297
subst 28245 28270 28248 28288 28298
subst 28245 28248 28162 28268 28299
+ 28160 26902
+ 28243 27596
= 28302 28289
= 27596 1
= 27596 59
subst 28305 6 6183 25772 28113
subst 28304 28174 28167 28224 28306
refl 28301
law 28308
subst 28303 26902 28167 28307 28309
= 28135 28122
= 28134 1
= 28134 6019
subst 28313 6 6183 25772 28152
subst 28312 28175 28160 28209 28314
refl 28119
law 28316
subst 28311 28059 28160 28315 28317
subst 28136 28301 28242 28310 28318
subst 28136 28242 28162 28300 28319
subst 28136 28162 28137 28241 28320
subst 28136 28137 28120 28159 28321
mp 28121 28133 28322
mp 28093 28118 28323
mp 6940 2968 28324
intro 28325
gen 28326
mp 116 2968 28327
intro 28328
dne 28329
intro 28330
intro 28331
gen 28332
gen 28333
gen 28334
mp 227 28092 28335
intro 28336
+ 5 193
= 28338 0
= 193 0
imp 28339 28340
imp 217 28341
all 28342
= 5344 0
imp 28344 990
ind 217
mp 28345 28346 13037
= 9 0
nz 8
law 28349
s 18
= 28351 1
+ 17 6
= 1 28353
addS 5 1
law 28355
refl 28338
law 28357
subst 28354 28338 9 28356 28358
subst 28352 28338 0 2968 28359
mp 28348 28350 28360
intro 28361
dne 28362
intro 28363
intro 28364
gen 28365
mp 28343 28347 28366
gen 28367
mp 219 28337 28368
intro 28369
spec 19893 1 19894
mp 108 28371 2968
mp 187 28372 2968
mp 186 19282 28373
mp 204 28374 2968
mp 14548 19280 28375
intro 28376
dne 28377
intro 28378
intro 28379
gen 28380
gen 28381
mp 215 28370 28382
intro 28383
spec 1863 1 2968
= 13997 1
= 1 133
refl 135
law 28388
subst 28387 135 17 2968 28389
subst 6942 17 135 28390 6950
= 13997 128
+ 112 193
+ 127 6
= 1 28394
= 28394 1
+ 112 231
+ 127 6183
= 28398 1
+ 51 113
+ 51 5887
= 28401 231
refl 28400
law 28403
subst 28402 113 9523 9626 28404
+ 127 231
+ 51 128
= 28406 28407
spec 23794 51 23795
spec 28408 1 28409
subst 28399 28400 9524 28405 28410
= 28394 128
refl 28393
law 28413
subst 28412 193 231 5368 28414
subst 28396 28397 9524 28411 28415
subst 28395 28393 9524 28416 28414
+ 6158 1
+ 6160 5
= 28419 1
+ 6160 1
= 28421 28407
spec 11708 112 11709
spec 28422 1 28423
subst 28420 28400 9524 28405 28424
= 13997 13
refl 737
law 28427
subst 28426 373 6158 6218 28428
subst 28386 28418 9524 28425 28429
subst 28386 9524 28393 28417 28430
subst 28392 193 5 26456 28431
subst 28386 135 17 28391 28432
mp 1828 28385 28433
intro 28434
mp 1865 2968 28435
intro 28436
gen 28437
mp 196 13391 28438
intro 28439
dne 28440
mp 1831 2968 28441
intro 28442
= 112 113
= 1 6202
refl 12757
law 28446
subst 28445 12757 17 12761 28447
subst 28444 0 1 13378 28448
subst 7567 25 5 2968 28449
mp 37 2968 28450
intro 28451
dne 28452
mp 1831 2968 28453
intro 28454
mp 192 28443 28455
intro 28456
dne 28457
mp 1831 2968 28458
intro 28459
gen 28460
mp 107 2968 28461
intro 28462
dne 28463
intro 28464
intro 28465
gen 28466
gen 28467
mp 211 28384 28468
intro 28469
imp 1414 13887
all 28471
imp 206 28472
all 28473
imp 97 89
imp 28475 13313
all 28476
ind 206
mp 97 2968 13344
intro 28479
dne 28480
intro 28481
gen 28482
mp 28477 28478 28483
spec 175 1 2968
spec 174 17 28485
spec 7509 1 2968
= 634 6
imp 28488 89
all 28489
imp 28490 89
imp 707 28491
spec 175 17 2968
spec 28492 1 28493
mp 121 28494 2968
subst 3271 193 5 26456 28495
mp 1831 2968 28496
intro 28497
mp 362 28487 28498
mp 354 28486 28499
subst 27584 193 5 26456 28500
mp 13201 2968 28501
intro 28502
gen 28503
mp 196 13391 28504
intro 28505
dne 28506
mp 13887 2968 28507
intro 28508
spec 97 6 2968
subst 13946 0 1 13378 28510
mp 13887 2968 28511
intro 28512
mp 192 28509 28513
intro 28514
dne 28515
intro 28516
gen 28517
intro 28518
gen 28519
mp 28474 28484 28520
mp 207 28470 28521
intro 28522
imp 28340 89
= 6 193
imp 28525 89
all 28526
imp 28527 89
imp 28524 28528
imp 198 28529
all 28530
imp 990 89
= 0 193
imp 28533 89
all 28534
imp 28535 89
imp 28532 28536
ind 198
mp 990 2968 13036
intro 28539
dne 28540
intro 28541
mp 28537 28538 28542
= 193 193
spec 28526 1 2968
refl 193
law 28546
mp 28544 28545 28547
intro 28548
intro 28549
intro 28550
gen 28551
mp 28531 28543 28552
mp 199 28523 28553
intro 28554
spec 110 1 2968
spec 109 5 28556
subst 5786 5 1 2968 5794
mp 5270 28557 28558
mp 204 19283 28559
mp 14548 19280 28560
intro 28561
intro 28562
gen 28563
gen 28564
mp 190 28555 28565
intro 28566
nz 1
law 28568
= 28338 5346
+ 1 6
= 28571 5344
= 6 0
imp 28572 28573
+ 1 168
= 28575 13
= 168 5
imp 28576 28577
all 28578
spec 46 193 2968
spec 28579 0 28580
spec 28574 5 28581
= 28353 1
= 1 12757
refl 5346
law 28585
subst 28584 5346 5 14775 28586
subst 25743 5 5346 28587 2968
+ 17 6183
= 28589 1
+ 17 231
= 28591 25752
spec 23639 51 23640
spec 28592 1 28593
subst 28590 9589 25740 25750 28594
= 28353 25
subst 28596 193 231 5368 28358
subst 28583 9588 25740 28595 28597
subst 28583 25740 7 25777 28598
subst 28583 7 5346 28588 28599
mp 28570 28582 28600
mp 28340 28569 28601
mp 89 2968 28602
intro 28603
gen 28604
mp 179 2968 28605
intro 28606
dne 28607
intro 28608
gen 28609
mp 182 28567 28610
intro 28611
spec 27862 1 2968
= 5867 193
= 1 135
refl 25
law 28616
subst 28615 25 5 2968 28617
subst 5786 5 25 28618 5794
= 5867 1
+ 51 42
s 25
= 1 5868
= 5868 1
+ 42 51
+ 5 112
+ 28626 51
= 28627 1
+ 1 12748
spec 9590 17 9592
+ 1 12753
+ 5 6194
= 28632 8
refl 28631
law 28634
subst 28633 12753 12748 12754 28635
+ 28626 1
= 28637 23637
spec 22 17 9602
spec 28638 51 28639
subst 28628 28631 28629 28636 28640
subst 28628 28629 28621 28630 28641
s 42
= 1 28627
+ 42 0
s 28645
+ 28626 0
s 28647
= 28648 193
add0 42
law 28650
refl 28646
law 28652
subst 28649 28645 42 28651 28653
addS 42 0
law 28655
subst 28628 28646 28643 28654 28656
refl 28625
law 28658
subst 28644 28625 28643 28657 28659
= 5868 193
spec 10195 1 10196
refl 28622
law 28663
subst 28661 25 42 28662 28664
subst 28624 28643 28625 28660 28665
subst 28624 28625 28621 28642 28666
subst 28623 28622 28621 28667 28664
+ 6158 5
= 28669 1
+ 51 135
= 28671 231
refl 25752
law 28673
subst 28672 25 42 28662 28674
= 28418 28400
spec 11708 17 11709
spec 28676 1 28677
subst 28670 25752 28621 28675 28678
= 5867 13
refl 169
law 28681
subst 28680 168 12748 12771 28682
subst 28620 25751 28621 28679 28683
subst 28620 28621 28622 28668 28684
subst 28614 25 5 28619 28685
mp 170 28613 28686
intro 28687
mp 27864 2968 28688
intro 28689
gen 28690
mp 107 2968 28691
intro 28692
dne 28693
intro 28694
gen 28695
gen 28696
mp 176 28612 28697
intro 28698
spec 130 1 2968
+ 113 5
= 28701 18
= 15953 113
= 5887 112
imp 28703 28704
= 21003 8
= 21002 5
imp 28706 28707
all 28708
spec 40 113 2968
spec 28709 17 28710
spec 28705 5 28711
+ 5887 17
= 28713 1
+ 1 28626
+ 133 5
= 1 28716
= 28716 1
+ 17 127
+ 28719 5
= 28720 1
+ 5 9523
spec 32 112 23655
+ 17 5887
= 28724 25
refl 23637
law 28726
subst 28725 113 9523 9626 28727
+ 28719 1
+ 17 128
= 28729 28730
spec 10139 112 10140
spec 28731 1 28732
subst 28721 23637 28722 28728 28733
subst 28721 28722 28715 28723 28734
= 28716 13
spec 6196 5 6197
refl 159
law 28738
subst 28736 135 28626 28737 28739
subst 28718 28637 28715 28735 28740
subst 28717 159 28715 28741 28739
+ 9523 5
+ 9526 17
= 28744 1
+ 1 135
+ 5 133
= 28747 8
refl 28746
law 28749
subst 28748 135 28626 28737 28750
spec 9601 5 9603
subst 28745 28746 28715 28751 28752
= 28713 42
refl 28701
law 28755
subst 28754 113 9523 9626 28756
subst 28714 28743 28715 28753 28757
subst 28714 28715 159 28742 28758
subst 28714 159 18 2968 28759
mp 28702 28712 28760
mp 114 28700 28761
intro 28762
mp 132 2968 28763
intro 28764
gen 28765
mp 162 2968 28766
intro 28767
dne 28768
intro 28769
gen 28770
gen 28771
gen 28772
mp 167 28699 28773
intro 28774
= 6099 146
imp 28776 89
all 28777
imp 28778 89
= 6111 5942
imp 28780 89
all 28781
imp 28782 89
+ 2711 6019
+ 5942 28784
= 28785 146
spec 28781 28784 2968
+ 4976 64
+ 5961 28788
= 28789 2648
= 1 23238
refl 547
law 28792
subst 28791 547 127 2968 28793
subst 9454 127 547 28794 9476
* 23238 5
+ 4976 28796
+ 5961 28797
* 23238 1
= 28798 28799
subst 9455 113 17 2968 9473
subst 6942 17 113 28801 6950
= 28798 1
+ 2711 869
+ 5772 28804
+ 64 28805
* 547 113
* 23238 5887
= 1 28808
= 28808 1
+ 5 274
* 28811 9523
+ 17 584
* 28813 9526
= 28814 1
+ 64 2711
+ 5772 869
+ 28816 28817
+ 3804 4976
+ 2570 6558
+ 28819 28820
= 28821 1
+ 2711 28817
+ 64 28823
+ 4976 28820
+ 3804 28825
= 28826 4993
+ 4976 23312
+ 2570 6013
= 28828 28829
spec 26169 5772 26170
spec 28830 869 28831
refl 28824
law 28833
subst 28827 28823 28805 28832 28834
+ 28819 1
= 28836 28259
spec 17994 2711 17995
spec 28837 28817 28838
subst 28822 28824 28806 28835 28839
* 5 9523
* 274 9523
+ 28841 28842
* 17 9526
* 584 9526
+ 28844 28845
= 28846 1
+ 28816 28842
+ 28819 28845
= 28849 28836
= 28845 1
+ 8031 5942
+ 8398 5961
= 28853 1
+ 5772 5942
+ 2570 5961
= 28856 23312
refl 28855
law 28858
subst 28857 5942 869 16878 28859
+ 1 5961
= 28853 28861
refl 28852
law 28863
subst 28862 8031 5772 16922 28864
subst 28854 28855 28817 28860 28865
* 584 8
+ 8398 9067
= 28867 28868
spec 10664 1 10665
spec 28869 112 28870
subst 28851 28852 28817 28866 28871
refl 28848
law 28873
subst 28850 28842 28817 28872 28874
+ 1 28845
= 28846 28876
= 28844 1
+ 59 2711
+ 69 4976
= 28880 6014
refl 28879
law 28882
subst 28881 59 64 17125 28883
spec 72 112 17523
subst 28878 28879 28816 28884 28885
refl 28843
law 28887
subst 28877 28841 28816 28886 28888
subst 28847 28848 28818 28875 28889
* 28813 1
+ 70 9067
= 28891 28892
spec 10182 274 10183
spec 28893 9523 28894
subst 28815 28843 28818 28890 28895
subst 28815 28818 28806 28840 28896
* 28811 113
* 28813 5887
= 28899 28891
refl 28898
law 28901
subst 28900 113 9523 9626 28902
* 1 5887
= 28808 28904
spec 4894 5 4895
refl 28807
law 28907
subst 28905 547 28811 28906 28908
subst 28810 28898 28812 28903 28909
subst 28810 28812 28806 28897 28910
subst 28809 28807 28806 28911 28908
+ 5772 2711
+ 64 28913
+ 869 28914
+ 2570 4976
+ 3804 28916
+ 6558 28917
= 28918 1
+ 869 28913
+ 64 28920
+ 6558 28916
+ 3804 28922
= 28923 4993
= 28922 1
+ 869 2711
+ 5772 28926
+ 6558 4976
+ 2570 28928
= 28929 23312
+ 6558 1
+ 1 6558
= 28931 28932
spec 15 869 2968
spec 28933 2711 28934
refl 28927
law 28936
subst 28930 28926 28804 28935 28937
+ 6558 23312
+ 2570 28931
= 28939 28940
+ 10441 8
+ 10441 1
+ 5 28943
= 28942 28944
all 28945
spec 34 869 2968
spec 28946 5772 28947
spec 28941 2711 28948
subst 28925 28927 28805 28938 28949
refl 28921
law 28951
subst 28924 28920 28805 28950 28952
+ 6558 4993
+ 3804 28931
= 28954 28955
spec 28946 64 28947
spec 28956 28913 28957
subst 28919 28921 28806 28953 28958
* 547 1
+ 2711 28960
+ 869 28961
+ 6558 28797
= 28963 28931
= 28797 1
+ 64 5772
+ 2711 28966
+ 3804 2570
+ 4976 28968
= 28969 1
+ 2711 5772
+ 64 28971
+ 4976 2570
+ 3804 28973
= 28974 4993
spec 6015 5772 6016
refl 28972
law 28977
subst 28975 28971 28913 28976 28978
spec 28260 5772 28261
subst 28970 28972 28914 28979 28980
= 28797 6013
= 28796 1
* 28811 1
* 28813 5
= 28985 1
+ 59 8031
+ 69 8398
= 28988 1
+ 64 8031
+ 3804 8398
= 28991 4993
refl 28990
law 28993
subst 28992 8031 5772 16922 28994
= 28988 17537
refl 28987
law 28997
subst 28996 59 64 17125 28998
subst 28989 28990 28966 28995 28999
spec 28893 1 28894
subst 28986 28987 28966 29000 29001
= 28796 64
refl 28960
law 29004
subst 29003 547 28811 28906 29005
subst 28983 28984 28966 29002 29006
refl 28961
law 29008
subst 28982 28960 28966 29007 29009
subst 28965 28967 28914 28981 29010
refl 28962
law 29012
subst 28964 28961 28914 29011 29013
+ 1 28797
= 28798 29015
+ 5942 28961
refl 29017
law 29018
subst 29016 5942 869 16878 29019
subst 28803 28962 28915 29014 29020
subst 28803 28915 28806 28959 29021
subst 28803 28806 28807 28912 29022
subst 28800 113 17 28802 29023
subst 28790 547 127 28795 29024
mp 28786 28787 29025
intro 29026
mp 28783 2968 29027
intro 29028
gen 29029
mp 116 2968 29030
intro 29031
dne 29032
mp 28779 2968 29033
intro 29034
gen 29035
mp 131 2968 29036
intro 29037
dne 29038
intro 29039
intro 29040
gen 29041
gen 29042
gen 29043
gen 29044
mp 158 28775 29045
intro 29046
+ 1133 1
= 29048 133
imp 29049 89
all 29050
imp 29051 89
+ 5853 1
= 29053 1133
imp 29054 89
all 29055
imp 29056 89
+ 1133 8
= 29058 133
spec 29055 8 2968
+ 5853 18
= 29061 9523
+ 23238 1
= 29061 29063
= 29061 1
+ 112 274
+ 5 29066
+ 1 29067
+ 547 113
+ 23238 5887
= 1 29070
= 29070 1
+ 28811 9523
+ 28813 9526
= 29074 1
+ 1 29066
+ 5 29076
spec 32 29066 23655
+ 274 9523
+ 5 29079
+ 584 9526
+ 17 29081
= 29082 25
= 29081 1
+ 1 1133
+ 5 5853
= 29086 8
spec 4894 112 4895
refl 29085
law 29089
subst 29087 1133 29066 29088 29090
spec 15648 1 15649
spec 11650 112 29092
subst 29084 29085 29076 29091 29093
refl 29080
law 29095
subst 29083 29079 29076 29094 29096
+ 28813 1
+ 17 1204
= 29098 29099
spec 10139 274 10140
spec 29100 9523 29101
subst 29075 29080 29077 29097 29102
subst 29075 29077 29068 29078 29103
+ 28811 113
+ 28813 5887
= 29106 29098
refl 29105
law 29108
subst 29107 113 9523 9626 29109
+ 1 5887
= 29070 29111
refl 29069
law 29113
subst 29112 547 28811 28906 29114
subst 29072 29105 29073 29110 29115
subst 29072 29073 29068 29104 29116
subst 29071 29069 29068 29117 29114
+ 29066 13
+ 127 584
+ 29120 7500
= 29121 1
+ 1 28811
+ 112 29123
+ 5 28813
+ 127 29125
= 29126 1
+ 112 28811
+ 1 29128
+ 127 28813
+ 5 29130
= 29131 8
+ 127 25
= 29133 28730
spec 23794 5 23795
spec 29134 274 29135
refl 29129
law 29137
subst 29132 29128 29067 29136 29138
spec 9537 28811 23802
subst 29127 29129 29068 29139 29140
+ 274 13
+ 112 29142
+ 584 7500
+ 127 29144
= 29145 128
= 29144 1
+ 1 547
+ 5 23238
= 29149 8
refl 29148
law 29151
subst 29150 547 28811 28906 29152
spec 11650 5 29092
subst 29147 29148 29123 29153 29154
refl 29143
law 29156
subst 29146 29142 29123 29155 29157
+ 29120 1
+ 127 1204
= 29159 29160
+ 547 1
= 29162 23791
all 29163
spec 23 112 2968
spec 29164 274 29165
spec 29161 13 29166
subst 29122 29143 29124 29158 29167
subst 29122 29124 29068 29141 29168
+ 29066 8
+ 29120 18
= 29171 29159
refl 29170
law 29173
subst 29172 8 13 23597 29174
+ 1 18
= 29061 29176
refl 29058
law 29178
subst 29177 1133 29066 29088 29179
subst 29065 29170 29119 29175 29180
subst 29065 29119 29068 29169 29181
subst 29065 29068 29069 29118 29182
subst 29064 113 17 28802 29183
subst 29062 547 127 28795 29184
mp 29059 29060 29185
intro 29186
mp 29057 2968 29187
intro 29188
gen 29189
mp 116 2968 29190
intro 29191
dne 29192
mp 29052 2968 29193
intro 29194
gen 29195
mp 131 2968 29196
intro 29197
dne 29198
intro 29199
intro 29200
gen 29201
gen 29202
gen 29203
gen 29204
mp 145 29047 29205
intro 29206
= 9535 17
spec 27777 8 2968
+ 274 18
= 29210 1
= 29210 13
= 1 21002
subst 29213 5887 112 2968 21115
subst 5489 112 5887 29214 5671
+ 1 9526
+ 21002 5
= 1 29217
= 29217 1
+ 21283 5
= 29220 1
+ 5 6195
spec 32 127 23655
+ 17 547
= 29224 25
spec 17974 1 17975
refl 9536
law 29227
subst 29225 128 6195 29226 29228
+ 21283 1
+ 17 2355
= 29230 29231
spec 10139 127 10140
spec 29232 1 29233
subst 29221 9536 29222 29229 29234
subst 29221 29222 29216 29223 29235
= 29217 13
spec 17974 5 17975
refl 15953
law 29239
subst 29237 5887 9526 29238 29240
subst 29219 9600 29216 29236 29241
subst 29218 15953 29216 29242 29240
+ 127 13
+ 274 7500
= 29245 1
+ 5 21002
= 29247 8
refl 29111
law 29249
subst 29248 5887 9526 29238 29250
spec 11651 1 11652
spec 23793 5 29252
subst 29246 29111 29216 29251 29253
= 29210 2355
refl 9535
law 29256
subst 29255 8 13 23597 29257
subst 29211 29244 29216 29254 29258
subst 29211 29216 15953 29243 29259
subst 29212 5887 112 29215 29260
subst 29211 113 17 28802 29261
mp 29208 29209 29262
intro 29263
mp 27779 2968 29264
intro 29265
gen 29266
mp 116 2968 29267
intro 29268
dne 29269
mp 22919 2968 29270
intro 29271
gen 29272
mp 116 2968 29273
intro 29274
dne 29275
intro 29276
intro 29277
gen 29278
gen 29279
gen 29280
mp 126 29207 29281
intro 29282
spec 106 0 2968
= 12757 1
subst 29285 5 1 2968 14775
mp 13027 29284 29286
intro 29287
intro 29288
gen 29289
gen 29290
mp 111 29283 29291
intro 29292
= 5338 193
spec 100 51 2968
= 1 6
subst 29296 193 231 5368 28547
subst 5343 231 193 29297 5340
mp 29294 29295 29298
intro 29299
gen 29300
mp 103 29293 29301
intro 29302
spec 95 1 2968
mp 3 29304 5361
intro 29305
gen 29306
mp 98 29303 29307
intro 29308
= 5344 1
spec 90 0 2968
mp 29310 29311 5350
intro 29312
gen 29313
mp 93 29309 29314
intro 29315
* 69 193
* 17 221
= 29317 29318
imp 84 29319
all 29320
* 5 12780
= 1100 29322
ind 84
* 69 0
= 29325 1
* 5 0
* 17 0
= 29328 70
= 1 29327
mul0 1
law 29331
refl 12780
law 29333
subst 29330 12780 0 29332 29334
refl 29327
law 29336
subst 29329 0 12780 29335 29337
= 1 29328
mul0 5
law 29340
subst 29339 29327 0 29341 29337
subst 10368 29327 29322 29338 29342
mul0 59
law 29344
subst 29326 0 29322 29343 29345
mp 29323 29324 29346
* 421 6
= 29348 1
+ 82 69
* 421 5
+ 29351 421
= 29352 1
+ 83 69
+ 26380 421
= 29355 1
+ 59 5
* 17 29357
+ 69 17
* 112 29359
= 29360 328
= 1 28140
mulS 5 1
law 29363
refl 221
law 29365
subst 29362 221 29357 29364 29366
refl 29358
law 29368
subst 29361 29357 221 29367 29369
= 1 29360
+ 69 1
* 112 29372
+ 26380 328
= 29373 29374
spec 9019 59 9020
spec 29375 5 29376
subst 29371 29358 29354 29377 29369
subst 29356 29358 29318 29370 29378
= 29352 25554
refl 29350
law 29381
subst 29380 82 83 2968 29382
subst 29353 29354 29318 29379 29383
mulS 69 1
law 29385
subst 29349 29350 29318 29384 29386
intro 29387
gen 29388
mp 29321 29347 29389
gen 29390
gen 29391
mp 87 29316 29392
intro 29393
* 9448 5
= 29395 1
* 1 18
* 5 9448
= 29398 1
+ 4989 64
+ 2711 3804
= 29401 1
+ 70 64
+ 148 3804
= 29404 9431
spec 66 1 2968
spec 65 5 29406
refl 29403
law 29408
subst 29405 64 59 29407 29409
= 29401 28218
spec 65 17 29406
refl 29400
law 29413
subst 29411 4989 70 29412 29414
subst 29402 29403 77 29410 29415
* 5 113
+ 2711 59
= 29417 29418
spec 73 17 9041
spec 29419 5 29420
subst 29399 29400 77 29416 29421
* 9448 1
* 1 9448
= 29423 29424
spec 66 18 2968
spec 29425 1 29426
subst 29396 29397 77 29422 29427
gen 29428
gen 29429
gen 29430
mp 81 29394 29431
intro 29432
* 17 28338
+ 69 220
= 29434 29435
imp 72 29436
all 29437
* 5 5344
+ 59 29327
= 29439 29440
ind 72
* 17 5346
= 29443 1
= 69 1
+ 59 0
+ 69 0
= 29447 29372
refl 29446
law 29449
subst 29448 0 29327 29342 29450
= 1 29447
add0 59
law 29453
subst 29452 29446 59 29454 29450
subst 29445 29446 29440 29451 29455
= 29443 70
refl 29439
law 29458
subst 29457 5344 1 5350 29459
subst 29444 59 29440 29456 29460
mp 29441 29442 29461
* 112 28353
= 29463 1
* 17 9
* 112 28351
= 29466 1
+ 68 17
* 112 18
+ 29469 112
= 29470 1
+ 71 17
+ 421 148
+ 29473 112
= 29474 1
+ 70 17
+ 69 29476
+ 148 112
+ 421 29478
= 29479 5024
mulS 17 1
law 29481
subst 28060 220 29476 29482 28062
refl 29477
law 29484
subst 29480 29476 220 29483 29485
+ 29473 1
+ 421 9431
= 29487 29488
+ 8015 5
+ 29490 1
+ 8015 8
= 29491 29492
all 29493
spec 23 69 2968
spec 29494 70 29495
spec 29489 17 29496
subst 29475 29477 29435 29486 29497
= 29470 9523
refl 29468
law 29500
subst 29499 68 71 2968 29501
subst 29471 29472 29435 29498 29502
mulS 17 8
law 29504
subst 29467 29468 29435 29503 29505
= 29463 328
refl 29434
law 29508
subst 29507 28338 9 28356 29509
subst 29464 29465 29435 29506 29510
intro 29511
gen 29512
mp 29438 29462 29513
gen 29514
gen 29515
mp 75 29433 29516
intro 29517
= 221 27229
imp 65 29519
all 29520
= 12780 48
ind 65
= 29327 1
subst 29524 0 48 10296 29332
mp 29522 29523 29525
= 28140 1
= 29359 1
+ 64 5
= 1 19909
spec 62 1 2968
spec 61 5 29531
refl 27229
law 29533
subst 29530 27229 29529 29532 29534
= 29359 42
refl 29357
law 29537
subst 29536 59 64 2968 29538
subst 29528 29529 27229 29535 29539
subst 29527 29357 27229 29540 29364
intro 29541
gen 29542
mp 29521 29526 29543
gen 29544
mp 67 29518 29545
intro 29546
* 6 193
+ 221 193
= 29548 29549
imp 61 29550
all 29551
+ 12780 0
= 27352 29553
ind 61
= 27356 1
+ 29327 0
= 1 29557
add0 12780
law 29559
refl 29553
law 29561
subst 29558 29553 12780 29560 29562
subst 10368 12780 29553 29563 29335
subst 29556 0 29553 29564 27360
mp 29554 29555 29565
* 168 6
= 29567 1
+ 909 168
= 29569 1
+ 60 6
+ 69 5
+ 29572 168
= 29573 1
+ 60 5
s 29575
+ 29572 17
s 29577
= 29578 1
+ 29357 1
s 29580
+ 29359 5
s 29582
= 29583 1
+ 29357 193
+ 29359 6
= 29586 28571
refl 29585
law 29588
subst 29587 29357 221 29367 29589
= 1 29586
addS 29357 1
law 29592
subst 29591 29585 29581 29593 29589
subst 29584 29585 29549 29590 29594
= 29578 193
+ 29572 1
+ 29372 5
= 29597 29598
+ 517 1
+ 5024 5
= 29600 29601
all 29602
spec 29 59 2968
spec 29603 1 29604
spec 29599 5 29605
refl 29576
law 29607
subst 29596 29575 29580 29606 29608
subst 29579 29581 29549 29595 29609
addS 60 5
law 29611
subst 29574 29576 29549 29610 29612
= 29569 28575
subst 29614 58 60 2968 27476
subst 29570 29571 29549 29613 29615
mulS 6 1
law 29617
subst 29568 27474 29549 29616 29618
intro 29619
gen 29620
mp 29552 29566 29621
gen 29622
mp 63 29547 29623
intro 29624
* 51 193
= 29626 193
imp 56 29627
all 29628
* 51 0
= 29630 0
ind 56
mul0 51
law 29633
mp 29631 29632 29634
* 51 6
= 29636 1
+ 55 51
+ 240 51
= 29639 1
+ 55 0
s 29641
+ 240 0
s 29643
= 29644 1
s 55
= 241 193
refl 29646
law 29648
subst 29647 55 1 2968 29649
= 29644 193
add0 55
law 29652
refl 29642
law 29654
subst 29651 29641 55 29653 29655
subst 29645 29646 193 29650 29656
addS 55 0
law 29658
subst 29640 29642 193 29657 29659
mulS 51 1
law 29661
subst 29637 29638 193 29660 29662
intro 29663
gen 29664
mp 29629 29635 29665
mp 57 29625 29666
intro 29667
= 9030 1
+ 12780 1
+ 29327 5
= 29671 1
= 29671 13
refl 29670
law 29674
subst 29673 12780 0 29332 29675
subst 29672 2 1 5361 29676
mulS 1 0
law 29678
subst 29669 29670 1 29677 29679
gen 29680
mp 54 29668 29681
intro 29682
* 0 193
= 29684 0
imp 49 29685
all 29686
* 0 0
= 29688 0
ind 49
mul0 0
law 29691
mp 29689 29690 29692
* 0 6
= 29694 1
+ 48 0
+ 10266 0
= 29697 1
add0 48
law 29699
subst 29698 48 0 2968 29700
mulS 0 1
law 29702
subst 29695 29696 0 29701 29703
intro 29704
gen 29705
mp 29687 29693 29706
mp 50 29683 29707
intro 29708
= 113 25
imp 29710 6940
= 128 8
imp 29712 28073
all 29713
spec 40 17 2968
spec 29714 5 29715
spec 29711 1 29716
= 135 1
= 28626 1
subst 29719 13 8 7514 2968
subst 29718 42 8 29720 28662
mp 36 29717 29721
intro 29722
gen 29723
gen 29724
gen 29725
mp 47 29709 29726
intro 29727
+ 17 193
= 29729 28338
imp 29730 37
imp 38 29731
all 29732
= 5346 5344
imp 29734 104
ind 38
subst 29285 5344 1 5350 2968
subst 6332 5346 1 29737 28587
intro 29738
mp 29735 29736 29739
= 28622 9
inj 25 8
law 29742
+ 112 6
= 29744 1
subst 29745 28338 9 28356 2968
= 1 29744
addS 17 1
law 29748
refl 29729
law 29750
subst 29747 29729 28622 29749 29751
subst 28624 29729 9 29746 29752
mp 29741 29743 29753
mp 36 2968 29754
intro 29755
intro 29756
gen 29757
mp 29733 29740 29758
gen 29759
gen 29760
mp 41 29728 29761
intro 29762
+ 112 18
= 29764 1
+ 9448 5
= 29766 1
+ 7500 1
+ 10129 1
= 29769 24048
spec 10139 17 10140
spec 29770 1 29771
= 29766 13
refl 19
law 29774
subst 29773 18 7500 10197 29775
subst 29767 29768 31 29772 29776
= 1 29766
+ 9448 1
= 29779 24047
spec 15955 5 15956
spec 29780 1 29781
subst 29778 19 20 29782 29775
subst 29765 19 31 29777 29783
gen 29784
gen 29785
gen 29786
mp 35 29763 29787
intro 29788
+ 17 13
+ 135 17
= 1 29791
spec 15955 1 15956
spec 10138 5 29793
refl 26
law 29795
subst 29792 26 29790 29794 29796
= 29764 113
refl 20
law 29799
subst 29798 8 13 23597 29800
subst 29765 29790 26 29797 29801
subst 29767 20 26 29802 29782
gen 29803
gen 29804
gen 29805
mp 30 29789 29806
intro 29807
+ 18 193
+ 17 28338
= 29809 29810
imp 21 29811
all 29812
+ 8 0
+ 5 5344
= 29814 29815
ind 21
+ 18 0
= 29818 1
= 18 25
= 1 5346
refl 5344
law 29822
subst 29821 5344 1 5350 29823
subst 29820 1 5344 29824 14429
add0 8
law 29826
subst 29819 8 29815 29825 29827
mp 29816 29817 29828
+ 9448 6
= 29830 1
s 19
s 29766
= 29833 1
s 20
s 29764
= 29836 1
+ 17 9
+ 112 28351
= 29839 113
refl 29838
law 29841
subst 29840 9 28338 28359 29842
= 1 29839
addS 17 8
law 29845
subst 29844 29838 29835 29846 29842
subst 29837 29838 29810 29843 29847
= 29833 193
refl 29832
law 29850
subst 29849 19 20 2968 29851
subst 29834 29835 29810 29848 29852
addS 18 1
law 29854
subst 29831 29832 29810 29853 29855
intro 29856
gen 29857
mp 29813 29829 29858
gen 29859
gen 29860
mp 24 29808 29861
intro 29862
= 28338 25735
imp 14 29864
all 29865
= 5344 2
ind 14
= 1 5296
refl 2
law 29870
subst 29869 2 1 5361 29871
subst 13027 1 2 29872 5350
mp 29867 29868 29873
s 13
= 1 25738
spec 11 1 2968
spec 10 5 29877
subst 29876 25735 29875 29878 25783
= 28351 193
refl 9
law 29881
subst 29880 8 13 2968 29882
subst 28352 29875 25735 29879 29883
subst 28583 9 25735 29884 28356
intro 29885
gen 29886
mp 29866 29874 29887
gen 29888
mp 16 29863 29889
intro 29890
+ 6 193
s 28338
= 29892 29893
imp 10 29894
all 29895
+ 193 0
= 29897 5345
ind 10
+ 6 0
= 29900 1
subst 28525 1 5344 29824 28547
add0 193
law 29903
subst 29901 193 5345 29902 29904
mp 29898 29899 29905
+ 168 6
= 29907 1
s 7
s 25741
= 29910 1
s 9
s 28351
= 29913 193
refl 29912
law 29915
subst 29914 9 28338 28359 29916
= 29910 193
refl 29909
law 29919
subst 29918 7 9 2968 29920
subst 29911 29912 29893 29917 29921
addS 6 1
law 29923
subst 29908 29909 29893 29922 29924
intro 29925
gen 29926
mp 29896 29906 29927
gen 29928
mp 12 29891 29929
intro 29930
+ 0 193
= 29932 193
imp 3 29933
all 29934
+ 0 0
= 29936 0
ind 3
mp 29937 29938 14492
+ 0 6
= 29940 1
subst 5360 2 1 2968 5363
addS 0 1
law 29943
subst 29941 5327 193 29942 29944
intro 29945
gen 29946
mp 29935 29939 29947
mp 4 29931 29948"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 1 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end ChooseFallingLinked

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace ChooseFallingLinked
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

end ChooseFallingLinked
