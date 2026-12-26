import Replay
import LegacyBlockSupport

namespace ChooseFallingLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n9
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 39
+ 72 3
v n7
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
v n6
s 103
+ 104 3
v n5
= 105 106
imp 107 9
all 108
imp 109 9
= 3 0
imp 110 111
+ 106 3
= 113 103
imp 114 9
all 115
imp 116 9
v n8
+ 118 32
= 119 25
v n14
= 24 121
imp 122 9
all 123
imp 124 9
imp 125 68
all 126
all 127
s 106
+ 129 3
v n12
s 131
* 132 5
s 133
= 130 134
imp 135 9
all 136
imp 137 9
* 3 134
+ 139 106
= 13 140
imp 141 9
all 142
imp 143 9
imp 144 9
imp 138 145
imp 146 9
imp 147 9
imp 128 148
imp 149 9
imp 150 9
imp 22 151
imp 152 9
imp 153 9
all 154
imp 155 9
imp 156 9
all 157
imp 158 9
v n13
= 24 160
imp 161 9
all 162
imp 163 9
imp 164 68
all 165
all 166
v n11
s 168
* 169 5
s 170
= 73 171
imp 172 9
all 173
imp 174 9
* 3 171
+ 176 39
= 13 177
imp 178 9
all 179
imp 180 9
imp 181 9
imp 175 182
imp 183 9
imp 184 9
imp 167 185
imp 186 9
imp 187 9
imp 22 188
imp 189 9
imp 190 9
all 191
imp 192 9
imp 193 9
all 194
imp 195 9
= 24 118
imp 197 9
all 198
imp 199 9
imp 200 68
all 201
all 202
s 32
+ 204 3
* 104 5
s 206
= 205 207
imp 208 9
all 209
imp 210 9
* 3 207
+ 212 32
= 13 213
imp 214 9
all 215
imp 216 9
imp 217 9
imp 211 218
imp 219 9
imp 220 9
imp 203 221
imp 222 9
imp 223 9
imp 22 224
imp 225 9
imp 226 9
all 227
imp 228 9
imp 229 9
all 230
imp 231 9
* 5 3
* 233 39
= 234 13
imp 235 9
imp 232 236
imp 237 9
imp 238 9
imp 196 239
imp 240 9
imp 241 9
imp 159 242
imp 243 9
imp 244 9
imp 120 245
imp 246 9
imp 247 9
all 248
imp 249 9
imp 250 9
all 251
imp 252 9
imp 253 9
all 254
imp 255 9
imp 256 9
all 257
imp 258 9
imp 117 259
imp 260 9
imp 112 261
imp 262 9
= 32 233
imp 264 9
imp 263 265
imp 266 9
imp 267 9
imp 102 268
imp 269 9
imp 270 9
all 271
imp 272 9
imp 273 9
all 274
imp 275 9
= 24 74
imp 277 9
all 278
imp 279 9
* 5 118
s 281
+ 282 3
= 283 54
imp 284 9
all 285
imp 286 9
+ 59 281
= 39 288
imp 289 9
all 290
imp 291 9
imp 292 9
imp 287 293
imp 294 9
imp 48 295
imp 280 296
all 297
all 298
* 129 5
s 300
= 205 301
imp 302 9
all 303
imp 304 9
* 3 301
+ 306 32
= 13 307
imp 308 9
all 309
imp 310 9
imp 311 9
imp 305 312
imp 313 9
imp 314 9
imp 299 315
imp 316 9
imp 317 9
imp 22 318
imp 319 9
imp 320 9
all 321
imp 322 9
imp 323 9
all 324
imp 325 9
+ 13 3
= 327 5
imp 328 9
all 329
imp 330 9
imp 326 331
imp 276 332
all 333
all 334
all 335
all 336"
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
s 51
+ 356 1
* 51 5
s 358
= 357 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 51
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 169 0
imp 373 89
all 374
imp 375 89
* 168 5
s 377
+ 378 1
s 168
* 380 112
s 381
= 379 382
imp 383 89
all 384
imp 385 89
* 1 382
+ 387 377
= 127 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
imp 307 395
imp 376 396
all 397
all 398
+ 261 1
= 400 359
imp 401 89
all 402
imp 403 89
+ 364 112
= 17 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 404 410
imp 411 89
imp 412 89
imp 399 413
imp 414 89
imp 415 89
imp 372 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 421 89
all 422
imp 423 89
= 1 51
imp 424 425
all 426
+ 51 1
= 428 6
imp 429 89
all 430
imp 431 89
all 432
= 279 17
imp 434 89
all 435
imp 436 89
imp 437 89
imp 278 438
imp 439 89
imp 440 89
all 441
imp 442 89
all 443
all 444
imp 316 307
all 446
all 447
all 448
all 449
imp 307 89
all 451
imp 452 89
all 453
all 454
all 455
v n6
s 457
= 169 458
imp 459 89
all 460
imp 461 89
imp 462 396
all 463
all 464
s 238
* 466 5
s 467
= 400 468
imp 469 89
all 470
imp 471 89
* 1 468
+ 473 112
= 17 474
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
imp 465 482
imp 483 89
imp 484 89
imp 372 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
v n7
= 169 494
imp 495 89
all 496
imp 497 89
imp 498 396
all 499
all 500
* 241 5
s 502
= 400 503
imp 504 89
all 505
imp 506 89
* 1 503
+ 508 112
= 17 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 507 514
imp 515 89
imp 516 89
imp 501 517
imp 518 89
imp 519 89
imp 372 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 525 89
all 526
imp 527 89
* 168 1
= 5 529
imp 530 89
imp 528 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 493 536
all 537
all 538
= 239 503
imp 540 89
all 541
imp 542 89
+ 508 127
= 17 544
imp 545 89
all 546
imp 547 89
imp 548 89
imp 543 549
imp 550 89
imp 551 89
imp 501 552
imp 553 89
imp 554 89
imp 372 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 560 89
all 561
imp 562 89
imp 528 104
imp 563 564
all 565
all 566
all 567
imp 186 89
imp 569 204
all 570
all 571
imp 372 89
imp 399 573
imp 574 89
imp 575 89
imp 372 576
imp 577 89
imp 578 89
all 579
imp 580 89
imp 581 89
all 582
imp 583 89
= 428 17
imp 585 89
all 586
imp 587 89
= 428 5
imp 589 89
all 590
imp 591 89
= 428 69
imp 593 89
all 594
imp 595 89
imp 592 596
imp 588 597
all 598
all 599
* 112 1
= 601 17
imp 602 89
all 603
imp 604 89
= 601 69
imp 606 89
all 607
imp 608 89
imp 605 609
all 610
all 611
all 612
imp 173 108
all 614
all 615
= 25 69
imp 617 89
all 618
imp 619 89
imp 592 620
all 621
all 622
= 8 112
imp 624 89
all 625
imp 626 89
= 59 17
imp 628 89
all 629
imp 630 89
imp 627 631
imp 592 632
all 633
imp 121 89
imp 634 635
imp 636 89
imp 637 89
imp 592 638
imp 639 89
imp 640 89
all 641
imp 642 89
all 643
all 644
imp 592 197
all 646
* 5 5
* 5 648
s 649
= 58 650
imp 651 89
all 652
imp 653 89
imp 592 654
all 655
* 112 17
* 657 59
* 148 70
= 658 659
all 660
all 661
all 662
all 663
= 428 127
imp 665 89
all 666
imp 667 89
= 8 127
imp 669 89
all 670
imp 671 89
= 59 240
imp 673 89
all 674
imp 675 89
imp 672 676
imp 592 677
all 678
= 25 112
imp 680 89
all 681
imp 682 89
* 168 240
s 684
* 685 5
* 261 240
s 687
* 688 1
s 689
= 686 690
imp 691 89
all 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 234 697
imp 683 698
imp 679 699
imp 668 700
all 701
all 702
all 703
all 704
s 70
* 5 706
+ 707 1
* 17 708
s 709
s 69
* 711 706
= 710 712
all 713
all 714
all 715
= 59 112
imp 717 89
all 718
imp 719 89
imp 204 720
imp 592 721
all 722
= 7 112
imp 724 89
all 725
imp 726 89
* 6 127
s 728
* 729 1
* 323 17
s 731
= 730 732
imp 733 89
all 734
imp 735 89
imp 727 736
all 737
imp 738 89
all 739
imp 740 89
imp 723 741
imp 588 742
all 743
all 744
s 266
+ 657 5
* 746 747
+ 17 748
* 1 747
+ 750 17
* 751 261
+ 752 5
= 749 753
all 754
all 755
all 756
all 757
* 323 1
= 759 5
imp 760 89
all 761
imp 762 89
+ 240 5
= 764 329
imp 765 89
all 766
imp 767 89
imp 768 89
imp 327 769
imp 770 89
imp 763 771
imp 336 772
all 773
all 774
all 775
all 776
all 777
= 428 112
imp 779 89
all 780
imp 781 89
= 59 127
imp 783 89
all 784
imp 785 89
imp 627 786
imp 592 787
all 788
= 5 329
imp 790 89
all 791
imp 792 89
imp 793 89
imp 327 794
imp 795 89
= 169 240
imp 797 89
all 798
imp 799 89
* 168 457
s 801
= 7 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 5
= 494 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
= 112 808
imp 816 89
all 817
imp 818 89
imp 819 89
imp 806 820
imp 821 89
imp 815 822
imp 800 823
all 824
all 825
imp 826 89
imp 796 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 627 832
imp 789 833
imp 782 834
all 835
all 836
all 837
all 838
imp 307 672
all 840
all 841
all 842
all 843
= 128 5
imp 845 89
all 846
imp 847 89
* 168 127
s 849
= 7 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 5
= 112 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
imp 815 863
imp 800 864
all 865
all 866
imp 867 89
all 868
imp 869 89
imp 848 870
imp 634 871
imp 592 872
all 873
all 874
all 875
all 876
s 246
= 400 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 112
= 17 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 169 457
imp 892 89
all 893
imp 894 89
* 168 494
s 896
= 7 897
imp 898 89
all 899
imp 900 89
v n8
* 1 897
+ 903 5
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
imp 911 307
imp 895 912
all 913
all 914
imp 915 89
imp 891 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
all 924
all 925
all 926
all 927
* 168 902
s 929
= 7 930
imp 931 89
all 932
imp 933 89
v n9
* 1 930
+ 936 5
= 935 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 934 942
imp 943 89
imp 944 815
imp 800 945
all 946
all 947
= 169 112
imp 949 89
all 950
imp 951 89
= 240 856
imp 953 89
all 954
imp 955 89
imp 956 89
imp 854 957
imp 958 89
imp 959 815
imp 952 960
imp 948 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
imp 895 396
all 970
all 971
imp 891 89
imp 972 973
imp 974 89
imp 975 89
imp 372 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
* 238 112
s 985
+ 986 1
= 987 468
imp 988 89
all 989
imp 990 89
+ 473 985
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 991 997
imp 998 89
imp 999 89
imp 465 1000
imp 1001 89
imp 1002 89
imp 372 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 984 1011
all 1012
all 1013
imp 984 89
all 1015
imp 1016 89
all 1017
imp 984 592
all 1019
all 1020
s 494
+ 1022 1
= 1023 457
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 457 1
= 1030 494
imp 1031 89
all 1032
imp 1033 89
+ 935 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 396
all 1043
all 1044
+ 241 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 240
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 372 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 396
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 239 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 372 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 902
imp 1113 89
all 1114
imp 1115 89
imp 1116 396
all 1117
all 1118
* 458 5
s 1120
= 400 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 372 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 902
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 240 112
= 1177 457
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 396
all 1184
all 1185
s 935
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 240
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 372 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 396
all 1219
all 1220
s 902
* 1222 5
s 1223
= 239 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 372 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 400 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 683 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 239 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 457 112
= 1312 494
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 396
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 240
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 372 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 239 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 372 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 240
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
imp 1027 191
imp 1112 1272
imp 1435 89
imp 1436 89
imp 1075 1437
imp 1438 89
imp 1439 89
imp 1037 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1034 1454
imp 1455 89
imp 1434 1456
imp 1457 89
= 127 59
imp 1459 89
imp 1458 1460
imp 1461 89
imp 1462 89
imp 1249 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
= 239 1121
imp 1472 89
all 1473
imp 1474 89
+ 1126 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 1483 89
imp 1119 1484
imp 1485 89
imp 1486 89
imp 372 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
= 1046 127
imp 1496 89
all 1497
imp 1498 89
imp 1499 191
= 128 240
imp 1501 89
all 1502
imp 1503 89
+ 494 112
= 1505 902
= 169 1047
imp 1507 89
all 1508
imp 1509 89
imp 1510 396
all 1511
all 1512
s 1179
* 1514 5
s 1515
= 1046 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 240
= 17 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
imp 1529 89
imp 1513 1530
imp 1531 89
imp 1532 89
imp 372 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 239 1323
imp 1542 89
all 1543
imp 1544 89
+ 1328 127
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 1553 89
imp 1320 1554
imp 1555 89
imp 1556 89
imp 372 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 1272
imp 1566 89
imp 1567 89
imp 1541 1568
imp 1569 89
imp 1570 89
imp 1506 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1504 1585
imp 1586 89
imp 1500 1587
imp 1588 89
= 17 59
imp 1589 1590
imp 1495 1591
imp 1471 1592
all 1593
all 1594
all 1595
all 1596
all 1597
imp 1251 1176
imp 1146 1599
imp 1249 1600
imp 1214 1601
imp 1178 1602
all 1603
all 1604
all 1605
all 1606
all 1607
all 1608
all 1609
= 7 0
imp 1611 89
all 1612
imp 1613 89
= 51 0
imp 1614 1615
+ 0 112
= 1617 127
= 169 935
imp 1619 89
all 1620
imp 1621 89
imp 1622 396
all 1623
all 1624
* 1022 5
s 1626
= 1046 1627
imp 1628 89
all 1629
imp 1630 89
* 1 1627
+ 1632 240
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1631 1638
imp 1639 89
imp 1640 89
imp 1625 1641
imp 1642 89
imp 1643 89
imp 372 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 239 359
imp 1653 89
all 1654
imp 1655 89
+ 364 127
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 89
imp 399 1665
imp 1666 89
imp 1667 89
imp 372 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
* 59 51
= 1677 17
imp 1678 89
imp 1146 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 1684 89
imp 1652 1685
imp 1686 89
imp 1687 89
imp 1618 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 97 1702
imp 1703 89
imp 1616 1704
imp 1705 89
all 1706
= 239 0
imp 1708 89
all 1709
imp 1710 89
imp 1711 191
= 2 127
imp 1713 89
all 1714
imp 1715 89
= 1617 494
imp 1676 1272
imp 1718 89
imp 1719 89
imp 1348 1720
imp 1721 89
imp 1722 89
imp 1717 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1716 1737
imp 1738 89
imp 1712 1739
imp 1740 89
imp 1590 89
imp 1741 1742
imp 1743 89
imp 1744 89
imp 1676 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 425
all 1754
all 1755
* 5 457
s 1757
+ 1758 1
= 1759 382
imp 1760 89
all 1761
imp 1762 89
+ 387 1757
= 127 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1763 1769
imp 1770 89
imp 307 1771
imp 376 1772
all 1773
all 1774
imp 1775 413
imp 1776 89
imp 1777 89
imp 372 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 425
all 1787
all 1788
* 5 240
s 1790
+ 1791 1
= 1792 382
imp 1793 89
all 1794
imp 1795 89
+ 387 1790
= 127 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1796 1802
imp 1803 89
imp 307 1804
imp 376 1805
all 1806
all 1807
imp 1808 573
imp 1809 89
imp 1810 89
imp 372 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
all 1819
* 5 494
s 1821
+ 1822 1
= 1823 382
imp 1824 89
all 1825
imp 1826 89
+ 387 1821
= 127 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1827 1833
imp 1834 89
imp 307 1835
imp 895 1836
all 1837
all 1838
imp 1839 973
imp 1840 89
imp 1841 89
imp 372 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 462 1836
all 1851
all 1852
* 112 240
s 1854
+ 1855 1
= 1856 468
imp 1857 89
all 1858
imp 1859 89
+ 473 1854
= 17 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1860 1866
imp 1867 89
imp 1868 89
imp 1853 1869
imp 1870 89
imp 1871 89
imp 372 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1850 1880
all 1881
all 1882
all 1883
imp 1850 89
all 1885
imp 1886 89
all 1887
all 1888
= 0 0
imp 186 1890
+ 127 112
= 1892 240
= 1046 1224
imp 1894 89
all 1895
imp 1896 89
+ 1229 240
= 17 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1904 89
imp 1905 89
imp 1221 1906
imp 1907 89
imp 1908 89
imp 372 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
= 239 1627
imp 1918 89
all 1919
imp 1920 89
+ 1632 127
= 17 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1921 1927
imp 1928 89
imp 1929 89
imp 1625 1930
imp 1931 89
imp 1932 89
imp 372 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
* 59 0
= 1942 17
imp 1943 89
imp 1146 1944
imp 1945 89
imp 1946 89
imp 1941 1947
imp 1948 89
imp 1949 89
imp 1917 1950
imp 1951 89
imp 1952 89
imp 1893 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 204 1967
imp 1968 89
imp 1891 1969
imp 1970 89
imp 186 1971
all 1972
all 1973
+ 261 17
= 1975 127
imp 1499 1306
imp 1565 1378
imp 1978 89
imp 1979 89
imp 1541 1980
imp 1981 89
imp 1982 89
imp 1506 1983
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
imp 1504 1997
imp 1998 89
imp 1977 1999
imp 2000 89
= 1046 238
imp 2002 89
all 2003
imp 2004 89
imp 2005 191
= 239 240
imp 2007 89
all 2008
imp 2009 89
+ 1022 112
= 2011 902
= 169 1085
imp 2013 89
all 2014
imp 2015 89
imp 2016 396
all 2017
all 2018
s 1321
* 2020 5
s 2021
= 239 2022
imp 2023 89
all 2024
imp 2025 89
* 1 2022
+ 2027 127
= 17 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 2026 2033
imp 2034 89
imp 2035 89
imp 2019 2036
imp 2037 89
imp 2038 89
imp 372 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 1272
imp 2048 89
imp 2049 89
imp 1541 2050
imp 2051 89
imp 2052 89
imp 2012 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2010 2067
imp 2068 89
imp 2006 2069
imp 2070 89
s 241
+ 2072 1
= 2073 238
imp 2074 89
all 2075
imp 2076 89
imp 2077 216
= 2011 1222
= 169 1048
imp 2080 89
all 2081
imp 2082 89
imp 2083 396
all 2084
all 2085
s 1514
* 2087 5
s 2088
= 1046 2089
imp 2090 89
all 2091
imp 2092 89
* 1 2089
+ 2094 240
= 17 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2093 2100
imp 2101 89
imp 2102 89
imp 2086 2103
imp 2104 89
imp 2105 89
imp 372 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
+ 240 127
* 59 2115
= 2116 17
imp 2117 89
imp 1146 2118
imp 2119 89
imp 2120 89
imp 2047 2121
imp 2122 89
imp 2123 89
imp 2114 2124
imp 2125 89
imp 2126 89
imp 2079 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 245 2141
imp 2142 89
imp 2078 2143
imp 2144 89
imp 2071 2145
imp 2001 2146
imp 1976 2147
all 2148
all 2149
all 2150
all 2151
all 2152
imp 180 1615
= 1892 127
imp 1941 1682
imp 2156 89
imp 2157 89
imp 1652 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 92 2175
imp 2176 89
imp 2154 2177
imp 2178 89
all 2179
= 239 261
imp 2181 89
all 2182
imp 2183 89
imp 2184 191
= 400 127
imp 2186 89
all 2187
imp 2188 89
+ 458 112
= 2190 494
= 169 1514
imp 2192 89
all 2193
imp 2194 89
imp 2195 396
all 2196
all 2197
s 1187
* 2199 5
s 2200
= 239 2201
imp 2202 89
all 2203
imp 2204 89
* 1 2201
+ 2206 127
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2205 2212
imp 2213 89
imp 2214 89
imp 2198 2215
imp 2216 89
imp 2217 89
imp 372 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 1272
imp 2227 89
imp 2228 89
imp 1348 2229
imp 2230 89
imp 2231 89
imp 2191 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2189 2246
imp 2247 89
imp 2185 2248
imp 2249 89
+ 466 1
= 2251 261
imp 2252 89
all 2253
imp 2254 89
imp 2255 216
= 400 238
imp 2257 89
all 2258
imp 2259 89
= 2190 1022
= 1046 2022
imp 2262 89
all 2263
imp 2264 89
+ 2027 240
= 17 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 2265 2271
imp 2272 89
imp 2273 89
imp 2019 2274
imp 2275 89
imp 2276 89
imp 372 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2226 2121
imp 2286 89
imp 2287 89
imp 2285 2288
imp 2289 89
imp 2290 89
imp 2261 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2260 2305
imp 2306 89
imp 2256 2307
imp 2308 89
imp 2250 2309
imp 1402 2310
all 2311
all 2312
all 2313
all 2314
imp 1296 89
all 2316
imp 2317 89
all 2318
all 2319
imp 1589 1742
imp 2321 89
imp 2322 89
imp 1495 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
all 2334
all 2335
imp 683 201
imp 117 191
imp 2338 89
imp 2337 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
all 2344
all 2345
imp 2255 191
imp 2285 2229
imp 2348 89
imp 2349 89
imp 2261 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2260 2364
imp 2365 89
imp 2347 2366
imp 2367 89
* 261 5
* 1 168
= 2369 2370
imp 2368 2371
imp 1402 2372
all 2373
all 2374
all 2375
all 2376
= 17 0
imp 1499 2378
* 59 457
= 2380 17
imp 2381 89
imp 1146 2382
imp 2383 89
imp 2384 89
imp 1565 2385
imp 2386 89
imp 2387 89
imp 1541 2388
imp 2389 89
imp 2390 89
imp 1506 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 1504 2405
imp 2406 89
imp 2379 2407
imp 2408 89
imp 2005 1306
imp 2047 1378
imp 2411 89
imp 2412 89
imp 1541 2413
imp 2414 89
imp 2415 89
imp 2012 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2010 2430
imp 2431 89
imp 2410 2432
imp 2433 89
imp 1504 1308
+ 240 1
= 2436 127
imp 2437 89
all 2438
imp 2439 89
imp 2440 191
imp 2441 89
imp 2435 2442
imp 2443 89
* 5 261
= 2445 70
imp 2444 2446
imp 2434 2447
imp 2409 2448
all 2449
all 2450
all 2451
all 2452
all 2453
+ 1036 51
= 169 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 396
all 2460
all 2461
+ 902 51
s 2463
* 2464 5
s 2465
= 239 2466
imp 2467 89
all 2468
imp 2469 89
* 1 2466
+ 2471 127
= 17 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2470 2477
imp 2478 89
imp 2479 89
imp 2462 2480
imp 2481 89
imp 2482 89
imp 372 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
+ 457 51
= 1023 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 191
+ 2492 1
= 2498 494
imp 2499 89
all 2500
imp 2501 89
+ 935 51
+ 2503 112
= 2504 1036
+ 1076 51
= 169 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 396
all 2511
all 2512
+ 1084 51
s 2514
* 2515 5
s 2516
= 239 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 127
= 17 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
imp 2530 89
imp 2513 2531
imp 2532 89
imp 2533 89
imp 372 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 1272
imp 2543 89
imp 2544 89
imp 1075 2545
imp 2546 89
imp 2547 89
imp 2505 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2502 2562
imp 2563 89
imp 2497 2564
imp 2565 89
imp 2566 1460
imp 2567 89
imp 2568 89
imp 2491 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
= 135 127
imp 1504 2578
imp 2440 1306
imp 2580 89
imp 2579 2581
imp 2582 89
imp 1458 1742
imp 2584 89
imp 2585 89
imp 1249 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 1590
imp 2583 2595
imp 2577 2596
all 2597
all 2598
all 2599
all 2600
all 2601
imp 2341 627
all 2603
all 2604
all 2605
imp 1853 482
imp 2607 89
imp 2608 89
imp 372 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
* 5 902
s 2618
+ 2619 1
= 2620 382
imp 2621 89
all 2622
imp 2623 89
+ 387 2618
= 127 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 307 2632
imp 498 2633
all 2634
all 2635
imp 2636 517
imp 2637 89
imp 2638 89
imp 372 2639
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
imp 2636 552
imp 2660 89
imp 2661 89
imp 372 2662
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
= 169 1022
imp 2677 89
all 2678
imp 2679 89
imp 2680 2633
all 2681
all 2682
* 2072 5
s 2684
= 400 2685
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
imp 372 2702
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
+ 458 1
= 2719 240
imp 2720 89
all 2721
imp 2722 89
imp 2723 191
= 2436 457
imp 2725 89
all 2726
imp 2727 89
+ 902 112
= 2729 935
= 1046 1087
imp 2731 89
all 2732
imp 2733 89
+ 1092 240
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
imp 2742 89
imp 1083 2743
imp 2744 89
imp 2745 89
imp 372 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
= 239 1516
imp 2755 89
all 2756
imp 2757 89
+ 1521 127
= 17 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
imp 2766 89
imp 1513 2767
imp 2768 89
imp 2769 89
imp 372 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 1272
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
imp 1941 2807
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
= 169 1187
imp 2820 89
all 2821
imp 2822 89
imp 2823 396
all 2824
all 2825
s 1022
* 2827 5
s 2828
= 239 2829
imp 2830 89
all 2831
imp 2832 89
* 1 2829
+ 2834 127
= 17 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2833 2840
imp 2841 89
imp 2842 89
imp 2826 2843
imp 2844 89
imp 2845 89
imp 372 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
= 2719 241
imp 2855 89
all 2856
imp 2857 89
imp 2858 191
= 1046 457
imp 2860 89
all 2861
imp 2862 89
+ 1222 112
= 2864 935
= 239 2089
imp 2866 89
all 2867
imp 2868 89
+ 2094 127
= 17 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2869 2875
imp 2876 89
imp 2877 89
imp 2086 2878
imp 2879 89
imp 2880 89
imp 372 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 1272
imp 2890 89
imp 2891 89
imp 2754 2892
imp 2893 89
imp 2894 89
imp 2865 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2863 2909
imp 2910 89
imp 2859 2911
imp 2912 89
imp 2913 2804
imp 2914 89
imp 2915 89
imp 2854 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2710 108
imp 2924 2925
all 2926
all 2927
imp 2819 2928
all 2929
= 1046 0
imp 2931 89
all 2932
imp 2933 89
imp 2934 191
= 2 240
imp 2936 89
all 2937
imp 2938 89
= 1617 902
imp 1541 1720
imp 2941 89
imp 2942 89
imp 2940 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2939 2957
imp 2958 89
imp 2935 2959
imp 2960 89
imp 2961 2804
imp 2962 89
imp 2963 89
imp 1676 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 376 1836
all 2973
all 2974
imp 2975 413
imp 2976 89
imp 2977 89
imp 372 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 108
imp 2972 2987
all 2988
all 2989
ind 2819
= 17 1
imp 2992 121
hyp
spec 110 5 2994
spec 2993 1 2995
= 1 5
imp 376 2633
all 2998
all 2999
imp 3000 413
imp 3001 89
imp 3002 89
imp 372 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 425
spec 1788 17 2994
spec 3012 1 3013
mp 2986 3014 2994
refl 1
law 3016
subst 2997 1 51 3015 3017
= 2719 0
imp 3019 89
all 3020
imp 3021 89
imp 3022 191
= 2 457
imp 3024 89
all 3025
imp 3026 89
= 1617 935
imp 2754 1720
imp 3029 89
imp 3030 89
imp 3028 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3027 3045
imp 3046 89
imp 3023 3047
imp 3048 89
imp 3049 1742
imp 3050 89
imp 3051 89
imp 1676 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 425
spec 1755 17 2994
spec 3061 5 3062
mp 2972 3063 2994
subst 2992 51 1 3018 3064
mp 104 2996 3065
intro 3066
intro 3067
gen 3068
gen 3069
mp 2990 2991 3070
* 5 935
s 3072
+ 3073 1
= 3074 382
imp 3075 89
all 3076
imp 3077 89
+ 387 3072
= 127 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3078 3084
imp 3085 89
imp 307 3086
imp 1116 3087
all 3088
all 3089
imp 3090 1135
imp 3091 89
imp 3092 89
imp 372 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
* 5 1036
s 3104
+ 3105 1
= 3106 382
imp 3107 89
all 3108
imp 3109 89
+ 387 3104
= 127 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3110 3116
imp 3117 89
imp 307 3118
imp 895 3119
all 3120
all 3121
imp 3122 973
imp 3123 89
imp 3124 89
imp 372 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
spec 1888 112 2994
spec 3136 17 3137
+ 1222 1
= 3139 494
imp 3140 89
all 3141
imp 3142 89
imp 3143 191
+ 494 1
= 3145 902
imp 3146 89
all 3147
imp 3148 89
+ 1036 112
= 3150 1179
v n16
= 169 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 396
all 3157
all 3158
s 1076
* 3160 5
s 3161
= 1046 3162
imp 3163 89
all 3164
imp 3165 89
* 1 3162
+ 3167 240
= 17 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3166 3173
imp 3174 89
imp 3175 89
imp 3159 3176
imp 3177 89
imp 3178 89
imp 372 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
= 239 1050
imp 3188 89
all 3189
imp 3190 89
+ 1055 127
= 17 3192
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 3191 3197
imp 3198 89
imp 3199 89
imp 1045 3200
imp 3201 89
imp 3202 89
imp 372 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 1272
imp 3212 89
imp 3213 89
imp 3187 3214
imp 3215 89
imp 3216 89
imp 3151 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3149 3231
imp 3232 89
imp 3144 3233
imp 3234 89
imp 3235 1742
imp 3236 89
imp 3237 89
imp 1372 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
+ 1187 1
= 3249 127
imp 3250 89
all 3251
imp 3252 89
imp 3253 191
= 128 935
imp 3255 89
all 3256
imp 3257 89
= 1505 1084
v n17
= 169 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 396
all 3265
all 3266
s 1038
* 3268 5
s 3269
= 1046 3270
imp 3271 89
all 3272
imp 3273 89
* 1 3270
+ 3275 240
= 17 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3274 3281
imp 3282 89
imp 3283 89
imp 3267 3284
imp 3285 89
imp 3286 89
imp 372 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 1568
imp 3296 89
imp 3297 89
imp 3259 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3258 3312
imp 3313 89
imp 3254 3314
imp 3315 89
imp 3316 1742
imp 3317 89
imp 3318 89
imp 1495 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
spec 2335 127 2994
spec 3330 112 3331
imp 1034 2725
= 3145 457
imp 3334 89
all 3335
imp 3336 89
imp 3337 191
imp 3338 89
imp 3333 3339
imp 3340 89
imp 3341 89
all 3342
= 25 902
imp 3344 89
all 3345
imp 3346 89
= 8 494
imp 3347 3348
+ 902 1
= 3350 17
imp 3351 89
all 3352
imp 3353 89
imp 3354 191
imp 3355 89
imp 3349 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
spec 2345 240 2994
spec 3361 127 3362
* 5 17
+ 3364 1
= 3365 127
imp 3366 89
all 3367
imp 3368 89
= 2436 3364
imp 3370 89
all 3371
imp 3372 89
* 17 112
= 1030 3374
imp 3375 89
all 3376
imp 3377 89
+ 3374 1
= 3379 5
imp 3380 89
all 3381
imp 3382 89
= 1030 5
imp 3384 89
all 3385
imp 3386 89
imp 3383 3387
imp 3378 3388
= 3145 17
imp 3390 89
all 3391
imp 3392 89
= 3145 5
imp 3394 89
all 3395
imp 3396 89
imp 108 3397
imp 3393 3398
all 3399
spec 125 127 2994
spec 3400 64 3401
spec 3389 112 3402
= 127 64
= 240 1
imp 3405 3387
spec 110 127 2994
spec 3406 64 3407
= 3249 902
imp 3409 89
all 3410
imp 3411 89
imp 3412 191
= 3350 935
imp 3414 89
all 3415
imp 3416 89
+ 1179 112
= 3418 1084
= 239 3162
imp 3420 89
all 3421
imp 3422 89
+ 3167 127
= 17 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3423 3429
imp 3430 89
imp 3431 89
imp 3159 3432
imp 3433 89
imp 3434 89
imp 372 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 1272
imp 3444 89
imp 3445 89
imp 3295 3446
imp 3447 89
imp 3448 89
imp 3419 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3417 3463
imp 3464 89
imp 3413 3465
imp 3466 89
imp 3467 2804
imp 3468 89
imp 3469 89
imp 1565 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
= 169 2514
imp 3479 89
all 3480
imp 3481 89
imp 3482 396
all 3483
all 3484
s 2455
* 3486 5
s 3487
= 239 3488
imp 3489 89
all 3490
imp 3491 89
* 1 3488
+ 3493 127
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3492 3499
imp 3500 89
imp 3501 89
imp 3485 3502
imp 3503 89
imp 3504 89
imp 372 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
= 3249 2463
imp 3514 89
all 3515
imp 3516 89
imp 3517 191
+ 2463 1
= 3519 935
imp 3520 89
all 3521
imp 3522 89
+ 1179 51
+ 3524 112
= 3525 1084
+ 3152 51
= 169 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 396
all 3532
all 3533
s 2506
* 3535 5
s 3536
= 239 3537
imp 3538 89
all 3539
imp 3540 89
* 1 3537
+ 3542 127
= 17 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 3541 3548
imp 3549 89
imp 3550 89
imp 3534 3551
imp 3552 89
imp 3553 89
imp 372 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 1272
imp 3563 89
imp 3564 89
imp 3295 3565
imp 3566 89
imp 3567 89
imp 3526 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3523 3582
imp 3583 89
imp 3518 3584
imp 3585 89
= 457 59
imp 3587 89
imp 3586 3588
imp 3589 89
imp 3590 89
imp 3513 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
+ 1047 51
= 169 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 396
all 3605
all 3606
s 3524
* 3608 5
s 3609
= 239 3610
imp 3611 89
all 3612
imp 3613 89
* 1 3610
+ 3615 127
= 17 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3614 3621
imp 3622 89
imp 3623 89
imp 3607 3624
imp 3625 89
imp 3626 89
imp 372 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
+ 1321 1
= 3636 2503
imp 3637 89
all 3638
imp 3639 89
imp 3640 191
+ 2503 1
= 3642 1036
imp 3643 89
all 3644
imp 3645 89
+ 2514 112
= 3647 1047
v n18
= 169 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 396
all 3654
all 3655
s 3152
* 3657 5
s 3658
= 1046 3659
imp 3660 89
all 3661
imp 3662 89
* 1 3659
+ 3664 240
= 17 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3663 3670
imp 3671 89
imp 3672 89
imp 3656 3673
imp 3674 89
imp 3675 89
imp 372 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
+ 3260 51
= 169 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 396
all 3690
all 3691
+ 1038 51
s 3693
* 3694 5
s 3695
= 239 3696
imp 3697 89
all 3698
imp 3699 89
* 1 3696
+ 3701 127
= 17 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3700 3707
imp 3708 89
imp 3709 89
imp 3692 3710
imp 3711 89
imp 3712 89
imp 372 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 1272
imp 3722 89
imp 3723 89
imp 3684 3724
imp 3725 89
imp 3726 89
imp 3648 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3646 3741
imp 3742 89
imp 3641 3743
imp 3744 89
= 494 59
imp 3746 89
imp 3745 3747
imp 3748 89
imp 3749 89
imp 3635 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
+ 457 5
= 3759 494
imp 3149 3760
= 3350 494
imp 3762 89
all 3763
imp 3764 89
imp 3765 1306
imp 3766 89
imp 3761 3767
imp 3768 89
= 3636 935
imp 3770 89
all 3771
imp 3772 89
imp 3773 191
+ 935 1
= 3775 1036
imp 3776 89
all 3777
imp 3778 89
+ 1084 112
= 3780 1047
= 239 3270
imp 3782 89
all 3783
imp 3784 89
+ 3275 127
= 17 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 3785 3791
imp 3792 89
imp 3793 89
imp 3267 3794
imp 3795 89
imp 3796 89
imp 372 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 1272
imp 3806 89
imp 3807 89
imp 3684 3808
imp 3809 89
imp 3810 89
imp 3781 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3779 3825
imp 3826 89
imp 3774 3827
imp 3828 89
imp 3829 1742
imp 3830 89
imp 3831 89
imp 2778 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
= 240 59
imp 3840 3841
imp 3769 3842
imp 3758 3843
+ 1514 1
= 3845 2455
imp 3846 89
all 3847
imp 3848 89
imp 3849 191
+ 2455 1
= 3851 1179
imp 3852 89
all 3853
imp 3854 89
+ 3600 112
= 3856 1076
v n19
= 169 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 396
all 3863
all 3864
s 3260
* 3866 5
s 3867
= 1046 3868
imp 3869 89
all 3870
imp 3871 89
* 1 3868
+ 3873 240
= 17 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3872 3879
imp 3880 89
imp 3881 89
imp 3865 3882
imp 3883 89
imp 3884 89
imp 372 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
+ 3649 51
= 169 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 396
all 3899
all 3900
s 3527
* 3902 5
s 3903
= 239 3904
imp 3905 89
all 3906
imp 3907 89
* 1 3904
+ 3909 127
= 17 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3908 3915
imp 3916 89
imp 3917 89
imp 3901 3918
imp 3919 89
imp 3920 89
imp 372 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 1272
imp 3930 89
imp 3931 89
imp 3893 3932
imp 3933 89
imp 3934 89
imp 3857 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3855 3949
imp 3950 89
imp 3850 3951
imp 3952 89
= 902 59
imp 3954 89
imp 3953 3955
imp 3956 89
imp 3957 89
imp 2542 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
+ 494 5
= 3967 902
imp 3417 3968
= 3775 902
imp 3970 89
all 3971
imp 3972 89
imp 3973 1306
imp 3974 89
imp 3969 3975
imp 3976 89
= 3845 1036
imp 3978 89
all 3979
imp 3980 89
imp 3981 191
+ 1036 1
= 3983 1179
imp 3984 89
all 3985
imp 3986 89
+ 1047 112
= 3988 1076
= 239 3659
imp 3990 89
all 3991
imp 3992 89
+ 3664 127
= 17 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3993 3999
imp 4000 89
imp 4001 89
imp 3656 4002
imp 4003 89
imp 4004 89
imp 372 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 1272
imp 4014 89
imp 4015 89
imp 3893 4016
imp 4017 89
imp 4018 89
imp 3989 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 3987 4033
imp 4034 89
imp 3982 4035
imp 4036 89
imp 4037 1742
imp 4038 89
imp 4039 89
imp 1112 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 3587
imp 3977 4049
imp 3966 4050
all 4051
= 169 3693
imp 4053 89
all 4054
imp 4055 89
imp 4056 396
all 4057
all 4058
s 3600
* 4060 5
s 4061
= 239 4062
imp 4063 89
all 4064
imp 4065 89
* 1 4062
+ 4067 127
= 17 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4066 4073
imp 4074 89
imp 4075 89
imp 4059 4076
imp 4077 89
imp 4078 89
imp 372 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
+ 1085 1
= 4088 3524
imp 4089 89
all 4090
imp 4091 89
imp 4092 191
+ 3524 1
= 4094 1084
imp 4095 89
all 4096
imp 4097 89
+ 2506 112
= 4099 1038
v n20
= 169 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 396
all 4106
all 4107
s 3649
* 4109 5
s 4110
= 1046 4111
imp 4112 89
all 4113
imp 4114 89
* 1 4111
+ 4116 240
= 17 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4115 4122
imp 4123 89
imp 4124 89
imp 4108 4125
imp 4126 89
imp 4127 89
imp 372 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
+ 3858 51
= 169 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 396
all 4142
all 4143
s 3685
* 4145 5
s 4146
= 239 4147
imp 4148 89
all 4149
imp 4150 89
* 1 4147
+ 4152 127
= 17 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4151 4158
imp 4159 89
imp 4160 89
imp 4144 4161
imp 4162 89
imp 4163 89
imp 372 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 1272
imp 4173 89
imp 4174 89
imp 4136 4175
imp 4176 89
imp 4177 89
imp 4100 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4098 4192
imp 4193 89
imp 4093 4194
imp 4195 89
imp 4196 1460
imp 4197 89
imp 4198 89
imp 4087 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
+ 902 5
= 4208 935
imp 3779 4209
= 3983 935
imp 4211 89
all 4212
imp 4213 89
imp 4214 1306
imp 4215 89
imp 4210 4216
imp 4217 89
= 4088 1179
imp 4219 89
all 4220
imp 4221 89
imp 4222 191
+ 1179 1
= 4224 1084
imp 4225 89
all 4226
imp 4227 89
+ 1076 112
= 4229 1038
= 239 3868
imp 4231 89
all 4232
imp 4233 89
+ 3873 127
= 17 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 4234 4240
imp 4241 89
imp 4242 89
imp 3865 4243
imp 4244 89
imp 4245 89
imp 372 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 1272
imp 4255 89
imp 4256 89
imp 4136 4257
imp 4258 89
imp 4259 89
imp 4230 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4228 4274
imp 4275 89
imp 4223 4276
imp 4277 89
imp 4278 1742
imp 4279 89
imp 4280 89
imp 3211 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 1590
imp 4218 4290
imp 4207 4291
all 4292
all 4293
+ 1048 1
= 4295 2492
imp 4296 89
all 4297
imp 4298 89
imp 4299 191
= 2498 1047
imp 4301 89
all 4302
imp 4303 89
= 2504 3152
v n21
= 169 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 396
all 4311
all 4312
s 3858
* 4314 5
s 4315
= 1046 4316
imp 4317 89
all 4318
imp 4319 89
* 1 4316
+ 4321 240
= 17 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4320 4327
imp 4328 89
imp 4329 89
imp 4313 4330
imp 4331 89
imp 4332 89
imp 372 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 2545
imp 4342 89
imp 4343 89
imp 4305 4344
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
imp 4355 89
all 4356
imp 4357 89
imp 4304 4358
imp 4359 89
imp 4300 4360
imp 4361 89
imp 4362 1460
imp 4363 89
imp 4364 89
imp 2491 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
= 128 1179
imp 4374 89
all 4375
imp 4376 89
= 135 1036
imp 4377 4378
= 4224 127
imp 4380 89
all 4381
imp 4382 89
imp 4383 1306
imp 4384 89
imp 4379 4385
imp 4386 89
= 4295 457
imp 4388 89
all 4389
imp 4390 89
imp 4391 191
= 1030 1047
imp 4393 89
all 4394
imp 4395 89
= 1035 3152
imp 4341 1437
imp 4398 89
imp 4399 89
imp 4397 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4396 4414
imp 4415 89
imp 4392 4416
imp 4417 89
imp 4418 1742
imp 4419 89
imp 4420 89
imp 1249 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 1590
imp 4387 4430
imp 4373 4431
all 4432
all 4433
all 4434
spec 2601 457 2994
spec 4435 240 4436
spec 4294 127 4437
spec 4052 1 4438
spec 3844 5 4439
= 3636 112
imp 4441 89
all 4442
imp 4443 89
imp 4444 191
= 113 1036
imp 4446 89
all 4447
imp 4448 89
= 1312 1047
imp 3684 1406
imp 4451 89
imp 4452 89
imp 4450 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4449 4467
imp 4468 89
imp 4445 4469
imp 4470 89
imp 4471 3747
imp 4472 89
imp 4473 89
imp 563 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
+ 240 51
= 458 1
+ 51 240
= 1 2492
+ 1 457
= 1030 4487
spec 15 240 2994
spec 4488 51 4489
refl 4483
law 4491
subst 4486 4483 4485 4490 4492
= 2492 1
+ 240 0
s 4495
+ 457 0
s 4497
= 4498 193
add0 240
law 4500
refl 4496
law 4502
subst 4499 4495 240 4501 4503
addS 240 0
law 4505
subst 4494 4496 241 4504 4506
subst 4486 4483 241 4507 4492
subst 4484 4483 4485 4490 4508
subst 4484 4485 4483 4493 4509
subst 4482 241 4483 4510 2994
mp 3599 4440 4511
mp 3341 4512 2994
mp 3478 4513 2994
mp 3404 3408 4514
mp 3373 3403 4515
* 494 112
+ 4517 1
= 4518 127
imp 4519 89
all 4520
imp 4521 89
= 3365 4517
imp 4523 89
all 4524
imp 4525 89
* 902 127
= 3379 4527
imp 4528 89
all 4529
imp 4530 89
+ 4527 1
= 4532 5
imp 4533 89
all 4534
imp 4535 89
imp 4536 3383
imp 4531 4537
* 112 127
+ 4539 1
= 4540 17
imp 4541 89
all 4542
imp 4543 89
= 4540 5
imp 4545 89
all 4546
imp 4547 89
imp 108 4548
imp 4544 4549
all 4550
* 457 17
spec 125 64 2994
spec 4551 4552 4553
spec 4538 112 4554
imp 3348 89
all 4556
imp 4557 89
* 902 5
= 3379 4559
imp 4560 89
all 4561
imp 4562 89
imp 121 4563
imp 3347 4564
= 113 935
imp 4566 89
all 4567
imp 4568 89
+ 657 1
* 935 5
= 4570 4571
imp 4572 89
all 4573
imp 4574 89
imp 108 4575
imp 4569 4576
all 4577
spec 157 1 2994
spec 156 457 4579
spec 4578 5 4580
spec 4565 17 4581
imp 3149 1031
imp 3765 191
imp 4584 89
imp 4583 4585
imp 4586 89
= 8 902
imp 4588 89
all 4589
imp 4590 89
imp 4587 4591
= 25 935
imp 4593 89
all 4594
imp 4595 89
imp 4596 4588
= 3775 17
imp 4598 89
all 4599
imp 4600 89
imp 4601 191
imp 4602 89
imp 4597 4603
imp 4604 89
= 8 935
imp 4606 89
all 4607
imp 4608 89
imp 4605 4609
all 4610
spec 2605 457 2994
spec 4611 240 4612
spec 4592 1 4613
mp 3341 4614 2994
mp 4558 4582 4615
* 5 1179
s 4617
+ 4618 1
= 4619 382
imp 4620 89
all 4621
imp 4622 89
+ 387 4617
= 127 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 4623 4629
imp 4630 89
imp 307 4631
imp 1218 4632
all 4633
all 4634
imp 4635 1906
imp 4636 89
imp 4637 89
imp 372 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 3829 1460
imp 4647 89
imp 4648 89
imp 2778 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
* 5 1084
s 4658
+ 4659 1
= 4660 382
imp 4661 89
all 4662
imp 4663 89
+ 387 4658
= 127 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4664 4670
imp 4671 89
imp 307 4672
imp 1183 4673
all 4674
all 4675
= 400 1189
imp 4677 89
all 4678
imp 4679 89
+ 1194 112
= 17 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4680 4686
imp 4687 89
imp 4688 89
imp 4676 4689
imp 4690 89
imp 4691 89
imp 372 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 121
imp 4657 4701
imp 4037 2804
imp 4703 89
imp 4704 89
imp 1112 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
* 5 1047
s 4714
+ 4715 1
= 4716 382
imp 4717 89
all 4718
imp 4719 89
+ 387 4714
= 127 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4720 4726
imp 4727 89
imp 307 4728
imp 1317 4729
all 4730
all 4731
= 400 1323
imp 4733 89
all 4734
imp 4735 89
+ 1328 112
= 17 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4736 4742
imp 4743 89
imp 4744 89
imp 4732 4745
imp 4746 89
imp 4747 89
imp 372 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 108
imp 4713 4757
all 4758
spec 4759 5 2994
spec 4702 17 4760
mp 3478 4761 2994
mp 4646 4762 2994
mp 683 4616 4763
mp 4526 4555 4764
= 4552 112
= 4517 1
imp 4767 4536
spec 110 4552 2994
spec 4768 112 4769
= 1 127
= 127 1
* 17 457
= 1 4517
* 494 1
* 1 494
= 4775 4776
spec 66 457 2994
spec 4777 17 4778
refl 4552
law 4780
subst 4774 4552 4773 4779 4781
= 169 1321
imp 4783 89
all 4784
imp 4785 89
imp 4786 4632
all 4787
all 4788
s 1222
* 4790 5
s 4791
= 2719 4792
imp 4793 89
all 4794
imp 4795 89
* 1 4792
+ 4797 457
= 17 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4796 4803
imp 4804 89
imp 4805 89
imp 4789 4806
imp 4807 89
imp 4808 89
imp 372 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
= 2719 1189
imp 4818 89
all 4819
imp 4820 89
+ 1194 457
= 17 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4821 4827
imp 4828 89
imp 4829 89
imp 4676 4830
imp 4831 89
imp 4832 89
imp 372 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 2195 4673
all 4842
all 4843
= 400 2201
imp 4845 89
all 4846
imp 4847 89
+ 2206 112
= 17 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4848 4854
imp 4855 89
imp 4856 89
imp 4844 4857
imp 4858 89
imp 4859 89
imp 372 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
* 112 494
= 1 4869
imp 4868 4870
imp 4841 4871
imp 4732 1554
imp 4873 89
imp 4874 89
imp 372 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 2016 4729
all 4884
all 4885
= 400 2022
imp 4887 89
all 4888
imp 4889 89
+ 2027 112
= 17 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 4890 4896
imp 4897 89
imp 4898 89
imp 4886 4899
imp 4900 89
imp 4901 89
imp 372 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
= 1 2618
imp 4910 4911
imp 4883 4912
all 4913
* 5 1076
s 4915
+ 4916 1
= 4917 382
imp 4918 89
all 4919
imp 4920 89
+ 387 4915
= 127 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4921 4927
imp 4928 89
imp 307 4929
imp 498 4930
all 4931
all 4932
imp 4933 552
imp 4934 89
imp 4935 89
imp 372 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 2680 4930
all 4945
all 4946
imp 4947 2699
imp 4948 89
imp 4949 89
imp 372 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
= 1 3072
imp 4958 4959
imp 4944 4960
all 4961
all 4962
spec 2717 457 2994
spec 4963 240 4964
spec 4914 17 4965
spec 4872 112 4966
mp 4646 4967 2994
mp 4817 4968 2994
subst 4772 4773 4552 4782 4969
refl 112
law 4971
subst 4771 112 4552 4970 4972
mp 4766 4770 4973
mp 4522 4765 4974
mp 3369 4516 4975
mp 2440 2994 4976
intro 4977
gen 4978
mp 3343 3363 4979
intro 4980
dne 4981
mp 132 2994 4982
intro 4983
gen 4984
mp 3248 3332 4985
intro 4986
dne 4987
mp 117 2994 4988
intro 4989
gen 4990
mp 3103 3138 4991
intro 4992
dne 4993
intro 4994
intro 4995
gen 4996
gen 4997
intro 4998
gen 4999
mp 2930 3071 5000
gen 5001
intro 5002
* 127 457
s 5004
+ 5005 1
= 5006 2685
imp 5007 89
all 5008
imp 5009 89
+ 2690 5004
= 17 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5010 5016
imp 5017 89
imp 5018 89
imp 2683 5019
imp 5020 89
imp 5021 89
imp 372 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
= 169 1222
imp 5031 89
all 5032
imp 5033 89
imp 5034 3087
all 5035
all 5036
s 458
* 5038 5
s 5039
= 239 5040
imp 5041 89
all 5042
imp 5043 89
* 1 5040
+ 5045 127
= 17 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5044 5051
imp 5052 89
imp 5053 89
imp 5037 5054
imp 5055 89
imp 5056 89
imp 372 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
= 400 5040
imp 5066 89
all 5067
imp 5068 89
+ 5045 112
= 17 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5069 5075
imp 5076 89
imp 5077 89
imp 5037 5078
imp 5079 89
imp 5080 89
imp 372 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 104
imp 5065 5090
imp 2823 3119
all 5092
all 5093
imp 5094 2843
imp 5095 89
imp 5096 89
imp 372 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
= 400 2829
imp 5106 89
all 5107
imp 5108 89
+ 2834 112
= 17 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5109 5115
imp 5116 89
imp 5117 89
imp 5094 5118
imp 5119 89
imp 5120 89
imp 372 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 104
imp 5105 5130
all 5131
imp 498 4632
all 5133
all 5134
imp 5135 552
imp 5136 89
imp 5137 89
imp 372 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5135 517
imp 5147 89
imp 5148 89
imp 372 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 104
imp 5146 5158
all 5159
all 5160
spec 2675 112 2994
spec 5161 168 5162
spec 5132 1 5163
spec 5091 2711 5164
mp 2710 5165 2994
s 4869
+ 5167 1
= 5168 5040
imp 5169 89
all 5170
imp 5171 89
+ 5045 4869
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5172 5178
imp 5179 89
imp 5180 89
imp 5037 5181
imp 5182 89
imp 5183 89
imp 372 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 3101 5192
imp 462 3119
all 5194
all 5195
* 112 902
s 5197
+ 5198 1
= 5199 468
imp 5200 89
all 5201
imp 5202 89
+ 473 5197
= 17 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5203 5209
imp 5210 89
imp 5211 89
imp 5196 5212
imp 5213 89
imp 5214 89
imp 372 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 3133 5223
all 5224
spec 1883 112 2994
spec 5225 17 5226
spec 5193 5 5227
mp 2670 5228 2994
mp 5030 5166 5229
intro 5230
intro 5231
gen 5232
gen 5233
gen 5234
gen 5235
mp 2718 5003 5236
intro 5237
= 239 2685
imp 5239 89
all 5240
imp 5241 89
+ 2690 127
= 17 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5242 5248
imp 5249 89
imp 5250 89
imp 2683 5251
imp 5252 89
imp 5253 89
imp 372 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 2710 104
imp 5262 5263
all 5264
all 5265
imp 2674 5266
all 5267
imp 2975 1665
imp 5269 89
imp 5270 89
imp 372 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 2986 104
imp 5279 5280
all 5281
all 5282
ind 2674
spec 3012 5 3013
mp 5279 5285 2994
subst 2992 51 1 3018 5286
intro 5287
intro 5288
gen 5289
gen 5290
mp 5283 5284 5291
* 1 127
= 17 5293
imp 5294 89
imp 3101 5295
imp 5296 89
imp 5297 89
all 5298
imp 1622 3119
all 5300
all 5301
= 400 1627
imp 5303 89
all 5304
imp 5305 89
+ 1632 112
= 17 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5306 5312
imp 5313 89
imp 5314 89
imp 5302 5315
imp 5316 89
imp 5317 89
imp 372 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
* 1 240
= 5 5327
imp 5328 89
imp 5326 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5089 5334
imp 5196 482
imp 5336 89
imp 5337 89
imp 372 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
* 1 457
= 5 5347
imp 5348 89
imp 5157 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5346 5354
all 5355
spec 2658 112 2994
spec 5356 17 5357
spec 5335 5 5358
mp 5262 5359 2994
= 17 5327
imp 5361 89
imp 5326 5362
imp 5363 89
imp 5364 89
all 5365
= 400 1224
imp 5367 89
all 5368
imp 5369 89
+ 1229 112
= 17 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5370 5376
imp 5377 89
imp 5378 89
imp 4635 5379
imp 5380 89
imp 5381 89
imp 372 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 5349
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5129 5395
imp 462 4632
all 5397
all 5398
imp 5399 482
imp 5400 89
imp 5401 89
imp 372 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 498 4673
all 5411
all 5412
imp 5413 517
imp 5414 89
imp 5415 89
imp 372 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
= 5 4776
imp 5425 89
imp 5424 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5410 5431
all 5432
spec 2658 127 2994
spec 5433 112 5434
spec 5396 5 5435
mp 5065 5436 2994
= 112 17
= 4773 1
= 1 112
mp 5361 2994 2994
intro 5441
intro 5442
mp 5363 2994 5443
intro 5444
dne 5445
refl 17
law 5447
subst 5440 17 5327 5446 5448
= 4773 5347
imp 5302 1930
imp 5451 89
imp 5452 89
imp 372 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5390 2992
imp 4646 5462
imp 4676 1361
imp 5464 89
imp 5465 89
imp 372 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 4700 104
imp 5474 5475
all 5476
spec 5477 5 2994
spec 5463 1 5478
= 112 1790
imp 5480 89
imp 5461 5481
mp 5461 2994 2994
intro 5483
intro 5484
mp 5482 2994 5485
intro 5486
dne 5487
mp 5461 5479 5488
mp 5326 2994 2994
intro 5490
intro 5491
mp 5363 2994 5492
intro 5493
dne 5494
mp 5326 5489 5495
refl 1790
law 5497
subst 5450 5 1 5496 5498
subst 5439 5327 17 5449 5499
mp 5480 2994 2994
intro 5501
intro 5502
mp 5482 2994 5503
intro 5504
dne 5505
subst 4772 1790 17 5500 5506
mp 5438 2994 5507
intro 5508
gen 5509
mp 5366 5437 5510
intro 5511
dne 5512
mp 37 2994 5513
intro 5514
gen 5515
mp 5299 5360 5516
intro 5517
dne 5518
intro 5519
intro 5520
gen 5521
gen 5522
intro 5523
gen 5524
mp 5268 5292 5525
gen 5526
mp 2676 5238 5527
intro 5528
imp 5299 89
= 112 5327
imp 5531 89
imp 5326 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
* 241 17
s 5538
= 7 5539
imp 5540 89
all 5541
imp 5542 89
* 1 5539
+ 5544 5
= 112 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
imp 5543 5550
imp 5551 89
imp 5552 89
all 5553
= 240 300
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 298 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
all 5564
spec 455 5 2994
spec 5565 1 5566
spec 453 112 5567
= 127 5347
imp 5569 89
imp 5390 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
spec 5573 1 2994
= 127 365
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 363 5581
imp 5582 89
= 457 300
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 298 5588
imp 5589 89
= 457 3079
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 3078 5595
imp 5596 89
imp 5590 5597
imp 1116 5598
all 5599
all 5600
= 169 1121
imp 5602 89
all 5603
imp 5604 89
+ 1126 17
= 127 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5605 5611
imp 5612 89
imp 5613 89
imp 5601 5614
imp 5615 89
imp 5616 89
imp 5583 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
spec 5324 17 2994
* 51 17
s 5624
= 357 5625
imp 5626 89
all 5627
imp 5628 89
* 1 5625
+ 5630 51
= 112 5631
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 5629 5636
imp 5637 89
* 380 127
s 5639
= 2620 5640
imp 5641 89
all 5642
imp 5643 89
* 1 5640
+ 5645 2618
= 240 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5644 5651
imp 5652 89
imp 959 5653
imp 498 5654
all 5655
all 5656
imp 5657 5553
imp 5658 89
imp 5659 89
imp 5638 5660
imp 5661 89
spec 5620 5 2994
mp 5638 2994 2994
= 400 1222
imp 5665 89
all 5666
imp 5667 89
= 7 688
imp 5669 89
all 5670
imp 5671 89
* 1 688
+ 5673 5
= 457 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5672 5679
imp 5680 89
s 261
* 5682 240
s 5683
= 3074 5684
imp 5685 89
all 5686
imp 5687 89
* 1 5684
+ 5689 3072
= 457 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
imp 5681 5697
imp 5668 5698
* 380 457
s 5700
= 3106 5701
imp 5702 89
all 5703
imp 5704 89
* 1 5701
+ 5706 3104
= 494 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 5705 5712
imp 5713 89
imp 815 5714
imp 2823 5715
all 5716
spec 5717 5 2994
spec 5699 1 5718
= 3145 1022
imp 5720 89
all 5721
imp 5722 89
= 400 902
imp 5724 89
all 5725
imp 5726 89
= 3350 5
imp 5728 89
all 5729
imp 5730 89
= 400 5
imp 5732 89
all 5733
imp 5734 89
imp 5731 5735
imp 5727 5736
= 239 17
imp 5738 89
all 5739
imp 5740 89
= 239 5
imp 5742 89
all 5743
imp 5744 89
imp 108 5745
imp 5741 5746
all 5747
spec 125 6 2994
spec 5748 457 5749
spec 5737 458 5750
mp 498 5751 2994
spec 102 457 2994
mp 5723 5752 5753
mp 2680 5719 5754
mp 959 5755 2994
intro 5756
intro 5757
gen 5758
gen 5759
mp 5657 2994 5760
mp 5552 5761 2994
intro 5762
mp 5659 5664 5763
intro 5764
mp 5662 5663 5765
intro 5766
mp 5622 5623 5767
intro 5768
mp 5326 2994 5769
* 2072 17
s 5771
= 1759 5772
imp 5773 89
all 5774
imp 5775 89
* 1 5772
+ 5777 1757
= 112 5778
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 5776 5783
imp 5784 89
= 239 5772
imp 5786 89
all 5787
imp 5788 89
+ 5777 127
= 112 5790
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 5789 5795
imp 5796 89
* 5038 112
s 5798
= 1046 5799
imp 5800 89
all 5801
imp 5802 89
* 1 5799
+ 5804 240
= 127 5805
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 5803 5810
imp 5811 89
= 7 5799
imp 5813 89
all 5814
imp 5815 89
+ 5804 5
= 127 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5816 5822
imp 5823 89
imp 5824 4772
imp 5812 5825
* 2827 127
s 5827
= 169 5828
imp 5829 89
all 5830
imp 5831 89
* 1 5828
+ 5833 17
= 240 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5832 5839
imp 5840 89
= 7 5828
imp 5842 89
all 5843
imp 5844 89
+ 5833 5
= 240 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5845 5851
imp 5852 89
imp 5853 104
imp 5841 5854
all 5855
= 169 688
imp 5857 89
all 5858
imp 5859 89
+ 5673 17
= 457 5861
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
imp 5860 5866
imp 5867 89
imp 5681 104
imp 5868 5869
all 5870
all 5871
= 494 329
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 327 5877
imp 5878 89
= 494 341
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 340 5884
imp 5885 89
imp 5886 104
imp 5879 5887
all 5888
all 5889
all 5890
spec 354 17 2994
spec 5891 5 5892
spec 5872 238 5893
spec 5856 112 5894
spec 5826 5327 5895
mp 5797 5896 2994
= 1046 241
imp 5898 89
all 5899
imp 5900 89
= 2719 458
imp 5902 89
all 5903
imp 5904 89
* 458 112
s 5906
= 7 5907
imp 5908 89
all 5909
imp 5910 89
* 1 5907
+ 5912 5
= 127 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5911 5918
imp 5919 89
= 1823 5799
imp 5921 89
all 5922
imp 5923 89
+ 5804 1821
= 127 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5924 5930
imp 5931 89
imp 5920 5932
imp 5905 5933
imp 2680 5654
all 5935
spec 5936 127 2994
spec 5934 1 5937
spec 92 238 2994
mp 5901 5938 5939
mp 5552 5940 2994
mp 5785 5897 5941
mp 5531 5770 5942
intro 5943
mp 5534 5576 5944
intro 5945
mp 5575 2994 5946
intro 5947
gen 5948
mp 5554 5568 5949
intro 5950
dne 5951
intro 5952
mp 481 2994 2994
intro 5954
intro 5955
mp 2607 2994 5956
intro 5957
dne 5958
mp 481 5953 5959
intro 5960
mp 1853 2994 2994
intro 5962
intro 5963
mp 2607 2994 5964
intro 5965
dne 5966
mp 1853 5961 5967
intro 5968
mp 2608 2994 2994
intro 5970
intro 5971
mp 2610 2994 5972
intro 5973
dne 5974
mp 2608 5969 5975
intro 5976
mp 372 2994 2994
intro 5978
intro 5979
mp 2610 2994 5980
intro 5981
dne 5982
mp 372 5977 5983
intro 5984
mp 2611 5985 2994
mp 5537 2994 5986
intro 5987
gen 5988
mp 2613 2994 5989
intro 5990
dne 5991
mp 5530 2994 5992
intro 5993
gen 5994
mp 2616 2994 5995
intro 5996
dne 5997
intro 5998
gen 5999
gen 6000
gen 6001
mp 2659 5529 6002
intro 6003
imp 117 89
= 13 17
spec 625 5 2994
+ 5 17
= 6008 1
mp 2337 2994 2994
intro 6010
intro 6011
mp 2340 2994 6012
intro 6013
dne 6014
imp 848 89
imp 6016 672
spec 206 17 2994
spec 6017 5 6018
mp 6005 6019 2994
mp 683 6015 6020
spec 15 1 2994
spec 14 5 6022
subst 6009 8 17 6021 6023
mp 6006 6007 6024
intro 6025
mp 627 2994 6026
intro 6027
mp 2338 2994 2994
intro 6029
intro 6030
mp 2340 2994 6031
intro 6032
dne 6033
mp 117 6034 2994
subst 2997 1 0 6035 3017
spec 97 17 2994
subst 672 0 1 6036 6037
mp 627 2994 6038
intro 6039
mp 6005 6028 6040
intro 6041
dne 6042
intro 6043
gen 6044
gen 6045
gen 6046
mp 2606 6004 6047
intro 6048
imp 1625 5315
imp 6050 89
imp 6051 89
imp 372 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
spec 1017 112 2994
= 112 69
imp 1458 89
all 6065
= 3139 17
imp 6067 89
all 6068
imp 6069 89
imp 6070 191
= 1177 1179
imp 3187 1275
imp 6073 89
imp 6074 89
imp 6072 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 3347 6089
imp 6090 89
imp 6071 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
spec 2319 240 2994
spec 6096 127 6097
= 127 657
+ 494 51
= 3139 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 191
+ 6100 1
= 6106 902
imp 6107 89
all 6108
imp 6109 89
+ 2455 112
= 6111 1179
imp 4087 1272
imp 6113 89
imp 6114 89
imp 3187 6115
imp 6116 89
imp 6117 89
imp 6112 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6110 6132
imp 6133 89
imp 6105 6134
imp 6135 89
imp 6136 89
all 6137
= 3249 17
imp 6139 89
all 6140
imp 6141 89
imp 6142 191
= 1177 1084
imp 3295 1275
imp 6145 89
imp 6146 89
imp 6144 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 4596 6161
imp 6162 89
imp 6143 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
spec 2319 457 2994
spec 6168 4483 6169
* 127 112
= 240 6171
= 457 1
* 458 17
* 6174 1
* 1022 112
* 6176 5
= 6177 1
* 1 458
* 17 6179
* 5 1022
* 112 6181
= 6182 1
* 5 127
* 17 6184
* 240 127
= 1 6186
* 240 1
* 17 240
* 112 6189
= 6188 6190
imp 3143 1306
imp 3211 1378
imp 6193 89
imp 6194 89
imp 3187 6195
imp 6196 89
imp 6197 89
imp 3151 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 3149 6212
imp 6213 89
imp 6192 6214
imp 6215 89
imp 3841 89
imp 3829 6217
imp 6218 89
imp 6219 89
imp 2778 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 4037 3588
imp 6229 89
imp 6230 89
imp 1112 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
= 2719 1323
imp 6240 89
all 6241
imp 6242 89
+ 1328 457
= 17 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6243 6249
imp 6250 89
imp 6251 89
imp 1320 6252
imp 6253 89
imp 6254 89
imp 372 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
= 127 601
imp 3467 6264
imp 6263 6265
imp 6239 6266
imp 4278 3747
imp 6268 89
imp 6269 89
imp 3211 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 3829 3841
imp 2778 6279
imp 6278 6280
all 6281
= 4295 1084
imp 6283 89
all 6284
imp 6285 89
imp 6286 191
+ 1084 1
= 6288 1047
imp 6289 89
all 6290
imp 6291 89
+ 1038 112
= 6293 3152
= 239 4111
imp 6295 89
all 6296
imp 6297 89
+ 4116 127
= 17 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6298 6304
imp 6305 89
imp 6306 89
imp 4108 6307
imp 6308 89
imp 6309 89
imp 372 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 1272
imp 6319 89
imp 6320 89
imp 4341 6321
imp 6322 89
imp 6323 89
imp 6294 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6292 6338
imp 6339 89
imp 6287 6340
imp 6341 89
imp 6342 1460
imp 6343 89
imp 6344 89
imp 3443 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 4037 1590
imp 1112 6354
imp 6353 6355
all 6356
all 6357
+ 3160 1
= 6359 457
imp 6360 89
all 6361
imp 6362 89
imp 6363 191
= 1030 1076
imp 6365 89
all 6366
imp 6367 89
= 1035 3260
v n22
= 169 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 396
all 6375
all 6376
s 4101
* 6378 5
s 6379
= 1046 6380
imp 6381 89
all 6382
imp 6383 89
* 1 6380
+ 6385 240
= 17 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6384 6391
imp 6392 89
imp 6393 89
imp 6377 6394
imp 6395 89
imp 6396 89
imp 372 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 1437
imp 6406 89
imp 6407 89
imp 6369 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6368 6422
imp 6423 89
imp 6364 6424
imp 6425 89
imp 6426 1460
imp 6427 89
imp 6428 89
imp 1249 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
= 4088 127
imp 6438 89
all 6439
imp 6440 89
imp 6441 191
= 128 1084
imp 6443 89
all 6444
imp 6445 89
= 1505 1038
imp 4136 1568
imp 6448 89
imp 6449 89
imp 6447 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6446 6464
imp 6465 89
imp 6442 6466
imp 6467 89
imp 6468 1590
imp 1495 6469
imp 6437 6470
all 6471
all 6472
all 6473
spec 1597 494 2994
spec 6474 457 6475
spec 6358 112 6476
spec 6282 17 6477
spec 6267 5 6478
mp 6228 6479 2994
mp 1214 6480 2994
mp 6216 6481 2994
subst 4771 112 69 6482 4972
* 240 657
= 6484 1
* 17 127
* 5 6486
= 1 6190
= 6190 1
* 3364 127
* 3374 1
* 17 601
= 6491 6492
* 148 1
* 112 59
= 6494 6495
all 6496
spec 86 5 2994
spec 6497 17 6498
spec 6493 127 6499
* 69 127
* 657 240
= 6502 5327
= 601 2648
spec 66 17 2994
spec 6504 5 6505
refl 6501
law 6507
subst 6503 69 3364 6506 6508
= 1 6502
* 657 1
* 112 70
= 6511 6512
* 127 5
* 6514 1
* 127 59
= 6515 6516
all 6517
spec 86 17 2994
spec 6518 5 6519
spec 6513 127 6520
subst 6510 6501 6185 6521 6508
subst 6489 6501 6490 6509 6522
subst 6489 6490 6487 6500 6523
refl 6185
law 6525
subst 6488 6185 6487 6524 6526
* 127 3364
* 240 3374
= 6529 1
* 5 146
* 240 112
* 17 6532
= 6533 70
= 6188 5327
spec 66 127 2994
spec 6535 17 6536
refl 6531
law 6538
subst 6534 146 6486 6537 6539
* 6184 17
* 6189 1
* 17 6188
= 6542 6543
spec 6497 127 6498
spec 6544 17 6545
* 6514 17
* 240 17
* 6548 112
= 6549 2648
spec 6535 5 6536
refl 6547
law 6552
subst 6550 6514 6184 6551 6553
= 1 6549
* 6548 1
* 240 70
= 6556 6557
* 457 5
* 6559 1
* 457 59
= 6560 6561
all 6562
spec 86 127 2994
spec 6563 5 6564
spec 6558 17 6565
subst 6555 6547 6528 6566 6553
subst 6530 6547 6541 6554 6567
subst 6530 6541 6531 6546 6568
subst 6530 6531 6487 6540 6569
= 6484 6188
* 127 69
refl 6572
law 6573
subst 6571 69 3364 6506 6574
subst 6485 6528 6487 6570 6575
subst 6485 6487 6185 6527 6576
subst 6191 69 112 6483 6577
refl 6171
law 6579
subst 6187 6171 6185 6578 6580
= 6182 601
+ 457 127
= 6583 494
imp 3149 6584
imp 3765 1028
imp 6586 89
imp 6585 6587
imp 6588 89
= 3139 1022
imp 6590 89
all 6591
imp 6592 89
imp 6593 191
= 1023 902
imp 6595 89
all 6596
imp 6597 89
+ 1321 112
= 6599 1179
= 169 3268
imp 6601 89
all 6602
imp 6603 89
imp 6604 396
all 6605
all 6606
s 1048
* 6608 5
s 6609
= 239 6610
imp 6611 89
all 6612
imp 6613 89
* 1 6610
+ 6615 127
= 17 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6614 6621
imp 6622 89
imp 6623 89
imp 6607 6624
imp 6625 89
imp 6626 89
imp 372 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 1272
imp 6636 89
imp 6637 89
imp 3187 6638
imp 6639 89
imp 6640 89
imp 6600 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6598 6655
imp 6656 89
imp 6594 6657
imp 6658 89
imp 3412 2378
imp 3443 2385
imp 6661 89
imp 6662 89
imp 3295 6663
imp 6664 89
imp 6665 89
imp 3419 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 3417 6680
imp 6681 89
imp 6660 6682
imp 6683 89
= 3249 1222
imp 6685 89
all 6686
imp 6687 89
imp 6688 1306
= 3139 935
imp 6690 89
all 6691
imp 6692 89
+ 1514 112
= 6694 1084
= 169 3657
imp 6696 89
all 6697
imp 6698 89
imp 6699 396
all 6700
all 6701
s 3160
* 6703 5
s 6704
= 239 6705
imp 6706 89
all 6707
imp 6708 89
* 1 6705
+ 6710 127
= 17 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6709 6716
imp 6717 89
imp 6718 89
imp 6702 6719
imp 6720 89
imp 6721 89
imp 372 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 1378
imp 6731 89
imp 6732 89
imp 3295 6733
imp 6734 89
imp 6735 89
imp 6695 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6693 6750
imp 6751 89
imp 6689 6752
imp 6753 89
imp 3417 3146
imp 3973 191
imp 6756 89
imp 6755 6757
imp 6758 89
= 6181 70
imp 6759 6760
imp 6754 6761
imp 6684 6762
= 112 0
imp 3773 6764
* 59 494
= 6766 17
imp 6767 89
imp 1146 6768
imp 6769 89
imp 6770 89
imp 3805 6771
imp 6772 89
imp 6773 89
imp 3684 6774
imp 6775 89
imp 6776 89
imp 3781 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 3779 6791
imp 6792 89
imp 6765 6793
imp 6794 89
= 3636 1187
imp 6796 89
all 6797
imp 6798 89
imp 6799 1306
= 3249 1036
imp 6801 89
all 6802
imp 6803 89
+ 1085 112
= 6805 1047
= 169 3866
imp 6807 89
all 6808
imp 6809 89
imp 6810 396
all 6811
all 6812
s 3268
* 6814 5
s 6815
= 239 6816
imp 6817 89
all 6818
imp 6819 89
* 1 6816
+ 6821 127
= 17 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6820 6827
imp 6828 89
imp 6829 89
imp 6813 6830
imp 6831 89
imp 6832 89
imp 372 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 1378
imp 6842 89
imp 6843 89
imp 3684 6844
imp 6845 89
imp 6846 89
imp 6806 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6804 6861
imp 6862 89
imp 6800 6863
imp 6864 89
imp 3779 3414
imp 4214 191
imp 6867 89
imp 6866 6868
imp 6869 89
* 5 1222
= 6871 601
imp 6870 6872
imp 6865 6873
imp 6795 6874
all 6875
imp 3981 2378
imp 4013 2385
imp 6878 89
imp 6879 89
imp 3893 6880
imp 6881 89
imp 6882 89
imp 3989 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 3987 6897
imp 6898 89
imp 6877 6899
imp 6900 89
= 3845 1321
imp 6902 89
all 6903
imp 6904 89
imp 6905 1306
= 3636 1179
imp 6907 89
all 6908
imp 6909 89
+ 1048 112
= 6911 1076
= 169 4109
imp 6913 89
all 6914
imp 6915 89
imp 6916 396
all 6917
all 6918
s 3657
* 6920 5
s 6921
= 239 6922
imp 6923 89
all 6924
imp 6925 89
* 1 6922
+ 6927 127
= 17 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6926 6933
imp 6934 89
imp 6935 89
imp 6919 6936
imp 6937 89
imp 6938 89
imp 372 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 1378
imp 6948 89
imp 6949 89
imp 3893 6950
imp 6951 89
imp 6952 89
imp 6912 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6910 6967
imp 6968 89
imp 6906 6969
imp 6970 89
imp 3987 3776
= 4224 1036
imp 6973 89
all 6974
imp 6975 89
imp 6976 191
imp 6977 89
imp 6972 6978
imp 6979 89
* 5 1187
= 6981 70
imp 6980 6982
imp 6971 6983
imp 6901 6984
all 6985
all 6986
imp 6441 2378
imp 4136 2388
imp 6989 89
imp 6990 89
imp 6447 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 6446 7005
imp 7006 89
imp 6988 7007
imp 7008 89
= 4088 238
imp 7010 89
all 7011
imp 7012 89
imp 7013 1306
= 239 1084
imp 7015 89
all 7016
imp 7017 89
= 2011 1038
imp 4136 2413
imp 7020 89
imp 7021 89
imp 7019 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7018 7036
imp 7037 89
imp 7014 7038
imp 7039 89
= 113 1179
imp 6446 7041
= 6288 127
imp 7043 89
all 7044
imp 7045 89
imp 7046 191
imp 7047 89
imp 7042 7048
imp 7049 89
imp 7050 2446
imp 7040 7051
imp 7009 7052
all 7053
all 7054
all 7055
spec 2453 494 2994
spec 7056 457 7057
spec 6987 5 7058
spec 6876 1 7059
spec 6763 127 7060
mp 6216 7061 2994
= 3249 5
imp 7063 89
all 7064
imp 7065 89
imp 7066 1306
= 1892 1084
imp 1941 1378
imp 7069 89
imp 7070 89
imp 3295 7071
imp 7072 89
imp 7073 89
imp 7068 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 4609 7088
imp 7089 89
imp 7067 7090
imp 7091 89
= 6100 1
+ 51 457
= 1 1022
= 1022 1
+ 1 494
= 3145 7097
spec 15 457 2994
spec 7098 51 7099
= 1 6100
+ 494 0
s 7102
= 7103 193
add0 457
law 7105
refl 4498
law 7107
subst 7104 4497 457 7106 7108
addS 457 0
law 7110
subst 7093 4498 458 7109 7111
refl 2492
law 7113
subst 7101 2492 458 7112 7114
subst 7096 2492 7094 7100 7115
refl 458
law 7117
subst 7095 458 7094 7116 7118
subst 7093 7094 458 7119 7100
subst 7092 2492 458 7120 2994
mp 6659 7062 7121
mp 6589 7122 2994
refl 6180
law 7124
subst 6582 6179 6184 7123 7125
subst 6183 6185 6171 6581 7126
* 1 17
* 1 4773
+ 7128 7129
= 1 6182
+ 1 5347
* 17 7132
+ 5 1821
* 112 7134
= 7135 1
* 17 5347
+ 70 7137
* 112 1821
+ 148 7139
= 7140 1
+ 7128 7137
+ 2711 7139
+ 2711 1
= 7143 7144
= 7139 1
* 7128 457
* 2711 1
* 5 601
= 7148 7149
spec 86 1 2994
spec 85 17 7151
spec 7150 457 7152
* 70 457
* 148 494
= 7155 4776
spec 6504 1 6505
refl 7154
law 7158
subst 7156 70 7128 7157 7159
= 1 7155
spec 6518 1 6519
spec 6496 457 7162
subst 7161 7154 7137 7163 7159
subst 7146 7154 7147 7160 7164
subst 7146 7147 7129 7153 7165
refl 7142
law 7167
subst 7145 7137 7129 7166 7168
+ 1 7139
= 7140 7170
refl 7138
law 7172
subst 7171 70 7128 7157 7173
subst 7141 7142 7130 7169 7174
* 112 8
+ 148 601
= 7176 7177
* 127 8
* 127 1
+ 6514 7180
= 7179 7181
all 7182
spec 74 17 2994
spec 7183 1 7184
spec 7178 5347 7185
subst 7136 7138 7130 7175 7186
= 6181 1
* 1 7094
+ 51 494
* 5 7190
= 7191 1
+ 52 5347
* 5 51
+ 7194 1821
+ 1 1821
= 7195 7196
spec 53 1 2994
refl 7193
law 7199
subst 7197 52 1 7198 7200
* 5 428
+ 7194 59
= 7202 7203
spec 74 1 2994
spec 73 51 7205
spec 7204 457 7206
subst 7192 7193 7132 7201 7207
= 6181 59
refl 6179
law 7210
subst 7209 458 7094 7116 7211
subst 7188 7189 7132 7208 7212
subst 6582 6179 7132 7213 7125
subst 6183 7133 7130 7187 7214
subst 7131 6180 7130 7215 7125
+ 17 4773
* 7217 1
+ 112 4869
* 7219 5
= 7220 1
* 4773 1
+ 70 7222
* 4869 5
+ 148 7224
= 7225 1
+ 7128 7222
+ 2711 7224
= 7228 7144
= 7224 1
* 457 1
* 17 7231
* 494 5
* 112 7233
= 7234 601
spec 4777 1 4778
refl 7232
law 7237
subst 7235 7231 5347 7236 7238
* 4869 1
* 112 4775
= 7240 7241
spec 6518 457 6519
spec 7242 1 7243
subst 7230 7232 7137 7239 7244
subst 7230 7137 7129 7166 7245
refl 7227
law 7247
subst 7229 7222 7129 7246 7248
+ 1 7224
= 7225 7250
refl 7223
law 7252
subst 7251 70 7128 7157 7253
subst 7226 7227 7130 7249 7254
* 7219 1
+ 601 7240
= 7256 7257
+ 127 5
* 7259 1
+ 7180 59
= 7260 7261
all 7262
spec 80 17 2994
spec 7263 4773 7264
spec 7258 1 7265
subst 7221 7223 7130 7255 7266
= 6177 64
= 6176 1
* 7094 17
* 7190 112
= 7271 1
+ 5624 4552
* 51 112
+ 7274 4517
= 7275 1
+ 17 4552
+ 112 4517
= 7278 113
refl 7277
law 7280
subst 7279 4552 4773 4779 7281
+ 1 4517
= 7275 7283
spec 56 17 2994
refl 7273
law 7286
subst 7284 5624 17 7285 7287
subst 7276 7277 7217 7282 7288
* 7190 1
+ 55 4775
= 7290 7291
+ 51 5
* 7293 1
+ 55 59
= 7294 7295
all 7296
spec 80 51 2994
spec 7297 457 7298
spec 7292 17 7299
subst 7272 7273 7217 7289 7300
= 6176 2648
refl 6174
law 7303
subst 7302 458 7094 7116 7304
subst 7269 7270 7217 7301 7305
refl 6175
law 7307
subst 7268 6174 7217 7306 7308
subst 6178 7218 7130 7267 7309
subst 6178 7130 6180 7216 7310
subst 6178 6180 6171 7127 7311
= 169 3524
imp 7313 89
all 7314
imp 7315 89
imp 7316 396
all 7317
all 7318
* 1187 240
s 7320
+ 7321 1
s 2503
* 7323 5
s 7324
= 7322 7325
imp 7326 89
all 7327
imp 7328 89
* 1 7325
+ 7330 7320
= 17 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7329 7336
imp 7337 89
imp 7338 89
imp 7319 7339
imp 7340 89
imp 7341 89
imp 372 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
* 1321 457
s 7351
+ 7352 1
= 7353 3488
imp 7354 89
all 7355
imp 7356 89
+ 3493 7351
= 17 7358
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 7357 7363
imp 7364 89
imp 7365 89
imp 3485 7366
imp 7367 89
imp 7368 89
imp 372 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
* 6176 1
= 457 7378
imp 3586 7379
imp 7377 7380
imp 3966 7381
= 935 59
imp 7383 89
imp 4196 7384
imp 7385 89
imp 7386 89
imp 4087 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 3745 3746
imp 3635 7396
imp 7395 7397
all 7398
= 4295 2514
imp 7400 89
all 7401
imp 7402 89
imp 7403 191
+ 2514 1
= 7405 1047
imp 7406 89
all 7407
imp 7408 89
+ 3693 112
= 7410 3152
+ 4101 51
= 169 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 396
all 7417
all 7418
s 3894
* 7420 5
s 7421
= 239 7422
imp 7423 89
all 7424
imp 7425 89
* 1 7422
+ 7427 127
= 17 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7426 7433
imp 7434 89
imp 7435 89
imp 7419 7436
imp 7437 89
imp 7438 89
imp 372 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 7447 1272
imp 7448 89
imp 7449 89
imp 4341 7450
imp 7451 89
imp 7452 89
imp 7411 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7409 7467
imp 7468 89
imp 7404 7469
imp 7470 89
imp 7471 1460
imp 7472 89
imp 7473 89
imp 3562 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 3953 1590
imp 2542 7483
imp 7482 7484
all 7485
all 7486
spec 6474 2492 6475
spec 7487 240 7488
spec 7399 6174 7489
spec 7382 1 7490
mp 3758 7491 2994
imp 800 396
all 7493
all 7494
s 2369
= 7353 7496
imp 7497 89
all 7498
imp 7499 89
* 1 7496
+ 7501 7351
= 17 7502
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 7500 7507
imp 7508 89
imp 7509 89
imp 7495 7510
imp 7511 89
imp 7512 89
imp 372 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
subst 7101 2492 7094 7100 7114
subst 7096 7094 2492 7522 7116
imp 1320 4745
imp 7524 89
imp 7525 89
imp 372 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
* 1321 112
s 7535
+ 7536 1
= 7537 2022
imp 7538 89
all 7539
imp 7540 89
+ 2027 7535
= 17 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
imp 7549 89
imp 2019 7550
imp 7551 89
imp 7552 89
imp 372 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7534 7561
spec 1013 457 2994
spec 7562 17 7563
mp 1214 7564 2994
subst 7521 458 2492 7523 7565
mp 7350 7492 7566
mp 6136 7567 2994
subst 6173 6175 6171 7312 7568
mp 6172 2994 7569
intro 7570
gen 7571
mp 6138 6170 7572
intro 7573
dne 7574
mp 6099 2994 7575
intro 7576
gen 7577
mp 6066 6098 7578
intro 7579
dne 7580
mp 6064 2994 7581
intro 7582
gen 7583
mp 6062 6063 7584
intro 7585
dne 7586
intro 7587
intro 7588
intro 7589
gen 7590
gen 7591
gen 7592
gen 7593
gen 7594
mp 2602 6049 7595
intro 7596
imp 1499 89
* 17 261
+ 2445 7599
+ 70 7599
= 7600 7601
* 17 238
+ 7603 1
+ 148 1
= 7604 7605
= 7603 148
imp 7606 7607
* 112 241
+ 7609 1
= 7610 8
= 7609 5
imp 7611 7612
all 7613
spec 40 2445 2994
spec 7614 70 7615
spec 7608 7599 7616
* 112 238
+ 7603 7618
= 7619 1
* 18 261
+ 112 17
* 7622 238
= 7623 1
* 238 17
* 193 112
+ 148 7618
= 7626 7627
= 1 240
= 1 7259
mp 2435 2994 2994
intro 7631
intro 7632
mp 2443 2994 7633
intro 7634
dne 7635
= 2719 5
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
= 8 457
imp 7642 89
all 7643
imp 7644 89
imp 7641 7645
spec 571 127 2994
spec 7646 112 7647
mp 7598 7648 2994
mp 1504 7636 7649
refl 113
law 7651
subst 7630 113 127 7650 7652
refl 127
law 7654
subst 7629 127 113 7653 7655
s 7259
* 7657 112
= 7658 1
+ 17 3374
+ 7128 7660
= 1 7627
= 7627 1
+ 7128 7599
+ 2711 7618
= 7665 7144
= 7618 1
+ 51 112
* 17 7668
+ 51 127
* 112 7670
= 7671 1
* 17 51
+ 7673 3374
* 112 51
+ 7675 4539
+ 1 4539
= 7676 7677
spec 53 17 2994
refl 7674
law 7680
subst 7678 7673 17 7679 7681
* 112 428
+ 7675 601
= 7683 7684
spec 7183 51 7184
spec 7685 112 7686
subst 7672 7674 7660 7682 7687
= 7618 601
= 238 1
+ 112 51
+ 1 127
= 128 7692
spec 15 112 2994
spec 7693 51 7694
+ 127 51
= 1 7696
= 7696 1
+ 112 0
s 7699
+ 127 0
s 7701
= 7702 193
add0 112
law 7704
refl 7700
law 7706
subst 7703 7699 112 7705 7707
addS 112 0
law 7709
subst 7698 7700 261 7708 7710
refl 7691
law 7712
subst 7697 7691 261 7711 7713
subst 7690 7691 7668 7695 7714
refl 7599
law 7716
subst 7689 261 7668 7715 7717
subst 7667 7669 7660 7688 7718
refl 7664
law 7720
subst 7666 7599 7660 7719 7721
+ 1 7618
= 7627 7723
refl 7601
law 7725
subst 7724 70 7128 7157 7726
subst 7663 7664 7661 7722 7727
subst 7662 7601 7661 7728 7726
+ 1 112
+ 51 7730
* 7731 17
+ 5 127
+ 51 7733
* 7734 112
= 7735 1
+ 7128 3374
+ 17 7737
+ 112 7144
+ 2711 113
= 7739 7740
+ 127 8
+ 5 128
= 7742 7743
all 7744
spec 34 17 2994
spec 7745 7128 7746
spec 7741 3374 7747
* 7730 17
+ 5624 7749
* 7733 112
+ 7274 7751
= 7752 1
+ 17 7749
+ 112 7751
= 7755 113
= 7751 1
+ 7128 657
+ 2711 6171
= 7759 7144
= 7180 5293
spec 66 112 2994
spec 7761 17 7762
refl 7758
law 7764
subst 7760 657 3374 7763 7765
* 7733 1
+ 59 7180
= 7767 7768
spec 80 1 2994
spec 79 112 7770
spec 7769 17 7771
subst 7757 7758 7737 7766 7772
refl 7754
law 7774
subst 7756 7749 7737 7773 7775
+ 1 7751
= 7752 7777
refl 7750
law 7779
subst 7778 5624 17 7285 7780
subst 7753 7754 7738 7776 7781
* 7734 1
+ 55 7767
= 7783 7784
spec 7297 7730 7298
spec 7785 17 7786
subst 7736 7750 7738 7782 7787
subst 7736 7738 7661 7748 7788
= 7658 2648
s 113
= 7657 1
+ 7730 51
+ 7733 51
= 7794 1
+ 1 7668
+ 5 428
+ 51 8
= 7797 7798
spec 34 1 2994
spec 33 51 7800
spec 7799 112 7801
+ 1 7691
+ 5 7696
= 7804 8
refl 7803
law 7806
subst 7805 7691 7668 7695 7807
+ 7733 1
= 7809 7743
spec 23 1 2994
spec 22 112 7811
spec 7810 51 7812
subst 7795 7803 7796 7808 7813
subst 7795 7796 7731 7802 7814
s 7730
= 1 7794
+ 7730 0
s 7818
+ 7733 0
s 7820
= 7821 193
add0 7730
law 7823
refl 7819
law 7825
subst 7822 7818 7730 7824 7826
addS 7730 0
law 7828
subst 7795 7819 7816 7827 7829
refl 7793
law 7831
subst 7817 7793 7816 7830 7832
= 7657 193
spec 7693 1 7694
refl 7791
law 7836
subst 7834 113 7730 7835 7837
subst 7792 7816 7793 7833 7838
subst 7792 7793 7731 7815 7839
* 7791 17
refl 7841
law 7842
subst 7790 7791 7731 7840 7843
subst 7659 7732 7661 7789 7844
subst 7659 7661 7601 7729 7845
subst 7628 113 127 7656 7846
* 241 112
= 1 7848
= 18 0
imp 2077 7850
+ 457 240
* 59 7852
= 7853 17
imp 7854 89
imp 1146 7855
imp 7856 89
imp 7857 89
imp 2047 7858
imp 7859 89
imp 7860 89
imp 2114 7861
imp 7862 89
imp 7863 89
imp 2079 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 245 7878
imp 7879 89
imp 7851 7880
imp 7881 89
imp 2723 6764
imp 2778 6771
imp 7884 89
imp 7885 89
imp 2754 7886
imp 7887 89
imp 7888 89
imp 2730 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 2728 7903
imp 7904 89
imp 7883 7905
imp 7906 89
+ 5038 1
= 7908 241
imp 7909 89
all 7910
imp 7911 89
imp 7912 191
= 1046 458
imp 7914 89
all 7915
imp 7916 89
= 2864 1187
= 169 3160
imp 7919 89
all 7920
imp 7921 89
imp 7922 396
all 7923
all 7924
s 1085
* 7926 5
s 7927
= 1046 7928
imp 7929 89
all 7930
imp 7931 89
* 1 7928
+ 7933 240
= 17 7934
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 7932 7939
imp 7940 89
imp 7941 89
imp 7925 7942
imp 7943 89
imp 7944 89
imp 372 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 2892
imp 7954 89
imp 7955 89
imp 7918 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7917 7970
imp 7971 89
imp 7913 7972
imp 7973 89
* 1 238
= 7848 7975
imp 7974 7976
imp 7907 7977
imp 1027 1306
imp 1112 1378
imp 7980 89
imp 7981 89
imp 1075 7982
imp 7983 89
imp 7984 89
imp 1037 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 1034 7999
imp 8000 89
imp 7979 8001
imp 8002 89
+ 2827 1
= 8004 458
imp 8005 89
all 8006
imp 8007 89
imp 8008 191
= 2719 1022
imp 8010 89
all 8011
imp 8012 89
+ 1187 112
= 8014 1321
= 1046 6610
imp 8016 89
all 8017
imp 8018 89
+ 6615 240
= 17 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8019 8025
imp 8026 89
imp 8027 89
imp 6607 8028
imp 8029 89
imp 8030 89
imp 372 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
= 239 7928
imp 8040 89
all 8041
imp 8042 89
+ 7933 127
= 17 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 8043 8049
imp 8050 89
imp 8051 89
imp 7925 8052
imp 8053 89
imp 8054 89
imp 372 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 1272
imp 8064 89
imp 8065 89
imp 8039 8066
imp 8067 89
imp 8068 89
imp 8015 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8013 8083
imp 8084 89
imp 8009 8085
imp 8086 89
* 1 241
= 1120 8088
imp 8087 8089
imp 8003 8090
all 8091
= 3139 112
imp 8093 89
all 8094
imp 8095 89
imp 8096 1306
= 113 902
imp 8098 89
all 8099
imp 8100 89
= 1312 1179
imp 3187 1381
imp 8103 89
imp 8104 89
imp 8102 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8101 8119
imp 8120 89
imp 8097 8121
imp 8122 89
+ 4790 1
= 8124 261
imp 8125 89
all 8126
imp 8127 89
imp 8128 191
= 2190 1514
= 1046 6705
imp 8131 89
all 8132
imp 8133 89
+ 6710 240
= 17 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8134 8140
imp 8141 89
imp 8142 89
imp 6702 8143
imp 8144 89
imp 8145 89
imp 372 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 8154 2229
imp 8155 89
imp 8156 89
imp 8130 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 5668 8171
imp 8172 89
imp 8129 8173
imp 8174 89
= 1626 2370
imp 8175 8176
imp 8123 8177
all 8178
all 8179
spec 2376 127 2994
spec 8180 112 8181
spec 8092 17 8182
spec 7978 18 8183
mp 2409 8184 2994
= 113 0
imp 7912 8186
+ 494 127
* 59 8188
= 8189 17
imp 8190 89
imp 1146 8191
imp 8192 89
imp 8193 89
imp 2889 8194
imp 8195 89
imp 8196 89
imp 7953 8197
imp 8198 89
imp 8199 89
imp 7918 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 7917 8214
imp 8215 89
imp 8187 8216
imp 8217 89
imp 2913 8218
imp 7907 8219
= 1023 458
imp 8221 89
all 8222
imp 8223 89
imp 8224 191
= 2719 494
imp 8226 89
all 8227
imp 8228 89
= 8014 1036
imp 1075 8066
imp 8231 89
imp 8232 89
imp 8230 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8229 8247
imp 8248 89
imp 8225 8249
imp 8250 89
imp 8008 216
imp 8063 2121
imp 8253 89
imp 8254 89
imp 8039 8255
imp 8256 89
imp 8257 89
imp 8015 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8013 8272
imp 8273 89
imp 8252 8274
imp 8275 89
imp 8251 8276
imp 8003 8277
all 8278
= 3139 261
imp 8280 89
all 8281
imp 8282 89
imp 8283 191
= 2190 1179
imp 3187 2229
imp 8286 89
imp 8287 89
imp 8285 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 5727 8302
imp 8303 89
imp 8284 8304
imp 8305 89
imp 8128 216
imp 8154 2288
imp 8308 89
imp 8309 89
imp 8130 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 5668 8324
imp 8325 89
imp 8307 8326
imp 8327 89
imp 8306 8328
imp 8123 8329
all 8330
all 8331
spec 2314 127 2994
spec 8332 112 8333
spec 8279 17 8334
spec 8220 5 8335
mp 2409 8336 2994
mp 2434 8337 2994
mp 7882 8185 8338
refl 7625
law 8340
subst 7849 7625 7621 8339 8341
subst 7624 7625 7601 7847 8342
+ 2711 7660
+ 5 8344
= 1 7623
* 6008 7668
+ 17 112
* 8348 7670
= 8349 1
+ 5 2711
+ 8351 7660
+ 17 6486
+ 8353 1
+ 6486 1
+ 17 8355
= 8354 8356
+ 112 8
= 159 8358
all 8359
spec 23 5 2994
spec 8360 2711 8361
spec 8357 7660 8362
* 5 7668
+ 8364 7669
* 17 7670
+ 8366 7671
= 8367 1
+ 8351 7669
+ 8353 7671
= 8370 8354
refl 8369
law 8372
subst 8371 7669 7660 7688 8373
+ 1 7671
= 8367 8375
= 8366 1
+ 7194 2711
+ 7673 6486
+ 1 6486
= 8379 8380
spec 53 5 2994
refl 8378
law 8383
subst 8381 7194 5 8382 8384
* 17 428
+ 7673 70
= 8386 8387
all 7178
spec 74 5 2994
spec 8389 51 8390
spec 8388 112 8391
subst 8377 8378 8351 8385 8392
refl 8365
law 8394
subst 8376 8364 8351 8393 8395
subst 8368 8369 8352 8374 8396
* 8348 1
+ 70 601
= 8398 8399
* 135 1
+ 601 59
= 8401 8402
all 8403
spec 80 5 2994
spec 8404 17 8405
spec 8400 7668 8406
subst 8350 8365 8352 8397 8407
subst 8350 8352 8345 8363 8408
* 6008 261
* 8348 238
= 8411 8398
refl 8410
law 8413
subst 8412 261 7668 7715 8414
= 7623 7975
= 113 7730
spec 15 17 2994
spec 8417 5 8418
refl 7621
law 8420
subst 8416 18 6008 8419 8421
subst 7624 8410 8347 8415 8422
subst 7624 8347 8345 8409 8423
subst 8346 7621 8345 8424 8421
+ 8351 7599
+ 8353 7618
= 8427 8354
refl 8426
law 8429
subst 8428 7599 7660 7719 8430
= 7619 7723
= 7603 1
= 7603 70
refl 2445
law 8435
subst 8434 261 7668 7715 8436
subst 8433 8364 8351 8393 8437
refl 7600
law 8439
subst 8432 2445 8351 8438 8440
subst 7620 8426 8352 8431 8441
subst 7620 8352 8345 8363 8442
subst 7620 8345 7621 8425 8443
subst 7620 7621 7601 8343 8444
mp 7602 7617 8445
mp 2446 2994 8446
intro 8447
= 7603 64
imp 2802 191
imp 2723 8450
= 1023 17
imp 8452 89
all 8453
imp 8454 89
imp 8455 191
= 25 494
imp 8457 89
all 8458
imp 8459 89
= 1177 1036
imp 1075 1275
imp 8462 89
imp 8463 89
imp 8461 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 8460 8478
imp 8479 89
imp 8456 8480
imp 8481 89
imp 8482 191
imp 8455 8483
all 8484
spec 1300 127 2994
spec 8485 112 8486
spec 8451 17 8487
mp 1499 8488 2994
mp 2409 8489 2994
subst 5440 17 0 8490 5448
* 0 5
= 7975 8492
= 1 17
imp 2913 191
imp 2858 8495
spec 8485 261 8486
spec 8496 5 8497
= 128 238
imp 8499 89
all 8500
imp 8501 89
= 2436 5
imp 8503 89
all 8504
imp 8505 89
imp 8506 7640
imp 2723 8507
= 1023 5
imp 8509 89
all 8510
imp 8511 89
imp 108 8512
imp 8455 8513
all 8514
spec 125 238 2994
spec 8515 112 8516
spec 8508 261 8517
mp 1499 8518 2994
spec 102 112 2994
mp 8502 8519 8520
mp 2005 8498 8521
mp 2434 8522 2994
refl 5
law 8524
subst 8494 5 0 8523 8525
* 0 238
= 8527 1
= 1 8492
spec 49 1 2994
refl 48
law 8531
subst 8529 48 0 8530 8532
* 0 7668
spec 49 7668 2994
= 8527 48
* 0 261
refl 8537
law 8538
subst 8536 261 7668 7715 8539
subst 8528 8534 0 8535 8540
subst 8528 0 48 8533 8541
subst 8493 0 5 8526 8542
subst 8449 0 17 8491 8543
mp 2446 2994 8544
intro 8545
mp 7598 8448 8546
intro 8547
dne 8548
intro 8549
intro 8550
intro 8551
gen 8552
gen 8553
gen 8554
gen 8555
gen 8556
mp 2454 7597 8557
intro 8558
imp 1305 89
= 1046 5
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
= 8 240
imp 8566 89
all 8567
imp 8568 89
imp 8565 8569
spec 571 112 2994
spec 8570 17 8571
mp 8560 8572 2994
= 7625 2445
imp 1221 5379
imp 8575 89
imp 8576 89
imp 372 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
spec 1017 127 2994
= 7848 7603
* 458 127
= 8590 7609
imp 1146 89
all 8592
spec 1017 17 2994
* 1022 240
* 127 458
= 8595 8596
= 69 193
imp 8598 89
all 8599
= 59 0
imp 8601 89
spec 198 59 2994
= 0 59
= 0 1
imp 8605 89
imp 592 8606
spec 189 0 2994
spec 8607 59 8608
= 428 148
imp 8610 89
all 8611
imp 8612 89
imp 592 8613
imp 782 8614
spec 599 5 2994
spec 8615 1 8616
imp 7534 592
spec 1020 457 2994
spec 8618 5 8619
mp 1372 8620 2994
mp 588 8617 8621
imp 6060 592
spec 1020 112 2994
spec 8623 1 8624
mp 1146 8625 2994
mp 592 8622 8626
mp 596 8609 8627
= 1 69
refl 59
law 8630
subst 8629 59 0 2994 8631
mp 8604 8628 8632
intro 8633
mp 8602 8603 8634
* 1222 457
* 240 1022
= 8636 8637
* 8636 193
* 8637 193
= 8639 8640
* 1187 494
* 8642 193
* 457 1222
* 8644 193
= 8643 8645
= 8642 8644
imp 8646 8647
* 1321 902
* 8649 193
= 8650 221
= 8649 5
imp 8651 8652
all 8653
spec 229 8636 2994
spec 8654 8637 8655
spec 8648 1 8656
* 8642 1
* 8644 1
= 8658 8659
* 8642 657
= 8661 1
* 69 457
* 1222 8663
* 8637 69
* 657 494
* 1187 8666
= 8667 1
* 1222 112
* 1187 127
= 8670 1
* 1022 17
* 8672 5
* 8673 240
* 8669 17
* 8675 457
= 8676 1
* 5 6189
* 240 494
* 17 8679
* 5 8680
+ 8678 8681
* 8644 657
= 1 8683
= 8683 1
+ 240 8679
* 8686 3364
* 457 902
+ 457 8688
* 8689 3374
= 8690 1
* 240 3364
* 8679 3364
+ 8692 8693
* 457 3374
* 8688 3374
+ 8695 8696
= 8697 1
+ 8678 8693
* 112 457
* 17 8700
+ 8701 8696
+ 8701 1
= 8702 8703
= 8696 1
* 17 494
* 5 8706
* 240 8707
* 17 5197
* 457 8709
= 8710 1
* 240 8706
* 5 8712
* 457 5197
* 17 8714
= 8715 70
= 8714 1
* 6189 494
* 8700 1
* 112 7231
= 8719 8720
spec 6518 240 6519
spec 8721 494 8722
* 6548 494
* 457 112
* 8725 902
* 1 902
= 8726 8727
= 7231 5347
spec 66 240 2994
spec 8729 17 8730
refl 8724
law 8732
subst 8728 6548 6189 8731 8733
= 1 8726
* 8725 1
* 457 601
= 8736 8737
* 7233 1
* 494 59
= 8739 8740
all 8741
spec 86 240 2994
spec 8742 17 8743
spec 8738 494 8744
subst 8735 8724 8712 8745 8733
subst 8717 8724 8718 8734 8746
subst 8717 8718 8680 8723 8747
refl 8713
law 8749
subst 8716 8712 8680 8748 8750
* 1790 8706
= 7222 7232
spec 6497 240 6498
spec 8753 8706 8754
* 240 5
* 8756 8706
* 4552 5197
* 1 5197
= 8758 8759
spec 8729 5 8730
refl 8757
law 8762
subst 8760 8756 1790 8761 8763
= 1 8758
* 4552 1
* 457 70
= 8766 8767
spec 8742 5 8743
spec 8768 8706 8769
subst 8765 8757 8708 8770 8763
subst 8711 8757 8752 8764 8771
subst 8711 8752 8713 8755 8772
subst 8711 8713 8681 8751 8773
* 494 3364
* 240 8775
* 902 3374
* 457 8777
= 8778 7231
= 8777 1
* 494 17
* 5 8781
* 902 112
* 17 8783
= 8784 70
* 902 1
= 8786 8727
spec 66 494 2994
spec 8787 17 8788
refl 8782
law 8790
subst 8785 8781 8706 8789 8791
* 1821 17
* 17 902
* 8794 1
* 17 8786
= 8795 8796
spec 6497 494 6498
spec 8797 17 8798
* 7233 17
* 902 17
* 8801 112
= 8802 2648
spec 8787 5 8788
refl 8800
law 8805
subst 8803 7233 1821 8804 8806
= 1 8802
* 8801 1
* 902 70
= 8809 8810
* 4571 1
* 935 59
= 8812 8813
all 8814
spec 86 494 2994
spec 8815 5 8816
spec 8811 17 8817
subst 8808 8800 8775 8818 8806
subst 8780 8800 8793 8807 8819
subst 8780 8793 8782 8799 8820
subst 8780 8782 8707 8792 8821
refl 8776
law 8823
subst 8779 8775 8707 8822 8824
* 8688 1
* 457 8786
= 8826 8827
spec 8742 494 8743
spec 8828 3364 8829
subst 8705 8776 8708 8825 8830
subst 8705 8708 8681 8774 8831
refl 8699
law 8833
subst 8704 8693 8681 8832 8834
+ 1 8696
= 8697 8836
= 8695 1
* 5 6548
* 17 8725
= 8840 70
refl 8839
law 8842
subst 8841 6548 6189 8731 8843
* 1790 17
spec 8753 17 8754
* 8756 17
* 4552 112
= 8848 2648
refl 8847
law 8850
subst 8849 8756 1790 8761 8851
= 1 8848
spec 8768 17 8769
subst 8853 8847 8692 8854 8851
subst 8838 8847 8845 8852 8855
subst 8838 8845 8839 8846 8856
subst 8838 8839 8678 8844 8857
refl 8694
law 8859
subst 8837 8692 8678 8858 8860
subst 8698 8699 8682 8835 8861
* 8689 1
+ 7231 8826
= 8863 8864
* 3967 1
+ 4775 59
= 8866 8867
all 8868
spec 80 240 2994
spec 8869 8679 8870
spec 8865 3364 8871
subst 8691 8694 8682 8862 8872
* 8686 69
* 8689 657
= 8875 8863
refl 8874
law 8877
subst 8876 69 3364 6506 8878
* 1 657
= 8683 8880
= 8644 1
* 240 7190
+ 51 902
* 457 8884
= 8885 1
* 240 51
+ 8887 8679
* 457 51
+ 8889 8688
+ 1 8688
= 8890 8891
spec 53 240 2994
refl 8888
law 8894
subst 8892 8887 240 8893 8895
* 457 428
+ 8889 7231
= 8897 8898
* 494 8
+ 7233 4775
= 8900 8901
all 8902
spec 74 240 2994
spec 8903 51 8904
spec 8899 494 8905
subst 8886 8888 8686 8896 8906
= 8644 7231
= 1222 1
+ 1 902
= 3350 8910
spec 15 494 2994
spec 8911 51 8912
= 1 2463
= 2463 1
+ 902 0
s 8916
= 8917 193
add0 494
law 8919
refl 7103
law 8921
subst 8918 7102 494 8920 8922
addS 494 0
law 8924
subst 8915 7103 1022 8923 8925
refl 6100
law 8927
subst 8914 6100 1022 8926 8928
subst 8909 6100 7190 8913 8929
refl 8637
law 8931
subst 8908 1022 7190 8930 8932
subst 8882 8883 8686 8907 8933
refl 8665
law 8935
subst 8881 8637 8686 8934 8936
subst 8685 8874 8687 8879 8937
subst 8685 8687 8682 8873 8938
subst 8684 8665 8682 8939 8936
+ 3364 8707
* 8941 240
+ 3374 8709
* 8943 457
= 8944 1
* 3364 240
* 8707 240
+ 8946 8947
* 3374 457
* 8709 457
+ 8949 8950
= 8951 1
+ 8678 8947
+ 8701 8950
= 8954 8703
= 8950 1
* 8706 240
* 5 8957
* 5197 457
* 17 8959
= 8960 70
= 8959 1
* 494 240
* 17 8963
* 902 457
* 112 8965
= 8966 601
spec 8787 240 8788
refl 8964
law 8969
subst 8967 8963 8679 8968 8970
* 5197 1
* 112 8786
= 8972 8973
spec 6518 494 6519
spec 8974 240 8975
subst 8962 8964 8680 8971 8976
refl 8958
law 8978
subst 8961 8957 8680 8977 8979
* 8709 1
* 17 8972
= 8981 8982
spec 6497 8706 6498
spec 8983 240 8984
subst 8956 8958 8681 8980 8985
refl 8953
law 8987
subst 8955 8947 8681 8986 8988
+ 1 8950
= 8951 8990
spec 6493 240 6499
refl 8948
law 8993
subst 8991 8946 8678 8992 8994
subst 8952 8953 8682 8989 8995
* 8943 1
+ 6491 8981
= 8997 8998
+ 4539 5
* 9000 1
* 4539 1
+ 9002 59
= 9001 9003
all 9004
spec 80 3364 2994
spec 9005 8707 9006
spec 8999 240 9007
subst 8945 8948 8682 8996 9008
= 8676 5347
= 8675 1
+ 17 8706
* 9012 5
+ 112 5197
* 9014 17
= 9015 1
* 8706 5
+ 69 9017
* 5197 17
+ 657 9019
= 9020 1
+ 3364 9017
+ 3374 9019
= 9023 3379
= 9019 1
* 17 1821
* 112 8794
= 9027 1
* 3364 494
spec 6493 494 6499
* 69 494
* 657 902
= 9032 8727
refl 9031
law 9034
subst 9033 69 3364 6506 9035
= 1 9032
spec 6513 494 6520
subst 9037 9031 9026 9038 9035
subst 9028 9031 9029 9036 9039
subst 9028 9029 8707 9030 9040
* 17 7233
* 112 8801
= 9043 601
refl 9042
law 9045
subst 9044 7233 1821 8804 9046
spec 8974 5 8975
subst 9025 9042 9026 9047 9048
subst 9025 9026 8707 9041 9049
refl 9022
law 9051
subst 9024 9017 8707 9050 9052
+ 1 9019
= 9020 9054
refl 9018
law 9056
subst 9055 69 3364 6506 9057
subst 9021 9022 8941 9053 9058
* 9014 1
+ 601 8972
= 9060 9061
spec 7263 8706 7264
spec 9062 5 9063
subst 9016 9018 8941 9059 9064
= 8675 7128
= 8669 1
* 7190 17
* 8884 112
= 9069 1
+ 5624 8781
+ 7274 8783
= 9072 1
+ 17 8781
+ 112 8783
= 9075 113
refl 9074
law 9077
subst 9076 8781 8706 8789 9078
+ 1 8783
= 9072 9080
refl 9071
law 9082
subst 9081 5624 17 7285 9083
subst 9073 9074 9012 9079 9084
* 8884 1
+ 55 8786
= 9086 9087
spec 7297 494 7298
spec 9088 17 9089
subst 9070 9071 9012 9085 9090
= 8669 2648
refl 8672
law 9093
subst 9092 1022 7190 8930 9094
subst 9067 9068 9012 9091 9095
refl 8673
law 9097
subst 9066 8672 9012 9096 9098
subst 9011 9013 8941 9065 9099
refl 8674
law 9101
subst 9010 8673 8941 9100 9102
subst 8677 8942 8682 9009 9103
subst 8677 8682 8665 8940 9104
= 1 8676
* 1321 240
s 9107
+ 9108 1
= 9109 2022
imp 9110 89
all 9111
imp 9112 89
+ 2027 9107
= 17 9114
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 9113 9119
imp 9120 89
imp 9121 89
imp 2019 9122
imp 9123 89
imp 9124 89
imp 372 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
* 1514 457
s 9134
+ 9135 1
= 9136 2089
imp 9137 89
all 9138
imp 9139 89
+ 2094 9134
= 17 9141
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 9140 9146
imp 9147 89
imp 9148 89
imp 2086 9149
imp 9150 89
imp 9151 89
imp 372 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
+ 1022 127
= 9161 1222
+ 2199 1
= 9163 1222
imp 9164 89
all 9165
imp 9166 89
= 240 0
imp 9167 9168
= 3139 1187
imp 9170 89
all 9171
imp 9172 89
= 6694 1085
= 1046 6816
imp 9175 89
all 9176
imp 9177 89
+ 6821 240
= 17 9179
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
imp 9178 9184
imp 9185 89
imp 9186 89
imp 6813 9187
imp 9188 89
imp 9189 89
imp 372 9190
imp 9191 89
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
* 59 935
= 9199 17
imp 9200 89
imp 1146 9201
imp 9202 89
imp 9203 89
imp 6730 9204
imp 9205 89
imp 9206 89
imp 9198 9207
imp 9208 89
imp 9209 89
imp 9174 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9173 9224
imp 9225 89
imp 9169 9226
imp 9227 89
+ 2020 1
= 9229 1187
imp 9230 89
all 9231
imp 9232 89
= 457 0
imp 9233 9234
= 3249 1321
imp 9236 89
all 9237
imp 9238 89
= 6805 1048
= 1046 6922
imp 9241 89
all 9242
imp 9243 89
+ 6927 240
= 17 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9244 9250
imp 9251 89
imp 9252 89
imp 6919 9253
imp 9254 89
imp 9255 89
imp 372 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
* 59 1036
= 9265 17
imp 9266 89
imp 1146 9267
imp 9268 89
imp 9269 89
imp 6841 9270
imp 9271 89
imp 9272 89
imp 9264 9273
imp 9274 89
imp 9275 89
imp 9240 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9239 9290
imp 9291 89
imp 9235 9292
imp 9293 89
+ 1222 240
= 9295 1187
* 1085 494
s 9297
+ 9298 1
= 9299 7928
imp 9300 89
all 9301
imp 9302 89
+ 7933 9297
= 17 9304
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 9303 9309
imp 9310 89
imp 9311 89
imp 7925 9312
imp 9313 89
imp 9314 89
imp 372 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
* 8669 1
* 9324 457
= 9325 8670
imp 8585 9326
imp 9160 9327
imp 9323 9328
imp 9296 9329
imp 9294 9330
+ 2087 1
= 9332 1321
imp 9333 89
all 9334
imp 9335 89
= 494 0
imp 9336 9337
= 3636 1514
imp 9339 89
all 9340
imp 9341 89
= 6911 3160
= 169 4314
imp 9344 89
all 9345
imp 9346 89
imp 9347 396
all 9348
all 9349
s 3866
* 9351 5
s 9352
= 1046 9353
imp 9354 89
all 9355
imp 9356 89
* 1 9353
+ 9358 240
= 17 9359
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
imp 9357 9364
imp 9365 89
imp 9366 89
imp 9350 9367
imp 9368 89
imp 9369 89
imp 372 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
* 59 1179
= 9379 17
imp 9380 89
imp 1146 9381
imp 9382 89
imp 9383 89
imp 6947 9384
imp 9385 89
imp 9386 89
imp 9378 9387
imp 9388 89
imp 9389 89
imp 9343 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9342 9404
imp 9405 89
imp 9338 9406
imp 9407 89
+ 1187 457
= 9409 1321
* 1048 902
s 9411
+ 9412 1
= 9413 6610
imp 9414 89
all 9415
imp 9416 89
+ 6615 9411
= 17 9418
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 9417 9423
imp 9424 89
imp 9425 89
imp 6607 9426
imp 9427 89
imp 9428 89
imp 372 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 1186 4689
imp 9438 89
imp 9439 89
imp 372 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
= 6766 9107
imp 9448 9449
imp 8063 9450
imp 9437 9451
imp 9410 9452
imp 9408 9453
all 9454
+ 7926 1
= 9456 1514
imp 9457 89
all 9458
imp 9459 89
= 902 0
imp 9460 9461
= 3845 1085
imp 9463 89
all 9464
imp 9465 89
+ 3160 112
= 9467 3268
= 169 6378
imp 9469 89
all 9470
imp 9471 89
imp 9472 396
all 9473
all 9474
s 4109
* 9476 5
s 9477
= 1046 9478
imp 9479 89
all 9480
imp 9481 89
* 1 9478
+ 9483 240
= 17 9484
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
imp 9482 9489
imp 9490 89
imp 9491 89
imp 9475 9492
imp 9493 89
imp 9494 89
imp 372 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
= 239 9353
imp 9504 89
all 9505
imp 9506 89
+ 9358 127
= 17 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9507 9513
imp 9514 89
imp 9515 89
imp 9350 9516
imp 9517 89
imp 9518 89
imp 372 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
* 59 1084
= 9528 17
imp 9529 89
imp 1146 9530
imp 9531 89
imp 9532 89
imp 9527 9533
imp 9534 89
imp 9535 89
imp 9503 9536
imp 9537 89
imp 9538 89
imp 9468 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9466 9553
imp 9554 89
imp 9462 9555
imp 9556 89
+ 1321 494
= 9558 1514
imp 7534 1148
imp 6635 9560
imp 8154 9561
imp 9559 9562
imp 9557 9563
all 9564
all 9565
+ 6608 1
= 9567 1085
imp 9568 89
all 9569
imp 9570 89
= 935 0
imp 9571 9572
= 4088 1048
imp 9574 89
all 9575
imp 9576 89
+ 3268 112
= 9578 3657
s 4306
= 169 9580
imp 9581 89
all 9582
imp 9583 89
imp 9584 396
all 9585
all 9586
s 4314
* 9588 5
s 9589
= 1046 9590
imp 9591 89
all 9592
imp 9593 89
* 1 9590
+ 9595 240
= 17 9596
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
imp 9594 9601
imp 9602 89
imp 9603 89
imp 9587 9604
imp 9605 89
imp 9606 89
imp 372 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
= 239 9478
imp 9616 89
all 9617
imp 9618 89
+ 9483 127
= 17 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9619 9625
imp 9626 89
imp 9627 89
imp 9475 9628
imp 9629 89
imp 9630 89
imp 372 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
* 59 1047
= 9640 17
imp 9641 89
imp 1146 9642
imp 9643 89
imp 9644 89
imp 9639 9645
imp 9646 89
imp 9647 89
imp 9615 9648
imp 9649 89
imp 9650 89
imp 9579 9651
imp 9652 89
imp 9653 89
all 9654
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
imp 9577 9665
imp 9666 89
imp 9573 9667
imp 9668 89
imp 1146 9200
imp 6730 9670
imp 9198 9671
imp 9174 9672
imp 9669 9673
all 9674
all 9675
all 9676
+ 6703 1
= 9678 1048
imp 9679 89
all 9680
imp 9681 89
imp 9682 1028
= 4295 3160
imp 9684 89
all 9685
imp 9686 89
+ 3657 112
= 9688 3866
s 6370
= 169 9690
imp 9691 89
all 9692
imp 9693 89
imp 9694 396
all 9695
all 9696
s 6378
* 9698 5
s 9699
= 1046 9700
imp 9701 89
all 9702
imp 9703 89
* 1 9700
+ 9705 240
= 17 9706
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
imp 9704 9711
imp 9712 89
imp 9713 89
imp 9697 9714
imp 9715 89
imp 9716 89
imp 372 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
= 239 9590
imp 9726 89
all 9727
imp 9728 89
+ 9595 127
= 17 9730
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 9729 9735
imp 9736 89
imp 9737 89
imp 9587 9738
imp 9739 89
imp 9740 89
imp 372 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 9749 1152
imp 9750 89
imp 9751 89
imp 9725 9752
imp 9753 89
imp 9754 89
imp 9689 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
imp 9687 9769
imp 9770 89
imp 9683 9771
imp 9772 89
imp 6841 1252
imp 9264 9774
imp 9240 9775
imp 9773 9776
all 9777
all 9778
all 9779
all 9780
+ 6814 1
= 9782 457
imp 9783 89
all 9784
imp 9785 89
imp 9786 1028
= 1030 3268
imp 9788 89
all 9789
imp 9790 89
= 1035 4109
v n23
s 9793
= 169 9794
imp 9795 89
all 9796
imp 9797 89
imp 9798 396
all 9799
all 9800
s 9580
* 9802 5
s 9803
= 1046 9804
imp 9805 89
all 9806
imp 9807 89
* 1 9804
+ 9809 240
= 17 9810
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
imp 9808 9815
imp 9816 89
imp 9817 89
imp 9801 9818
imp 9819 89
imp 9820 89
imp 372 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 1155
imp 9830 89
imp 9831 89
imp 9792 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9791 9846
imp 9847 89
imp 9787 9848
imp 9849 89
= 1177 3160
imp 9378 1253
imp 9851 9852
imp 9850 9853
all 9854
all 9855
all 9856
all 9857
all 9858
spec 1262 1222 2994
spec 9859 1022 9860
spec 9781 240 9861
spec 9677 127 9862
spec 9566 8669 9863
spec 9455 8672 9864
spec 9331 5 9865
mp 9228 9866 2994
= 9295 1
s 8188
+ 902 240
s 9870
= 9871 193
refl 9869
law 9873
subst 9872 8188 902 2994 9874
+ 127 494
+ 51 9876
= 1 9871
= 9871 1
+ 9876 51
+ 240 902
+ 9881 51
= 9882 1
+ 127 7190
+ 240 428
+ 51 2436
= 9885 9886
+ 457 8
+ 5 1030
= 9888 9889
all 9890
spec 34 127 2994
spec 9891 51 9892
spec 9887 494 9893
+ 127 6100
+ 240 2463
= 9896 2436
refl 9895
law 9898
subst 9897 6100 7190 8913 9899
+ 9881 1
+ 240 3350
= 9901 9902
+ 3759 1
= 9904 9888
all 9905
spec 23 127 2994
spec 9906 494 9907
spec 9903 51 9908
subst 9883 9895 9884 9900 9909
subst 9883 9884 9877 9894 9910
s 9876
= 1 9882
+ 9876 0
s 9914
+ 9881 0
s 9916
= 9917 193
add0 9876
law 9919
refl 9915
law 9921
subst 9918 9914 9876 9920 9922
addS 9876 0
law 9924
subst 9883 9915 9912 9923 9925
refl 9880
law 9927
subst 9913 9880 9912 9926 9928
spec 8911 127 8912
subst 9872 8188 9876 9930 9874
subst 9879 9912 9880 9929 9931
subst 9879 9880 9877 9911 9932
subst 9878 9869 9877 9933 9874
+ 7190 127
+ 8884 240
= 9936 1
+ 51 8188
+ 51 9870
= 9939 428
refl 9938
law 9941
subst 9940 8188 9876 9930 9942
+ 8884 1
+ 51 3350
= 9944 9945
+ 7293 1
= 9947 7798
all 9948
spec 23 51 2994
spec 9949 494 9950
spec 9946 127 9951
subst 9937 9938 9877 9943 9952
+ 1 240
= 9295 9954
refl 9161
law 9956
subst 9955 1022 7190 8930 9957
subst 9868 9935 9877 9953 9958
subst 9868 9877 9869 9934 9959
subst 9868 9869 1222 9875 9960
mp 9162 9867 9961
= 2719 1516
imp 9963 89
all 9964
imp 9965 89
+ 1521 457
= 17 9967
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
imp 9966 9972
imp 9973 89
imp 9974 89
imp 1513 9975
imp 9976 89
imp 9977 89
imp 372 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
= 400 1087
imp 9987 89
all 9988
imp 9989 89
+ 1092 112
= 17 9991
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 9990 9996
imp 9997 89
imp 9998 89
imp 1083 9999
imp 10000 89
imp 10001 89
imp 372 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
* 1085 112
s 10011
+ 10012 1
= 10013 7928
imp 10014 89
all 10015
imp 10016 89
+ 7933 10011
= 17 10018
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
imp 10017 10023
imp 10024 89
imp 10025 89
imp 7925 10026
imp 10027 89
imp 10028 89
imp 372 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 10010 10037
spec 1013 902 2994
spec 10038 112 10039
mp 9986 10040 2994
mp 9160 9962 10041
= 400 1516
imp 10043 89
all 10044
imp 10045 89
+ 1521 112
= 17 10047
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
imp 10046 10052
imp 10053 89
imp 10054 89
imp 1513 10055
imp 10056 89
imp 10057 89
imp 372 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
* 1514 112
s 10067
+ 10068 1
= 10069 2089
imp 10070 89
all 10071
imp 10072 89
+ 2094 10067
= 17 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10073 10079
imp 10080 89
imp 10081 89
imp 2086 10082
imp 10083 89
imp 10084 89
imp 372 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10066 10093
spec 1013 494 2994
spec 10094 17 10095
mp 1348 10096 2994
mp 9133 10042 10097
mp 1941 10098 2994
subst 9106 8674 8669 10099 9102
subst 8671 8674 8665 9105 10100
* 1187 1
= 8667 10102
= 8188 902
imp 3412 9234
imp 3443 9270
imp 10106 89
imp 10107 89
imp 3295 10108
imp 10109 89
imp 10110 89
imp 3419 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 3417 10125
imp 10126 89
imp 10105 10127
imp 10128 89
imp 3773 9337
imp 3805 9384
imp 10131 89
imp 10132 89
imp 3684 10133
imp 10134 89
imp 10135 89
imp 3781 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 3779 10150
imp 10151 89
imp 10130 10152
imp 10153 89
= 9870 935
= 1023 1087
imp 10156 89
all 10157
imp 10158 89
+ 1092 494
= 17 10160
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
imp 10159 10165
imp 10166 89
imp 10167 89
imp 1083 10168
imp 10169 89
imp 10170 89
imp 372 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
* 601 494
= 10180 127
imp 8585 10181
imp 9986 10182
imp 10179 10183
imp 10155 10184
imp 10154 10185
imp 3981 9461
imp 4013 9533
imp 10188 89
imp 10189 89
imp 3893 10190
imp 10191 89
imp 10192 89
imp 3989 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 3987 10207
imp 10208 89
imp 10187 10209
imp 10210 89
+ 935 457
= 10212 1036
= 3139 1050
imp 10214 89
all 10215
imp 10216 89
+ 1055 902
= 17 10218
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
imp 10217 10223
imp 10224 89
imp 10225 89
imp 1045 10226
imp 10227 89
imp 10228 89
imp 372 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
= 1147 240
imp 9448 10238
imp 1112 10239
imp 10237 10240
imp 10213 10241
imp 10211 10242
all 10243
imp 4222 9572
imp 4254 9645
imp 10246 89
imp 10247 89
imp 4136 10248
imp 10249 89
imp 10250 89
imp 4230 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 4228 10265
imp 10266 89
imp 10245 10267
imp 10268 89
+ 1036 494
= 10270 1179
imp 7534 9200
imp 3211 10272
imp 3187 10273
imp 10271 10274
imp 10269 10275
all 10276
all 10277
= 1036 0
imp 6286 10279
* 59 1076
= 10281 17
imp 10282 89
imp 1146 10283
imp 10284 89
imp 10285 89
imp 6318 10286
imp 10287 89
imp 10288 89
imp 4341 10289
imp 10290 89
imp 10291 89
imp 6294 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 6292 10306
imp 10307 89
imp 10280 10308
imp 10309 89
imp 1146 9266
imp 3443 10311
imp 3295 10312
imp 3419 10313
imp 10310 10314
all 10315
all 10316
all 10317
= 6359 1047
imp 10319 89
all 10320
imp 10321 89
imp 10322 1028
+ 1047 1
= 10324 1076
imp 10325 89
all 10326
imp 10327 89
+ 3152 112
= 10329 3260
= 239 4316
imp 10331 89
all 10332
imp 10333 89
+ 4321 127
= 17 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 10334 10340
imp 10341 89
imp 10342 89
imp 4313 10343
imp 10344 89
imp 10345 89
imp 372 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10354 1152
imp 10355 89
imp 10356 89
imp 6405 10357
imp 10358 89
imp 10359 89
imp 10330 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10328 10374
imp 10375 89
imp 10323 10376
imp 10377 89
imp 3805 1252
imp 3684 10379
imp 3781 10380
imp 10378 10381
all 10382
all 10383
all 10384
all 10385
+ 3268 1
= 10387 457
imp 10388 89
all 10389
imp 10390 89
imp 10391 1028
= 1030 1038
imp 10393 89
all 10394
imp 10395 89
= 1035 3649
= 169 9793
imp 10398 89
all 10399
imp 10400 89
imp 10401 396
all 10402
all 10403
* 9580 5
s 10405
= 1046 10406
imp 10407 89
all 10408
imp 10409 89
* 1 10406
+ 10411 240
= 17 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10410 10417
imp 10418 89
imp 10419 89
imp 10404 10420
imp 10421 89
imp 10422 89
imp 372 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
imp 10431 1155
imp 10432 89
imp 10433 89
imp 10397 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10396 10448
imp 10449 89
imp 10392 10450
imp 10451 89
= 1177 1076
imp 3893 1253
imp 10453 10454
imp 10452 10455
all 10456
all 10457
all 10458
all 10459
all 10460
spec 1262 902 2994
spec 10461 494 10462
spec 10386 457 10463
spec 10318 127 10464
spec 10278 112 10465
spec 10244 17 10466
spec 10186 5 10467
mp 10129 10468 2994
mp 10104 10469 2994
mp 9986 10470 2994
mp 1348 10471 2994
mp 1941 10472 2994
refl 8664
law 10474
subst 10103 8663 112 10473 10475
subst 8668 8669 8665 10101 10476
* 5 4773
* 17 8688
* 5 10479
+ 10478 10480
= 1 8667
* 8884 10478
+ 51 935
* 17 4869
* 10484 10485
= 10486 1
* 51 10478
* 902 10478
+ 10488 10489
* 51 10485
* 935 10485
+ 10491 10492
= 10493 1
+ 10478 10489
+ 10485 10492
+ 10485 1
= 10496 10497
= 10492 1
* 902 4773
* 5 10500
* 935 4869
* 17 10502
= 10503 70
= 10502 1
* 17 8965
* 935 494
* 112 10507
= 10508 601
* 935 1
* 1 935
= 10510 10511
spec 66 902 2994
spec 10512 457 10513
refl 10506
law 10515
subst 10509 8965 8688 10514 10516
* 8794 457
* 112 935
* 10519 1
* 112 10510
= 10520 10521
spec 6518 902 6519
spec 10522 457 10523
* 8801 457
* 935 112
* 10526 494
= 10527 4776
spec 10512 17 10513
refl 10525
law 10530
subst 10528 8801 8794 10529 10531
= 1 10527
* 10526 1
* 935 601
= 10534 10535
* 1036 5
* 10537 1
* 1036 59
= 10538 10539
all 10540
spec 86 902 2994
spec 10541 17 10542
spec 10536 457 10543
subst 10533 10525 10500 10544 10531
subst 10505 10525 10518 10532 10545
subst 10505 10518 10506 10524 10546
subst 10505 10506 10479 10517 10547
refl 10501
law 10549
subst 10504 10500 10479 10548 10550
* 2618 4773
* 17 935
* 10553 1
* 17 10510
= 10554 10555
spec 6497 902 6498
spec 10556 4773 10557
* 4559 4773
* 935 17
* 10560 4869
* 1 4869
= 10561 10562
spec 10512 5 10513
refl 10559
law 10565
subst 10563 4559 2618 10564 10566
= 1 10561
* 10560 1
* 935 70
= 10569 10570
spec 10541 5 10542
spec 10571 4773 10572
subst 10568 10559 10489 10573 10566
subst 10499 10559 10552 10567 10574
subst 10499 10552 10501 10558 10575
subst 10499 10501 10480 10551 10576
refl 10495
law 10578
subst 10498 10489 10480 10577 10579
+ 1 10492
= 10493 10581
spec 56 10478 2994
refl 10490
law 10584
subst 10582 10488 10478 10583 10585
subst 10494 10495 10481 10580 10586
* 10484 1
+ 55 10510
= 10588 10589
spec 7297 902 7298
spec 10590 10478 10591
subst 10487 10490 10481 10587 10592
* 8884 8663
* 10484 8666
= 10595 10588
= 8666 1
* 3364 457
spec 6493 457 6499
= 8666 4776
refl 8663
law 10601
subst 10600 69 3364 6506 10602
subst 10597 10598 10478 10599 10603
refl 10594
law 10605
subst 10596 8663 10478 10604 10606
* 1 8666
= 8667 10608
= 1187 1
+ 1 935
= 3775 10611
spec 15 902 2994
spec 10612 51 10613
= 1 2503
= 2503 1
+ 935 0
s 10617
= 10618 193
add0 902
law 10620
refl 8917
law 10622
subst 10619 8916 902 10621 10623
addS 902 0
law 10625
subst 10616 8917 1222 10624 10626
refl 2463
law 10628
subst 10615 2463 1222 10627 10629
subst 10610 2463 8884 10614 10630
subst 10609 1222 8884 10631 10475
subst 8668 10594 10483 10607 10632
subst 8668 10483 10481 10593 10633
subst 10482 8664 10481 10634 10475
* 8689 3364
* 494 935
+ 494 10637
* 10638 3374
= 10639 1
* 457 3364
* 8688 3364
+ 10641 10642
* 494 3374
* 10637 3374
+ 10644 10645
= 10646 1
+ 10478 10642
+ 10485 10645
= 10649 10497
= 10645 1
* 5 8794
* 457 10652
* 17 10519
* 494 10654
= 10655 1
* 457 8794
* 5 10657
* 494 10519
* 17 10659
= 10660 70
= 10659 1
* 4773 902
spec 7242 902 7243
* 4552 902
* 4517 935
= 10666 10511
refl 10665
law 10668
subst 10667 4552 4773 4779 10669
= 1 10666
* 4517 1
* 494 601
= 10672 10673
* 4559 1
* 902 59
= 10675 10676
all 10677
spec 86 457 2994
spec 10678 17 10679
spec 10674 902 10680
subst 10671 10665 10657 10681 10669
subst 10662 10665 10663 10670 10682
subst 10662 10663 10479 10664 10683
refl 10658
law 10685
subst 10661 10657 10479 10684 10686
* 1757 8794
* 8706 1
* 17 4775
= 10689 10690
spec 6497 457 6498
spec 10691 8794 10692
* 6559 8794
* 8781 10519
* 1 10519
= 10695 10696
spec 4777 5 4778
refl 10694
law 10699
subst 10697 6559 1757 10698 10700
= 1 10695
* 8781 1
* 494 70
= 10703 10704
spec 10678 5 10679
spec 10705 8794 10706
subst 10702 10694 10653 10707 10700
subst 10656 10694 10688 10701 10708
subst 10656 10688 10658 10693 10709
subst 10656 10658 10480 10687 10710
* 902 3364
* 457 10712
* 935 3374
* 494 10714
= 10715 4775
= 10714 1
* 5 8801
* 17 10526
= 10719 70
refl 10718
law 10721
subst 10720 8801 8794 10529 10722
* 2618 17
spec 10556 17 10557
* 4559 17
* 10560 112
= 10727 2648
refl 10726
law 10729
subst 10728 4559 2618 10564 10730
= 1 10727
spec 10571 17 10572
subst 10732 10726 10712 10733 10730
subst 10717 10726 10724 10731 10734
subst 10717 10724 10718 10725 10735
subst 10717 10718 10652 10723 10736
refl 10713
law 10738
subst 10716 10712 10652 10737 10739
* 10637 1
* 494 10510
= 10741 10742
spec 10678 902 10679
spec 10743 3364 10744
subst 10651 10713 10653 10740 10745
subst 10651 10653 10480 10711 10746
refl 10648
law 10748
subst 10650 10642 10480 10747 10749
+ 1 10645
= 10646 10751
= 10644 1
* 5 4552
* 17 4517
= 10755 70
refl 10754
law 10757
subst 10756 4552 4773 4779 10758
* 1757 17
spec 10691 17 10692
* 6559 17
* 8781 112
= 10763 2648
refl 10762
law 10765
subst 10764 6559 1757 10698 10766
= 1 10763
spec 10705 17 10706
subst 10768 10762 10641 10769 10766
subst 10753 10762 10760 10767 10770
subst 10753 10760 10754 10761 10771
subst 10753 10754 10478 10759 10772
refl 10643
law 10774
subst 10752 10641 10478 10773 10775
subst 10647 10648 10481 10750 10776
* 10638 1
+ 4775 10741
= 10778 10779
* 4208 1
+ 8786 59
= 10781 10782
all 10783
spec 80 457 2994
spec 10784 8688 10785
spec 10780 3364 10786
subst 10640 10643 10481 10777 10787
* 8689 69
* 10638 657
= 10790 10778
refl 10789
law 10792
subst 10791 69 3364 6506 10793
= 8661 8880
= 8642 1
* 8884 457
* 10484 494
= 10798 1
* 51 457
+ 10800 8965
* 51 494
+ 10802 10507
= 10803 1
+ 457 8965
+ 494 10507
= 10806 3145
refl 10805
law 10808
subst 10807 8965 8688 10514 10809
+ 1 10507
= 10803 10811
spec 56 457 2994
refl 10801
law 10814
subst 10812 10800 457 10813 10815
subst 10804 10805 8689 10810 10816
spec 10590 457 10591
subst 10799 10801 8689 10817 10818
= 8642 4776
refl 8636
law 10821
subst 10820 1222 8884 10631 10822
subst 10796 10797 8689 10819 10823
* 8636 69
refl 10825
law 10826
subst 10795 8636 8689 10824 10827
subst 8662 10789 10636 10794 10828
subst 8662 10636 10481 10788 10829
subst 8662 10481 8664 10635 10830
subst 8662 8664 8665 10477 10831
subst 8660 69 193 2994 10832
mp 8641 8657 10833
mp 8638 2994 10834
intro 10835
gen 10836
mp 8600 8635 10837
intro 10838
dne 10839
mp 8597 2994 10840
intro 10841
gen 10842
mp 8593 8594 10843
intro 10844
dne 10845
mp 8591 2994 10846
intro 10847
gen 10848
mp 8587 8588 10849
intro 10850
dne 10851
mp 8589 2994 10852
intro 10853
gen 10854
mp 8587 8588 10855
intro 10856
dne 10857
mp 8574 2994 10858
intro 10859
gen 10860
mp 1310 8573 10861
intro 10862
dne 10863
mp 2371 2994 10864
intro 10865
= 249 2445
imp 1589 191
imp 1499 10868
= 2719 17
imp 10870 89
all 10871
imp 10872 89
imp 10873 191
= 25 457
imp 10875 89
all 10876
imp 10877 89
= 1177 935
imp 2754 1275
imp 10880 89
imp 10881 89
imp 10879 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10878 10896
imp 10897 89
imp 10874 10898
imp 10899 89
imp 10900 191
imp 10873 10901
all 10902
spec 1300 112 2994
spec 10903 17 10904
spec 10869 5 10905
mp 1305 10906 2994
mp 1402 10907 2994
subst 8494 5 0 10908 8525
* 238 0
* 1 261
= 10910 10911
imp 2077 191
imp 2114 2050
imp 10914 89
imp 10915 89
imp 2079 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 245 10930
imp 10931 89
imp 10913 10932
imp 10933 89
imp 10934 191
imp 2077 10935
= 7908 17
imp 10937 89
all 10938
imp 10939 89
imp 10940 191
= 25 458
imp 10942 89
all 10943
imp 10944 89
= 1177 1187
imp 7953 1275
imp 10947 89
imp 10948 89
imp 10946 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
imp 10945 10963
imp 10964 89
imp 10941 10965
imp 10966 89
imp 10967 191
imp 10940 10968
all 10969
spec 1300 261 2994
spec 10970 168 10971
spec 10936 1 10972
= 2073 6
imp 10974 89
all 10975
imp 10976 89
imp 8564 10977
spec 175 261 2994
spec 10978 17 10979
mp 1305 10980 2994
mp 2255 10973 10981
mp 2368 10982 2994
subst 2997 1 0 10983 3017
= 10910 1
* 0 168
= 1 8537
= 8537 1
+ 51 17
* 0 10989
spec 49 10989 2994
= 8537 48
= 261 1
+ 17 51
spec 8417 51 8418
= 1 7691
= 7691 1
+ 17 0
s 10998
= 7700 193
add0 17
law 11001
refl 10999
law 11003
subst 11000 10998 17 11002 11004
addS 17 0
law 11006
subst 10997 10999 168 11005 11007
refl 10994
law 11009
subst 10996 10994 168 11008 11010
subst 10993 10994 10989 10995 11011
refl 10986
law 11013
subst 10992 168 10989 11012 11014
subst 10988 10990 0 10991 11015
subst 10987 10986 0 11016 11014
* 7668 0
mul0 7668
law 11019
* 1 0
= 10910 11021
* 261 0
refl 11023
law 11024
subst 11022 261 7668 7715 11025
subst 10985 11018 0 11020 11026
subst 10985 0 10986 11017 11027
subst 10912 0 1 10984 11028
subst 10867 0 5 10909 11029
mp 2371 2994 11030
intro 11031
mp 8560 10866 11032
intro 11033
dne 11034
intro 11035
intro 11036
gen 11037
gen 11038
gen 11039
gen 11040
mp 2377 8559 11041
intro 11042
imp 635 627
spec 206 5 2994
spec 11044 1 11045
mp 200 11046 2994
imp 1311 680
imp 132 191
imp 11049 89
imp 11048 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
spec 11053 1 2994
intro 2994
mp 2337 2994 11057
mp 117 2994 2994
intro 11059
dne 11060
intro 11061
mp 2338 11058 11062
intro 11063
mp 2341 11056 11064
intro 11065
mp 11055 2994 11066
intro 11067
gen 11068
mp 203 11047 11069
intro 11070
dne 11071
mp 2344 2994 11072
intro 11073
+ 1 0
= 11075 5
imp 204 11076
imp 108 1890
imp 11078 89
imp 11077 11079
imp 11080 89
spec 2342 0 2994
+ 5 0
= 11083 1
spec 214 1 2994
spec 213 5 11085
mp 204 11086 2994
mp 108 11087 2994
add0 1
law 11089
subst 11084 1 5 11088 11090
intro 11091
mp 11077 2994 11092
refl 0
law 11094
intro 11095
mp 11078 11093 11096
intro 11097
mp 11081 11082 11098
intro 11099
mp 2344 2994 11100
intro 11101
mp 200 11074 11102
intro 11103
dne 11104
gen 11105
gen 11106
mp 2346 11043 11107
intro 11108
spec 1017 1 2994
imp 2802 1742
imp 11111 89
imp 11112 89
imp 1941 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 1427 89
all 11125
= 1046 17
imp 11127 89
all 11128
imp 11129 89
imp 11130 191
= 25 240
imp 11132 89
all 11133
imp 11134 89
= 1177 902
imp 1541 1275
imp 11137 89
imp 11138 89
imp 11136 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11135 11153
imp 11154 89
imp 11131 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
spec 2319 17 2994
spec 11160 5 11161
imp 2594 89
all 11163
imp 11164 89
= 657 59
imp 11166 89
imp 2802 11167
imp 11168 89
imp 11169 89
imp 1941 11170
imp 11171 89
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
spec 11163 59 2994
= 1046 1121
imp 11180 89
all 11181
imp 11182 89
+ 1126 240
= 17 11184
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 11183 11189
imp 11190 89
imp 11191 89
imp 1119 11192
imp 11193 89
imp 11194 89
imp 372 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
= 69 70
imp 11204 89
imp 1589 11205
imp 11206 89
imp 11207 89
imp 11203 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
spec 11176 5 2994
= 59 59
imp 11215 89
imp 1427 11216
imp 11217 89
imp 11218 89
imp 563 11219
imp 11220 89
spec 11211 1 2994
mp 563 2994 2994
mp 1427 2994 2994
mp 11215 11224 8631
intro 11225
mp 11218 11223 11226
intro 11227
mp 11221 11222 11228
intro 11229
mp 11213 11214 11230
intro 11231
mp 11178 11179 11232
intro 11233
mp 11165 2994 11234
intro 11235
gen 11236
mp 11126 11162 11237
intro 11238
dne 11239
mp 11124 2994 11240
intro 11241
gen 11242
mp 1016 11110 11243
intro 11244
dne 11245
gen 11246
gen 11247
mp 2336 11109 11248
intro 11249
+ 5682 1
= 11251 17
imp 11252 89
all 11253
imp 11254 89
imp 11255 191
= 25 261
imp 11257 89
all 11258
imp 11259 89
= 1177 458
= 1046 2201
imp 11262 89
all 11263
imp 11264 89
+ 2206 240
= 17 11266
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
imp 11265 11271
imp 11272 89
imp 11273 89
imp 2198 11274
imp 11275 89
imp 11276 89
imp 372 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 11285 1275
imp 11286 89
imp 11287 89
imp 11261 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 11260 11302
imp 11303 89
imp 11256 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
all 11309
imp 2319 11310
all 11311
imp 588 191
= 25 0
imp 11314 89
all 11315
imp 11316 89
= 1177 0
= 1046 359
imp 11319 89
all 11320
imp 11321 89
+ 364 240
= 17 11323
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 11322 11328
imp 11329 89
imp 11330 89
imp 399 11331
imp 11332 89
imp 11333 89
imp 372 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
imp 11342 1275
imp 11343 89
imp 11344 89
imp 11318 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11317 11359
imp 11360 89
imp 11313 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
all 11366
ind 2319
imp 592 1890
imp 216 89
all 11370
imp 11371 89
= 1892 0
imp 11342 1950
imp 11374 89
imp 11375 89
imp 11373 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11372 11390
imp 11391 89
imp 11369 11392
imp 11393 89
spec 11364 0 2994
imp 592 11394
spec 1973 0 2994
spec 11396 1 11397
imp 8606 592
imp 97 11399
spec 210 0 2994
spec 11400 1 11401
spec 97 1 2994
mp 97 11402 11403
subst 191 0 1 2994 11095
mp 191 2994 11405
intro 11406
mp 8606 11404 11407
mp 592 11398 11408
mp 11394 11395 11409
intro 11410
mp 11366 2994 11411
intro 11412
imp 592 1615
imp 11342 2158
imp 11415 89
imp 11416 89
imp 11373 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11372 11431
imp 11432 89
imp 11414 11433
imp 11434 89
spec 11364 51 2994
subst 2997 1 0 2994 3017
spec 1706 0 2994
subst 11435 0 1 11437 11438
mp 11435 11436 11439
intro 11440
mp 11366 2994 11441
intro 11442
mp 192 11413 11443
intro 11444
dne 11445
gen 11446
mp 11367 11368 11447
spec 198 1 2994
mp 192 11449 2994
= 2251 112
imp 11451 89
all 11452
imp 11453 89
imp 11454 191
= 113 238
imp 11456 89
all 11457
imp 11458 89
= 1312 1022
imp 2285 1406
imp 11461 89
imp 11462 89
imp 11460 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 11459 11477
imp 11478 89
imp 11455 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
imp 5741 191
= 25 127
imp 11486 89
all 11487
imp 11488 89
= 1177 494
imp 1348 1275
imp 11491 89
imp 11492 89
imp 11490 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11489 11507
imp 11508 89
imp 11485 11509
imp 11510 89
imp 11511 89
all 11512
spec 11160 1 2994
= 2073 127
imp 11515 89
all 11516
imp 11517 89
imp 11518 191
= 128 241
imp 11520 89
all 11521
imp 11522 89
= 1505 1222
imp 2114 1568
imp 11525 89
imp 11526 89
imp 11524 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11523 11541
imp 11542 89
imp 11519 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
= 1046 261
imp 11549 89
all 11550
imp 11551 89
imp 11552 191
= 400 240
imp 11554 89
all 11555
imp 11556 89
= 2190 902
imp 1541 2229
imp 11559 89
imp 11560 89
imp 11558 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 11557 11575
imp 11576 89
imp 11553 11577
imp 11578 89
imp 11579 89
all 11580
imp 10900 89
all 11582
imp 11583 89
spec 11584 6 2994
= 7908 240
imp 11586 89
all 11587
imp 11588 89
imp 11589 191
= 2436 458
imp 11591 89
all 11592
imp 11593 89
= 2729 1187
imp 7953 2781
imp 11596 89
imp 11597 89
imp 11595 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 11594 11612
imp 11613 89
imp 11590 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
imp 11518 216
imp 1565 2121
imp 11621 89
imp 11622 89
imp 2114 11623
imp 11624 89
imp 11625 89
imp 11524 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11523 11640
imp 11641 89
imp 11620 11642
imp 11643 89
spec 11617 8 2994
= 7908 5
imp 11646 89
all 11647
imp 11648 89
imp 11649 7850
= 8 458
imp 11651 89
all 11652
imp 11653 89
= 1892 1187
imp 1941 7858
imp 11656 89
imp 11657 89
imp 7953 11658
imp 11659 89
imp 11660 89
imp 11655 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 11654 11675
imp 11676 89
imp 11650 11677
imp 11678 89
subst 4771 112 168 2994 4972
= 1046 112
imp 11681 89
all 11682
imp 11683 89
imp 11684 1306
= 113 240
imp 11686 89
all 11687
imp 11688 89
= 1312 902
imp 1541 1381
imp 11691 89
imp 11692 89
imp 11690 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
imp 11689 11707
imp 11708 89
imp 11685 11709
imp 11710 89
= 2719 127
imp 11712 89
all 11713
imp 11714 89
imp 11715 2378
= 128 457
imp 11717 89
all 11718
imp 11719 89
= 1505 935
imp 2754 2388
imp 11722 89
imp 11723 89
imp 11721 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 11720 11738
imp 11739 89
imp 11716 11740
imp 11741 89
= 2719 238
imp 11743 89
all 11744
imp 11745 89
imp 11746 191
= 239 457
imp 11748 89
all 11749
imp 11750 89
= 2011 935
imp 2754 2050
imp 11753 89
imp 11754 89
imp 11752 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11751 11769
imp 11770 89
imp 11747 11771
imp 11772 89
= 7908 238
imp 11774 89
all 11775
imp 11776 89
imp 11777 11314
= 239 458
imp 11779 89
all 11780
imp 11781 89
= 2011 1187
* 59 6583
= 11784 17
imp 11785 89
imp 1146 11786
imp 11787 89
imp 11788 89
imp 2047 11789
imp 11790 89
imp 11791 89
imp 7953 11792
imp 11793 89
imp 11794 89
imp 11783 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 11782 11809
imp 11810 89
imp 11778 11811
imp 11812 89
imp 11773 11813
imp 11742 11814
= 1023 240
imp 11816 89
all 11817
imp 11818 89
imp 11819 1306
= 2436 494
imp 11821 89
all 11822
imp 11823 89
= 2729 1036
imp 2778 1378
imp 11826 89
imp 11827 89
imp 1075 11828
imp 11829 89
imp 11830 89
imp 11825 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11824 11845
imp 11846 89
imp 11820 11847
imp 11848 89
= 1023 241
imp 11850 89
all 11851
imp 11852 89
imp 11853 191
= 1046 494
imp 11855 89
all 11856
imp 11857 89
= 2864 1036
imp 1075 2892
imp 11860 89
imp 11861 89
imp 11859 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 11858 11876
imp 11877 89
imp 11854 11878
imp 11879 89
= 8004 241
imp 11881 89
all 11882
imp 11883 89
imp 11884 216
= 1046 1022
imp 11886 89
all 11887
imp 11888 89
= 2864 1321
imp 2889 2121
imp 11891 89
imp 11892 89
imp 8039 11893
imp 11894 89
imp 11895 89
imp 11890 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 11889 11910
imp 11911 89
imp 11885 11912
imp 11913 89
imp 11880 11914
imp 11849 11915
all 11916
spec 8332 17 8333
spec 11917 5 11918
spec 11815 1 11919
mp 11711 11920 2994
mp 11579 11921 2994
subst 11679 168 112 11680 11922
mp 11644 11645 11923
intro 11924
mp 11619 2994 11925
intro 11926
gen 11927
mp 11581 11585 11928
intro 11929
dne 11930
mp 11548 2994 11931
intro 11932
gen 11933
mp 11513 11514 11934
intro 11935
dne 11936
mp 11484 2994 11937
intro 11938
gen 11939
mp 196 11450 11940
intro 11941
dne 11942
mp 11309 2994 11943
intro 11944
+ 380 1
= 11946 5
imp 11947 89
all 11948
imp 11949 89
imp 11950 1615
= 8 168
imp 11952 89
all 11953
imp 11954 89
= 1892 241
imp 4786 396
all 11957
all 11958
= 1046 4792
imp 11960 89
all 11961
imp 11962 89
+ 4797 240
= 17 11964
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 11963 11969
imp 11970 89
imp 11971 89
imp 11959 11972
imp 11973 89
imp 11974 89
imp 372 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 11983 2158
imp 11984 89
imp 11985 89
imp 11956 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 11955 12000
imp 12001 89
imp 11951 12002
imp 12003 89
spec 11307 51 2994
= 11251 5
imp 12006 89
all 12007
imp 12008 89
imp 12009 1615
= 8 261
imp 12011 89
all 12012
imp 12013 89
= 1892 458
imp 11285 2158
imp 12016 89
imp 12017 89
imp 12015 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 12014 12032
imp 12033 89
imp 12010 12034
imp 12035 89
spec 1706 6 2994
subst 12036 0 1 11437 12037
mp 12004 12005 12038
intro 12039
mp 11309 2994 12040
intro 12041
mp 192 11945 12042
intro 12043
dne 12044
gen 12045
intro 12046
gen 12047
mp 11312 11448 12048
mp 2320 11250 12049
intro 12050
imp 5438 89
= 17 112
imp 12053 89
= 112 1
imp 12055 89
imp 12056 5745
imp 848 12057
spec 210 17 2994
spec 12058 112 12059
mp 1311 12060 8573
subst 5440 17 112 2994 5448
mp 5438 2994 12062
intro 12063
mp 12054 12061 12064
+ 238 5
= 12066 240
imp 12067 8220
+ 241 17
= 12069 457
imp 12070 8278
all 12071
+ 458 17
= 12073 494
= 8124 1022
imp 12075 89
all 12076
imp 12077 89
imp 12078 216
= 1023 1222
imp 12080 89
all 12081
imp 12082 89
= 6599 1514
imp 6635 2121
imp 12085 89
imp 12086 89
imp 8154 12087
imp 12088 89
imp 12089 89
imp 12084 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
imp 12083 12104
imp 12105 89
imp 12079 12106
imp 12107 89
imp 6659 12108
imp 6216 12109
imp 12074 12110
all 12111
all 12112
= 1975 902
imp 3253 1306
imp 3295 1980
imp 12116 89
imp 12117 89
imp 3259 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
imp 3258 12132
imp 12133 89
imp 12115 12134
imp 12135 89
= 3249 238
imp 12137 89
all 12138
imp 12139 89
imp 12140 191
= 239 935
imp 12142 89
all 12143
imp 12144 89
= 2011 1084
imp 3295 2050
imp 12147 89
imp 12148 89
imp 12146 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12145 12163
imp 12164 89
imp 12141 12165
imp 12166 89
= 9163 238
imp 12168 89
all 12169
imp 12170 89
imp 12171 216
= 239 1187
imp 12173 89
all 12174
imp 12175 89
= 2011 1085
imp 9198 2124
imp 12178 89
imp 12179 89
imp 12177 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12176 12194
imp 12195 89
imp 12172 12196
imp 12197 89
imp 12167 12198
imp 12136 12199
imp 12114 12200
all 12201
all 12202
all 12203
spec 2152 127 2994
spec 12204 112 12205
spec 12113 1 12206
spec 12072 17 12207
spec 12068 5 12208
mp 2186 12209 2994
mp 2409 12210 2994
mp 2434 12211 2994
mp 7882 2994 12212
intro 12213
gen 12214
mp 2188 12065 12215
intro 12216
dne 12217
mp 2309 2994 12218
intro 12219
= 1 18
= 13 51
= 400 112
imp 12223 89
all 12224
imp 12225 89
imp 12226 1615
= 113 112
imp 12228 89
all 12229
imp 12230 89
= 1312 457
imp 1372 1682
imp 12233 89
imp 12234 89
imp 1214 12235
imp 12236 89
imp 12237 89
imp 12232 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12231 12252
imp 12253 89
imp 12227 12254
imp 12255 89
imp 12226 1306
imp 1214 1381
imp 12258 89
imp 12259 89
imp 12232 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 12231 12274
imp 12275 89
imp 12257 12276
imp 12277 89
= 239 127
imp 12279 89
all 12280
imp 12281 89
imp 12282 2378
= 128 127
imp 12284 89
all 12285
imp 12286 89
= 1505 494
imp 1348 2388
imp 12289 89
imp 12290 89
imp 12288 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 12287 12305
imp 12306 89
imp 12283 12307
imp 12308 89
imp 12282 191
imp 1348 1568
imp 12311 89
imp 12312 89
imp 12288 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12287 12327
imp 12328 89
imp 12310 12329
imp 12330 89
imp 12331 2992
imp 12309 12332
= 1046 240
imp 12334 89
all 12335
imp 12336 89
imp 12337 1306
= 2436 240
imp 12339 89
all 12340
imp 12341 89
= 2729 902
imp 1541 11828
imp 12344 89
imp 12345 89
imp 12343 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12342 12360
imp 12361 89
imp 12338 12362
imp 12363 89
imp 12337 191
imp 1541 2781
imp 12366 89
imp 12367 89
imp 12343 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12342 12382
imp 12383 89
imp 12365 12384
imp 12385 89
imp 12386 104
imp 12364 12387
all 12388
= 2719 112
imp 12390 89
all 12391
imp 12392 89
imp 12393 1306
= 113 457
imp 12395 89
all 12396
imp 12397 89
= 1312 935
imp 2754 1381
imp 12400 89
imp 12401 89
imp 12399 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12398 12416
imp 12417 89
imp 12394 12418
imp 12419 89
imp 12393 191
imp 2754 1406
imp 12422 89
imp 12423 89
imp 12399 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
all 12436
imp 12437 89
imp 12398 12438
imp 12439 89
imp 12421 12440
imp 12441 89
imp 12442 104
imp 12420 12443
all 12444
all 12445
spec 1432 17 2994
spec 12446 17 12447
spec 12389 5 12448
spec 12333 51 12449
= 7 127
imp 12451 89
all 12452
imp 12453 89
imp 12454 2378
= 1505 127
imp 1652 2388
imp 12457 89
imp 12458 89
imp 12456 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 848 12473
imp 12474 89
imp 12455 12475
imp 12476 89
subst 12477 112 17 2994 2994
mp 12278 12450 12478
spec 2179 17 2994
mp 12256 12479 12480
subst 8494 5 51 12481 8525
= 428 51
imp 2071 191
imp 2005 12484
spec 10903 168 10904
spec 12485 1 12486
= 7 238
imp 12488 89
all 12489
imp 12490 89
subst 4771 112 17 2994 4972
spec 92 168 2994
subst 12491 17 112 12492 12493
mp 2184 12487 12494
mp 2250 12495 2994
subst 2997 1 0 12496 3017
add0 51
law 12498
subst 12483 0 1 12497 12499
subst 12222 51 5 12482 12500
refl 8
law 12502
subst 12221 8 51 12501 12503
imp 12491 1615
= 2011 127
imp 2047 1682
imp 12507 89
imp 12508 89
imp 1652 12509
imp 12510 89
imp 12511 89
imp 12506 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 5745 12526
imp 12527 89
imp 12505 12528
imp 12529 89
= 261 193
refl 168
law 12532
subst 12531 17 112 12492 12533
spec 2179 168 2994
subst 12530 168 261 12534 12535
subst 10934 51 8 12504 12536
mp 2309 2994 12537
intro 12538
mp 12052 12220 12539
intro 12540
dne 12541
mp 2309 2994 12542
intro 12543
= 13 0
= 2 0
= 113 261
imp 12547 89
all 12548
imp 12549 89
imp 848 8564
imp 1499 12551
imp 108 7640
imp 10873 12553
all 12554
spec 125 261 2994
spec 12555 17 12556
spec 12552 168 12557
mp 1305 12558 2994
spec 102 17 2994
mp 12550 12559 12560
mp 2184 12487 12561
mp 2250 12562 2994
subst 2997 1 0 12563 3017
add0 0
law 12565
subst 12546 0 1 12564 12566
subst 12545 0 5 10909 12567
subst 12221 8 0 12568 12503
= 2073 5
imp 12570 89
all 12571
imp 12572 89
imp 12573 1890
= 8 241
imp 12575 89
all 12576
imp 12577 89
= 1892 1222
imp 2114 1950
imp 12580 89
imp 12581 89
imp 12579 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 12578 12596
imp 12597 89
imp 12574 12598
imp 12599 89
imp 12573 12600
spec 1973 261 2994
spec 12601 168 12602
mp 2255 12603 10981
subst 10934 0 8 12569 12604
mp 2309 2994 12605
intro 12606
mp 8560 12544 12607
intro 12608
dne 12609
intro 12610
intro 12611
gen 12612
gen 12613
gen 12614
gen 12615
mp 2315 12051 12616
intro 12617
= 169 17
imp 12619 89
all 12620
imp 12621 89
imp 12622 1615
= 25 17
imp 12624 89
all 12625
imp 12626 89
= 1177 240
imp 1249 1682
imp 12629 89
imp 12630 89
imp 1917 12631
imp 12632 89
imp 12633 89
imp 12628 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 12627 12648
imp 12649 89
imp 12623 12650
imp 12651 89
* 52 51
= 12653 1
= 11083 5
= 10998 17
= 1677 5
imp 12657 12256
imp 424 12658
imp 563 12659
imp 563 12660
imp 12656 12661
= 7699 112
imp 12282 1615
imp 1565 1682
imp 12665 89
imp 12666 89
imp 1348 12667
imp 12668 89
imp 12669 89
imp 12288 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12287 12684
imp 12685 89
imp 12664 12686
imp 12687 89
imp 1678 12688
imp 424 12689
imp 1495 12690
imp 11203 12691
imp 12663 12692
all 12693
= 7701 127
imp 12337 1615
imp 2778 1682
imp 12697 89
imp 12698 89
imp 1541 12699
imp 12700 89
imp 12701 89
imp 12343 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12342 12716
imp 12717 89
imp 12696 12718
imp 12719 89
imp 1678 12720
imp 424 12721
imp 1941 12722
imp 1652 12723
imp 12695 12724
all 12725
all 12726
= 2719 457
imp 12728 89
all 12729
imp 12730 89
imp 12731 1615
= 1030 457
imp 12733 89
all 12734
imp 12735 89
= 1035 935
imp 1112 1682
imp 12738 89
imp 12739 89
imp 2754 12740
imp 12741 89
imp 12742 89
imp 12737 12743
imp 12744 89
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12736 12757
imp 12758 89
imp 12732 12759
imp 12760 89
imp 1678 12761
imp 1146 12762
imp 1249 12763
imp 1917 12764
imp 12628 12765
all 12766
all 12767
all 12768
= 1023 494
imp 12770 89
all 12771
imp 12772 89
imp 12773 1028
= 3145 494
imp 12775 89
all 12776
imp 12777 89
= 3150 1036
imp 3211 1152
imp 12780 89
imp 12781 89
imp 1075 12782
imp 12783 89
imp 12784 89
imp 12779 12785
imp 12786 89
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12778 12799
imp 12800 89
imp 12774 12801
imp 12802 89
imp 1251 12803
imp 1146 12804
imp 1372 12805
imp 1214 12806
imp 12232 12807
all 12808
all 12809
all 12810
all 12811
= 3139 457
imp 12813 89
all 12814
imp 12815 89
imp 12816 1028
= 1030 902
imp 12818 89
all 12819
imp 12820 89
= 1035 1179
imp 3187 1155
imp 12823 89
imp 12824 89
imp 12822 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
imp 12821 12839
imp 12840 89
imp 12817 12841
imp 12842 89
imp 1251 12843
imp 1146 12844
imp 1249 12845
imp 1348 12846
imp 11490 12847
all 12848
all 12849
all 12850
all 12851
all 12852
spec 1609 5 2994
spec 12853 5 12854
spec 12812 51 12855
spec 12769 0 12856
spec 12727 1 12857
spec 12694 1 12858
spec 12662 51 12859
add0 5
law 12861
mp 12655 12860 12862
mp 984 12863 2994
mp 984 12864 2994
mp 584 12865 2994
* 7194 51
= 12867 1
= 12867 52
refl 12653
law 12870
subst 12869 52 1 7198 12871
subst 12868 52 1 7198 12872
mp 12654 12866 12873
mp 12652 2994 12874
intro 12875
gen 12876
mp 1016 11110 12877
intro 12878
dne 12879
gen 12880
mp 2180 12618 12881
intro 12882
imp 7912 7850
imp 2889 7858
imp 12885 89
imp 12886 89
imp 7953 12887
imp 12888 89
imp 12889 89
imp 7918 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 7917 12904
imp 12905 89
imp 12884 12906
imp 12907 89
= 7622 0
imp 8008 12909
+ 494 457
* 59 12911
= 12912 17
imp 12913 89
imp 1146 12914
imp 12915 89
imp 12916 89
imp 8063 12917
imp 12918 89
imp 12919 89
imp 8039 12920
imp 12921 89
imp 12922 89
imp 8015 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 8013 12937
imp 12938 89
imp 12910 12939
imp 12940 89
imp 12078 11373
+ 902 494
* 59 12943
= 12944 17
imp 12945 89
imp 1146 12946
imp 12947 89
imp 12948 89
imp 6635 12949
imp 12950 89
imp 12951 89
imp 8154 12952
imp 12953 89
imp 12954 89
imp 12084 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12083 12969
imp 12970 89
imp 12942 12971
imp 12972 89
* 241 1
* 1120 12974
* 12975 1892
= 12976 8672
s 8669
+ 12978 1
= 12979 4792
imp 12980 89
all 12981
imp 12982 89
+ 4797 8669
= 17 12984
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
imp 12983 12989
imp 12990 89
imp 12991 89
imp 11959 12992
imp 12993 89
imp 12994 89
imp 372 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
s 8670
+ 13004 1
= 13005 2201
imp 13006 89
all 13007
imp 13008 89
+ 2206 8670
= 17 13010
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
imp 13009 13015
imp 13016 89
imp 13017 89
imp 2198 13018
imp 13019 89
imp 13020 89
imp 372 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
+ 458 241
= 13030 1022
+ 1022 458
= 13032 1222
imp 2198 4857
imp 13034 89
imp 13035 89
imp 372 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
* 8672 1
* 13045 2115
= 13046 8669
= 2115 0
imp 9167 13048
+ 935 902
* 59 13050
= 13051 17
imp 13052 89
imp 1146 13053
imp 13054 89
imp 13055 89
imp 6730 13056
imp 13057 89
imp 13058 89
imp 9198 13059
imp 13060 89
imp 13061 89
imp 9174 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 9173 13076
imp 13077 89
imp 13049 13078
imp 13079 89
imp 13047 13080
imp 13044 13081
imp 9133 13082
imp 9160 13083
imp 13033 13084
+ 1222 1022
= 13086 1187
imp 2019 4899
imp 13088 89
imp 13089 89
imp 372 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
= 7853 8670
= 7852 0
imp 9233 13100
+ 1036 935
* 59 13102
= 13103 17
imp 13104 89
imp 1146 13105
imp 13106 89
imp 13107 89
imp 6841 13108
imp 13109 89
imp 13110 89
imp 9264 13111
imp 13112 89
imp 13113 89
imp 9240 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 9239 13128
imp 13129 89
imp 13101 13130
imp 13131 89
imp 13099 13132
imp 13098 13133
imp 2889 13134
imp 9323 13135
imp 13087 13136
all 13137
+ 1187 1222
= 13139 1321
= 400 2089
imp 13141 89
all 13142
imp 13143 89
+ 2094 112
= 17 13145
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 13144 13150
imp 13151 89
imp 13152 89
imp 2086 13153
imp 13154 89
imp 13155 89
imp 372 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
= 12911 0
imp 9336 13165
+ 1179 1036
* 59 13167
= 13168 17
imp 13169 89
imp 1146 13170
imp 13171 89
imp 13172 89
imp 6947 13173
imp 13174 89
imp 13175 89
imp 9378 13176
imp 13177 89
imp 13178 89
imp 9343 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
imp 9342 13193
imp 13194 89
imp 13166 13195
imp 13196 89
imp 12913 13197
imp 13164 13198
imp 8063 13199
imp 8039 13200
imp 13140 13201
all 13202
all 13203
= 12943 0
imp 9460 13205
+ 1084 1179
* 59 13207
= 13208 17
imp 13209 89
imp 1146 13210
imp 13211 89
imp 13212 89
imp 9527 13213
imp 13214 89
imp 13215 89
imp 9503 13216
imp 13217 89
imp 13218 89
imp 9468 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 9466 13233
imp 13234 89
imp 13206 13235
imp 13236 89
imp 12945 13237
imp 1146 13238
imp 6635 13239
imp 8154 13240
imp 12084 13241
all 13242
all 13243
all 13244
imp 9571 1028
imp 9639 1152
imp 13247 89
imp 13248 89
imp 9615 13249
imp 13250 89
imp 13251 89
imp 9579 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
all 13264
imp 13265 89
imp 9577 13266
imp 13267 89
imp 13246 13268
imp 13269 89
imp 1251 13270
imp 1146 13271
imp 6730 13272
imp 9198 13273
imp 9174 13274
all 13275
all 13276
all 13277
all 13278
= 1177 1048
= 9678 457
imp 13281 89
all 13282
imp 13283 89
imp 13284 1028
= 1030 3160
imp 13286 89
all 13287
imp 13288 89
= 1035 3866
imp 9725 1155
imp 13291 89
imp 13292 89
imp 13290 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13289 13307
imp 13308 89
imp 13285 13309
imp 13310 89
imp 1251 13311
imp 1146 13312
imp 1249 13313
imp 9264 13314
imp 13280 13315
all 13316
all 13317
all 13318
all 13319
all 13320
spec 1609 1022 2994
spec 13321 458 13322
spec 13279 1892 13323
spec 13245 241 13324
spec 13204 8672 13325
spec 13138 1120 13326
spec 13085 12974 13327
= 13032 1
+ 458 240
s 13330
+ 1022 457
s 13332
= 13333 193
refl 13331
law 13335
subst 13334 13330 494 2994 13336
+ 240 457
+ 51 13338
+ 51 13339
= 1 13333
= 13333 1
+ 13339 51
+ 457 494
+ 51 13344
+ 13345 51
= 13346 1
+ 13338 51
+ 51 13348
+ 13344 51
+ 51 13350
= 13351 428
= 13350 1
+ 240 7094
+ 457 428
+ 51 1030
= 13355 13356
+ 494 8
+ 5 3145
= 13358 13359
all 13360
spec 34 240 2994
spec 13361 51 13362
spec 13357 457 13363
+ 240 2492
+ 457 6100
= 13366 1030
refl 13365
law 13368
subst 13367 2492 7094 7100 13369
+ 13344 1
+ 457 3145
= 13371 13372
+ 3967 1
= 13374 13358
all 13375
spec 23 240 2994
spec 13376 457 13377
spec 13373 51 13378
subst 13353 13365 13354 13370 13379
subst 13353 13354 13339 13364 13380
refl 13349
law 13382
subst 13352 13348 13339 13381 13383
+ 13345 1
+ 51 13371
= 13385 13386
spec 9949 13338 9950
spec 13387 51 13388
subst 13347 13349 13340 13384 13389
s 13339
= 1 13346
+ 13339 0
s 13393
+ 13345 0
s 13395
= 13396 193
add0 13339
law 13398
refl 13394
law 13400
subst 13397 13393 13339 13399 13401
addS 13339 0
law 13403
subst 13347 13394 13391 13402 13404
refl 13343
law 13406
subst 13392 13343 13391 13405 13407
= 13332 1
+ 7094 240
+ 7190 457
= 13411 1
+ 51 7852
+ 51 12911
= 13414 428
spec 7098 240 7099
refl 13413
law 13417
subst 13415 7852 13338 13416 13418
+ 7190 1
+ 51 3145
= 13420 13421
spec 9949 457 9950
spec 13422 240 13423
subst 13412 13413 13339 13419 13424
= 13332 4487
refl 13330
law 13427
subst 13426 458 7094 7116 13428
subst 13409 13410 13339 13425 13429
subst 13334 13330 13339 13430 13336
subst 13342 13391 13343 13408 13431
subst 13342 13343 13340 13390 13432
subst 13341 13331 13340 13433 13336
+ 7094 4485
+ 7190 7094
= 13436 1
+ 457 4485
+ 51 13438
+ 494 7094
+ 51 13440
= 13441 428
= 13440 1
+ 494 428
= 13444 13421
+ 902 8
+ 5 3350
= 13446 13447
all 13448
spec 34 457 2994
spec 13449 51 13450
spec 13445 240 13451
subst 13443 13413 13339 13419 13452
refl 13439
law 13454
subst 13442 13438 13339 13453 13455
spec 13422 4485 13423
subst 13437 13439 13340 13456 13457
+ 7094 241
+ 7190 458
= 13460 13420
refl 13459
law 13462
subst 13461 241 4485 4509 13463
+ 1 458
= 13032 13465
refl 13030
law 13467
subst 13466 458 7094 7116 13468
subst 13329 13459 13435 13464 13469
subst 13329 13435 13340 13458 13470
subst 13329 13340 13331 13434 13471
subst 13329 13331 1022 13337 13472
mp 13031 13328 13473
mp 9133 13474 10097
spec 7562 5 7563
mp 1372 13476 2994
mp 13029 13475 13477
* 1187 112
s 13479
+ 13480 1
= 13481 2201
imp 13482 89
all 13483
imp 13484 89
+ 2206 13479
= 17 13486
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 13485 13491
imp 13492 89
imp 13493 89
imp 2198 13494
imp 13495 89
imp 13496 89
imp 372 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 9448 13505
spec 1013 240 2994
spec 13506 1 13507
mp 8585 13508 2994
mp 13003 13478 13509
* 8672 1120
* 13511 2115
= 13512 1
* 5 12974
* 13514 127
* 458 13515
* 1120 1
* 13517 112
* 241 13518
+ 13516 13519
* 17 1120
* 13521 240
* 1022 13522
* 8673 127
* 458 13524
+ 13523 13525
= 13526 1
+ 6174 5538
+ 6176 5906
= 13529 7626
= 1 902
= 1 13332
subst 13532 13330 494 2994 13428
refl 494
law 13534
subst 13531 494 13330 13533 13535
= 13529 1
+ 6189 4773
+ 17 13538
+ 17 13539
* 13331 17
* 13333 112
= 1 13542
= 13542 1
* 13340 17
+ 51 13345
* 13546 112
= 13547 1
* 13339 17
+ 5624 13549
* 13345 112
+ 7274 13551
= 13552 1
+ 17 13549
+ 112 13551
= 13555 113
= 13551 1
* 13338 17
+ 5624 13558
* 13344 112
+ 7274 13560
= 13561 1
+ 17 13558
+ 112 13560
= 13564 113
= 13560 1
+ 6548 4552
+ 8725 4517
= 13568 1
+ 6189 4552
+ 8700 4517
+ 8700 1
= 13571 13572
refl 13570
law 13574
subst 13573 4552 4773 4779 13575
= 13568 7283
refl 13567
law 13578
subst 13577 6548 6189 8731 13579
subst 13569 13570 13538 13576 13580
* 13344 1
+ 7231 4775
= 13582 13583
spec 8869 457 8870
spec 13584 17 13585
subst 13566 13567 13538 13581 13586
refl 13563
law 13588
subst 13565 13558 13538 13587 13589
+ 1 13560
= 13561 13591
refl 13559
law 13593
subst 13592 5624 17 7285 13594
subst 13562 13563 13539 13590 13595
* 13345 1
+ 55 13582
= 13597 13598
spec 7297 13338 7298
spec 13599 17 13600
subst 13557 13559 13539 13596 13601
refl 13554
law 13603
subst 13556 13549 13539 13602 13604
+ 1 13551
= 13552 13606
refl 13550
law 13608
subst 13607 5624 17 7285 13609
subst 13553 13554 13540 13605 13610
* 13546 1
+ 55 13597
= 13612 13613
spec 7297 13339 7298
spec 13614 17 13615
subst 13548 13550 13540 13611 13616
= 13542 2648
refl 13541
law 13619
subst 13618 13331 13340 13433 13620
subst 13544 13545 13540 13617 13621
subst 13543 13541 13540 13622 13620
+ 17 6189
+ 7217 13624
+ 112 8700
+ 7219 13626
= 13627 1
+ 4773 13624
+ 17 13629
+ 4869 13626
+ 112 13631
= 13632 113
= 13631 1
+ 4773 6189
+ 17 13635
+ 4869 8700
+ 112 13637
= 13638 113
+ 4869 1
+ 1 4869
= 13640 13641
spec 15 4773 2994
spec 13642 6189 13643
refl 13636
law 13645
subst 13639 13635 13538 13644 13646
+ 4869 113
+ 112 13640
= 13648 13649
* 127 902
+ 13651 8
+ 13651 1
+ 5 13653
= 13652 13654
all 13655
spec 34 4773 2994
spec 13656 17 13657
spec 13650 6189 13658
subst 13634 13636 13539 13647 13659
refl 13630
law 13661
subst 13633 13629 13539 13660 13662
+ 7219 1
= 13664 13649
+ 7259 1
= 13666 7742
all 13667
spec 23 17 2994
spec 13668 4773 13669
spec 13665 13624 13670
subst 13628 13630 13540 13663 13671
+ 7217 5538
+ 7219 5906
= 13674 13664
= 5906 1
* 4485 17
* 7094 112
= 13678 1
+ 5624 6548
+ 7274 8725
= 13681 1
+ 17 6548
+ 112 8725
= 13684 113
refl 13683
law 13686
subst 13685 6548 6189 8731 13687
+ 1 8725
= 13681 13689
refl 13680
law 13691
subst 13690 5624 17 7285 13692
subst 13682 13683 13624 13688 13693
* 7094 1
+ 55 7231
= 13695 13696
spec 7297 240 7298
spec 13697 17 13698
subst 13679 13680 13624 13694 13699
= 5906 2648
refl 5538
law 13702
subst 13701 241 4485 4509 13703
subst 13676 13677 13624 13700 13704
refl 13673
law 13706
subst 13675 5538 13624 13705 13707
+ 1 5906
= 13529 13709
refl 13528
law 13711
subst 13710 6174 7217 7306 13712
subst 13537 13673 13625 13708 13713
subst 13537 13625 13540 13672 13714
subst 13537 13540 13541 13623 13715
subst 13530 13330 494 13536 13716
* 1022 1
+ 13718 13525
= 13719 13529
= 1 13522
+ 457 241
= 13722 494
imp 3143 1028
imp 3187 12782
imp 13725 89
imp 13726 89
imp 3151 13727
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
imp 3149 13741
imp 13742 89
imp 13724 13743
imp 13744 89
imp 3412 9168
imp 3443 9204
imp 13747 89
imp 13748 89
imp 3295 13749
imp 13750 89
imp 13751 89
imp 3419 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 3417 13766
imp 13767 89
imp 13746 13768
imp 13769 89
+ 494 458
= 13771 902
* 70 240
= 13773 112
imp 13044 13774
imp 1348 13775
imp 9986 13776
imp 13772 13777
imp 13770 13778
imp 3773 9234
imp 3805 9270
imp 13781 89
imp 13782 89
imp 3684 13783
imp 13784 89
imp 13785 89
imp 3781 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 3779 13800
imp 13801 89
imp 13780 13802
imp 13803 89
+ 902 1022
= 13805 935
= 2380 127
imp 13098 13807
imp 2778 13808
imp 10179 13809
imp 13806 13810
imp 13804 13811
all 13812
imp 3981 9337
imp 4013 9384
imp 13815 89
imp 13816 89
imp 3893 13817
imp 13818 89
imp 13819 89
imp 3989 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
all 13832
imp 13833 89
imp 3987 13834
imp 13835 89
imp 13814 13836
imp 13837 89
+ 935 1222
= 13839 1036
imp 13164 6767
imp 1112 13841
imp 1075 13842
imp 13840 13843
imp 13838 13844
all 13845
all 13846
imp 4222 9461
imp 4254 9533
imp 13849 89
imp 13850 89
imp 4136 13851
imp 13852 89
imp 13853 89
imp 4230 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
imp 4228 13868
imp 13869 89
imp 13848 13870
imp 13871 89
imp 1146 1148
imp 3211 13873
imp 3187 13874
imp 3151 13875
imp 13872 13876
all 13877
all 13878
all 13879
imp 6286 1028
imp 6318 1152
imp 13882 89
imp 13883 89
imp 4341 13884
imp 13885 89
imp 13886 89
imp 6294 13887
imp 13888 89
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 6292 13901
imp 13902 89
imp 13881 13903
imp 13904 89
imp 3443 1252
imp 3295 13906
imp 3419 13907
imp 13905 13908
all 13909
all 13910
all 13911
all 13912
imp 6363 1028
imp 6405 1155
imp 13915 89
imp 13916 89
imp 6369 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 6368 13931
imp 13932 89
imp 13914 13933
imp 13934 89
= 1177 1047
imp 3684 1253
imp 13936 13937
imp 13935 13938
all 13939
all 13940
all 13941
all 13942
all 13943
spec 1262 494 2994
spec 13944 457 13945
spec 13913 127 13946
spec 13880 241 13947
spec 13847 17 13948
spec 13813 5 13949
spec 13779 12974 13950
mp 13745 13951 2994
= 13771 1
subst 13532 13330 13339 13430 13428
= 13771 3145
refl 13722
law 13956
subst 13955 241 4485 4509 13957
subst 13953 13438 13339 13453 13958
subst 13953 13339 13330 13954 13959
subst 13953 13330 494 2994 13960
mp 13723 13952 13961
mp 1348 13962 2994
mp 1372 13963 2994
mp 13003 13964 13509
refl 13515
law 13966
subst 13721 13515 17 13965 13967
* 458 1
+ 6176 13969
= 13970 13529
= 1 13524
= 13330 494
imp 6593 6764
imp 6635 6771
imp 13975 89
imp 13976 89
imp 3187 13977
imp 13978 89
imp 13979 89
imp 6600 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 6598 13994
imp 13995 89
imp 13974 13996
imp 13997 89
imp 6688 1028
imp 6730 1152
imp 14000 89
imp 14001 89
imp 3295 14002
imp 14003 89
imp 14004 89
imp 6695 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
all 14017
imp 14018 89
imp 6693 14019
imp 14020 89
imp 13999 14021
imp 14022 89
= 13332 902
* 13045 127
= 14025 112
imp 9448 14026
imp 9133 14027
imp 9986 14028
imp 14024 14029
imp 14023 14030
imp 6799 9168
imp 6841 9204
imp 14033 89
imp 14034 89
imp 3684 14035
imp 14036 89
imp 14037 89
imp 6806 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 6804 14052
imp 14053 89
imp 14032 14054
imp 14055 89
+ 1222 494
= 14057 935
= 1373 127
imp 7534 14059
imp 2889 14060
imp 10179 14061
imp 14058 14062
imp 14056 14063
all 14064
imp 6905 9234
imp 6947 9270
imp 14067 89
imp 14068 89
imp 3893 14069
imp 14070 89
imp 14071 89
imp 6912 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
all 14084
imp 14085 89
imp 6910 14086
imp 14087 89
imp 14066 14088
imp 14089 89
+ 1187 902
= 14091 1036
imp 10066 2381
imp 8063 14093
imp 1075 14094
imp 14092 14095
imp 14090 14096
all 14097
all 14098
= 4088 1514
imp 14100 89
all 14101
imp 14102 89
imp 14103 9337
= 3845 1084
imp 14105 89
all 14106
imp 14107 89
= 9467 1038
imp 9527 9384
imp 14110 89
imp 14111 89
imp 4136 14112
imp 14113 89
imp 14114 89
imp 14109 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 14108 14129
imp 14130 89
imp 14104 14131
imp 14132 89
imp 1146 6767
imp 6635 14134
imp 3187 14135
imp 6600 14136
imp 14133 14137
all 14138
all 14139
all 14140
= 4295 1085
imp 14142 89
all 14143
imp 14144 89
imp 14145 1028
= 4088 1047
imp 14147 89
all 14148
imp 14149 89
= 9578 3152
imp 4341 13249
imp 14152 89
imp 14153 89
imp 14151 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
all 14166
imp 14167 89
imp 14150 14168
imp 14169 89
imp 14146 14170
imp 14171 89
imp 6730 1252
imp 3295 14173
imp 6695 14174
imp 14172 14175
all 14176
all 14177
all 14178
all 14179
spec 13944 458 13945
spec 14180 112 14181
spec 14141 240 14182
spec 14099 17 14183
spec 14065 1120 14184
spec 14031 1 14185
mp 13998 14186 2994
mp 13973 14187 2994
mp 1348 14188 2994
mp 13029 14189 13477
mp 8585 14190 2994
refl 13518
law 14192
subst 13972 13518 17 14191 14193
subst 13971 17 13518 14194 13712
subst 13720 17 13515 13968 14195
subst 13527 13528 8672 13717 14196
* 1 2711
* 5 1854
* 1 14199
* 240 457
* 112 14201
* 5 14202
* 1 14203
* 5 8700
* 1 14205
* 1 6184
* 127 240
* 5 14208
* 1 14209
* 127 14201
* 5 14211
* 1 14212
* 5 5004
* 1 14214
+ 14213 14215
+ 14210 14216
+ 14207 14217
+ 14206 14218
+ 14204 14219
+ 14200 14220
+ 14198 14221
= 1 13526
+ 14204 14206
+ 14200 14224
+ 14198 14225
+ 14218 14226
* 17 14201
* 5 14228
* 457 494
* 240 14230
* 17 14231
* 5 14232
+ 14233 8681
+ 14229 14234
+ 8678 14235
* 17 5004
* 5 14237
* 127 14230
* 17 14239
* 5 14240
* 127 494
* 17 14242
* 5 14243
+ 14241 14244
+ 14238 14245
+ 6487 14246
+ 14236 14247
= 14248 1
+ 14206 14217
+ 14204 14250
+ 14200 14251
+ 14198 14252
+ 14207 14253
+ 14244 14235
+ 14241 14255
+ 14238 14256
+ 6487 14257
+ 8678 14258
= 14259 1
+ 14207 14252
+ 14198 14261
+ 8678 14257
+ 6487 14263
+ 6487 1
= 14264 14265
= 14263 1
+ 14207 14251
+ 14200 14268
+ 8678 14256
+ 14238 14270
+ 14238 1
= 14271 14272
= 14270 1
+ 14207 14250
+ 14204 14275
+ 8678 14255
+ 14241 14277
+ 14241 1
= 14278 14279
+ 14244 1
+ 8678 14281
+ 8678 1
+ 14244 14283
= 14282 14284
+ 8701 8
+ 5 8703
= 14286 14287
all 14288
spec 34 14207 2994
spec 14289 14206 14290
spec 14285 14217 14291
refl 14276
law 14293
subst 14280 14275 14219 14292 14294
+ 8678 14279
+ 14241 14283
= 14296 14297
spec 14289 14204 14290
spec 14298 14250 14299
subst 14274 14276 14220 14295 14300
refl 14269
law 14302
subst 14273 14268 14220 14301 14303
+ 8678 14272
+ 14238 14283
= 14305 14306
spec 14289 14200 14290
spec 14307 14251 14308
subst 14267 14269 14221 14304 14309
refl 14262
law 14311
subst 14266 14261 14221 14310 14312
+ 8678 14265
+ 6487 14283
= 14314 14315
spec 14289 14198 14290
spec 14316 14252 14317
subst 14260 14262 14222 14313 14318
+ 14217 14226
+ 14207 14320
+ 14235 14247
+ 8678 14322
= 14323 14283
= 14322 1
+ 14206 14216
+ 14204 14326
+ 14200 14327
+ 14198 14328
+ 14210 14329
+ 14244 14234
+ 14241 14331
+ 14238 14332
+ 6487 14333
+ 14229 14334
= 14335 1
+ 14210 14328
+ 14198 14337
+ 14229 14333
+ 6487 14339
= 14340 14265
= 14339 1
+ 14210 14327
+ 14200 14343
+ 14229 14332
+ 14238 14345
= 14346 14272
= 14345 1
+ 14210 14326
+ 14204 14349
+ 14229 14331
+ 14241 14351
= 14352 14279
+ 14229 14281
+ 14229 1
+ 14244 14355
= 14354 14356
* 112 14230
* 17 14358
+ 14359 8
+ 14359 1
+ 5 14361
= 14360 14362
all 14363
spec 34 14210 2994
spec 14364 14206 14365
spec 14357 14216 14366
refl 14350
law 14368
subst 14353 14349 14250 14367 14369
+ 14229 14279
+ 14241 14355
= 14371 14372
spec 14364 14204 14365
spec 14373 14326 14374
subst 14348 14350 14251 14370 14375
refl 14344
law 14377
subst 14347 14343 14251 14376 14378
+ 14229 14272
+ 14238 14355
= 14380 14381
spec 14364 14200 14365
spec 14382 14327 14383
subst 14342 14344 14252 14379 14384
refl 14338
law 14386
subst 14341 14337 14252 14385 14387
+ 14229 14265
+ 6487 14355
= 14389 14390
spec 14364 14198 14365
spec 14391 14328 14392
subst 14336 14338 14253 14388 14393
+ 14216 14226
+ 14210 14395
+ 14234 14247
+ 14229 14397
= 14398 14355
= 14397 1
+ 14206 14215
+ 14204 14401
+ 14200 14402
+ 14198 14403
+ 14213 14404
+ 14244 8681
+ 14241 14406
+ 14238 14407
+ 6487 14408
+ 14233 14409
= 14410 1
+ 14213 14403
+ 14198 14412
+ 14233 14408
+ 6487 14414
= 14415 14265
= 14414 1
+ 14213 14402
+ 14200 14418
+ 14233 14407
+ 14238 14420
= 14421 14272
= 14420 1
+ 14213 14401
+ 14204 14424
+ 14233 14406
+ 14241 14426
= 14427 14279
+ 14233 14281
+ 14233 1
+ 14244 14430
= 14429 14431
* 494 902
* 457 14433
* 112 14434
* 17 14435
+ 14436 8
+ 14436 1
+ 5 14438
= 14437 14439
all 14440
spec 34 14213 2994
spec 14441 14206 14442
spec 14432 14215 14443
refl 14425
law 14445
subst 14428 14424 14326 14444 14446
+ 14233 14279
+ 14241 14430
= 14448 14449
spec 14441 14204 14442
spec 14450 14401 14451
subst 14423 14425 14327 14447 14452
refl 14419
law 14454
subst 14422 14418 14327 14453 14455
+ 14233 14272
+ 14238 14430
= 14457 14458
spec 14441 14200 14442
spec 14459 14402 14460
subst 14417 14419 14328 14456 14461
refl 14413
law 14463
subst 14416 14412 14328 14462 14464
+ 14233 14265
+ 6487 14430
= 14466 14467
spec 14441 14198 14442
spec 14468 14403 14469
subst 14411 14413 14329 14465 14470
+ 14215 14226
+ 14213 14472
+ 8681 14247
+ 14233 14474
= 14475 14430
= 14474 1
+ 14215 14225
+ 14198 14478
+ 8681 14246
+ 6487 14480
= 14481 14265
= 14480 1
+ 14215 14224
+ 14200 14484
+ 8681 14245
+ 14238 14486
= 14487 14272
= 14486 1
+ 14215 14206
+ 14204 14490
+ 8681 14244
+ 14241 14492
= 14493 14279
+ 8681 1
+ 1 8681
= 14495 14496
spec 15 14215 2994
spec 14497 14206 14498
refl 14491
law 14500
subst 14494 14490 14401 14499 14501
+ 8681 14279
+ 14241 14495
= 14503 14504
* 112 8688
* 17 14506
+ 14507 8
+ 14507 1
+ 5 14509
= 14508 14510
all 14511
spec 34 14215 2994
spec 14512 14204 14513
spec 14505 14206 14514
subst 14489 14491 14402 14502 14515
refl 14485
law 14517
subst 14488 14484 14402 14516 14518
+ 8681 14272
+ 14238 14495
= 14520 14521
spec 14512 14200 14513
spec 14522 14224 14523
subst 14483 14485 14403 14519 14524
refl 14479
law 14526
subst 14482 14478 14403 14525 14527
+ 8681 14265
+ 6487 14495
= 14529 14530
spec 14512 14198 14513
spec 14531 14225 14532
subst 14477 14479 14404 14528 14533
refl 14473
law 14535
subst 14476 14472 14404 14534 14536
+ 14234 1
+ 14233 14495
= 14538 14539
+ 14436 5
+ 14541 1
= 14542 14437
all 14543
spec 23 14213 2994
spec 14544 14215 14545
spec 14540 14226 14546
subst 14400 14473 14405 14537 14547
subst 14400 14405 14329 14471 14548
refl 14396
law 14550
subst 14399 14395 14329 14549 14551
+ 14235 1
+ 14229 14538
= 14553 14554
+ 14359 5
+ 14556 1
= 14557 14360
all 14558
spec 23 14210 2994
spec 14559 14216 14560
spec 14555 14226 14561
subst 14325 14396 14330 14552 14562
subst 14325 14330 14253 14394 14563
refl 14321
law 14565
subst 14324 14320 14253 14564 14566
+ 14236 1
+ 8678 14553
= 14568 14569
+ 8701 5
+ 14571 1
= 14572 14286
all 14573
spec 23 14207 2994
spec 14574 14217 14575
spec 14570 14226 14576
subst 14249 14321 14254 14567 14577
subst 14249 14254 14222 14319 14578
+ 14218 13519
+ 14236 13525
= 14581 14568
= 13525 1
+ 14198 14206
* 4485 14584
+ 6487 14244
* 7094 14586
= 14587 1
+ 14200 14204
+ 14584 14589
+ 14238 14241
+ 14586 14591
= 14592 1
+ 14206 14589
+ 14198 14594
+ 14244 14591
+ 6487 14596
= 14597 14265
= 14596 1
+ 14206 14204
+ 14200 14600
+ 14244 14241
+ 14238 14602
= 14603 14272
+ 1 14244
= 14281 14605
spec 15 14206 2994
spec 14606 14204 14607
refl 14601
law 14609
subst 14604 14600 14224 14608 14610
+ 14244 14272
+ 14238 14281
= 14612 14613
* 240 902
* 112 14615
* 17 14616
+ 14617 8
+ 14617 1
+ 5 14619
= 14618 14620
all 14621
spec 34 14206 2994
spec 14622 14200 14623
spec 14614 14204 14624
subst 14599 14601 14225 14611 14625
refl 14595
law 14627
subst 14598 14594 14225 14626 14628
+ 14586 1
+ 6487 14281
= 14630 14631
* 17 1854
+ 14633 5
+ 14634 1
+ 14633 8
= 14635 14636
all 14637
spec 23 14198 2994
spec 14638 14206 14639
spec 14632 14589 14640
subst 14593 14595 14226 14629 14641
* 51 14584
* 240 14584
+ 14643 14644
* 51 14586
* 457 14586
+ 14646 14647
= 14648 1
+ 14584 14644
+ 14586 14647
= 14651 14630
= 14647 1
* 240 14198
* 240 14206
+ 14654 14655
* 457 6487
* 457 14244
+ 14657 14658
= 14659 1
+ 14200 14655
+ 14238 14658
= 14662 14272
= 14658 1
* 240 14205
* 1 14665
* 457 14243
* 5 14667
= 14668 59
= 14667 1
* 240 8700
* 5 14671
* 457 14242
* 17 14673
= 14674 70
= 14673 1
* 1854 457
* 5004 1
* 127 7231
= 14678 14679
* 8756 1
* 240 59
= 14681 14682
all 14683
spec 86 112 2994
spec 14684 240 14685
spec 14680 457 14686
* 6532 457
* 457 127
* 14689 494
= 14690 4776
spec 8729 112 8730
refl 14688
law 14693
subst 14691 6532 1854 14692 14694
= 1 14690
* 14689 1
* 457 7180
= 14697 14698
spec 8742 112 8743
spec 14699 457 14700
subst 14696 14688 14671 14701 14694
subst 14676 14688 14677 14695 14702
subst 14676 14677 14202 14687 14703
refl 14672
law 14705
subst 14675 14671 14202 14704 14706
* 1790 8700
spec 8753 8700 8754
* 8756 8700
* 4552 14242
* 1 14242
= 14711 14712
refl 14710
law 14714
subst 14713 8756 1790 8761 14715
= 1 14711
spec 8768 8700 8769
subst 14717 14710 14665 14718 14715
subst 14670 14710 14708 14716 14719
subst 14670 14708 14672 14709 14720
subst 14670 14672 14203 14707 14721
refl 14666
law 14723
subst 14669 14665 14203 14722 14724
* 5327 14205
* 1757 1
* 5 7231
= 14727 14728
spec 85 240 7151
spec 14729 14205 14730
* 6188 14205
* 6559 14243
* 1 14243
= 14733 14734
spec 8729 1 8730
refl 14732
law 14737
subst 14735 6188 5327 14736 14738
= 1 14733
spec 8742 1 8743
spec 6562 14205 14741
subst 14740 14732 14655 14742 14738
subst 14664 14732 14726 14739 14743
subst 14664 14726 14666 14731 14744
subst 14664 14666 14204 14725 14745
refl 14661
law 14747
subst 14663 14655 14204 14746 14748
+ 1 14658
= 14659 14750
= 14657 1
* 240 2711
* 1 14753
* 457 6486
* 5 14755
= 14756 59
= 14755 1
* 5 6532
* 17 14689
= 14760 70
refl 14759
law 14762
subst 14761 6532 1854 14692 14763
* 1790 112
spec 8753 112 8754
* 8756 112
* 4552 127
= 14768 5293
refl 14767
law 14770
subst 14769 8756 1790 8761 14771
= 1 14768
spec 8768 112 8769
subst 14773 14767 14753 14774 14771
subst 14758 14767 14765 14772 14775
subst 14758 14765 14759 14766 14776
subst 14758 14759 14199 14764 14777
refl 14754
law 14779
subst 14757 14753 14199 14778 14780
* 5327 2711
spec 14729 2711 14730
* 6188 2711
* 6559 6486
* 1 6486
= 14785 14786
refl 14784
law 14788
subst 14787 6188 5327 14736 14789
= 1 14785
spec 6562 2711 14741
subst 14791 14784 14654 14792 14789
subst 14752 14784 14782 14790 14793
subst 14752 14782 14754 14783 14794
subst 14752 14754 14200 14781 14795
refl 14656
law 14797
subst 14751 14654 14200 14796 14798
subst 14660 14661 14589 14749 14799
* 457 14265
+ 14657 7231
= 14801 14802
spec 8903 14198 8904
spec 14803 14206 14804
subst 14653 14656 14589 14800 14805
refl 14650
law 14807
subst 14652 14644 14589 14806 14808
+ 1 14647
= 14648 14810
= 14646 1
* 51 14198
* 51 14206
+ 14813 14814
* 51 6487
* 51 14244
+ 14816 14817
= 14818 1
+ 14198 14814
+ 6487 14817
= 14821 14265
spec 56 14206 2994
refl 14820
law 14824
subst 14822 14814 14206 14823 14825
+ 1 14817
= 14818 14827
spec 56 14198 2994
refl 14815
law 14830
subst 14828 14813 14198 14829 14831
subst 14819 14820 14584 14826 14832
* 51 14265
+ 14816 55
= 14834 14835
* 51 8
+ 358 55
= 14837 14838
all 14839
spec 74 51 2994
spec 14840 14198 14841
spec 14836 14206 14842
subst 14812 14815 14584 14833 14843
refl 14645
law 14845
subst 14811 14643 14584 14844 14846
subst 14649 14650 14590 14809 14847
spec 13697 14584 13698
subst 14588 14645 14590 14848 14849
subst 14588 14590 14226 14642 14850
* 4485 13518
* 7094 13524
= 14853 13695
= 13524 1
* 1 1757
+ 64 14856
* 14857 112
* 8941 127
= 14859 1
* 64 112
* 14856 112
+ 14861 14862
* 8707 127
+ 6490 14864
= 14865 1
+ 14198 14862
+ 6487 14864
= 14868 14265
= 14864 1
* 1757 112
* 1 14871
* 8706 127
* 5 14873
= 14874 59
= 14873 1
* 5 8725
* 494 127
* 17 14878
= 14879 70
spec 4777 112 4778
refl 14877
law 14882
subst 14880 8725 8700 14881 14883
spec 10691 112 10692
subst 14876 14877 14205 14884 14885
refl 14872
law 14887
subst 14875 14871 14205 14886 14888
* 8707 1
* 5 10689
= 14890 14891
spec 85 1757 7151
spec 14892 112 14893
subst 14870 14872 14206 14889 14894
refl 14867
law 14896
subst 14869 14862 14206 14895 14897
+ 1 14864
= 14865 14899
* 3364 1
* 5 70
= 14901 14902
spec 85 5 7151
spec 14903 112 14904
refl 14863
law 14906
subst 14900 14861 14198 14905 14907
subst 14866 14867 14584 14898 14908
* 8941 1
+ 14901 14890
= 14910 14911
+ 3374 5
* 14913 1
+ 6491 59
= 14914 14915
all 14916
spec 80 64 2994
spec 14917 14856 14918
spec 14912 112 14919
subst 14860 14863 14584 14909 14920
= 13524 5293
= 8673 1
+ 5 1757
* 14924 1
= 9013 1
+ 59 14727
= 9018 1
+ 64 14727
= 9022 3365
= 9017 1
* 5 5347
= 9026 1
* 64 457
spec 14903 457 14904
= 9031 4776
= 70 7128
spec 66 5 2994
spec 14937 1 14938
refl 2380
law 14940
subst 14936 59 64 14939 14941
= 1 9031
spec 6497 1 6498
spec 84 457 14944
subst 14943 2380 14932 14945 14941
subst 14933 2380 14934 14942 14946
subst 14933 14934 14856 14935 14947
= 9042 70
refl 14728
law 14950
subst 14949 7231 5347 7236 14951
spec 10691 1 10692
subst 14931 14728 14932 14952 14953
subst 14931 14932 14856 14948 14954
refl 14929
law 14956
subst 14930 14727 14856 14955 14957
+ 1 9017
= 9018 14959
refl 14927
law 14961
subst 14960 59 64 14939 14962
subst 14928 14929 14857 14958 14963
* 9012 1
+ 70 10689
= 14965 14966
spec 8404 1757 8405
spec 14967 1 14968
subst 14926 14927 14857 14964 14969
= 8673 64
= 8672 1
* 7094 5
= 9068 1
+ 358 6559
= 9071 1
+ 5 6559
= 9074 25
refl 14977
law 14979
subst 14978 6559 1757 10698 14980
+ 1 8781
= 9071 14982
spec 56 5 2994
refl 14975
law 14985
subst 14983 358 5 14984 14986
subst 14976 14977 14924 14981 14987
spec 7292 5 7299
subst 14974 14975 14924 14988 14989
= 8672 7128
refl 1120
law 14992
subst 14991 458 7094 7116 14993
subst 14972 14973 14924 14990 14994
refl 13517
law 14996
subst 14971 1120 14924 14995 14997
subst 14923 14925 14857 14970 14998
subst 14922 13517 14857 14999 14193
subst 14855 14858 14584 14921 15000
refl 14852
law 15002
subst 14854 13518 14584 15001 15003
* 1 13524
= 13525 15005
refl 13519
law 15007
subst 15006 241 4485 4509 15008
subst 14583 14852 14585 15004 15009
subst 14583 14585 14226 14851 15010
refl 14580
law 15012
subst 14582 13519 14226 15011 15013
+ 1 13525
= 13526 15015
= 13523 1
+ 14207 14210
* 7094 15018
+ 8678 14229
* 7190 15020
= 15021 1
+ 15018 14216
+ 15020 1
+ 8678 14355
= 15024 15025
spec 14574 14210 14575
spec 15026 14216 15027
* 51 15018
* 457 15018
+ 15029 15030
* 51 15020
* 494 15020
+ 15032 15033
= 15034 1
+ 15018 15030
+ 15020 15033
= 15037 15024
= 15033 1
+ 14215 14213
spec 14497 14213 14498
* 457 14207
* 457 14210
+ 15042 15043
* 494 8678
* 494 14229
+ 15045 15046
= 15047 1
+ 14215 15043
+ 8681 15046
= 15050 14495
= 15046 1
* 457 14209
* 1 15053
* 494 14228
* 5 15055
= 15056 59
= 15055 1
* 457 14208
* 5 15059
* 494 14201
* 17 15061
= 15062 70
= 15061 1
* 457 240
* 127 15065
* 494 457
* 240 15067
= 15068 6188
spec 4777 240 4778
refl 15066
law 15071
subst 15069 15065 14201 15070 15072
* 5004 240
* 8679 1
* 240 4775
= 15075 15076
spec 6563 457 6564
spec 15077 240 15078
* 14689 240
* 8963 457
= 15081 5347
spec 4777 127 4778
refl 15080
law 15084
subst 15082 14689 5004 15083 15085
= 1 15081
* 8963 1
* 494 6188
= 15088 15089
spec 10678 127 10679
spec 15090 240 15091
subst 15087 15080 15059 15092 15085
subst 15064 15080 15074 15086 15093
subst 15064 15074 15066 15079 15094
subst 15064 15066 14211 15073 15095
refl 15060
law 15097
subst 15063 15059 14211 15096 15098
* 1757 14208
spec 10691 14208 10692
* 6559 14208
* 8781 14201
* 1 14201
= 15103 15104
refl 15102
law 15106
subst 15105 6559 1757 10698 15107
= 1 15103
spec 10705 14208 10706
subst 15109 15102 15053 15110 15107
subst 15058 15102 15100 15108 15111
subst 15058 15100 15060 15101 15112
subst 15058 15060 14212 15099 15113
refl 15054
law 15115
subst 15057 15053 14212 15114 15116
* 5347 14209
* 1821 1
* 5 4775
= 15119 15120
spec 85 457 7151
spec 15121 14209 15122
* 7231 14209
* 7233 14228
* 1 14228
= 15125 15126
refl 15124
law 15128
subst 15127 7231 5347 7236 15129
= 1 15125
spec 10678 1 10679
spec 8741 14209 15132
subst 15131 15124 15043 15133 15129
subst 15052 15124 15118 15130 15134
subst 15052 15118 15054 15123 15135
subst 15052 15054 14213 15117 15136
refl 15049
law 15138
subst 15051 15043 14213 15137 15139
+ 1 15046
= 15047 15141
= 15045 1
* 457 6184
* 1 15144
* 494 6189
* 5 15146
= 15147 59
= 15146 1
* 5 14689
= 8964 70
refl 15150
law 15152
subst 15151 14689 5004 15083 15153
* 1757 127
spec 10691 127 10692
* 6559 127
* 8781 240
= 15158 5327
refl 15157
law 15160
subst 15159 6559 1757 10698 15161
= 1 15158
spec 10705 127 10706
subst 15163 15157 15144 15164 15161
subst 15149 15157 15155 15162 15165
subst 15149 15155 15150 15156 15166
subst 15149 15150 14214 15154 15167
refl 15145
law 15169
subst 15148 15144 14214 15168 15170
* 5347 6184
spec 15121 6184 15122
* 7231 6184
* 7233 6189
* 1 6189
= 15175 15176
refl 15174
law 15178
subst 15177 7231 5347 7236 15179
= 1 15175
spec 8741 6184 15132
subst 15181 15174 15042 15182 15179
subst 15143 15174 15172 15180 15183
subst 15143 15172 15145 15173 15184
subst 15143 15145 14215 15171 15185
refl 15044
law 15187
subst 15142 15042 14215 15186 15188
subst 15048 15049 15040 15140 15189
* 494 14283
+ 15045 4775
= 15191 15192
* 902 8
+ 4559 8786
= 15194 15195
all 15196
spec 74 457 2994
spec 15197 14207 15198
spec 15193 14210 15199
subst 15039 15044 15040 15190 15200
subst 15039 15040 14216 15041 15201
refl 15036
law 15203
subst 15038 15030 14216 15202 15204
+ 1 15033
= 15034 15206
= 15032 1
* 51 14207
* 51 14210
+ 15209 15210
* 51 8678
* 51 14229
+ 15212 15213
= 15214 1
+ 14207 15210
+ 8678 15213
= 15217 14283
spec 56 14210 2994
refl 15216
law 15220
subst 15218 15210 14210 15219 15221
+ 1 15213
= 15214 15223
spec 56 14207 2994
refl 15211
law 15226
subst 15224 15209 14207 15225 15227
subst 15215 15216 15018 15222 15228
* 51 14283
+ 15212 55
= 15230 15231
spec 14840 14207 14841
spec 15232 14210 15233
subst 15208 15211 15018 15229 15234
refl 15031
law 15236
subst 15207 15029 15018 15235 15237
subst 15035 15036 15023 15205 15238
spec 7292 15018 7299
subst 15022 15031 15023 15239 15240
subst 15022 15023 14218 15028 15241
* 7094 13515
* 7190 13522
= 15244 7290
= 13522 1
* 1 1790
+ 64 15247
* 15248 127
+ 3364 10478
* 15250 240
= 15251 1
* 64 127
* 15247 127
+ 15253 15254
* 10478 240
+ 8946 15256
= 15257 1
+ 14207 15254
+ 8678 15256
= 15260 14283
= 15256 1
* 1790 127
* 1 15263
* 4773 240
* 5 15265
= 15266 59
= 15265 1
* 5 6186
* 17 15065
= 15270 70
spec 8729 127 8730
refl 15269
law 15273
subst 15271 6186 14208 15272 15274
spec 8753 127 8754
subst 15268 15269 14209 15275 15276
refl 15264
law 15278
subst 15267 15263 14209 15277 15279
* 10478 1
* 5 7222
= 15281 15282
spec 85 1790 7151
spec 15283 127 15284
subst 15262 15264 14210 15280 15285
refl 15259
law 15287
subst 15261 15254 14210 15286 15288
+ 1 15256
= 15257 15290
spec 14903 127 14904
refl 15255
law 15293
subst 15291 15253 14207 15292 15294
subst 15258 15259 15018 15289 15295
* 15250 1
+ 14901 15281
= 15297 15298
spec 14917 15247 14918
spec 15299 127 15300
subst 15252 15255 15018 15296 15301
= 13522 5327
= 13521 1
+ 1 5327
* 5 15305
* 17 14924
= 15307 1
* 5 5327
+ 59 15309
* 17 1757
+ 69 15311
= 15312 1
+ 64 15309
+ 3364 15311
= 15315 3365
= 15311 1
* 64 240
spec 14903 240 14904
= 8663 5347
refl 1373
law 15321
subst 15320 59 64 14939 15322
= 1 8663
spec 84 240 14944
subst 15324 1373 15309 15325 15322
subst 15317 1373 15318 15323 15326
subst 15317 15318 15247 15319 15327
refl 15314
law 15329
subst 15316 15309 15247 15328 15330
+ 1 15311
= 15312 15332
refl 15310
law 15334
subst 15333 59 64 14939 15335
subst 15313 15314 15248 15331 15336
spec 8389 1 8390
spec 72 5327 15338
subst 15308 15310 15248 15337 15339
= 13521 70
= 1120 1
* 4485 1
= 14973 1
+ 55 6188
= 14975 1
+ 1 6188
= 14977 8
refl 15347
law 15349
subst 15348 6188 5327 14736 15350
+ 1 6559
= 14975 15352
spec 56 1 2994
refl 15345
law 15355
subst 15353 55 1 15354 15356
subst 15346 15347 15305 15351 15357
spec 13697 1 13698
subst 15344 15345 15305 15358 15359
= 1120 64
refl 12974
law 15362
subst 15361 241 4485 4509 15363
subst 15342 15343 15305 15360 15364
refl 13514
law 15366
subst 15341 12974 15305 15365 15367
subst 15304 15306 15248 15340 15368
subst 15303 13514 15248 15369 13967
subst 15246 15249 15018 15302 15370
refl 15243
law 15372
subst 15245 13515 15018 15371 15373
* 1 13522
= 13523 15375
refl 13516
law 15377
subst 15376 458 7094 7116 15378
subst 15017 15243 15019 15374 15379
subst 15017 15019 14218 15242 15380
refl 13520
law 15382
subst 15016 13516 14218 15381 15383
subst 13527 14580 14227 15014 15384
subst 13527 14227 14222 14579 15385
subst 14223 13520 14222 15386 15383
* 5 14201
* 1 15388
+ 15389 14856
+ 15247 15390
+ 64 15391
+ 112 127
* 15392 15393
* 17 14230
* 5 15395
+ 15396 8707
+ 10478 15397
+ 3364 15398
+ 127 240
* 15399 15400
= 15401 1
+ 14198 14207
+ 15403 14252
+ 6487 8678
+ 15405 14257
= 15406 1
+ 15405 1
= 15408 14315
spec 14638 14207 14639
spec 15409 14252 15410
subst 15407 14262 14222 14313 15411
* 64 15393
* 15391 15393
+ 15413 15414
* 3364 15400
* 15398 15400
+ 15416 15417
= 15418 1
+ 15403 15414
+ 15405 15417
= 15421 15408
= 15417 1
+ 14200 14210
+ 15424 14327
+ 14238 14229
+ 15426 14332
= 15427 1
+ 15426 1
= 15429 14381
* 112 8679
* 17 15431
+ 15432 5
+ 15433 1
+ 15432 8
= 15434 15435
all 15436
spec 23 14200 2994
spec 15437 14210 15438
spec 15430 14327 15439
subst 15428 14344 14252 14379 15440
* 15247 15393
* 15390 15393
+ 15442 15443
* 10478 15400
* 15397 15400
+ 15445 15446
= 15447 1
+ 15424 15443
+ 15426 15446
= 15450 15429
= 15446 1
+ 14204 14213
+ 15453 14401
+ 14241 14233
+ 15455 14406
= 15456 1
+ 15455 1
= 15458 14449
* 240 14433
* 112 15460
* 17 15461
+ 15462 5
+ 15463 1
+ 15462 8
= 15464 15465
all 15466
spec 23 14204 2994
spec 15467 14213 15468
spec 15459 14401 15469
subst 15457 14425 14327 14447 15470
* 15389 15393
* 14856 15393
+ 15472 15473
* 15396 15400
* 8707 15400
+ 15475 15476
= 15477 1
+ 15453 15473
+ 15455 15476
= 15480 15458
= 15476 1
* 14856 127
+ 14862 15483
+ 14864 8947
= 15485 1
+ 14206 15483
+ 14244 8947
= 15488 14281
= 8947 1
* 1 15155
= 8958 59
= 8957 1
subst 15493 15150 14214 15154 15156
refl 15491
law 15495
subst 15492 15155 14214 15494 15496
spec 14892 127 14893
subst 15490 15491 14215 15497 15498
refl 15487
law 15500
subst 15489 15483 14215 15499 15501
+ 1 8947
= 15485 15503
refl 15484
law 15505
subst 15504 14862 14206 14895 15506
subst 15486 15487 14401 15502 15507
* 8707 128
+ 14864 14890
= 15509 15510
* 8709 8
* 8709 5
+ 15513 8981
= 15512 15514
all 15515
spec 74 14856 2994
spec 15516 112 15517
spec 15511 127 15518
subst 15482 15484 14401 15508 15519
refl 15479
law 15521
subst 15481 15473 14401 15520 15522
+ 1 15476
= 15477 15524
= 15475 1
* 15389 112
* 15389 127
+ 15527 15528
* 15396 127
* 15396 240
+ 15530 15531
= 15532 1
+ 14204 15528
+ 14241 15531
= 15535 14279
= 15531 1
* 15388 127
* 1 15538
* 15395 240
* 5 15540
= 15541 59
= 15540 1
* 14201 127
* 5 15544
* 14230 240
* 17 15546
= 15547 70
= 15546 1
* 240 5004
* 457 8679
= 15551 1
* 14208 457
* 14201 1
* 240 7231
= 15554 15555
spec 6563 240 6564
spec 15556 457 15557
* 6186 457
* 15065 494
= 15560 4776
refl 15559
law 15562
subst 15561 6186 14208 15272 15563
= 1 15560
* 15065 1
* 457 6188
= 15566 15567
spec 8742 127 8743
spec 15568 457 15569
subst 15565 15559 15550 15570 15563
subst 15552 15559 15553 15564 15571
subst 15552 15553 14211 15558 15572
* 240 14689
* 457 8963
= 15575 7231
refl 15574
law 15577
subst 15576 14689 5004 15083 15578
* 14230 1
* 457 4775
= 15580 15581
spec 8742 457 8743
spec 15582 127 15583
subst 15549 15574 15550 15579 15584
subst 15549 15550 14211 15573 15585
refl 15545
law 15587
subst 15548 15544 14211 15586 15588
* 15395 1
* 17 15580
= 15590 15591
spec 6497 14201 6498
spec 15592 127 15593
subst 15543 15545 14212 15589 15594
refl 15539
law 15596
subst 15542 15538 14212 15595 15597
* 15396 1
* 5 15590
= 15599 15600
spec 85 15388 7151
spec 15601 127 15602
subst 15537 15539 14213 15598 15603
refl 15534
law 15605
subst 15536 15528 14213 15604 15606
+ 1 15531
= 15532 15608
= 15530 1
* 15388 112
* 1 15611
* 15395 127
* 5 15613
= 15614 59
= 15613 1
* 14201 112
* 5 15617
* 14230 127
* 17 15619
= 15620 70
= 15619 1
* 240 8725
* 457 14878
= 15624 7231
refl 15623
law 15626
subst 15625 8725 8700 14881 15627
spec 15582 112 15583
subst 15622 15623 14671 15628 15629
subst 15622 14671 14202 14704 15630
refl 15618
law 15632
subst 15621 15617 14202 15631 15633
spec 15592 112 15593
subst 15616 15618 14203 15634 15635
refl 15612
law 15637
subst 15615 15611 14203 15636 15638
spec 15601 112 15602
subst 15610 15612 14204 15639 15640
refl 15529
law 15642
subst 15609 15527 14204 15641 15643
subst 15533 15534 15453 15607 15644
* 15396 128
+ 15530 15599
= 15646 15647
* 112 14433
* 17 15649
* 15650 8
* 15650 5
* 15650 1
+ 15652 15653
= 15651 15654
all 15655
spec 74 15389 2994
spec 15656 112 15657
spec 15648 127 15658
subst 15526 15529 15453 15645 15659
refl 15474
law 15661
subst 15525 15472 15453 15660 15662
subst 15478 15479 15454 15523 15663
* 15397 1
+ 15599 14890
= 15665 15666
+ 15650 5
* 15668 1
+ 15653 59
= 15669 15670
all 15671
spec 80 15389 2994
spec 15672 14856 15673
spec 15667 15393 15674
subst 15452 15474 15454 15664 15675
subst 15452 15454 14327 15471 15676
refl 15449
law 15678
subst 15451 15443 14327 15677 15679
+ 1 15446
= 15447 15681
= 15445 1
* 15247 112
+ 15684 15254
* 10478 127
+ 15686 15256
= 15687 1
+ 14200 15254
+ 14238 15256
= 15690 14272
refl 15689
law 15692
subst 15691 15254 14210 15286 15693
= 15687 15290
= 15686 1
* 1 14765
* 4773 127
* 5 15698
= 15699 59
= 15698 1
subst 15701 14759 14199 14764 14766
refl 15697
law 15703
subst 15700 14765 14199 15702 15704
spec 15283 112 15284
subst 15696 15697 14200 15705 15706
refl 15685
law 15708
subst 15695 15684 14200 15707 15709
subst 15688 15689 15424 15694 15710
* 10478 128
+ 15686 15281
= 15712 15713
* 10485 8
* 10485 5
* 10485 1
+ 15716 15717
= 15715 15718
all 15719
spec 74 15247 2994
spec 15720 112 15721
spec 15714 127 15722
subst 15683 15685 15424 15711 15723
refl 15444
law 15725
subst 15682 15442 15424 15724 15726
subst 15448 15449 15425 15680 15727
* 15398 1
+ 15281 15665
= 15729 15730
+ 10485 5
* 15732 1
+ 15717 59
= 15733 15734
all 15735
spec 80 15247 2994
spec 15736 15390 15737
spec 15731 15393 15738
subst 15423 15444 15425 15728 15739
subst 15423 15425 14252 15441 15740
refl 15420
law 15742
subst 15422 15414 14252 15741 15743
+ 1 15417
= 15418 15745
= 15416 1
+ 14861 15253
+ 6490 8946
= 15749 1
+ 14198 15253
+ 6487 8946
= 15752 14265
refl 15751
law 15754
subst 15753 15253 14207 15292 15755
+ 1 8946
= 15749 15757
refl 15748
law 15759
subst 15758 14861 14198 14905 15760
subst 15750 15751 15403 15756 15761
* 3364 128
+ 6490 14901
= 15763 15764
* 3374 8
* 3374 5
+ 15767 6491
= 15766 15768
all 15769
spec 74 64 2994
spec 15770 112 15771
spec 15765 127 15772
subst 15747 15748 15403 15762 15773
refl 15415
law 15775
subst 15746 15413 15403 15774 15776
subst 15419 15420 15404 15744 15777
* 15399 1
+ 14901 15729
= 15779 15780
spec 14917 15391 14918
spec 15781 15393 15782
subst 15402 15415 15404 15778 15783
subst 15402 15404 14222 15412 15784
* 15392 1892
* 15399 2115
= 15787 15779
= 2436 9954
spec 15 127 2994
spec 15789 112 15790
refl 15786
law 15792
subst 15788 1892 15393 15791 15793
* 1 2115
= 13512 15795
= 13511 1
* 14924 15305
* 9012 14924
= 15799 1
+ 15248 15390
+ 15250 1
+ 10478 1
+ 3364 15803
= 15802 15804
+ 14913 1
+ 3374 8
= 15806 15807
all 15808
spec 23 64 2994
spec 15809 15247 15810
spec 15805 15390 15811
* 1757 15305
+ 15306 15813
* 8706 14924
+ 15307 15815
= 15816 1
+ 15248 15813
+ 15250 15815
= 15819 15802
= 15815 1
+ 14856 15389
+ 8707 1
+ 1 8707
= 15823 15824
spec 15 14856 2994
spec 15825 15389 15826
* 1757 5327
+ 14727 15828
* 8706 1757
+ 9017 15830
= 15831 1
+ 14856 15828
+ 8707 15830
= 15834 15823
= 15830 1
* 5 15104
* 5 14230
* 17 15838
= 15839 1
* 64 14201
spec 14903 14201 14904
* 59 14201
* 69 14230
* 1 14230
= 15844 15845
refl 15843
law 15847
subst 15846 59 64 14939 15848
= 1 15844
spec 84 14201 14944
subst 15850 15843 15837 15851 15848
subst 15840 15843 15841 15849 15852
subst 15840 15841 15389 15842 15853
* 457 5327
* 5 15855
* 494 1757
* 17 15857
= 15858 70
= 15857 1
* 1 15065
* 5 15067
= 15862 59
refl 15861
law 15864
subst 15863 15065 14201 15070 15865
* 5347 240
spec 15121 240 15122
* 7231 240
* 7233 457
= 15870 5347
refl 15869
law 15872
subst 15871 7231 5347 7236 15873
= 1 15870
spec 8741 240 15132
subst 15875 15869 15855 15876 15873
subst 15860 15869 15867 15874 15877
subst 15860 15867 15861 15868 15878
subst 15860 15861 15104 15866 15879
refl 15856
law 15881
subst 15859 15855 15104 15880 15882
spec 10691 5327 10692
subst 15836 15856 15837 15883 15884
subst 15836 15837 15389 15854 15885
refl 15833
law 15887
subst 15835 15828 15389 15886 15888
+ 1 15830
= 15831 15890
refl 15829
law 15892
subst 15891 14727 14856 14955 15893
subst 15832 15833 15822 15889 15894
* 8706 8
+ 9017 10689
= 15896 15897
* 5197 8
* 5197 5
+ 15900 8972
= 15899 15901
all 15902
spec 74 1757 2994
spec 15903 1 15904
spec 15898 5327 15905
subst 15821 15829 15822 15895 15906
subst 15821 15822 15390 15827 15907
refl 15818
law 15909
subst 15820 15813 15390 15908 15910
+ 1 15815
= 15816 15912
refl 15814
law 15914
subst 15913 15306 15248 15340 15915
subst 15817 15818 15801 15911 15916
spec 14967 15305 14968
subst 15800 15814 15801 15917 15918
subst 15800 15801 15392 15812 15919
* 14924 12974
* 9012 1120
= 15922 14965
refl 15921
law 15924
subst 15923 12974 15305 15365 15925
* 1 1120
= 13511 15927
refl 12975
law 15929
subst 15928 1120 14924 14995 15930
subst 15797 15921 15798 15926 15931
subst 15797 15798 15392 15920 15932
refl 12976
law 15934
subst 15796 12975 15392 15933 15935
subst 13513 15786 15394 15794 15936
subst 13513 15394 14222 15785 15937
subst 13513 14222 13520 15387 15938
subst 13513 13520 8672 14197 15939
mp 12977 13510 15940
mp 12973 2994 15941
intro 15942
gen 15943
mp 8587 8588 15944
intro 15945
dne 15946
mp 12941 2994 15947
intro 15948
gen 15949
mp 8587 8588 15950
intro 15951
dne 15952
mp 12908 2994 15953
intro 15954
gen 15955
mp 8587 8588 15956
intro 15957
dne 15958
intro 15959
intro 15960
intro 15961
gen 15962
gen 15963
gen 15964
gen 15965
gen 15966
mp 2153 12883 15967
intro 15968
mp 1891 2994 11096
spec 181 5 2994
imp 108 5735
imp 1267 15972
spec 5748 1 5749
spec 15973 5 15974
mp 186 15975 2994
mp 204 15976 2994
mp 12622 15971 15977
intro 15978
dne 15979
intro 15980
mp 1968 15970 15981
intro 15982
intro 15983
gen 15984
gen 15985
mp 1974 15969 15986
intro 15987
imp 2617 89
all 15989
imp 15990 89
imp 1887 15991
all 15992
imp 1786 89
all 15994
imp 15995 89
ind 1887
spec 15994 51 2994
spec 1819 1 2994
mp 1819 15998 15999
intro 16000
mp 15996 15997 16001
imp 2710 89
all 16003
imp 16004 89
spec 16003 7128 2994
s 8700
+ 16007 1
= 16008 2685
imp 16009 89
all 16010
imp 16011 89
+ 2690 8700
= 17 16013
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
imp 16012 16018
imp 16019 89
imp 16020 89
imp 2683 16021
imp 16022 89
imp 16023 89
imp 372 16024
imp 16025 89
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
imp 2647 16032
imp 895 3087
all 16034
all 16035
imp 16036 973
imp 16037 89
imp 16038 89
imp 372 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
imp 462 3087
all 16048
all 16049
= 5168 468
imp 16051 89
all 16052
imp 16053 89
+ 473 4869
= 17 16055
imp 16056 89
all 16057
imp 16058 89
imp 16059 89
imp 16054 16060
imp 16061 89
imp 16062 89
imp 16050 16063
imp 16064 89
imp 16065 89
imp 372 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 16047 16074
all 16075
spec 1883 17 2994
spec 16076 5 16077
spec 16033 1 16078
mp 1850 16079 2994
mp 1880 16006 16080
intro 16081
mp 16005 2994 16082
intro 16083
gen 16084
mp 1886 2994 16085
intro 16086
dne 16087
intro 16088
gen 16089
mp 15993 16002 16090
gen 16091
mp 1889 15988 16092
intro 16093
s 8679
+ 16095 1
= 16096 5040
imp 16097 89
all 16098
imp 16099 89
+ 5045 8679
= 17 16101
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 16100 16106
imp 16107 89
imp 16108 89
imp 5037 16109
imp 16110 89
imp 16111 89
imp 372 16112
imp 16113 89
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
all 16118
imp 16119 89
= 7 685
imp 16121 89
all 16122
imp 16123 89
* 1 685
+ 16125 5
= 457 16126
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
imp 16124 16131
imp 16132 89
imp 16133 307
imp 5034 16134
all 16135
all 16136
imp 16137 89
imp 16108 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
all 16144
imp 815 307
imp 2823 16146
all 16147
all 16148
imp 16149 89
imp 5117 16150
imp 16151 89
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
= 935 904
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
imp 901 16163
imp 16164 89
imp 16165 307
imp 895 16166
all 16167
all 16168
imp 16169 89
imp 891 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
all 16178
all 16179
spec 927 5 2994
spec 16180 1 16181
spec 925 261 16182
spec 16158 6486 16183
s 8688
+ 16185 1
= 16186 2829
imp 16187 89
all 16188
imp 16189 89
+ 2834 8688
= 17 16191
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 16190 16196
imp 16197 89
imp 16198 89
imp 5094 16199
imp 16200 89
imp 16201 89
imp 372 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
all 16208
imp 16209 89
s 10637
+ 16211 1
= 16212 4792
imp 16213 89
all 16214
imp 16215 89
+ 4797 10637
= 17 16217
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
imp 16216 16222
imp 16223 89
imp 16224 89
imp 4789 16225
imp 16226 89
imp 16227 89
imp 372 16228
imp 16229 89
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
all 16234
imp 16235 89
= 112 365
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
imp 363 16241
imp 16242 89
= 240 3111
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
imp 3110 16248
imp 16249 89
imp 5561 16250
imp 2823 16251
all 16252
all 16253
= 112 16191
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
imp 16190 16259
imp 16260 89
imp 16261 89
imp 16254 16262
imp 16263 89
imp 16264 89
imp 16243 16265
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
spec 16234 5 2994
spec 16268 1 2994
s 7274
= 357 16273
imp 16274 89
all 16275
imp 16276 89
* 1 16273
+ 16278 51
= 127 16279
imp 16280 89
all 16281
imp 16282 89
imp 16283 89
imp 16277 16284
imp 16285 89
= 428 458
imp 16287 89
all 16288
imp 16289 89
= 428 1022
imp 16291 89
all 16292
imp 16293 89
* 51 127
s 16295
= 7 16296
imp 16297 89
all 16298
imp 16299 89
* 1 16296
+ 16301 5
= 240 16302
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
imp 16300 16307
imp 16308 89
= 7 5625
imp 16310 89
all 16311
imp 16312 89
+ 5630 5
= 112 16314
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
imp 16313 16319
imp 16320 89
imp 16309 16321
imp 16294 16322
spec 16136 0 2994
spec 16323 51 16324
spec 432 240 2994
mp 16290 16325 16326
mp 16286 16327 2994
mp 372 2994 16328
= 5 494
imp 16330 89
* 380 240
s 16332
= 3074 16333
imp 16334 89
all 16335
imp 16336 89
* 1 16333
+ 16338 3072
= 457 16339
imp 16340 89
all 16341
imp 16342 89
imp 16343 89
imp 16337 16344
imp 16345 89
= 11946 1222
imp 16347 89
all 16348
imp 16349 89
= 11251 1187
imp 16351 89
all 16352
imp 16353 89
* 5682 457
s 16355
= 7 16356
imp 16357 89
all 16358
imp 16359 89
* 1 16356
+ 16361 5
= 494 16362
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
imp 16360 16367
imp 16368 89
* 5682 127
s 16370
= 7 16371
imp 16372 89
all 16373
imp 16374 89
* 1 16371
+ 16376 5
= 240 16377
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
imp 16375 16382
imp 16383 89
imp 16369 16384
imp 16354 16385
imp 911 16133
imp 4786 16387
all 16388
spec 16389 6 2994
spec 16386 8727 16390
= 11251 6
imp 16392 89
all 16393
imp 16394 89
imp 5735 16395
spec 175 6 2994
spec 16396 494 16397
mp 1116 16398 2994
mp 16350 16391 16399
= 400 935
imp 16401 89
all 16402
imp 16403 89
* 261 457
s 16405
= 7 16406
imp 16407 89
all 16408
imp 16409 89
* 1 16406
+ 16411 5
= 494 16412
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
imp 16410 16417
imp 16418 89
= 3106 16356
imp 16420 89
all 16421
imp 16422 89
+ 16361 3104
= 494 16424
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
imp 16423 16429
imp 16430 89
imp 16419 16431
imp 16404 16432
* 380 494
s 16434
= 4619 16435
imp 16436 89
all 16437
imp 16438 89
* 1 16435
+ 16440 4617
= 902 16441
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
imp 16439 16446
imp 16447 89
imp 911 16448
imp 1218 16449
all 16450
spec 16451 5 2994
spec 16433 1 16452
mp 1116 16453 2994
all 16389
imp 2195 945
all 16456
all 16457
= 400 1187
imp 16459 89
all 16460
imp 16461 89
imp 348 16419
imp 16462 16463
imp 16458 16464
* 168 935
s 16466
= 7 16467
imp 16468 89
all 16469
imp 16470 89
* 1 16467
+ 16472 5
= 1036 16473
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
imp 16471 16478
imp 16479 89
imp 16480 911
imp 2016 16481
all 16482
all 16483
imp 16133 911
imp 4786 16485
imp 16484 16486
all 16487
* 168 1036
s 16489
= 7 16490
imp 16491 89
all 16492
imp 16493 89
* 1 16490
+ 16495 5
= 1179 16496
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 16494 16501
imp 16502 89
imp 16503 944
imp 800 16504
all 16505
all 16506
imp 815 944
imp 952 16508
imp 16507 16509
all 16510
all 16511
* 168 1179
s 16513
= 7 16514
imp 16515 89
all 16516
imp 16517 89
* 1 16514
+ 16519 5
= 1084 16520
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
imp 16518 16525
imp 16526 89
= 1036 808
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
imp 806 16532
imp 16533 89
imp 16527 16534
imp 800 16535
all 16536
all 16537
= 902 856
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
imp 854 16543
imp 16544 89
imp 16545 16480
imp 952 16546
imp 16538 16547
all 16548
all 16549
all 16550
* 168 1084
s 16552
= 7 16553
imp 16554 89
all 16555
imp 16556 89
* 1 16553
+ 16558 5
= 1047 16559
imp 16560 89
all 16561
imp 16562 89
imp 16563 89
imp 16557 16564
imp 16565 89
imp 16566 815
imp 800 16567
all 16568
all 16569
imp 959 16503
imp 952 16571
imp 16570 16572
all 16573
all 16574
all 16575
all 16576
= 1076 937
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
imp 934 16582
imp 16583 89
imp 16584 815
imp 800 16585
all 16586
all 16587
= 1084 808
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
imp 806 16593
imp 16594 89
imp 959 16595
imp 952 16596
imp 16588 16597
all 16598
all 16599
all 16600
all 16601
all 16602
spec 968 240 2994
spec 16603 127 16604
spec 16577 112 16605
spec 16551 17 16606
spec 16512 1022 16607
spec 16488 5 16608
spec 16465 1 16609
mp 16455 16610 2994
mp 5034 16611 2994
mp 307 16612 2994
mp 16133 16454 16613
mp 16346 16400 16614
intro 16615
imp 2992 89
imp 16617 5735
imp 121 16618
spec 210 5 2994
spec 16619 494 16620
= 400 6
imp 16622 89
all 16623
imp 16624 89
imp 16625 121
spec 615 5 2994
spec 16626 494 16627
mp 5034 16628 2994
mp 3347 16621 16629
mp 16331 16630 2994
mp 1116 16616 16631
mp 3086 2994 16632
intro 16633
* 17 1036
s 16635
+ 16636 1
s 6
* 16638 127
s 16639
= 16637 16640
imp 16641 89
all 16642
imp 16643 89
* 1 16640
+ 16645 16635
= 240 16646
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
imp 16644 16651
imp 16652 89
subst 8494 5 494 2994 8525
* 2199 127
s 16655
= 3106 16656
imp 16657 89
all 16658
imp 16659 89
* 1 16656
+ 16661 3104
= 240 16662
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
imp 16660 16667
imp 16668 89
= 7 12978
imp 16670 89
all 16671
imp 16672 89
* 1 12978
+ 16674 5
= 127 16675
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
imp 16673 16680
imp 16681 89
= 1023 12978
imp 16683 89
all 16684
imp 16685 89
+ 16674 494
= 127 16687
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
imp 16686 16692
imp 16693 89
= 3139 13004
imp 16695 89
all 16696
imp 16697 89
* 1 13004
+ 16699 902
= 240 16700
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
imp 16698 16705
imp 16706 89
= 7 13004
imp 16708 89
all 16709
imp 16710 89
+ 16699 5
= 240 16712
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
imp 16711 16717
imp 16718 89
= 494 1
imp 16719 16720
imp 16707 16721
= 169 9108
imp 16723 89
all 16724
imp 16725 89
* 1 9108
+ 16727 17
= 457 16728
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 16726 16733
imp 16734 89
= 7 9108
imp 16736 89
all 16737
imp 16738 89
+ 16727 5
= 457 16740
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
imp 16739 16745
imp 16746 89
imp 16747 104
imp 16735 16748
all 16749
= 169 16406
imp 16751 89
all 16752
imp 16753 89
+ 16411 17
= 494 16755
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
imp 16754 16760
imp 16761 89
imp 16419 104
imp 16762 16763
all 16764
all 16765
= 902 329
imp 16767 89
all 16768
imp 16769 89
imp 16770 89
imp 327 16771
imp 16772 89
= 902 341
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
imp 340 16778
imp 16779 89
imp 16780 104
imp 16773 16781
all 16782
all 16783
all 16784
spec 354 112 2994
spec 16785 17 16786
spec 16766 494 16787
spec 16750 457 16788
spec 16722 1 16789
* 1222 240
s 16791
= 1023 16792
imp 16793 89
all 16794
imp 16795 89
* 1 16792
+ 16797 494
= 457 16798
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 16796 16803
imp 16804 89
= 3139 1222
imp 16806 89
all 16807
imp 16808 89
= 3249 1187
imp 16810 89
all 16811
imp 16812 89
* 1187 457
s 16814
= 7 16815
imp 16816 89
all 16817
imp 16818 89
* 1 16815
+ 16820 5
= 494 16821
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
imp 16819 16826
imp 16827 89
imp 16828 16719
imp 16813 16829
spec 16389 494 2994
spec 16830 457 16831
spec 92 1022 2994
mp 16809 16832 16833
mp 16805 16834 2994
mp 16694 16790 16835
= 169 729
imp 16837 89
all 16838
imp 16839 89
* 1 729
+ 16841 17
= 240 16842
imp 16843 89
all 16844
imp 16845 89
imp 16846 89
imp 16840 16847
imp 16848 89
subst 16849 5 494 2994 2994
mp 16682 16836 16850
subst 16669 457 1 16851 2994
subst 16653 494 5 16654 16852
mp 3086 2994 16853
intro 16854
mp 16331 16634 16855
intro 16856
dne 16857
intro 16858
intro 16859
gen 16860
gen 16861
mp 5037 2994 16862
mp 16108 16863 2994
intro 16864
mp 16111 16329 16865
intro 16866
mp 16114 16272 16867
intro 16868
mp 16270 16271 16869
intro 16870
intro 16871
mp 16137 2994 2994
intro 16873
intro 16874
mp 16139 2994 16875
intro 16876
dne 16877
mp 16137 16872 16878
intro 16879
mp 16108 2994 2994
intro 16881
intro 16882
mp 16139 2994 16883
intro 16884
dne 16885
mp 16108 16880 16886
intro 16887
mp 16140 16888 2994
mp 16236 2994 16889
intro 16890
gen 16891
mp 16142 2994 16892
intro 16893
dne 16894
mp 16210 2994 16895
intro 16896
gen 16897
mp 16145 16184 16898
intro 16899
dne 16900
intro 16901
mp 891 2994 2994
intro 16903
intro 16904
mp 1840 2994 16905
intro 16906
dne 16907
mp 891 16902 16908
intro 16909
mp 1839 2994 2994
intro 16911
intro 16912
mp 1840 2994 16913
intro 16914
dne 16915
mp 1839 16910 16916
intro 16917
mp 1841 2994 2994
intro 16919
intro 16920
mp 1843 2994 16921
intro 16922
dne 16923
mp 1841 16918 16924
intro 16925
mp 1843 2994 5980
intro 16927
dne 16928
mp 372 16926 16929
intro 16930
mp 1844 16931 2994
mp 16120 2994 16932
intro 16933
gen 16934
mp 1846 2994 16935
intro 16936
dne 16937
mp 5030 2994 16938
intro 16939
gen 16940
mp 1849 2994 16941
intro 16942
dne 16943
intro 16944
gen 16945
gen 16946
gen 16947
mp 1884 16094 16948
intro 16949
= 51 365
imp 16951 89
all 16952
imp 16953 89
imp 16954 89
imp 363 16955
imp 16956 89
= 51 300
imp 16958 89
all 16959
imp 16960 89
imp 16961 89
imp 298 16962
imp 16963 89
s 6184
+ 16965 1
= 16966 382
imp 16967 89
all 16968
imp 16969 89
+ 387 6184
= 51 16971
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
imp 16970 16976
imp 16977 89
imp 16964 16978
imp 376 16979
all 16980
all 16981
imp 16957 89
imp 16982 16983
imp 16984 89
imp 16985 89
imp 16957 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
spec 1817 51 2994
* 51 51
s 16993
= 357 16994
imp 16995 89
all 16996
imp 16997 89
* 1 16994
+ 16999 51
= 51 17000
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
imp 16998 17005
imp 17006 89
* 168 51
s 17008
= 7 17009
imp 17010 89
all 17011
imp 17012 89
* 1 17009
+ 17014 5
= 51 17015
imp 17016 89
all 17017
imp 17018 89
imp 17019 89
imp 17013 17020
imp 17021 89
s 2711
+ 17023 1
* 380 51
s 17025
= 17024 17026
imp 17027 89
all 17028
imp 17029 89
* 1 17026
+ 17031 2711
= 51 17032
imp 17033 89
all 17034
imp 17035 89
imp 17036 89
imp 17030 17037
imp 17038 89
imp 17022 17039
imp 376 17040
all 17041
all 17042
imp 17007 89
imp 17043 17044
imp 17045 89
imp 17046 89
imp 17007 17047
imp 17048 89
spec 16989 51 2994
+ 356 0
= 17051 16994
spec 16996 0 2994
= 17051 1
+ 51 51
= 1 16994
= 16994 1
= 1 17055
= 17055 1
+ 51 0
s 17060
= 17061 193
refl 17061
law 17063
subst 17062 17060 51 12499 17064
addS 51 0
law 17066
subst 17059 17061 356 17065 17067
refl 17055
law 17069
subst 17058 17055 356 17068 17070
= 16994 193
spec 56 51 2994
refl 16994
law 17074
subst 17072 16993 51 17073 17075
subst 17057 356 17055 17071 17076
subst 17056 16994 17055 17077 17075
+ 17055 0
add0 17055
law 17080
= 17051 11075
refl 17051
law 17083
subst 17082 356 17055 17071 17084
subst 17054 17079 17055 17081 17085
subst 17054 17055 16994 17078 17086
mp 17052 17053 17087
intro 17088
mp 16998 2994 17089
* 0 16994
+ 17091 51
= 51 17092
spec 17002 0 2994
= 1 17092
= 17092 1
+ 0 51
spec 3 51 2994
+ 1 51
= 17092 17099
= 17091 1
* 0 17055
spec 49 17055 2994
= 17091 48
refl 17091
law 17105
subst 17104 16994 17055 17077 17106
subst 17101 17102 0 17103 17107
refl 17092
law 17109
subst 17100 17091 0 17108 17110
subst 17096 17097 51 17098 17111
subst 17095 17092 51 17112 17110
mp 17093 17094 17113
intro 17114
mp 17004 17090 17115
intro 17116
mp 17007 2994 17117
= 2 17
imp 17119 89
all 17120
imp 17121 89
= 400 0
imp 17123 89
all 17124
imp 17125 89
imp 97 5735
imp 17126 17127
spec 5748 0 5749
spec 17128 5 17129
mp 376 17130 2994
spec 97 5 2994
mp 17122 17131 17132
mp 12622 15971 17133
intro 17134
dne 17135
intro 17136
intro 17137
gen 17138
gen 17139
mp 17043 2994 17140
mp 17007 17141 17117
intro 17142
mp 17046 17118 17143
intro 17144
mp 17049 17050 17145
intro 17146
mp 16991 16992 17147
intro 17148
gen 17149
mp 1820 16950 17150
intro 17151
= 5 51
= 17 51
= 239 5625
imp 17155 89
all 17156
imp 17157 89
+ 5630 127
= 112 17159
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
imp 17158 17164
imp 17165 89
imp 16321 12055
imp 17166 17167
= 169 16273
imp 17169 89
all 17170
imp 17171 89
+ 16278 17
= 127 17173
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
imp 17172 17178
imp 17179 89
= 7 16273
imp 17181 89
all 17182
imp 17183 89
+ 16278 5
= 127 17185
imp 17186 89
all 17187
imp 17188 89
imp 17189 89
imp 17184 17190
imp 17191 89
imp 17192 104
imp 17180 17193
all 17194
= 457 329
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
imp 327 17200
imp 17201 89
= 457 341
imp 17203 89
all 17204
imp 17205 89
imp 17206 89
imp 340 17207
imp 17208 89
imp 17209 104
imp 17202 17210
all 17211
all 17212
all 17213
spec 354 5 2994
spec 17214 1 17215
spec 352 0 17216
spec 17195 17 17217
spec 17168 51 17218
mp 412 17219 2994
mp 372 17220 2994
intro 17221
mp 412 2994 2994
intro 17223
intro 17224
mp 1776 2994 17225
intro 17226
dne 17227
mp 412 17222 17228
intro 17229
mp 1775 2994 2994
intro 17231
intro 17232
mp 1776 2994 17233
intro 17234
dne 17235
mp 1775 17230 17236
intro 17237
mp 1777 2994 2994
intro 17239
intro 17240
mp 1779 2994 17241
intro 17242
dne 17243
mp 1777 17238 17244
intro 17245
mp 1779 2994 5980
intro 17247
dne 17248
mp 372 17246 17249
intro 17250
mp 1780 17251 2994
mp 17154 2994 17252
intro 17253
gen 17254
mp 1782 2994 17255
intro 17256
dne 17257
mp 17153 2994 17258
intro 17259
gen 17260
mp 1785 2994 17261
intro 17262
dne 17263
intro 17264
gen 17265
gen 17266
mp 1789 17152 17267
intro 17268
imp 376 1615
= 1617 240
imp 1917 1685
imp 17272 89
imp 17273 89
imp 17271 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 17122 17288
imp 17289 89
imp 17270 17290
imp 17291 89
imp 17126 191
= 2 112
imp 17294 89
all 17295
imp 17296 89
= 1617 457
imp 1214 1720
imp 17299 89
imp 17300 89
imp 17298 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
imp 17312 89
all 17313
imp 17314 89
imp 17297 17315
imp 17316 89
imp 17293 17317
imp 17318 89
= 5 55
imp 17319 17320
imp 584 17321
imp 2972 17322
imp 3049 1460
imp 17324 89
imp 17325 89
imp 1676 17326
imp 17327 89
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
all 17332
imp 17333 89
imp 1741 1590
imp 1676 17335
imp 17334 17336
all 17337
= 1023 0
imp 17339 89
all 17340
imp 17341 89
imp 17342 191
= 2 494
imp 17344 89
all 17345
imp 17346 89
= 1617 1036
imp 1075 1720
imp 17349 89
imp 17350 89
imp 17348 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
all 17357
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
imp 17362 89
all 17363
imp 17364 89
imp 17347 17365
imp 17366 89
imp 17343 17367
imp 17368 89
imp 17369 1460
imp 17370 89
imp 17371 89
imp 1676 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 2961 1590
imp 1676 17381
imp 17380 17382
all 17383
all 17384
imp 12816 191
imp 3187 1437
imp 17387 89
imp 17388 89
imp 12822 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
imp 12821 17403
imp 17404 89
imp 17386 17405
imp 17406 89
imp 17407 1460
imp 17408 89
imp 17409 89
imp 1249 17410
imp 17411 89
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 11715 191
imp 2754 1568
imp 17420 89
imp 17421 89
imp 11721 17422
imp 17423 89
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
all 17428
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 11720 17436
imp 17437 89
imp 17419 17438
imp 17439 89
imp 17440 1590
imp 1495 17441
imp 17418 17442
all 17443
all 17444
all 17445
spec 1597 5 2994
spec 17446 0 17447
spec 17385 1 17448
spec 17338 51 17449
spec 17323 51 17450
mp 1753 17451 2994
mp 584 17452 2994
spec 1706 5 2994
mp 17292 17453 17454
subst 104 16993 51 17073 17455
intro 17456
gen 17457
gen 17458
mp 1756 17269 17459
intro 17460
* 55 51
= 17462 1
+ 0 5
= 17464 5
+ 0 17
= 17466 17
= 17462 5
imp 17126 1615
imp 1214 1685
imp 17470 89
imp 17471 89
imp 17298 17472
imp 17473 89
imp 17474 89
all 17475
imp 17476 89
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
imp 17297 17486
imp 17487 89
imp 17469 17488
imp 17489 89
imp 17468 17490
imp 528 17491
imp 584 17492
imp 563 17493
imp 17467 17494
= 1617 112
imp 1711 1615
imp 1348 1685
imp 17498 89
imp 17499 89
imp 1717 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
all 17506
imp 17507 89
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 1716 17514
imp 17515 89
imp 17497 17516
imp 17517 89
imp 1678 17518
imp 1146 17519
imp 1676 17520
imp 11203 17521
imp 17496 17522
all 17523
+ 0 127
= 17525 127
imp 2934 1615
imp 1541 1685
imp 17528 89
imp 17529 89
imp 2940 17530
imp 17531 89
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
imp 2939 17544
imp 17545 89
imp 17527 17546
imp 17547 89
imp 1678 17548
imp 6060 17549
imp 1676 17550
imp 1652 17551
imp 17526 17552
all 17553
all 17554
imp 3022 1615
imp 2754 1685
imp 17557 89
imp 17558 89
imp 3028 17559
imp 17560 89
imp 17561 89
all 17562
imp 17563 89
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
all 17568
imp 17569 89
imp 17570 89
all 17571
imp 17572 89
imp 3027 17573
imp 17574 89
imp 17556 17575
imp 17576 89
imp 1678 17577
imp 1146 17578
imp 1676 17579
imp 1917 17580
imp 17271 17581
all 17582
all 17583
all 17584
imp 17342 1028
imp 1676 1152
imp 17587 89
imp 17588 89
imp 1075 17589
imp 17590 89
imp 17591 89
imp 17348 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
all 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17347 17606
imp 17607 89
imp 17586 17608
imp 17609 89
imp 1251 17610
imp 1146 17611
imp 1676 17612
imp 1214 17613
imp 17298 17614
all 17615
all 17616
all 17617
all 17618
spec 12853 0 12854
spec 17619 51 17620
spec 17585 5 17621
spec 17555 1 17622
spec 17524 51 17623
spec 17495 1 17624
spec 3 5 2994
mp 17465 17625 17626
mp 984 17627 2994
mp 584 17628 2994
mp 984 17629 2994
* 358 51
= 17631 1
= 17631 52
refl 17462
law 17634
subst 17633 55 1 15354 17635
subst 17632 52 1 7198 17636
mp 17463 17630 17637
mp 17292 2994 17638
intro 17639
gen 17640
mp 1016 11110 17641
intro 17642
dne 17643
gen 17644
mp 1707 17461 17645
intro 17646
spec 181 457 2994
= 3139 5
imp 17649 89
all 17650
imp 17651 89
imp 3397 17652
imp 3143 17653
imp 108 7066
imp 6142 17655
all 17656
spec 125 458 2994
spec 17657 240 17658
spec 17654 457 17659
mp 1027 17660 2994
spec 1032 112 2994
mp 1178 17662 2994
intro 17663
mp 1034 17661 17664
mp 12773 17648 17665
intro 17666
dne 17667
intro 17668
mp 1029 2994 17669
+ 902 457
= 17671 935
imp 9448 6768
imp 17673 89
imp 17674 89
imp 2778 17675
imp 17676 89
imp 17677 89
imp 2754 17678
imp 17679 89
imp 17680 89
imp 17672 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
spec 1170 112 2994
+ 494 240
= 17694 902
= 1023 1516
imp 17696 89
all 17697
imp 17698 89
+ 1521 494
= 17 17700
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
imp 17699 17705
imp 17706 89
imp 17707 89
imp 1513 17708
imp 17709 89
imp 17710 89
imp 372 17711
imp 17712 89
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
all 17717
imp 17718 89
imp 13807 89
imp 8585 17720
imp 17721 89
imp 17722 89
imp 1565 17723
imp 17724 89
imp 17725 89
imp 17719 17726
imp 17727 89
imp 17728 89
imp 17695 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 17734 89
all 17735
imp 17736 89
spec 17690 17 2994
imp 13774 89
imp 6060 17739
imp 17740 89
imp 17741 89
imp 1214 17742
imp 17743 89
imp 17744 89
imp 6263 17745
imp 17746 89
imp 17747 89
imp 6584 17748
imp 17749 89
imp 17750 89
all 17751
imp 17752 89
spec 17735 5 2994
spec 17751 1 2994
mp 1178 2994 2994
mp 1214 2994 2994
mp 1249 2994 2994
mp 1146 2994 2994
mp 1251 17759 2994
intro 17760
mp 1271 17758 17761
intro 17762
mp 1274 17757 17763
intro 17764
mp 1277 17756 17765
intro 17766
mp 1280 17755 17767
intro 17768
mp 17753 17754 17769
intro 17770
mp 17737 17738 17771
intro 17772
mp 17692 17693 17773
intro 17774
intro 17775
mp 1173 17670 17776
intro 17777
intro 17778
intro 17779
intro 17780
intro 17781
intro 17782
gen 17783
gen 17784
gen 17785
gen 17786
gen 17787
gen 17788
gen 17789
mp 1610 17647 17790
intro 17791
= 64 6171
= 2719 1224
imp 17794 89
all 17795
imp 17796 89
+ 1229 457
= 17 17798
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
imp 17797 17803
imp 17804 89
imp 17805 89
imp 1221 17806
imp 17807 89
imp 17808 89
imp 372 17809
imp 17810 89
imp 17811 89
all 17812
imp 17813 89
imp 17814 89
all 17815
imp 17816 89
imp 9448 2992
imp 1214 17818
imp 7534 104
imp 1565 17820
all 17821
spec 567 240 2994
spec 17822 5 17823
spec 17819 112 17824
mp 1249 17825 2994
mp 17817 17826 2994
subst 8494 5 112 17827 8525
= 7180 6171
imp 1027 2378
imp 1112 2385
imp 17831 89
imp 17832 89
imp 1075 17833
imp 17834 89
imp 17835 89
imp 1037 17836
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
all 17848
imp 17849 89
imp 1034 17850
imp 17851 89
imp 17830 17852
imp 17853 89
imp 3235 104
imp 6216 17855
imp 3412 1306
imp 3443 1378
imp 17858 89
imp 17859 89
imp 3295 17860
imp 17861 89
imp 17862 89
imp 3419 17863
imp 17864 89
imp 17865 89
all 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 3417 17877
imp 17878 89
imp 17857 17879
imp 17880 89
imp 3467 104
imp 17881 17882
all 17883
imp 4444 1306
imp 3684 1381
imp 17886 89
imp 17887 89
imp 4450 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
all 17900
imp 17901 89
imp 4449 17902
imp 17903 89
imp 17885 17904
imp 17905 89
imp 4471 104
imp 17906 17907
all 17908
all 17909
spec 1432 457 2994
spec 17910 240 17911
spec 17884 1 17912
spec 17856 17 17913
mp 1458 17914 2994
mp 17854 17915 2994
subst 2997 1 17 17916 3017
refl 657
law 17918
subst 17829 17 1 17917 17919
subst 17793 112 5 17828 17920
subst 3405 59 657 17921 2994
intro 17922
mp 1459 2994 2994
intro 17924
intro 17925
mp 1461 2994 17926
intro 17927
dne 17928
mp 1459 17923 17929
intro 17930
mp 1458 2994 2994
intro 17932
intro 17933
mp 1461 2994 17934
intro 17935
dne 17936
mp 1458 17931 17937
intro 17938
mp 1462 2994 2994
intro 17940
intro 17941
mp 1464 2994 17942
intro 17943
dne 17944
mp 1462 17939 17945
intro 17946
intro 17758
intro 17948
mp 1464 2994 17949
intro 17950
dne 17951
mp 1249 17947 17952
intro 17953
mp 1465 17954 2994
mp 6099 2994 17955
intro 17956
gen 17957
mp 1467 2994 17958
intro 17959
dne 17960
mp 6064 2994 17961
intro 17962
gen 17963
mp 1470 2994 17964
intro 17965
dne 17966
intro 17967
intro 17968
intro 17969
gen 17970
gen 17971
gen 17972
gen 17973
gen 17974
mp 1598 17792 17975
intro 17976
= 127 112
= 240 127
= 457 240
* 457 193
* 240 193
= 17981 17982
* 494 193
= 17984 17981
= 494 457
imp 17985 17986
* 902 193
= 17988 221
= 902 5
imp 17989 17990
all 17991
spec 229 457 2994
spec 17992 240 17993
spec 17987 1 17994
= 4775 7231
* 494 657
= 17997 1
* 240 69
* 69 240
* 657 457
= 18001 1
* 457 657
= 1 18003
= 18003 1
= 18003 7231
refl 17999
law 18007
subst 18006 69 3364 6506 18008
subst 18005 8692 8678 8858 18009
subst 18004 17999 8678 18010 18008
= 18001 5347
refl 18000
law 18013
subst 18012 69 3364 6506 18014
subst 18002 8946 8678 8992 18015
subst 18002 8678 17999 18011 18016
= 1 18001
* 601 457
= 18019 127
imp 8585 18020
imp 9986 18021
imp 10179 18022
imp 10155 18023
imp 13804 18024
= 6766 240
imp 9448 18026
imp 1112 18027
imp 10237 18028
imp 10213 18029
imp 13838 18030
all 18031
imp 3211 9560
imp 3187 18033
imp 10271 18034
imp 13872 18035
all 18036
all 18037
imp 6286 9572
imp 6318 9645
imp 18040 89
imp 18041 89
imp 4341 18042
imp 18043 89
imp 18044 89
imp 6294 18045
imp 18046 89
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
all 18057
imp 18058 89
imp 6292 18059
imp 18060 89
imp 18039 18061
imp 18062 89
imp 3443 9670
imp 3295 18064
imp 3419 18065
imp 18063 18066
all 18067
all 18068
all 18069
spec 10386 240 10463
spec 18070 127 18071
spec 18038 112 18072
spec 18032 17 18073
spec 18025 5 18074
mp 13770 18075 2994
mp 10104 18076 2994
mp 9986 18077 2994
mp 1348 18078 2994
mp 1941 18079 2994
subst 18018 18000 112 18080 18014
subst 4772 18000 17999 18017 18081
subst 10597 112 17999 18082 10473
= 1 8666
subst 18084 8663 10478 10604 10602
= 17997 4775
* 457 69
refl 18087
law 18088
subst 18086 69 3364 6506 18089
subst 17998 10641 10478 10773 18090
subst 17998 10478 8663 18085 18091
subst 17998 8663 17999 18083 18092
subst 17996 69 193 2994 18093
mp 17983 17995 18094
mp 17980 2994 18095
intro 18096
gen 18097
mp 8600 8635 18098
intro 18099
dne 18100
mp 17979 2994 18101
intro 18102
gen 18103
mp 8593 8594 18104
intro 18105
dne 18106
mp 17978 2994 18107
intro 18108
gen 18109
mp 8587 8588 18110
intro 18111
dne 18112
mp 5438 2994 18113
intro 18114
gen 18115
mp 8587 8588 18116
intro 18117
dne 18118
mp 37 2994 18119
intro 18120
gen 18121
mp 1310 8573 18122
intro 18123
dne 18124
mp 104 2994 18125
intro 18126
spec 10869 1 10905
mp 1305 18128 2994
mp 1427 18129 2994
subst 2997 1 0 18130 3017
subst 2992 0 1 18131 10908
mp 104 2994 18132
intro 18133
mp 8560 18127 18134
intro 18135
dne 18136
intro 18137
intro 18138
gen 18139
gen 18140
gen 18141
gen 18142
mp 1433 17977 18143
intro 18144
mp 1268 2994 2994
intro 18146
intro 18147
mp 1295 2994 18148
intro 18149
dne 18150
mp 1267 18151 2994
intro 18152
intro 18153
gen 18154
gen 18155
gen 18156
mp 1301 18145 18157
intro 18158
mp 1173 2994 2994
intro 18160
intro 18161
mp 1175 2994 18162
intro 18163
dne 18164
mp 1034 18165 17664
= 18000 112
= 18001 127
* 6171 494
= 18169 240
* 6186 902
= 18171 457
* 15065 935
= 18173 1
= 1 494
= 3249 1050
imp 18176 89
all 18177
imp 18178 89
+ 1055 935
= 17 18180
imp 18181 89
all 18182
imp 18183 89
imp 18184 89
imp 18179 18185
imp 18186 89
imp 18187 89
imp 1045 18188
imp 18189 89
imp 18190 89
imp 372 18191
imp 18192 89
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
all 18197
imp 18198 89
= 3636 3162
imp 18200 89
all 18201
imp 18202 89
+ 3167 1036
= 17 18204
imp 18205 89
all 18206
imp 18207 89
imp 18208 89
imp 18203 18209
imp 18210 89
imp 18211 89
imp 3159 18212
imp 18213 89
imp 18214 89
imp 372 18215
imp 18216 89
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
all 18221
imp 18222 89
= 400 3162
imp 18224 89
all 18225
imp 18226 89
+ 3167 112
= 17 18228
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
imp 18227 18233
imp 18234 89
imp 18235 89
imp 3159 18236
imp 18237 89
imp 18238 89
imp 372 18239
imp 18240 89
imp 18241 89
all 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
imp 18247 16720
imp 18223 18248
= 400 3270
imp 18250 89
all 18251
imp 18252 89
+ 3275 112
= 17 18254
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
imp 18253 18259
imp 18260 89
imp 18261 89
imp 3267 18262
imp 18263 89
imp 18264 89
imp 372 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
all 18271
imp 18272 89
imp 18273 104
imp 3805 18274
all 18275
spec 567 1036 2994
spec 18276 457 18277
spec 18249 17 18278
mp 18199 18279 2994
mp 1075 18280 2994
refl 457
law 18282
subst 18175 457 17 18281 18283
* 5327 935
= 18285 112
= 1 457
= 3139 1087
imp 18288 89
all 18289
imp 18290 89
+ 1092 902
= 17 18292
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
imp 18291 18297
imp 18298 89
imp 18299 89
imp 1083 18300
imp 18301 89
imp 18302 89
imp 372 18303
imp 18304 89
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
all 18309
imp 18310 89
= 400 1050
imp 18312 89
all 18313
imp 18314 89
+ 1055 112
= 17 18316
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
imp 18315 18321
imp 18322 89
imp 18323 89
imp 1045 18324
imp 18325 89
imp 18326 89
imp 372 18327
imp 18328 89
imp 18329 89
all 18330
imp 18331 89
imp 18332 89
all 18333
imp 18334 89
imp 18335 6173
imp 18199 18336
imp 18247 104
imp 3443 18338
all 18339
spec 567 935 2994
spec 18340 240 18341
spec 18337 5 18342
mp 18311 18343 2994
mp 1112 18344 2994
refl 240
law 18346
subst 18287 240 5 18345 18347
* 70 935
= 18349 112
= 1023 1323
imp 18351 89
all 18352
imp 18353 89
+ 1328 494
= 17 18355
imp 18356 89
all 18357
imp 18358 89
imp 18359 89
imp 18354 18360
imp 18361 89
imp 18362 89
imp 1320 18363
imp 18364 89
imp 18365 89
imp 372 18366
imp 18367 89
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
all 18372
imp 18373 89
= 3139 1516
imp 18375 89
all 18376
imp 18377 89
+ 1521 902
= 17 18379
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
imp 18378 18384
imp 18385 89
imp 18386 89
imp 1513 18387
imp 18388 89
imp 18389 89
imp 372 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
all 18396
imp 18397 89
imp 10066 3405
imp 18398 18399
imp 10010 104
imp 1112 18401
all 18402
spec 567 494 2994
spec 18403 127 18404
spec 18400 1 18405
mp 18374 18406 2994
= 239 7496
imp 18408 89
all 18409
imp 18410 89
+ 7501 127
= 17 18412
imp 18413 89
all 18414
imp 18415 89
imp 18416 89
imp 18411 18417
imp 18418 89
imp 18419 89
imp 7495 18420
imp 18421 89
imp 18422 89
imp 372 18423
imp 18424 89
imp 18425 89
all 18426
imp 18427 89
imp 18428 89
all 18429
imp 18430 89
+ 935 494
= 1035 18432
= 7692 8910
= 127 902
imp 18434 18435
= 9954 13
= 240 5
imp 18437 18438
all 18439
spec 46 112 2994
spec 18440 494 18441
spec 18436 935 18442
+ 1036 127
= 18444 1
+ 1036 902
= 1 18446
refl 18432
law 18448
subst 18447 18432 1036 2994 18449
subst 18445 1036 18432 18450 2994
mp 18433 18443 18451
subst 18431 112 494 18452 2994
mp 7534 18407 18453
subst 7629 127 1 18454 7655
subst 18350 1 127 18455 2994
subst 18286 5 240 18348 18456
subst 18174 17 457 18284 18457
intro 18458
mp 1148 2994 2994
intro 18460
intro 18461
mp 1150 2994 18462
intro 18463
dne 18464
mp 1148 18459 18465
intro 18466
intro 17759
intro 18468
mp 1150 2994 18469
intro 18470
dne 18471
mp 1146 18467 18472
intro 18473
mp 1151 2994 2994
intro 18475
intro 18476
mp 1153 2994 18477
intro 18478
dne 18479
mp 1151 18474 18480
intro 18481
mp 1112 2994 2994
intro 18483
intro 18484
mp 1153 2994 18485
intro 18486
dne 18487
mp 1112 18482 18488
intro 18489
mp 1154 2994 2994
intro 18491
intro 18492
mp 1156 2994 18493
intro 18494
dne 18495
mp 1154 18490 18496
intro 18497
mp 1075 2994 2994
intro 18499
intro 18500
mp 1156 2994 18501
intro 18502
dne 18503
mp 1075 18498 18504
intro 18505
mp 1157 2994 2994
intro 18507
intro 18508
mp 1159 2994 18509
intro 18510
dne 18511
mp 1157 18506 18512
intro 18513
mp 1037 2994 2994
intro 18515
intro 18516
mp 1159 2994 18517
intro 18518
dne 18519
mp 1037 18514 18520
intro 18521
mp 1160 18522 2994
mp 18172 2994 18523
intro 18524
gen 18525
mp 1162 2994 18526
intro 18527
dne 18528
mp 18170 2994 18529
intro 18530
gen 18531
mp 1165 2994 18532
intro 18533
dne 18534
mp 18168 2994 18535
intro 18536
gen 18537
mp 1168 2994 18538
intro 18539
dne 18540
mp 18167 2994 18541
intro 18542
gen 18543
mp 1171 18166 18544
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
mp 1263 18159 18559
intro 18560
imp 493 592
all 18562
imp 1020 18563
all 18564
imp 424 592
all 18566
ind 1020
spec 426 1 2994
mp 424 18569 2994
subst 2997 1 51 18570 3017
spec 432 0 2994
subst 592 51 1 18571 18572
intro 18573
gen 18574
mp 18567 18568 18575
imp 2680 396
all 18577
all 18578
imp 18579 2699
imp 18580 89
imp 18581 89
imp 372 18582
imp 18583 89
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
all 18588
imp 18589 89
= 5 266
imp 18591 89
imp 1146 18592
imp 18593 89
imp 18594 89
all 18595
imp 18596 89
imp 18590 18597
spec 538 5 2994
spec 18598 1 18599
mp 493 18600 2994
subst 8494 5 529 2994 8525
= 428 261
imp 18603 89
all 18604
imp 18605 89
= 428 238
imp 18607 89
all 18608
imp 18609 89
= 428 246
imp 18611 89
all 18612
imp 18613 89
imp 592 18614
imp 18610 18615
spec 599 168 2994
spec 18616 1 18617
spec 432 17 2994
mp 18606 18618 18619
imp 1146 592
spec 18621 1 2994
mp 528 18622 2994
mp 592 18620 18623
subst 592 529 5 18602 18624
intro 18625
mp 530 2994 2994
intro 18627
intro 18628
mp 532 2994 18629
intro 18630
dne 18631
mp 530 18626 18632
intro 18633
mp 528 2994 2994
intro 18635
intro 18636
mp 532 2994 18637
intro 18638
dne 18639
mp 528 18634 18640
intro 18641
mp 533 18642 2994
mp 588 2994 18643
intro 18644
gen 18645
mp 535 18601 18646
intro 18647
dne 18648
intro 18649
gen 18650
intro 18651
gen 18652
mp 18565 18576 18653
mp 1021 18561 18654
intro 18655
imp 493 89
all 18657
imp 18658 89
imp 1017 18659
all 18660
imp 424 89
all 18662
imp 18663 89
ind 1017
spec 18662 51 2994
mp 584 18666 2994
intro 18667
mp 18664 18665 18668
imp 18590 89
all 18670
imp 18671 89
spec 18670 58 2994
s 7848
+ 18674 1
= 18675 2685
imp 18676 89
all 18677
imp 18678 89
+ 2690 7848
= 17 18680
imp 18681 89
all 18682
imp 18683 89
imp 18684 89
imp 18679 18685
imp 18686 89
imp 18687 89
imp 18579 18688
imp 18689 89
imp 18690 89
imp 372 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
imp 18696 89
all 18697
imp 18698 89
imp 528 18699
spec 1013 5 2994
spec 18700 1 18701
mp 984 18702 2994
mp 1011 18673 18703
intro 18704
mp 18672 2994 18705
intro 18706
gen 18707
mp 1016 2994 18708
intro 18709
dne 18710
intro 18711
gen 18712
mp 18661 18669 18713
mp 1018 18656 18714
intro 18715
* 241 127
s 18717
+ 18718 1
= 18719 2685
imp 18720 89
all 18721
imp 18722 89
+ 2690 18717
= 17 18724
imp 18725 89
all 18726
imp 18727 89
imp 18728 89
imp 18723 18729
imp 18730 89
imp 18731 89
imp 18579 18732
imp 18733 89
imp 18734 89
imp 372 18735
imp 18736 89
imp 18737 89
all 18738
imp 18739 89
imp 18740 89
all 18741
imp 18742 89
imp 5034 396
all 18744
all 18745
* 458 240
s 18747
+ 18748 1
= 18749 5040
imp 18750 89
all 18751
imp 18752 89
+ 5045 18747
= 17 18754
imp 18755 89
all 18756
imp 18757 89
imp 18758 89
imp 18753 18759
imp 18760 89
imp 18761 89
imp 18746 18762
imp 18763 89
imp 18764 89
imp 372 18765
imp 18766 89
imp 18767 89
all 18768
imp 18769 89
imp 18770 89
all 18771
imp 18772 89
imp 18761 16138
imp 18774 89
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
all 18779
* 261 17
spec 16158 18781 16183
* 1022 457
s 18783
+ 18784 1
= 18785 2829
imp 18786 89
all 18787
imp 18788 89
+ 2834 18783
= 17 18790
imp 18791 89
all 18792
imp 18793 89
imp 18794 89
imp 18789 18795
imp 18796 89
imp 18797 89
imp 2826 18798
imp 18799 89
imp 18800 89
imp 372 18801
imp 18802 89
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
* 1222 494
s 18810
+ 18811 1
= 18812 4792
imp 18813 89
all 18814
imp 18815 89
+ 4797 18810
= 17 18817
imp 18818 89
all 18819
imp 18820 89
imp 18821 89
imp 18816 18822
imp 18823 89
imp 18824 89
imp 11959 18825
imp 18826 89
imp 18827 89
imp 372 18828
imp 18829 89
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
= 240 388
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
imp 386 18841
imp 18842 89
imp 5561 18843
imp 2823 18844
all 18845
all 18846
= 112 18790
imp 18848 89
all 18849
imp 18850 89
imp 18851 89
imp 18789 18852
imp 18853 89
imp 18854 89
imp 18847 18855
imp 18856 89
imp 18857 89
imp 16243 18858
imp 18859 89
imp 18860 89
all 18861
imp 18862 89
spec 18834 5 2994
spec 18861 1 2994
= 379 16333
imp 18866 89
all 18867
imp 18868 89
+ 16338 377
= 457 18870
imp 18871 89
all 18872
imp 18873 89
imp 18874 89
imp 18869 18875
imp 18876 89
spec 16386 58 16390
mp 16350 18878 16399
+ 7496 1
= 18880 16356
imp 18881 89
all 18882
imp 18883 89
+ 16361 2369
= 494 18885
imp 18886 89
all 18887
imp 18888 89
imp 18889 89
imp 18884 18890
imp 18891 89
imp 16419 18892
imp 16404 18893
= 379 16435
imp 18895 89
all 18896
imp 18897 89
+ 16440 377
= 902 18899
imp 18900 89
all 18901
imp 18902 89
imp 18903 89
imp 18898 18904
imp 18905 89
imp 911 18906
imp 1218 18907
all 18908
spec 18909 5 2994
spec 18894 1 18910
mp 1116 18911 2994
mp 16133 18912 16613
mp 18877 18879 18913
intro 18914
mp 1116 18915 16631
mp 395 2994 18916
intro 18917
* 6 17
s 18919
+ 18920 1
= 18921 16640
imp 18922 89
all 18923
imp 18924 89
+ 16645 18919
= 240 18926
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
imp 18925 18931
imp 18932 89
+ 1189 1
= 18934 16656
imp 18935 89
all 18936
imp 18937 89
+ 16661 1188
= 240 18939
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
imp 18938 18944
imp 18945 89
subst 18946 457 1 16851 2994
subst 18933 494 5 16654 18947
mp 395 2994 18948
intro 18949
mp 16331 18918 18950
intro 18951
dne 18952
intro 18953
intro 18954
gen 18955
gen 18956
mp 18746 2994 18957
mp 18761 18958 2994
intro 18959
mp 18764 16329 18960
intro 18961
mp 18767 18865 18962
intro 18963
mp 18863 18864 18964
intro 18965
intro 18966
mp 18774 2994 16875
intro 18968
dne 18969
mp 16137 18967 18970
intro 18971
mp 18761 2994 2994
intro 18973
intro 18974
mp 18774 2994 18975
intro 18976
dne 18977
mp 18761 18972 18978
intro 18979
mp 18775 18980 2994
mp 18836 2994 18981
intro 18982
gen 18983
mp 18777 2994 18984
intro 18985
dne 18986
mp 18809 2994 18987
intro 18988
gen 18989
mp 18780 18782 18990
intro 18991
dne 18992
intro 18993
mp 974 2994 16905
intro 18995
dne 18996
mp 891 18994 18997
intro 18998
mp 972 2994 2994
intro 19000
intro 19001
mp 974 2994 19002
intro 19003
dne 19004
mp 972 18999 19005
intro 19006
mp 975 2994 2994
intro 19008
intro 19009
mp 977 2994 19010
intro 19011
dne 19012
mp 975 19007 19013
intro 19014
mp 977 2994 5980
intro 19016
dne 19017
mp 372 19015 19018
intro 19019
mp 978 19020 2994
mp 18773 2994 19021
intro 19022
gen 19023
mp 980 2994 19024
intro 19025
dne 19026
mp 18743 2994 19027
intro 19028
gen 19029
mp 983 2994 19030
intro 19031
dne 19032
intro 19033
gen 19034
gen 19035
mp 1014 18716 19036
intro 19037
* 261 494
s 19039
= 7 19040
imp 19041 89
all 19042
imp 19043 89
* 1 19040
+ 19045 5
= 902 19046
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
imp 19044 19051
imp 19052 89
imp 19053 89
all 19054
imp 944 89
all 19056
imp 19057 89
= 1036 300
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
imp 298 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
all 19068
spec 455 457 2994
spec 19069 240 19070
spec 19058 5 19071
= 169 19040
imp 19073 89
all 19074
imp 19075 89
+ 19045 17
= 902 19077
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
imp 19076 19082
imp 19083 89
* 238 902
s 19085
= 7 19086
imp 19087 89
all 19088
imp 19089 89
* 1 19086
+ 19091 5
= 935 19092
imp 19093 89
all 19094
imp 19095 89
imp 19096 89
imp 19090 19097
imp 19098 89
* 238 457
s 19100
= 169 19101
imp 19102 89
all 19103
imp 19104 89
* 1 19101
+ 19106 17
= 494 19107
imp 19108 89
all 19109
imp 19110 89
imp 19111 89
imp 19105 19112
imp 19113 89
= 7 19101
imp 19115 89
all 19116
imp 19117 89
+ 19106 5
= 494 19119
imp 19120 89
all 19121
imp 19122 89
imp 19123 89
imp 19118 19124
imp 19125 89
imp 19126 104
imp 19114 19127
* 241 494
s 19129
= 169 19130
imp 19131 89
all 19132
imp 19133 89
* 1 19130
+ 19135 17
= 902 19136
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
imp 19134 19141
imp 19142 89
= 7 19130
imp 19144 89
all 19145
imp 19146 89
+ 19135 5
= 902 19148
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
imp 19147 19153
imp 19154 89
imp 19155 104
imp 19143 19156
all 19157
* 261 902
s 19159
= 169 19160
imp 19161 89
all 19162
imp 19163 89
* 1 19160
+ 19165 17
= 935 19166
imp 19167 89
all 19168
imp 19169 89
imp 19170 89
imp 19164 19171
imp 19172 89
= 7 19160
imp 19174 89
all 19175
imp 19176 89
+ 19165 5
= 935 19178
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
imp 19177 19183
imp 19184 89
imp 19185 104
imp 19173 19186
all 19187
all 19188
= 1036 329
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
imp 327 19194
imp 19195 89
= 1036 341
imp 19197 89
all 19198
imp 19199 89
imp 19200 89
imp 340 19201
imp 19202 89
imp 19203 104
imp 19196 19204
all 19205
all 19206
all 19207
spec 354 240 2994
spec 19208 127 19209
spec 19189 17 19210
spec 19158 1 19211
spec 19128 5 19212
imp 19099 19126
imp 2010 19214
imp 895 16481
all 19216
spec 19217 17 2994
spec 19215 1 19218
mp 2189 19219 2994
mp 19053 19220 2994
mp 5681 19213 19221
mp 5868 19222 2994
subst 19099 1 5 19223 2994
mp 19084 2994 19224
intro 19225
gen 19226
mp 19055 19072 19227
intro 19228
dne 19229
intro 19230
intro 19231
intro 19232
gen 19233
gen 19234
gen 19235
gen 19236
gen 19237
gen 19238
gen 19239
mp 969 19038 19240
intro 19241
imp 672 631
imp 592 19243
all 19244
+ 240 17
+ 19246 1
= 19247 5
imp 19248 89
all 19249
imp 19250 89
imp 19251 89
imp 19245 19252
imp 19253 89
imp 19254 89
imp 592 19255
imp 19256 89
imp 19257 89
all 19258
+ 1312 1
= 19260 5
imp 19261 89
all 19262
imp 19263 89
imp 19264 89
imp 634 19265
imp 19266 89
imp 19267 89
imp 592 19268
imp 19269 89
imp 19270 89
all 19271
imp 19272 89
spec 644 113 2994
spec 19273 5 19274
imp 944 307
imp 498 19276
all 19277
all 19278
imp 19279 89
imp 551 19280
imp 19281 89
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
all 19286
imp 19287 89
imp 911 863
imp 895 19289
all 19290
all 19291
imp 19292 89
all 19293
imp 8569 631
imp 592 19295
all 19296
imp 944 863
imp 498 19298
all 19299
all 19300
imp 19301 89
all 19302
imp 19303 89
imp 3387 19304
imp 19297 19305
imp 592 19306
imp 16480 863
imp 800 19308
all 19309
all 19310
imp 19311 89
all 19312
imp 19313 89
imp 3397 19314
imp 634 19315
imp 592 19316
all 19317
= 1179 808
imp 19319 89
all 19320
imp 19321 89
imp 19322 89
imp 806 19323
imp 19324 89
imp 19325 863
imp 800 19326
all 19327
all 19328
imp 19329 89
all 19330
imp 19331 89
imp 5731 19332
imp 634 19333
imp 592 19334
all 19335
all 19336
spec 876 127 2994
spec 19337 112 19338
spec 19318 17 19339
spec 19307 1 19340
mp 592 19341 2994
mp 19245 19342 2994
= 2436 19246
imp 19344 89
all 19345
imp 19346 89
= 1030 1312
imp 19348 89
all 19349
imp 19350 89
imp 19264 3387
imp 19351 19352
spec 3400 7259 3401
spec 19353 1 19354
= 7259 7259
spec 19345 5 2994
refl 7259
law 19358
mp 19356 19357 19359
intro 19360
mp 19347 19355 19361
mp 19251 19362 2994
mp 8506 19343 19363
imp 16480 307
imp 1116 19365
all 19366
all 19367
imp 19368 89
imp 11191 19369
imp 19370 89
imp 19371 89
all 19372
imp 19373 89
imp 19374 89
all 19375
imp 19376 89
= 239 18674
imp 19378 89
all 19379
imp 19380 89
* 1 18674
+ 19382 127
= 5 19383
imp 19384 89
all 19385
imp 19386 89
imp 19387 89
imp 19381 19388
imp 19389 89
= 127 16126
imp 19391 89
all 19392
imp 19393 89
imp 19394 89
imp 16124 19395
imp 19396 89
= 112 16126
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
imp 16124 19402
imp 19403 89
imp 19397 19404
imp 498 19405
all 19406
all 19407
imp 19408 89
imp 19390 19409
imp 19410 89
imp 19411 89
all 19412
imp 8569 720
imp 592 19414
all 19415
imp 7645 786
imp 592 19417
all 19418
s 8590
= 169 19420
imp 19421 89
all 19422
imp 19423 89
* 1 19420
+ 19425 17
= 5 19426
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
imp 19424 19431
imp 19432 89
= 240 808
imp 19434 89
all 19435
imp 19436 89
imp 19437 89
imp 806 19438
imp 19439 89
imp 19440 822
imp 1116 19441
all 19442
all 19443
imp 19444 89
imp 19433 19445
imp 19446 89
imp 19447 89
all 19448
imp 19449 89
imp 627 19450
imp 19419 19451
imp 782 19452
imp 627 676
imp 592 19454
all 19455
= 5 5861
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
imp 5860 19461
imp 19462 89
= 457 904
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
imp 901 19468
imp 19469 89
= 112 904
imp 19471 89
all 19472
imp 19473 89
imp 19474 89
imp 901 19475
imp 19476 89
imp 19470 19477
imp 800 19478
all 19479
all 19480
imp 19481 89
imp 19463 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 672 19487
imp 19456 19488
imp 668 19489
all 19490
spec 838 1 2994
spec 837 5 19492
spec 19491 112 19493
spec 19453 17 19494
mp 588 19495 2994
mp 19416 19496 2994
= 19260 17
imp 19498 89
all 19499
imp 19500 89
= 113 1312
imp 19502 89
all 19503
imp 19504 89
= 128 8188
imp 19506 89
all 19507
imp 19508 89
+ 8188 1
= 19510 5
imp 19511 89
all 19512
imp 19513 89
imp 19514 848
imp 19509 19515
= 2436 17
imp 19517 89
all 19518
imp 19519 89
imp 108 8506
imp 19520 19521
all 19522
spec 125 17 2994
spec 19523 19246 19524
spec 19516 5 19525
+ 17 240
= 19527 19246
spec 19503 240 2994
spec 8417 240 8418
mp 19528 19529 19530
intro 19531
mp 19505 19526 19532
mp 19501 19533 2994
mp 117 19497 19534
= 2719 1627
imp 19536 89
all 19537
imp 19538 89
+ 1632 457
= 17 19540
imp 19541 89
all 19542
imp 19543 89
imp 19544 89
imp 19539 19545
imp 19546 89
imp 16503 307
imp 1622 19548
all 19549
all 19550
imp 19551 89
imp 19547 19552
imp 19553 89
imp 19554 89
all 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
spec 19558 1 2994
imp 944 19404
imp 498 19562
all 19563
all 19564
imp 19565 89
imp 19390 19566
imp 19567 89
spec 19372 17 2994
mp 19390 2994 2994
= 240 16412
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
imp 16410 19575
imp 19576 89
= 127 16412
imp 19578 89
all 19579
imp 19580 89
imp 19581 89
imp 16410 19582
imp 19583 89
imp 19577 19584
imp 5727 19585
= 240 904
imp 19587 89
all 19588
imp 19589 89
imp 19590 89
imp 901 19591
imp 19592 89
imp 19470 19593
imp 1622 19594
all 19595
spec 19596 5 2994
spec 19586 1 19597
mp 498 19598 2994
* 261 935
s 19600
= 7 19601
imp 19602 89
all 19603
imp 19604 89
* 1 19601
+ 19606 5
= 1036 19607
imp 19608 89
all 19609
imp 19610 89
imp 19611 89
imp 19605 19612
imp 19613 89
imp 19614 19577
imp 5727 19615
imp 16503 19470
imp 1622 19617
all 19618
spec 19619 5 2994
spec 19616 1 19620
mp 498 19621 2994
mp 944 19622 2994
mp 19397 19599 19623
intro 19624
intro 19625
gen 19626
gen 19627
mp 19565 19570 19628
intro 19629
mp 19568 19569 19630
intro 19631
mp 19374 19561 19632
intro 19633
intro 19634
mp 19408 2994 2994
intro 19636
intro 19637
mp 19410 2994 19638
intro 19639
dne 19640
mp 19408 19635 19641
intro 19642
intro 19570
intro 19644
mp 19410 2994 19645
intro 19646
dne 19647
mp 19390 19643 19648
intro 19649
mp 19411 19650 2994
mp 19560 2994 19651
intro 19652
gen 19653
mp 19413 19535 19654
intro 19655
dne 19656
mp 19377 2994 19657
intro 19658
gen 19659
mp 19294 19364 19660
intro 19661
dne 19662
intro 19663
mp 19251 2994 2994
intro 19665
intro 19666
mp 19253 2994 19667
intro 19668
dne 19669
mp 19251 19664 19670
intro 19671
mp 19245 2994 2994
intro 19673
intro 19674
mp 19253 2994 19675
intro 19676
dne 19677
mp 19245 19672 19678
intro 19679
mp 19254 2994 2994
intro 19681
intro 19682
mp 19256 2994 19683
intro 19684
dne 19685
mp 19254 19680 19686
intro 19687
mp 592 2994 2994
intro 19689
intro 19690
mp 19256 2994 19691
intro 19692
dne 19693
mp 592 19688 19694
intro 19695
mp 19257 19696 2994
mp 19288 2994 19697
intro 19698
gen 19699
mp 19259 19275 19700
intro 19701
dne 19702
gen 19703
gen 19704
gen 19705
gen 19706
mp 928 19242 19707
intro 19708
= 169 127
imp 19710 89
all 19711
imp 19712 89
imp 911 19404
imp 19713 19714
all 19715
all 19716
imp 19717 89
all 19718
imp 19719 89
imp 627 19720
all 19721
spec 19721 5 2994
spec 92 5 2994
mp 12627 19723 19724
intro 19725
= 169 238
imp 19727 89
all 19728
imp 19729 89
imp 19730 19714
all 19731
all 19732
imp 19733 89
all 19734
imp 19735 89
imp 727 19736
imp 19721 19737
all 19738
imp 376 864
all 19740
all 19741
imp 19742 89
all 19743
imp 19744 89
imp 17122 19745
ind 19721
= 0 300
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
imp 298 19752
imp 19753 89
imp 16133 19754
imp 376 19755
all 19756
all 19757
spec 19743 0 2994
mp 19758 19759 17140
intro 19760
intro 19761
mp 19746 19747 19762
mp 627 2994 2994
= 169 241
imp 19765 89
all 19766
imp 19767 89
imp 944 822
imp 19768 19769
all 19770
all 19771
imp 19772 89
all 19773
imp 19774 89
imp 16419 89
all 19776
imp 911 89
all 19778
imp 19779 89
= 935 300
imp 19781 89
all 19782
imp 19783 89
imp 19784 89
imp 298 19785
imp 19786 89
imp 19787 89
all 19788
imp 19789 89
all 19790
spec 455 240 2994
spec 19791 127 19792
spec 19780 5 19793
imp 16480 19477
imp 462 19795
all 19796
all 19797
imp 19798 89
all 19799
imp 19800 89
* 238 240
s 19802
= 169 19803
imp 19804 89
all 19805
imp 19806 89
* 1 19803
+ 19808 17
= 5 19809
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
imp 19807 19814
imp 19815 89
imp 19593 19477
imp 895 19817
all 19818
all 19819
imp 19820 89
imp 19816 19821
imp 19822 89
imp 19823 89
all 19824
= 428 240
imp 19826 89
all 19827
imp 19828 89
= 59 457
imp 19830 89
all 19831
imp 19832 89
imp 8569 19833
imp 592 19834
all 19835
* 241 457
s 19837
= 169 19838
imp 19839 89
all 19840
imp 19841 89
* 1 19838
+ 19843 17
= 5 19844
imp 19845 89
all 19846
imp 19847 89
imp 19848 89
imp 19842 19849
imp 19850 89
= 457 937
imp 19852 89
all 19853
imp 19854 89
imp 19855 89
imp 934 19856
imp 19857 89
= 112 937
imp 19859 89
all 19860
imp 19861 89
imp 19862 89
imp 934 19863
imp 19864 89
imp 19858 19865
imp 498 19866
all 19867
all 19868
imp 19869 89
imp 19851 19870
imp 19871 89
imp 19872 89
all 19873
imp 19874 89
imp 8569 19875
imp 19836 19876
imp 19829 19877
= 428 457
imp 19879 89
all 19880
imp 19881 89
= 59 494
imp 19883 89
all 19884
imp 19885 89
imp 627 19886
imp 592 19887
all 19888
= 5 19077
imp 19890 89
all 19891
imp 19892 89
imp 19893 89
imp 19076 19894
imp 19895 89
= 494 16473
imp 19897 89
all 19898
imp 19899 89
imp 19900 89
imp 16471 19901
imp 19902 89
= 112 16473
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
imp 16471 19908
imp 19909 89
imp 19903 19910
imp 800 19911
all 19912
all 19913
imp 19914 89
imp 19896 19915
imp 19916 89
imp 19917 89
all 19918
imp 19919 89
imp 7645 19920
imp 19889 19921
imp 19882 19922
all 19923
= 902 808
imp 19925 89
all 19926
imp 19927 89
imp 19928 89
imp 806 19929
imp 19930 89
imp 19931 822
imp 800 19932
all 19933
all 19934
imp 19935 89
imp 796 19936
imp 19937 89
imp 19938 89
all 19939
imp 19940 89
imp 627 19941
imp 789 19942
imp 782 19943
all 19944
all 19945
spec 838 5 2994
spec 19946 112 19947
spec 19924 17 19948
spec 19878 1 19949
mp 668 19950 2994
imp 4558 19833
imp 592 19952
spec 19953 1 2994
mp 592 19954 2994
imp 8506 108
imp 11135 19956
spec 125 1 2994
spec 124 112 19958
spec 19957 240 19959
mp 672 19960 2994
mp 11720 19961 2994
mp 7645 19955 19962
intro 19963
intro 19964
gen 19965
mp 679 19951 19966
= 3145 127
imp 19968 89
all 19969
imp 19970 89
imp 5731 108
imp 3347 19972
spec 124 457 19958
spec 19973 112 19974
* 238 494
s 19976
= 7 19977
imp 19978 89
all 19979
imp 19980 89
* 1 19977
+ 19982 5
= 902 19983
imp 19984 89
all 19985
imp 19986 89
imp 19987 89
imp 19981 19988
imp 19989 89
imp 19990 4591
imp 944 4609
all 19992
= 8 1036
imp 19994 89
all 19995
imp 19996 89
imp 19065 19997
all 19998
all 19999
spec 843 457 2994
spec 20000 240 20001
spec 19993 17 20002
spec 19991 1 20003
mp 16419 20004 2994
mp 4558 19975 20005
mp 19971 20006 2994
mp 672 19967 20007
imp 16503 19865
imp 2680 20009
all 20010
all 20011
imp 20012 89
all 20013
imp 20014 89
spec 20013 1 2994
= 5 240
imp 20017 89
= 400 494
imp 20019 89
all 20020
imp 20021 89
= 457 19178
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
imp 19177 20027
imp 20028 89
= 127 19178
imp 20030 89
all 20031
imp 20032 89
imp 20033 89
imp 19177 20034
imp 20035 89
imp 20029 20036
imp 20022 20037
= 240 16473
imp 20039 89
all 20040
imp 20041 89
imp 20042 89
imp 16471 20043
imp 20044 89
imp 19903 20045
imp 1116 20046
all 20047
spec 20048 5 2994
spec 20038 1 20049
mp 895 20050 2994
* 261 1036
s 20052
= 7 20053
imp 20054 89
all 20055
imp 20056 89
* 1 20053
+ 20058 5
= 1179 20059
imp 20060 89
all 20061
imp 20062 89
imp 20063 89
imp 20057 20064
imp 20065 89
imp 20066 20029
imp 20022 20067
imp 16527 19903
imp 1116 20069
all 20070
spec 20071 5 2994
spec 20068 1 20072
mp 895 20073 2994
mp 16480 20074 2994
mp 19593 20051 20075
intro 20076
spec 16619 240 16620
spec 16626 240 16627
mp 462 20079 2994
mp 10878 20078 20080
mp 20018 20081 2994
mp 895 20077 20082
mp 19477 2994 20083
intro 20084
* 6 902
s 20086
= 169 20087
imp 20088 89
all 20089
imp 20090 89
* 1 20087
+ 20092 17
= 127 20093
imp 20094 89
all 20095
imp 20096 89
imp 20097 89
imp 20091 20098
imp 20099 89
subst 8494 5 240 2994 8525
* 458 935
s 20102
= 7 20103
imp 20104 89
all 20105
imp 20106 89
* 1 20103
+ 20108 5
= 1036 20109
imp 20110 89
all 20111
imp 20112 89
imp 20113 89
imp 20107 20114
imp 20115 89
* 1022 902
s 20117
= 7 20118
imp 20119 89
all 20120
imp 20121 89
* 1 20118
+ 20123 5
= 127 20124
imp 20125 89
all 20126
imp 20127 89
imp 20128 89
imp 20122 20129
imp 20130 89
= 239 20103
imp 20132 89
all 20133
imp 20134 89
+ 20108 127
= 1036 20136
imp 20137 89
all 20138
imp 20139 89
imp 20140 89
imp 20135 20141
imp 20142 89
* 1022 1036
s 20144
= 1046 20145
imp 20146 89
all 20147
imp 20148 89
* 1 20145
+ 20150 240
= 1179 20151
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
imp 20149 20156
imp 20157 89
= 7 20145
imp 20159 89
all 20160
imp 20161 89
+ 20150 5
= 1179 20163
imp 20164 89
all 20165
imp 20166 89
imp 20167 89
imp 20162 20168
imp 20169 89
imp 20170 4772
imp 20158 20171
* 1222 1179
s 20173
= 169 20174
imp 20175 89
all 20176
imp 20177 89
* 1 20174
+ 20179 17
= 1084 20180
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
imp 20178 20185
imp 20186 89
= 7 20174
imp 20188 89
all 20189
imp 20190 89
+ 20179 5
= 1084 20192
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
imp 20191 20197
imp 20198 89
imp 20199 104
imp 20187 20200
all 20201
* 261 1084
s 20203
= 169 20204
imp 20205 89
all 20206
imp 20207 89
* 1 20204
+ 20209 17
= 1047 20210
imp 20211 89
all 20212
imp 20213 89
imp 20214 89
imp 20208 20215
imp 20216 89
= 7 20204
imp 20218 89
all 20219
imp 20220 89
+ 20209 5
= 1047 20222
imp 20223 89
all 20224
imp 20225 89
imp 20226 89
imp 20221 20227
imp 20228 89
imp 20229 104
imp 20217 20230
all 20231
all 20232
= 1076 329
imp 20234 89
all 20235
imp 20236 89
imp 20237 89
imp 327 20238
imp 20239 89
= 1076 341
imp 20241 89
all 20242
imp 20243 89
imp 20244 89
imp 340 20245
imp 20246 89
imp 20247 104
imp 20240 20248
all 20249
all 20250
all 20251
spec 354 935 2994
spec 20252 902 20253
spec 20233 240 20254
spec 20202 112 20255
spec 20172 1 20256
mp 20143 20257 2994
mp 20116 20258 2994
subst 20131 112 1 20259 2994
intro 20260
* 6 1036
s 20262
= 169 20263
imp 20264 89
all 20265
imp 20266 89
* 1 20263
+ 20268 17
= 1179 20269
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
imp 20267 20274
imp 20275 89
subst 18287 240 5 20101 18347
subst 20276 5 240 20277 2994
mp 20116 20261 20278
subst 20100 240 5 20101 20279
mp 19477 2994 20280
intro 20281
mp 20018 20085 20282
intro 20283
dne 20284
intro 20285
intro 20286
gen 20287
gen 20288
mp 19798 20016 20289
intro 20290
intro 20291
mp 19820 2994 2994
intro 20293
intro 20294
mp 19822 2994 20295
intro 20296
dne 20297
mp 19820 20292 20298
intro 20299
mp 19816 2994 2994
intro 20301
intro 20302
mp 19822 2994 20303
intro 20304
dne 20305
mp 19816 20300 20306
intro 20307
mp 19823 20308 2994
mp 20015 2994 20309
intro 20310
gen 20311
mp 19825 20008 20312
intro 20313
dne 20314
mp 19801 2994 20315
intro 20316
gen 20317
mp 19777 19794 20318
intro 20319
dne 20320
mp 19775 2994 20321
intro 20322
gen 20323
mp 19719 19764 20324
intro 20325
dne 20326
intro 20327
= 25 168
imp 20329 89
all 20330
imp 20331 89
imp 186 108
imp 20332 20333
spec 124 193 19958
spec 20334 17 20335
spec 102 1 2994
mp 102 20336 20337
mp 727 20338 2994
mp 627 20328 20339
intro 20340
intro 20341
gen 20342
mp 19739 19763 20343
mp 19722 19726 20344
intro 20345
intro 20346
intro 20347
gen 20348
gen 20349
gen 20350
gen 20351
mp 877 19709 20352
intro 20353
mp 304 2994 2994
intro 20355
intro 20356
mp 306 2994 20357
intro 20358
dne 20359
+ 5 299
= 20361 127
spec 11133 299 2994
* 5 323
+ 17 20364
= 20365 1
subst 7629 127 300 2994 7655
= 25 42
spec 15 5 2994
spec 20368 299 20369
subst 20366 300 127 20367 20370
mp 20362 20363 20371
intro 20372
mp 11135 2994 20373
intro 20374
gen 20375
mp 303 20360 20376
intro 20377
dne 20378
intro 20379
gen 20380
gen 20381
gen 20382
gen 20383
mp 844 20354 20384
intro 20385
* 6 240
s 20387
* 20388 1
* 19803 17
s 20390
= 20389 20391
imp 20392 89
all 20393
imp 20394 89
imp 12454 20395
all 20396
imp 20397 89
all 20398
imp 204 676
imp 592 20400
all 20401
* 6 457
s 20403
* 20404 1
* 16406 17
s 20406
= 20405 20407
imp 20408 89
all 20409
imp 20410 89
imp 727 20411
all 20412
imp 20413 89
all 20414
imp 20415 89
imp 20402 20416
imp 668 20417
spec 744 17 2994
spec 20418 5 20419
mp 782 20420 2994
mp 789 20421 2994
= 400 19803
imp 20423 89
all 20424
imp 20425 89
+ 19808 112
= 5 20427
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
imp 20426 20432
imp 20433 89
imp 911 19477
imp 895 20435
all 20436
all 20437
imp 20438 89
imp 20434 20439
imp 20440 89
imp 20441 89
all 20442
imp 20443 89
* 323 5
s 20445
* 322 240
+ 20447 17
* 20446 20448
+ 240 20449
= 20450 329
imp 20451 89
all 20452
imp 20453 89
imp 20454 89
imp 327 20455
imp 20456 89
* 19838 112
s 20458
* 19837 494
+ 20460 127
* 20459 20461
+ 494 20462
= 20463 808
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
imp 806 20468
imp 20469 89
imp 815 20470
imp 800 20471
all 20472
all 20473
imp 20474 89
imp 20457 20475
imp 20476 89
s 308
* 293 127
+ 20479 5
* 20478 20480
+ 127 20481
spec 20442 20482 2994
= 25 322
imp 20484 89
all 20485
imp 20486 89
imp 121 16625
spec 175 5 2994
spec 20488 293 20489
= 128 322
imp 20491 89
all 20492
imp 20493 89
imp 8506 121
imp 11689 20495
= 128 17
imp 20497 89
all 20498
imp 20499 89
imp 108 848
imp 20500 20501
all 20502
spec 125 5 2994
spec 20503 112 20504
spec 20496 293 20505
mp 11489 20506 2994
+ 16295 1
= 20508 322
imp 20509 89
all 20510
imp 20511 89
= 128 16295
imp 20513 89
all 20514
imp 20515 89
* 51 240
= 2436 20517
imp 20518 89
all 20519
imp 20520 89
+ 20517 1
= 20522 5
imp 20523 89
all 20524
imp 20525 89
imp 20526 8506
imp 20521 20527
= 1030 17
imp 20529 89
all 20530
imp 20531 89
imp 108 3387
imp 20532 20533
all 20534
spec 125 112 2994
spec 20535 7274 20536
spec 20528 293 20537
= 112 7274
imp 4772 8506
spec 110 112 2994
spec 20540 7274 20541
= 1 16295
spec 56 112 2994
refl 7274
law 20545
subst 20543 7274 112 20544 20546
mp 20539 20542 20547
mp 20516 20538 20548
= 20522 246
imp 20550 89
all 20551
imp 20552 89
imp 8506 20553
imp 18610 20554
= 428 241
imp 20556 89
all 20557
imp 20558 89
+ 5624 1
= 20560 502
imp 20561 89
all 20562
imp 20563 89
imp 108 20564
imp 20559 20565
all 20566
= 20560 148
imp 20568 89
all 20569
imp 20570 89
imp 108 20571
imp 782 20572
all 20573
all 20574
spec 157 51 2994
spec 20575 168 20576
spec 20567 112 20577
spec 20555 112 20578
mp 18606 20579 18619
spec 92 112 2994
mp 12287 20580 20581
mp 20512 20549 20582
mp 20494 20507 20583
mp 20487 20490 20584
mp 327 2994 20585
* 1 20480
+ 20587 127
* 20588 294
+ 20589 5
= 20482 20590
spec 20452 20588 2994
s 759
* 20593 20448
+ 240 20594
* 1 20448
+ 20596 240
* 20597 323
+ 20598 17
= 20595 20599
* 19803 1
s 20601
* 19802 457
+ 20603 5
* 20602 20604
+ 457 20605
* 1 20604
+ 20607 457
* 20608 19803
+ 20609 5
= 20606 20610
all 20611
* 19838 1
s 20613
* 19837 17
+ 20615 5
* 20614 20616
+ 17 20617
* 1 20616
+ 20619 17
* 20620 19838
+ 20621 5
= 20618 20622
all 20623
all 20624
spec 757 293 2994
spec 20625 127 20626
spec 20612 5 20627
spec 20600 1 20628
mp 20591 20592 20629
intro 20630
mp 20454 20586 20631
intro 20632
mp 20457 2994 20633
* 802 1
= 20635 20462
imp 20636 89
all 20637
imp 20638 89
* 19040 1
= 20640 5
imp 20641 89
all 20642
imp 20643 89
= 4208 19077
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
imp 19076 20649
imp 20650 89
imp 20644 20651
imp 19084 20652
+ 20603 112
* 20391 20654
= 169 19086
imp 20656 89
all 20657
imp 20658 89
+ 19091 17
= 935 20660
imp 20661 89
all 20662
imp 20663 89
imp 20664 89
imp 20659 20665
imp 20666 89
* 19086 1
= 20668 5
imp 20669 89
all 20670
imp 20671 89
+ 935 5
= 20673 20660
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
imp 20659 20678
imp 20679 89
imp 20672 20680
imp 20667 20681
all 20682
= 169 19601
imp 20684 89
all 20685
imp 20686 89
+ 19606 17
= 1036 20688
imp 20689 89
all 20690
imp 20691 89
imp 20692 89
imp 20687 20693
imp 20694 89
* 19601 1
= 20696 5
imp 20697 89
all 20698
imp 20699 89
+ 1036 5
= 20701 20688
imp 20702 89
all 20703
imp 20704 89
imp 20705 89
imp 20687 20706
imp 20707 89
imp 20700 20708
imp 20695 20709
all 20710
all 20711
= 1179 329
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
imp 327 20717
imp 20718 89
+ 1179 5
= 20720 329
imp 20721 89
all 20722
imp 20723 89
imp 20724 89
imp 327 20725
imp 20726 89
imp 763 20727
imp 20719 20728
all 20729
all 20730
all 20731
spec 777 457 2994
spec 20732 240 20733
spec 20712 5 20734
spec 20683 1 20735
spec 20653 20655 20736
mp 815 20737 2994
= 20635 20459
imp 20739 89
all 20740
imp 20741 89
* 458 494
s 20743
* 20744 127
s 20745
= 20640 20746
imp 20747 89
all 20748
imp 20749 89
* 20746 5
= 20640 20751
imp 20752 89
all 20753
imp 20754 89
imp 20750 20755
= 20668 17
imp 20757 89
all 20758
imp 20759 89
= 20668 69
imp 20761 89
all 20762
imp 20763 89
imp 20760 20764
all 20765
spec 612 20388 2994
spec 20766 20391 20767
spec 20756 20654 20768
= 7 457
imp 20770 89
all 20771
imp 20772 89
* 6 494
s 20774
* 20775 1
= 20776 20746
imp 20777 89
all 20778
imp 20779 89
imp 20773 20780
spec 20781 5 2994
mp 800 20782 2994
mp 20742 20769 20783
mp 20639 20738 20784
intro 20785
intro 20786
gen 20787
gen 20788
mp 20474 20634 20789
intro 20790
mp 20477 20483 20791
intro 20792
mp 20444 2994 20793
intro 20794
gen 20795
mp 20399 20422 20796
intro 20797
dne 20798
intro 20799
intro 20800
intro 20801
gen 20802
gen 20803
gen 20804
gen 20805
mp 839 20386 20806
intro 20807
mp 327 2994 2994
intro 20809
intro 20810
mp 335 2994 20811
intro 20812
dne 20813
mp 327 2994 20814
mp 333 2994 2994
intro 20816
intro 20817
mp 335 2994 20818
intro 20819
dne 20820
+ 457 17
= 20822 20427
imp 20823 89
all 20824
imp 20825 89
= 20601 17
imp 20827 89
all 20828
+ 19843 127
= 1505 20830
imp 20831 89
all 20832
imp 20833 89
* 8 19803
+ 20835 112
= 20822 20836
spec 20832 8 2994
* 18 19838
+ 20839 127
= 7730 20840
* 5 19803
+ 20842 112
subst 18175 457 20843 2994 18283
* 17 19838
+ 20845 127
+ 20846 1
= 20847 20840
* 19838 5
= 1 20849
refl 20601
law 20851
subst 20850 20601 17 2994 20852
subst 5440 17 20601 20853 5448
+ 20846 20849
= 20855 1
* 1 14208
+ 1790 112
+ 14209 20858
+ 5 20859
+ 5327 20860
+ 20857 20861
+ 1 20862
= 1 20840
= 20840 1
+ 14209 1790
+ 5 20866
+ 5327 20867
+ 20857 20868
+ 1 20869
+ 20870 112
+ 14228 4773
+ 17 20872
+ 1757 20873
+ 15388 20874
+ 5 20875
+ 20876 127
= 20877 1
+ 20869 112
+ 1 20879
+ 20875 127
+ 5 20881
= 20882 8
= 20881 1
+ 20868 112
+ 20857 20885
+ 20874 127
+ 15388 20887
+ 15388 1
= 20888 20889
= 20887 1
+ 20867 112
+ 5327 20892
+ 20873 127
+ 1757 20894
+ 1757 1
= 20895 20896
= 20894 1
+ 20866 112
+ 5 20899
+ 20872 127
+ 17 20901
= 20902 25
+ 20872 1
+ 4773 1
+ 14228 20905
= 20904 20906
+ 14358 5
+ 20908 1
+ 14358 8
= 20909 20910
all 20911
spec 23 14209 2994
spec 20912 1790 20913
spec 20907 112 20914
refl 20900
law 20916
subst 20903 20899 20859 20915 20917
+ 20873 1
+ 17 20904
= 20919 20920
spec 8360 20866 8361
spec 20921 112 20922
subst 20898 20900 20860 20918 20923
refl 20893
law 20925
subst 20897 20892 20860 20924 20926
+ 20874 1
+ 1757 20919
= 20928 20929
+ 8706 5
+ 20931 1
+ 8706 8
= 20932 20933
all 20934
spec 23 5327 2994
spec 20935 20867 20936
spec 20930 112 20937
subst 20891 20893 20861 20927 20938
refl 20886
law 20940
subst 20890 20885 20861 20939 20941
+ 20875 1
+ 15388 20928
= 20943 20944
+ 15395 5
+ 20946 1
+ 15395 8
= 20947 20948
all 20949
spec 23 20857 2994
spec 20950 20868 20951
spec 20945 112 20952
subst 20884 20886 20862 20942 20953
refl 20880
law 20955
subst 20883 20879 20862 20954 20956
+ 20876 1
+ 5 20943
= 20958 20959
spec 22 20869 7811
spec 20960 112 20961
subst 20878 20880 20863 20957 20962
= 20840 7692
= 20839 1
+ 14208 240
+ 51 20966
* 13 20967
+ 14201 457
+ 51 20969
* 6008 20970
= 20971 1
+ 20857 5327
+ 1 20973
+ 20974 20867
+ 15388 1757
+ 5 20976
+ 20977 20873
= 20978 1
+ 20973 20867
+ 1 20980
+ 20976 20873
+ 5 20982
= 20983 8
+ 20976 1
+ 15388 20896
= 20985 20986
spec 20950 5327 20951
spec 20987 20867 20988
refl 20981
law 20990
subst 20984 20980 20869 20989 20991
+ 20977 1
+ 5 20985
= 20993 20994
spec 22 20973 7811
spec 20995 20867 20996
subst 20979 20981 20870 20992 20997
* 1 20967
* 5 20967
+ 20999 21000
* 5 20970
* 17 20970
+ 21002 21003
= 21004 1
+ 20974 21000
+ 20977 21003
= 21007 20993
= 21003 1
* 5 20966
+ 7194 21010
* 17 20969
+ 7673 21012
= 21013 1
+ 5 21010
+ 17 21012
= 21016 25
+ 14201 1
* 17 21018
+ 14228 70
= 21019 21020
spec 8389 14208 8390
spec 21021 240 21022
refl 21015
law 21024
subst 21017 21010 20866 21023 21025
+ 1 21012
= 21013 21027
refl 21011
law 21029
subst 21028 7194 5 8382 21030
subst 21014 21015 20867 21026 21031
spec 8388 20966 8391
subst 21009 21011 20867 21032 21033
refl 21006
law 21035
subst 21008 21000 20867 21034 21036
+ 1 21003
= 21004 21038
= 21002 1
* 1 20966
+ 52 21041
* 5 20969
+ 7194 21043
= 21044 1
+ 1 21041
+ 5 21043
= 21047 8
* 5 21018
+ 15388 59
= 21049 21050
spec 73 14208 7205
spec 21051 240 21052
refl 21046
law 21054
subst 21048 21041 20973 21053 21055
+ 1 21043
= 21044 21057
refl 21042
law 21059
subst 21058 52 1 7198 21060
subst 21045 21046 20974 21056 21061
spec 7204 20966 7206
subst 21040 21042 20974 21062 21063
refl 21001
law 21065
subst 21039 20999 20974 21064 21066
subst 21005 21006 20975 21037 21067
* 6008 1
+ 59 70
= 21069 21070
spec 79 5 7770
spec 21071 20967 21072
subst 20972 21001 20975 21068 21073
subst 20972 20975 20870 20998 21074
* 13 19803
* 6008 19838
= 21077 21069
= 19838 1
+ 20966 51
+ 20969 51
= 21081 1
+ 14208 4485
+ 14201 428
+ 51 21018
= 21084 21085
+ 14230 8
+ 14230 1
+ 5 21088
= 21087 21089
all 21090
spec 34 14208 2994
spec 21091 51 21092
spec 21086 240 21093
+ 14208 4483
+ 14201 2492
= 21096 21018
refl 21095
law 21098
subst 21097 4483 4485 4490 21099
+ 20969 1
+ 14201 1030
= 21101 21102
+ 14230 5
+ 21104 1
= 21105 21087
all 21106
spec 23 14208 2994
spec 21107 240 21108
spec 21103 51 21109
subst 21082 21095 21083 21100 21110
subst 21082 21083 20967 21094 21111
s 20966
= 1 21081
+ 20966 0
s 21115
+ 20969 0
s 21117
= 21118 193
add0 20966
law 21120
refl 21116
law 21122
subst 21119 21115 20966 21121 21123
addS 20966 0
law 21125
subst 21082 21116 21113 21124 21126
refl 21080
law 21128
subst 21114 21080 21113 21127 21129
= 19838 193
= 19837 1
* 7670 240
* 4485 457
= 21134 1
+ 240 14208
spec 4488 14208 4489
+ 20517 14208
+ 10800 14201
+ 1 14201
= 21139 21140
spec 56 240 2994
refl 21138
law 21143
subst 21141 20517 240 21142 21144
= 15343 15345
spec 7297 127 7298
spec 21146 240 21147
subst 21135 21138 21136 21145 21148
subst 21135 21136 20966 21137 21149
= 19837 5347
= 241 1
spec 15789 51 15790
= 1 4483
= 4483 1
= 4496 193
add0 127
law 21157
refl 7702
law 21159
subst 21156 7701 127 21158 21160
addS 127 0
law 21162
subst 21155 7702 238 21161 21163
refl 7696
law 21165
subst 21154 7696 238 21164 21166
subst 21152 7696 7670 21153 21167
refl 19802
law 21169
subst 21151 238 7670 21168 21170
subst 21132 21133 20966 21150 21171
refl 19803
law 21173
subst 21131 19802 20966 21172 21174
subst 21079 21113 21080 21130 21175
subst 21079 21080 20967 21112 21176
refl 21076
law 21178
subst 21078 19803 20967 21177 21179
= 20839 19843
spec 20368 1 20369
refl 20835
law 21183
subst 21181 8 13 21182 21184
subst 20965 21076 20968 21180 21185
subst 20965 20968 20870 21075 21186
refl 20836
law 21188
subst 20964 20835 20870 21187 21189
subst 20865 20871 20863 20963 21190
subst 20864 20836 20863 21191 21189
+ 20860 20974
+ 4773 127
+ 14228 21194
+ 17 21195
+ 21196 20977
= 21197 1
+ 5327 20859
+ 20857 21199
+ 1 21200
+ 5 21201
+ 1757 21195
+ 15388 21203
+ 5 21204
+ 17 21205
= 21206 1
+ 5 21200
+ 1 21208
+ 17 21204
+ 5 21210
= 21211 8
= 21210 1
+ 5 21199
+ 20857 21214
+ 17 21203
+ 15388 21216
= 21217 20889
+ 17 20896
+ 1757 25
= 21219 21220
+ 5 113
= 8358 21222
all 21223
spec 34 5 2994
spec 21224 5327 21225
spec 21221 20859 21226
refl 21215
law 21228
subst 21218 21214 20861 21227 21229
+ 17 20889
+ 15388 25
= 21231 21232
spec 21224 20857 21225
spec 21233 21199 21234
subst 21213 21215 20862 21230 21235
refl 21209
law 21237
subst 21212 21208 20862 21236 21238
spec 21224 1 21225
spec 32 21200 21240
subst 21207 21209 20863 21239 21241
+ 20859 20974
+ 5 21243
+ 21195 20977
+ 17 21245
= 21246 25
= 21245 1
+ 5327 20858
+ 20857 21249
+ 1 21250
+ 14209 21251
+ 1757 21194
+ 15388 21253
+ 5 21254
+ 14228 21255
= 21256 1
+ 14209 21250
+ 1 21258
+ 14228 21254
+ 5 21260
= 21261 8
= 21260 1
+ 14209 21249
+ 20857 21264
+ 14228 21253
+ 15388 21266
= 21267 20889
+ 14228 20896
+ 14228 1
+ 1757 21270
= 21269 21271
+ 14358 1
+ 5 21273
= 20910 21274
all 21275
spec 34 14209 2994
spec 21276 5327 21277
spec 21272 20858 21278
refl 21265
law 21280
subst 21268 21264 21199 21279 21281
+ 14228 20889
+ 15388 21270
= 21283 21284
spec 21276 20857 21277
spec 21285 21249 21286
subst 21263 21265 21200 21282 21287
refl 21259
law 21289
subst 21262 21258 21200 21288 21290
+ 14228 8
+ 5 21270
= 21292 21293
spec 21276 1 21277
spec 21294 21250 21295
subst 21257 21259 21201 21291 21296
+ 20858 20974
+ 14209 21298
+ 21194 20977
+ 14228 21300
= 21301 21270
= 21300 1
+ 5327 112
+ 20857 21304
+ 1 21305
+ 1790 21306
+ 1757 127
+ 15388 21308
+ 5 21309
+ 4773 21310
= 21311 1
+ 1790 21305
+ 1 21313
+ 4773 21309
+ 5 21315
= 21316 8
= 21315 1
+ 1790 21304
+ 20857 21319
+ 4773 21308
+ 15388 21321
= 21322 20889
+ 4773 20896
+ 1757 20905
= 21324 21325
+ 4869 8
+ 5 13640
= 21327 21328
all 21329
spec 34 1790 2994
spec 21330 5327 21331
spec 21326 112 21332
refl 21320
law 21334
subst 21323 21319 21249 21333 21335
+ 4773 20889
+ 15388 20905
= 21337 21338
spec 21330 20857 21331
spec 21339 21304 21340
subst 21318 21320 21250 21336 21341
refl 21314
law 21343
subst 21317 21313 21250 21342 21344
+ 4773 8
+ 5 20905
= 21346 21347
spec 21330 1 21331
spec 21348 21305 21349
subst 21312 21314 21251 21345 21350
+ 112 20974
+ 1790 21352
+ 127 20977
+ 4773 21354
= 21355 20905
= 21354 1
+ 112 20973
+ 1 21358
+ 127 20976
+ 5 21360
= 21361 8
= 21360 1
+ 112 5327
+ 20857 21364
+ 127 1757
+ 15388 21366
= 21367 20889
spec 7693 5327 7694
refl 21365
law 21370
subst 21368 21364 21304 21369 21371
+ 127 20889
+ 15388 128
= 21373 21374
+ 240 8
+ 5 2436
= 21376 21377
all 21378
spec 34 112 2994
spec 21379 20857 21380
spec 21375 5327 21381
subst 21363 21365 21305 21372 21382
refl 21359
law 21384
subst 21362 21358 21305 21383 21385
spec 21379 1 21380
spec 7744 20973 21387
subst 21357 21359 21306 21386 21388
refl 21353
law 21390
subst 21356 21352 21306 21389 21391
+ 21194 1
+ 4773 128
= 21393 21394
+ 4869 5
+ 21396 1
= 21397 21327
all 21398
spec 23 1790 2994
spec 21399 112 21400
spec 21395 20974 21401
subst 21303 21353 21307 21392 21402
subst 21303 21307 21251 21351 21403
refl 21299
law 21405
subst 21302 21298 21251 21404 21406
+ 21195 1
+ 14228 21393
= 21408 21409
spec 20912 20858 20913
spec 21410 20974 21411
subst 21248 21299 21252 21407 21412
subst 21248 21252 21201 21297 21413
refl 21244
law 21415
subst 21247 21243 21201 21414 21416
+ 21196 1
+ 17 21408
= 21418 21419
spec 8360 20859 8361
spec 21420 20974 21421
subst 21198 21244 21202 21417 21422
subst 21198 21202 20863 21242 21423
+ 20860 20601
+ 21196 20849
= 21426 21418
= 20849 1
* 20967 1
* 20970 5
= 21430 1
* 20966 1
+ 55 21432
* 20969 5
+ 358 21434
= 21435 1
+ 1 21432
+ 5 21434
= 21438 8
= 21434 1
* 14208 1
+ 21441 6188
* 14201 5
+ 21443 6559
= 21444 1
+ 20857 6188
+ 15388 6559
= 21447 20889
refl 21446
law 21449
subst 21448 6188 5327 14736 21450
= 21444 15352
= 21443 1
* 127 5327
* 240 1757
= 21455 1
* 5293 240
* 1790 1
* 5 6188
= 21458 21459
spec 85 127 7151
spec 21460 240 21461
* 7180 240
* 8756 457
= 21464 5347
spec 6535 1 6536
refl 21463
law 21467
subst 21465 7180 5293 21466 21468
= 1 21464
spec 6563 1 6564
spec 14683 240 21471
subst 21470 21463 21454 21472 21468
subst 21456 21463 21457 21469 21473
subst 21456 21457 20857 21462 21474
* 127 6188
* 240 6559
= 21477 6188
refl 21476
law 21479
subst 21478 6188 5327 14736 21480
spec 15556 1 15557
subst 21453 21476 21454 21481 21482
subst 21453 21454 20857 21475 21483
refl 21442
law 21485
subst 21452 21441 20857 21484 21486
subst 21445 21446 20973 21451 21487
* 20969 1
+ 15554 7231
= 21489 21490
* 21104 1
+ 15580 59
= 21492 21493
all 21494
spec 80 14208 2994
spec 21495 240 21496
spec 21491 1 21497
subst 21440 21442 20973 21488 21498
refl 21437
law 21500
subst 21439 21432 20973 21499 21501
+ 1 21434
= 21435 21503
refl 21433
law 21505
subst 21504 55 1 15354 21506
subst 21436 21437 20974 21502 21507
* 20970 1
+ 55 21489
= 21509 21510
spec 7297 20966 7298
spec 21511 1 21512
subst 21431 21433 20974 21508 21513
= 20849 64
subst 21515 19803 20967 21177 20852
subst 21428 21429 20974 21514 21516
refl 21425
law 21518
subst 21427 20601 20974 21517 21519
+ 1 20849
= 20855 21521
= 20846 1
= 20846 7692
= 20845 1
= 20845 70
refl 20842
law 21527
subst 21526 19803 20967 21177 21528
subst 21525 21000 20867 21034 21529
refl 20843
law 21531
subst 21524 20842 20867 21530 21532
subst 21523 20892 20860 20924 21533
+ 20843 20601
refl 21535
law 21536
subst 21522 20843 20860 21534 21537
subst 20856 21425 21193 21520 21538
subst 20856 21193 20863 21424 21539
subst 20856 20863 20836 21192 21540
subst 20848 20601 17 20854 21541
subst 20841 20843 457 20844 21542
mp 20837 20838 21543
intro 21544
mp 20834 2994 21545
intro 21546
gen 21547
mp 20829 2994 21548
intro 21549
dne 21550
mp 20826 2994 21551
intro 21552
gen 21553
mp 332 20821 21554
intro 21555
dne 21556
mp 768 20815 21557
intro 21558
intro 21559
intro 21560
gen 21561
gen 21562
gen 21563
gen 21564
gen 21565
mp 778 20808 21566
intro 21567
+ 6171 17
* 878 21569
+ 112 21570
= 21571 1
* 1 3374
* 112 112
* 17 21574
* 1 21575
+ 5 7660
+ 21576 21577
+ 21573 21578
+ 14198 21579
+ 64 21580
* 5 21569
+ 21582 112
* 21583 238
+ 21584 17
= 1 21585
= 21585 1
+ 21576 7660
+ 21573 21588
+ 14198 21589
+ 64 21590
+ 21591 5
* 5 4539
* 127 127
* 112 21594
* 5 21595
+ 112 4539
+ 21596 21597
+ 21593 21598
+ 6487 21599
+ 3364 21600
+ 21601 17
= 21602 1
+ 21590 5
+ 64 21604
+ 21600 17
+ 3364 21606
= 21607 3365
= 21606 1
+ 21589 5
+ 14198 21610
+ 21599 17
+ 6487 21612
= 21613 14265
= 21612 1
+ 21588 5
+ 21573 21616
+ 21598 17
+ 21593 21618
+ 21593 1
= 21619 21620
= 21618 1
+ 7660 5
+ 21576 21623
+ 21597 17
+ 21596 21625
+ 21596 1
= 21626 21627
= 21625 1
+ 5 3374
+ 17 21630
+ 112 25
+ 17 113
= 21632 21633
spec 7745 5 7746
spec 21634 3374 21635
+ 17 14913
+ 4539 17
+ 112 21638
= 21639 113
= 4540 7677
spec 15 3374 2994
spec 21641 5 21642
refl 21637
law 21644
subst 21640 14913 21630 21643 21645
+ 21597 1
+ 112 4540
= 21647 21648
spec 13668 3374 13669
spec 21649 5 21650
subst 21629 21637 21631 21646 21651
subst 21629 21631 21577 21636 21652
refl 21624
law 21654
subst 21628 21623 21577 21653 21655
+ 21598 1
+ 21596 21647
= 21657 21658
* 240 240
* 127 21660
* 17 21661
+ 21662 5
+ 21663 1
+ 21662 8
= 21664 21665
all 21666
spec 23 21576 2994
spec 21667 7660 21668
spec 21659 5 21669
subst 21622 21624 21578 21656 21670
refl 21617
law 21672
subst 21621 21616 21578 21671 21673
+ 21599 1
+ 21593 21657
= 21675 21676
* 17 14208
+ 21678 5
+ 21679 1
+ 21678 8
= 21680 21681
all 21682
spec 23 21573 2994
spec 21683 21588 21684
spec 21677 5 21685
subst 21615 21617 21579 21674 21686
refl 21611
law 21688
subst 21614 21610 21579 21687 21689
+ 21600 1
+ 6487 21675
= 21691 21692
spec 14638 21589 14639
spec 21693 5 21694
subst 21609 21611 21580 21690 21695
refl 21605
law 21697
subst 21608 21604 21580 21696 21698
+ 21601 1
+ 3364 21691
= 21700 21701
spec 15809 21590 15810
spec 21702 5 21703
subst 21603 21605 21581 21699 21704
= 21585 42
= 21584 1
+ 21573 17
+ 64 21708
* 21709 7668
+ 21593 112
+ 3364 21711
* 21712 7670
= 21713 1
+ 64 14198
+ 21715 21589
+ 3364 6487
+ 21717 1
+ 3364 14265
= 21718 21719
spec 15809 14198 15810
spec 21720 21589 21721
* 64 7668
* 21708 7668
+ 21723 21724
* 3364 7670
* 21711 7670
+ 21726 21727
= 21728 1
+ 21715 21724
+ 21717 21727
= 21731 21718
= 21727 1
+ 21573 21576
+ 21734 7660
+ 21593 21596
+ 21736 1
+ 21593 21627
= 21737 21738
spec 21683 21576 21684
spec 21739 7660 21740
* 21573 7668
+ 21742 7669
* 21593 7670
+ 21744 7671
= 21745 1
+ 21734 7669
+ 21736 7671
= 21748 21737
refl 21747
law 21750
subst 21749 7669 7660 7688 21751
= 21745 8375
= 21744 1
* 21573 51
* 21573 112
+ 21755 21756
* 21593 51
* 21593 127
+ 21758 21759
= 21760 1
+ 21573 21756
+ 21593 21759
= 21763 21620
= 21759 1
* 3374 112
* 1 21766
* 4539 127
* 5 21768
= 21769 59
* 112 7180
= 9002 21771
spec 6518 112 6519
spec 21772 112 21773
refl 21767
law 21775
subst 21770 21766 21575 21774 21776
* 21593 1
* 5 9002
= 21778 21779
spec 85 3374 7151
spec 21780 112 21781
subst 21765 21767 21576 21777 21782
refl 21762
law 21784
subst 21764 21756 21576 21783 21785
+ 1 21759
= 21760 21787
spec 53 21573 2994
refl 21757
law 21790
subst 21788 21755 21573 21789 21791
subst 21761 21762 21734 21786 21792
* 21593 428
+ 21758 21778
= 21794 21795
* 21678 8
* 21678 5
* 21678 1
+ 21798 21799
= 21797 21800
all 21801
spec 74 21573 2994
spec 21802 51 21803
spec 21796 112 21804
subst 21754 21757 21734 21793 21805
refl 21743
law 21807
subst 21753 21742 21734 21806 21808
subst 21746 21747 21735 21752 21809
* 21711 1
+ 21778 601
= 21811 21812
* 21679 1
+ 21799 59
= 21814 21815
all 21816
spec 80 21573 2994
spec 21817 17 21818
spec 21813 7668 21819
subst 21733 21743 21735 21810 21820
subst 21733 21735 21589 21741 21821
refl 21730
law 21823
subst 21732 21724 21589 21822 21824
+ 1 21727
= 21728 21826
= 21726 1
* 64 51
+ 21829 14861
* 3364 51
+ 21831 6490
= 21832 1
+ 64 14861
+ 3364 6490
= 21835 3365
refl 21834
law 21837
subst 21836 14861 14198 14905 21838
+ 1 6490
= 21832 21840
spec 53 64 2994
refl 21830
law 21843
subst 21841 21829 64 21842 21844
subst 21833 21834 21715 21839 21845
* 3364 428
+ 21831 14901
= 21847 21848
spec 15770 51 15771
spec 21849 112 21850
subst 21828 21830 21715 21846 21851
refl 21725
law 21853
subst 21827 21723 21715 21852 21854
subst 21729 21730 21716 21825 21855
* 21712 1
+ 14901 21811
= 21857 21858
spec 14917 21708 14918
spec 21859 7668 21860
subst 21714 21725 21716 21856 21861
subst 21714 21716 21591 21722 21862
* 21709 261
* 21712 238
= 21865 21857
refl 21864
law 21867
subst 21866 261 7668 7715 21868
= 21584 7975
= 21583 1
+ 64 21573
+ 21872 17
+ 3364 21593
+ 21874 1
+ 3364 21620
= 21875 21876
spec 15809 21573 15810
spec 21877 17 21878
= 21583 7730
= 21582 1
* 1 21630
* 5 25
+ 3364 59
= 21883 21884
spec 73 5 7205
spec 21885 3374 21886
= 21582 59
= 21569 1
= 21569 42
refl 747
law 21891
subst 21890 657 3374 7763 21892
subst 21889 14913 21630 21643 21893
refl 750
law 21895
subst 21888 747 21630 21894 21896
subst 21881 21882 21872 21887 21897
refl 751
law 21899
subst 21880 750 21872 21898 21900
subst 21871 21873 21709 21879 21901
refl 752
law 21903
subst 21870 751 21709 21902 21904
subst 21707 21864 21710 21869 21905
subst 21707 21710 21591 21863 21906
refl 753
law 21908
subst 21706 752 21591 21907 21909
subst 21587 21592 21581 21705 21910
subst 21586 753 21581 21911 21909
+ 21576 21630
+ 21573 21913
+ 14198 21914
+ 64 21915
+ 17 21916
+ 17 4539
+ 21596 21918
+ 21593 21919
+ 6487 21920
+ 3364 21921
+ 112 21922
= 21923 1
+ 17 21915
+ 64 21925
+ 112 21921
+ 3364 21927
= 21928 3365
= 21927 1
+ 17 21914
+ 14198 21931
+ 112 21920
+ 6487 21933
= 21934 14265
= 21933 1
+ 17 21913
+ 21573 21937
+ 112 21919
+ 21593 21939
= 21940 21620
= 21939 1
+ 21576 21631
+ 112 21918
+ 21596 21944
= 21945 21627
refl 21943
law 21947
subst 21946 21631 21577 21636 21948
+ 112 21627
+ 21596 113
= 21950 21951
spec 7745 21576 7746
spec 21952 21630 21953
subst 21942 21943 21578 21949 21954
refl 21938
law 21956
subst 21941 21937 21578 21955 21957
+ 112 21620
+ 21593 113
= 21959 21960
spec 7745 21573 7746
spec 21961 21913 21962
subst 21936 21938 21579 21958 21963
refl 21932
law 21965
subst 21935 21931 21579 21964 21966
+ 112 14265
+ 6487 113
= 21968 21969
spec 7745 14198 7746
spec 21970 21914 21971
subst 21930 21932 21580 21967 21972
refl 21926
law 21974
subst 21929 21925 21580 21973 21975
+ 112 3365
+ 3364 113
= 21977 21978
spec 7745 64 7746
spec 21979 21915 21980
subst 21924 21926 21581 21976 21981
= 21571 113
= 21570 1
+ 1 2648
+ 51 21985
* 21986 21630
+ 5 6184
+ 51 21988
* 21989 21918
= 21990 1
+ 14198 21734
+ 64 21992
+ 21630 21993
+ 6487 21736
+ 3364 21995
+ 21918 21996
= 21997 1
+ 21576 3374
+ 21573 21999
+ 14198 22000
+ 64 22001
+ 5 22002
+ 21596 4539
+ 21593 22004
+ 6487 22005
+ 3364 22006
+ 17 22007
= 22008 1
+ 5 22001
+ 64 22010
+ 17 22006
+ 3364 22012
= 22013 3365
= 22012 1
+ 5 22000
+ 14198 22016
+ 17 22005
+ 6487 22018
= 22019 14265
= 22018 1
+ 5 21999
+ 21573 22022
+ 17 22004
+ 21593 22024
= 22025 21620
+ 17 21627
+ 21596 25
= 22027 22028
spec 21224 21576 21225
spec 22029 3374 22030
refl 22023
law 22032
subst 22026 22022 21913 22031 22033
+ 17 21620
+ 21593 25
= 22035 22036
spec 21224 21573 21225
spec 22037 21999 22038
subst 22021 22023 21914 22034 22039
refl 22017
law 22041
subst 22020 22016 21914 22040 22042
+ 17 14265
+ 6487 25
= 22044 22045
spec 21224 14198 21225
spec 22046 22000 22047
subst 22015 22017 21915 22043 22048
refl 22011
law 22050
subst 22014 22010 21915 22049 22051
+ 17 3365
+ 3364 25
= 22053 22054
spec 21224 64 21225
spec 22055 22001 22056
subst 22009 22011 21916 22052 22057
+ 3374 21993
+ 5 22059
+ 4539 21996
+ 17 22061
= 22062 25
= 22061 1
+ 3374 21992
+ 64 22065
+ 4539 21995
+ 3364 22067
= 22068 3365
= 22067 1
+ 3374 21734
+ 14198 22071
+ 4539 21736
+ 6487 22073
= 22074 14265
= 22073 1
+ 3374 21576
+ 21573 22077
+ 4539 21596
+ 21593 22079
= 22080 21620
spec 21641 21576 21642
refl 22078
law 22083
subst 22081 22077 21999 22082 22084
+ 4539 21620
+ 21593 4540
= 22086 22087
+ 14208 8
+ 14208 1
+ 5 22090
= 22089 22091
all 22092
spec 34 3374 2994
spec 22093 21573 22094
spec 22088 21576 22095
subst 22076 22078 22000 22085 22096
refl 22072
law 22098
subst 22075 22071 22000 22097 22099
+ 4539 14265
+ 6487 4540
= 22101 22102
spec 22093 14198 22094
spec 22103 21734 22104
subst 22070 22072 22001 22100 22105
refl 22066
law 22107
subst 22069 22065 22001 22106 22108
+ 4539 3365
+ 3364 4540
= 22110 22111
spec 22093 64 22094
spec 22112 21992 22113
subst 22064 22066 22002 22109 22114
refl 22060
law 22116
subst 22063 22059 22002 22115 22117
+ 21918 1
+ 17 4540
= 22119 22120
spec 8360 3374 8361
spec 22121 21993 22122
subst 21998 22060 22003 22118 22123
subst 21998 22003 21916 22058 22124
* 51 21630
* 21985 21630
+ 22126 22127
* 51 21918
* 21988 21918
+ 22129 22130
= 22131 1
+ 21630 22127
+ 21918 22130
= 22134 22119
= 22130 1
+ 14198 21576
+ 21872 22137
+ 6487 21596
+ 21874 22139
= 22140 1
+ 21573 22137
+ 64 22142
+ 21593 22139
+ 3364 22144
= 22145 3365
+ 21593 14265
+ 6487 21620
= 22147 22148
+ 21678 1
+ 5 22150
= 21681 22151
all 22152
spec 34 21573 2994
spec 22153 14198 22154
spec 22149 21576 22155
refl 22143
law 22157
subst 22146 22142 21992 22156 22158
spec 21877 22137 21878
subst 22141 22143 21993 22159 22160
* 2648 21630
+ 21882 22162
* 5 21918
* 6184 21918
+ 22164 22165
= 22166 1
+ 21872 22162
+ 21874 22165
= 22169 21875
= 22165 1
* 2648 5
* 2648 3374
+ 22172 22173
* 6184 4539
+ 6541 22175
= 22176 1
+ 14198 22173
+ 6487 22175
= 22179 14265
= 22175 1
* 112 3374
* 1 22182
* 127 4539
* 5 22184
= 22185 59
= 22184 1
* 657 112
* 6171 127
= 22189 5293
refl 22188
law 22191
subst 22190 657 3374 7763 22192
= 1 22189
* 6171 1
* 127 601
= 22195 22196
spec 14684 17 14685
spec 22197 112 22198
subst 22194 22188 22182 22199 22192
subst 22187 22188 21766 22193 22200
subst 22187 21766 21575 21774 22201
refl 22183
law 22203
subst 22186 22182 21575 22202 22204
* 6184 1
* 5 7180
= 22206 22207
spec 85 112 7151
spec 22208 3374 22209
subst 22181 22183 21576 22205 22210
refl 22178
law 22212
subst 22180 22173 21576 22211 22213
+ 1 22175
= 22176 22215
= 6541 1
* 1 148
= 6531 59
spec 7761 5 7762
refl 22218
law 22221
subst 22219 148 2711 22220 22222
spec 22208 5 22209
subst 22217 22218 14198 22223 22224
refl 22174
law 22226
subst 22216 22172 14198 22225 22227
subst 22177 22178 22137 22214 22228
* 6184 25
+ 6541 22206
= 22230 22231
* 6189 8
* 6189 5
+ 22234 6542
= 22233 22235
all 22236
spec 74 2648 2994
spec 22237 5 22238
spec 22232 3374 22239
subst 22171 22174 22137 22229 22240
refl 22168
law 22242
subst 22170 22162 22137 22241 22243
+ 1 22165
= 22166 22245
refl 22163
law 22247
subst 22246 21882 21872 21887 22248
subst 22167 22168 22138 22244 22249
* 21988 1
+ 59 22206
= 22251 22252
spec 79 2648 7770
spec 22253 21630 22254
subst 22136 22163 22138 22250 22255
subst 22136 22138 21993 22161 22256
refl 22133
law 22258
subst 22135 22127 21993 22257 22259
+ 1 22130
= 22131 22261
= 22129 1
* 51 3374
+ 358 22264
* 51 4539
+ 5624 22266
= 22267 1
+ 5 22264
+ 17 22266
= 22270 25
spec 56 3374 2994
refl 22269
law 22273
subst 22271 22264 3374 22272 22274
+ 1 22266
= 22267 22276
refl 22265
law 22278
subst 22277 358 5 14984 22279
subst 22268 22269 21630 22275 22280
* 51 25
+ 5624 55
= 22282 22283
spec 14840 5 14841
spec 22284 3374 22285
subst 22263 22265 21630 22281 22286
refl 22128
law 22288
subst 22262 22126 21630 22287 22289
subst 22132 22133 21994 22260 22290
* 21989 1
+ 55 22251
= 22292 22293
spec 7297 21985 7298
spec 22294 21630 22295
subst 21991 22128 21994 22291 22296
subst 21991 21994 21916 22125 22297
* 21986 747
* 21989 21569
= 22300 22292
refl 22299
law 22302
subst 22301 747 21630 21894 22303
* 1 21569
= 21570 22305
= 878 1
+ 21985 51
+ 21988 51
= 22309 1
+ 51 2648
+ 1 22311
spec 7799 2648 7801
+ 2648 51
+ 1 22314
+ 6184 51
+ 5 22316
= 22317 8
+ 6184 1
+ 1 6184
= 22319 22320
spec 15 2648 2994
spec 22321 51 22322
refl 22315
law 22324
subst 22318 22314 22311 22323 22325
+ 21988 1
+ 5 22319
= 22327 22328
spec 22 2648 7811
spec 22329 51 22330
subst 22310 22315 22312 22326 22331
subst 22310 22312 21986 22313 22332
s 21985
= 1 22309
+ 21985 0
s 22336
+ 21988 0
s 22338
= 22339 193
add0 21985
law 22341
refl 22337
law 22343
subst 22340 22336 21985 22342 22344
addS 21985 0
law 22346
subst 22310 22337 22334 22345 22347
refl 22308
law 22349
subst 22335 22308 22334 22348 22350
= 878 193
= 246 1
* 7668 1
* 7670 5
= 22355 1
+ 55 601
+ 358 6514
= 22358 1
+ 1 601
+ 5 6514
= 22361 8
spec 7761 1 7762
refl 22360
law 22364
subst 22362 601 2648 22363 22365
+ 1 6514
= 22358 22367
refl 22357
law 22369
subst 22368 55 1 15354 22370
subst 22359 22360 21985 22366 22371
* 7670 1
+ 55 7180
= 22373 22374
spec 7297 112 7298
spec 22375 1 22376
subst 22356 22357 21985 22372 22377
= 246 64
refl 266
law 22380
subst 22379 261 7668 7715 22381
subst 22353 22354 21985 22378 22382
refl 746
law 22384
subst 22352 266 21985 22383 22385
subst 22307 22334 22308 22351 22386
subst 22307 22308 21986 22333 22387
refl 748
law 22389
subst 22306 746 21986 22388 22390
subst 21984 22299 21987 22304 22391
subst 21984 21987 21916 22298 22392
refl 749
law 22394
subst 21983 748 21916 22393 22395
subst 21572 21917 21581 21982 22396
subst 21572 21581 753 21912 22397
gen 22398
gen 22399
gen 22400
gen 22401
mp 758 21568 22402
intro 22403
imp 727 20395
all 22405
imp 22406 89
all 22407
imp 22408 89
imp 204 22409
all 22410
spec 22410 1 2994
spec 92 1 2994
mp 92 22412 22413
intro 22414
imp 278 20395
all 22416
imp 22417 89
all 22418
imp 22419 89
imp 234 22420
imp 22410 22421
all 22422
imp 1614 736
all 22424
imp 22425 89
all 22426
imp 22427 89
imp 97 22428
ind 22410
* 6 112
s 22431
* 22432 1
* 294 0
s 22434
= 22433 22435
imp 22436 89
all 22437
imp 22438 89
imp 1614 22439
all 22440
spec 22426 0 2994
spec 181 1 2994
imp 97 186
imp 376 22444
all 15973
spec 125 193 2994
spec 22446 0 22447
spec 22445 1 22448
mp 1614 22449 2994
mp 97 22450 11403
mp 180 22443 22451
intro 22452
dne 22453
intro 22454
gen 22455
mp 22441 22442 22456
intro 22457
intro 22458
mp 22429 22430 22459
spec 20334 5 20335
mp 102 22461 20337
mp 234 22462 2994
mp 204 2994 22463
* 19838 17
s 22465
= 20405 22466
imp 22467 89
all 22468
imp 22469 89
imp 12491 22470
all 22471
imp 22472 89
all 22473
imp 22474 89
* 688 5
= 22476 20602
imp 22477 89
all 22478
imp 22479 89
imp 22480 89
all 22481
* 802 5
= 22483 20614
imp 22484 89
all 22485
imp 22486 89
imp 22487 89
all 22488
imp 22489 89
imp 12454 22490
imp 12287 22491
imp 19836 22492
imp 19829 22493
imp 7645 19886
imp 592 22495
all 22496
* 897 5
s 20640
= 22498 22499
imp 22500 89
all 22501
imp 22502 89
imp 22503 89
all 22504
imp 22505 89
imp 234 22506
imp 11135 22507
imp 22497 22508
imp 19882 22509
all 22510
= 428 494
imp 22512 89
all 22513
imp 22514 89
= 59 902
imp 22516 89
all 22517
imp 22518 89
imp 672 22519
imp 592 22520
all 22521
* 930 5
* 19160 1
s 22524
= 22523 22525
imp 22526 89
all 22527
imp 22528 89
imp 22529 89
all 22530
imp 22531 89
imp 234 22532
imp 683 22533
imp 22522 22534
imp 22515 22535
all 22536
all 22537
spec 704 112 2994
spec 22538 17 22539
spec 22511 17 22540
spec 22494 5 22541
mp 668 22542 2994
mp 679 22543 2994
spec 92 17 2994
mp 12231 22544 22545
mp 952 22546 2994
= 7 241
imp 22548 89
all 22549
imp 22550 89
* 20744 17
s 22552
= 20776 22553
imp 22554 89
all 22555
imp 22556 89
imp 22551 22557
all 22558
imp 22559 89
all 22560
imp 22561 89
= 7 458
imp 22563 89
all 22564
imp 22565 89
* 20087 1
* 20118 17
s 22568
= 22567 22569
imp 22570 89
all 22571
imp 22572 89
imp 22566 22573
all 22574
imp 22575 89
all 22576
imp 22577 89
* 127 22553
+ 22579 17
* 20744 22580
s 22581
= 20776 22582
imp 22583 89
all 22584
imp 22585 89
imp 22551 22586
all 22587
* 17 20602
+ 22589 1
spec 22576 22590 2994
* 930 1
= 22592 5
imp 22593 89
all 22594
imp 22595 89
s 20849
* 20459 22597
* 112 22597
+ 22599 5
* 19838 22600
s 22601
= 1 22582
* 20744 1
s 22604
* 127 22605
+ 22606 1
* 20744 22607
s 22608
* 20746 22605
= 22609 22610
* 20118 1
s 22612
* 5 22613
+ 22614 1
* 20118 22615
s 22616
* 20118 5
s 22618
* 22619 22613
= 22617 22620
all 22621
spec 715 19838 2994
spec 22622 112 22623
spec 22611 5 22624
refl 22602
law 22626
subst 22603 22602 22598 22625 22627
imp 4771 89
* 20746 22553
= 20776 22630
imp 22631 89
all 22632
imp 22633 89
* 20118 240
s 22635
= 22592 22636
imp 22637 89
all 22638
imp 22639 89
* 22636 5
= 22592 22641
imp 22642 89
all 22643
imp 22644 89
imp 22640 22645
= 20696 17
imp 22647 89
all 22648
imp 22649 89
= 20696 69
imp 22651 89
all 22652
imp 22653 89
imp 22650 22654
all 22655
* 193 457
s 22657
spec 612 22658 2994
spec 22656 20459 22659
spec 22646 22597 22660
= 7 240
imp 22662 89
all 22663
imp 22664 89
= 22567 22636
imp 22666 89
all 22667
imp 22668 89
imp 20773 22669
spec 22670 1 2994
spec 210 1 2994
spec 209 127 22672
spec 615 1 2994
spec 614 127 22674
mp 22551 22675 2994
mp 8569 22673 22676
mp 22629 22677 2994
mp 22665 22671 22678
mp 20780 22661 22679
mp 22634 2994 22680
intro 22681
* 20118 112
s 22683
* 22636 22684
= 22567 22685
imp 22686 89
all 22687
imp 22688 89
subst 2997 1 127 2994 3017
* 458 902
s 22691
* 22692 1
= 22693 5
imp 22694 89
all 22695
imp 22696 89
* 22597 20459
= 1 22630
* 20746 1
* 1 20746
= 22700 22701
spec 66 20459 2994
spec 22702 22597 22703
refl 22598
law 22705
subst 22699 22598 22698 22704 22706
* 19130 1
= 22708 22553
imp 22709 89
all 22710
imp 22711 89
= 22693 22684
imp 22713 89
all 22714
imp 22715 89
* 22684 5
= 22693 22717
imp 22718 89
all 22719
imp 22720 89
imp 22716 22721
* 1022 935
s 22723
* 22724 1
= 22725 17
imp 22726 89
all 22727
imp 22728 89
= 22725 69
imp 22730 89
all 22731
imp 22732 89
imp 22729 22733
all 22734
spec 612 19101 2994
spec 22735 22597 22736
spec 22722 20459 22737
* 19101 17
= 22739 22597
spec 22710 17 2994
mp 22740 22741 2994
intro 22742
mp 22712 22738 22743
subst 22697 22698 22598 22707 22744
subst 22689 127 1 22690 22745
mp 22634 2994 22746
intro 22747
mp 22629 22682 22748
intro 22749
dne 22750
subst 22596 22598 22602 22628 22751
intro 22752
gen 22753
mp 22588 22591 22754
intro 22755
mp 22578 2994 22756
intro 22757
gen 22758
mp 22479 2994 22759
intro 22760
dne 22761
mp 22562 2994 22762
intro 22763
gen 22764
mp 22482 22547 22765
intro 22766
dne 22767
mp 22475 2994 22768
intro 22769
gen 22770
mp 22408 22464 22771
intro 22772
dne 22773
intro 22774
intro 22775
gen 22776
mp 22423 22460 22777
mp 22411 22415 22778
intro 22779
intro 22780
gen 22781
gen 22782
mp 745 22404 22783
intro 22784
s 148
* 17 22786
+ 22787 5
* 112 22788
s 22789
= 22790 1
* 17 17
* 5 22792
* 1 22793
+ 7128 3364
+ 22794 22795
+ 51 22796
s 657
* 22798 22786
= 1 22799
= 22799 1
+ 51 3364
+ 51 7128
* 22802 22803
+ 51 3374
+ 51 2711
* 22805 22806
= 22807 1
+ 22794 3364
+ 22803 22809
* 5 21575
+ 22811 3374
+ 22806 22812
= 22813 1
+ 7128 22809
+ 51 22815
+ 2711 22812
+ 51 22817
= 22818 428
+ 22811 1
+ 2711 22820
+ 22811 7144
= 22821 22822
+ 6486 8
+ 5 8355
= 22824 22825
all 22826
spec 34 7128 2994
spec 22827 22794 22828
spec 22823 3364 22829
refl 22816
law 22831
subst 22819 22815 22796 22830 22832
+ 22806 1
+ 51 7144
= 22834 22835
spec 9949 7128 9950
spec 22836 22809 22837
subst 22814 22816 22797 22833 22838
* 51 22803
* 3364 22803
+ 22840 22841
* 51 22806
* 3374 22806
+ 22843 22844
= 22845 1
+ 22803 22841
+ 22806 22844
= 22848 22834
= 22844 1
+ 3364 22794
+ 1 3374
= 3379 22852
spec 15 3364 2994
spec 22853 22794 22854
* 3364 7128
+ 21831 22856
* 3374 51
* 3374 2711
+ 22858 22859
= 22860 1
+ 3364 22856
+ 3374 22859
= 22863 3379
= 22859 1
* 1 22792
* 5 22866
* 5 21574
* 17 22868
= 22869 1
* 64 22792
spec 14903 22792 14904
* 59 22792
* 69 21574
* 1 21574
= 22874 22875
refl 22873
law 22877
subst 22876 59 64 14939 22878
= 1 22874
spec 84 22792 14944
subst 22880 22873 22867 22881 22878
subst 22870 22873 22871 22879 22882
subst 22870 22871 22794 22872 22883
* 17 7128
* 5 22885
* 112 2711
* 17 22887
= 22888 70
= 22887 1
* 7128 17
spec 7150 17 7152
* 70 17
* 148 112
= 22894 2648
refl 22893
law 22896
subst 22895 70 7128 7157 22897
= 1 22894
spec 6496 17 7162
subst 22899 22893 22885 22900 22897
subst 22890 22893 22891 22898 22901
subst 22890 22891 22866 22892 22902
refl 22886
law 22904
subst 22889 22885 22866 22903 22905
spec 6493 7128 6499
subst 22865 22886 22867 22906 22907
subst 22865 22867 22794 22884 22908
refl 22862
law 22910
subst 22864 22856 22794 22909 22911
+ 1 22859
= 22860 22913
spec 53 3364 2994
refl 22857
law 22916
subst 22914 21831 3364 22915 22917
subst 22861 22862 22851 22912 22918
* 3374 428
+ 22858 6491
= 22920 22921
* 4539 8
* 4539 5
+ 22924 9002
= 22923 22925
all 22926
spec 74 3364 2994
spec 22927 51 22928
spec 22922 7128 22929
subst 22850 22857 22851 22919 22930
subst 22850 22851 22809 22855 22931
refl 22847
law 22933
subst 22849 22841 22809 22932 22934
+ 1 22844
= 22845 22936
= 22843 1
* 51 7128
+ 16993 22939
* 51 2711
+ 16993 22941
= 22942 1
+ 51 22939
+ 51 22941
= 22945 428
spec 56 7128 2994
refl 22944
law 22948
subst 22946 22939 7128 22947 22949
+ 1 22941
= 22942 22951
refl 22940
law 22953
subst 22952 16993 51 17073 22954
subst 22943 22944 22803 22950 22955
* 51 428
+ 16993 55
= 22957 22958
spec 14840 51 14841
spec 22959 7128 22960
subst 22938 22940 22803 22956 22961
refl 22842
law 22963
subst 22937 22840 22803 22962 22964
subst 22846 22847 22810 22935 22965
* 22805 1
+ 55 6491
= 22967 22968
spec 7297 3364 7298
spec 22969 22803 22970
subst 22808 22842 22810 22966 22971
subst 22808 22810 22797 22839 22972
* 22802 706
* 22805 22786
= 22975 22967
= 22786 1
+ 7128 51
+ 1 2711
= 7144 22979
spec 15 7128 2994
spec 22980 51 22981
s 7128
+ 2711 51
= 1 22984
= 22984 1
+ 7128 0
s 22987
+ 2711 0
s 22989
= 22990 193
add0 7128
law 22992
refl 22988
law 22994
subst 22991 22987 7128 22993 22995
addS 7128 0
law 22997
subst 22986 22988 22983 22996 22998
refl 22978
law 23000
subst 22985 22978 22983 22999 23001
= 22786 193
refl 706
law 23004
subst 23003 70 7128 7157 23005
subst 22977 22983 22978 23002 23006
subst 22977 22978 22803 22982 23007
refl 22974
law 23009
subst 22976 706 22803 23008 23010
* 1 22786
= 22799 23012
= 22798 1
+ 3364 51
spec 22853 51 22854
s 3364
+ 3374 51
= 1 23018
= 23018 1
+ 3364 0
s 23021
+ 3374 0
s 23023
= 23024 193
add0 3364
law 23026
refl 23022
law 23028
subst 23025 23021 3364 23027 23029
addS 3364 0
law 23031
subst 23020 23022 23017 23030 23032
refl 23015
law 23034
subst 23019 23015 23017 23033 23035
= 22798 193
refl 711
law 23038
subst 23037 69 3364 6506 23039
subst 23014 23017 23015 23036 23040
subst 23014 23015 22802 23016 23041
refl 712
law 23043
subst 23013 711 22802 23042 23044
subst 22801 22974 22804 23011 23045
subst 22801 22804 22797 22973 23046
subst 22800 712 22797 23047 23044
+ 22796 51
+ 2711 3374
+ 22811 23050
+ 23051 51
= 23052 1
+ 51 22795
+ 22794 23054
+ 22811 428
+ 51 22820
= 23056 23057
* 17 21595
+ 23059 8
+ 23059 1
+ 5 23061
= 23060 23062
all 23063
spec 34 22794 2994
spec 23064 51 23065
spec 23058 22795 23066
+ 22795 51
+ 22794 23068
+ 23050 51
+ 22811 23070
= 23071 22820
= 23070 1
+ 7128 22802
+ 2711 428
= 23075 22835
spec 22827 51 22828
spec 23076 3364 23077
+ 7128 23015
+ 2711 23018
= 23080 7144
refl 23079
law 23082
subst 23081 23015 22802 23016 23083
+ 23050 1
+ 2711 3379
= 23085 23086
+ 6486 5
+ 23088 1
= 23089 22824
all 23090
spec 23 7128 2994
spec 23091 3364 23092
spec 23087 51 23093
subst 23073 23079 23074 23084 23094
subst 23073 23074 23054 23078 23095
refl 23069
law 23097
subst 23072 23068 23054 23096 23098
+ 23051 1
+ 22811 23085
= 23100 23101
+ 23059 5
+ 23103 1
= 23104 23060
all 23105
spec 23 22794 2994
spec 23106 22795 23107
spec 23102 51 23108
subst 23053 23069 23055 23099 23109
subst 23053 23055 22797 23067 23110
s 22796
= 1 23052
+ 22796 0
s 23114
+ 23051 0
s 23116
= 23117 193
add0 22796
law 23119
refl 23115
law 23121
subst 23118 23114 22796 23120 23122
addS 22796 0
law 23124
subst 23053 23115 23112 23123 23125
refl 23049
law 23127
subst 23113 23049 23112 23126 23128
= 22790 193
= 22789 1
* 1 3364
+ 23132 5
+ 1 23133
* 17 23134
* 5 3374
+ 23136 17
+ 5 23137
* 112 23138
= 23139 1
* 17 23133
+ 70 23141
* 112 23137
+ 148 23143
= 23144 1
+ 7128 23141
+ 2711 23143
= 23147 7144
= 23143 1
* 17 23132
+ 23150 69
* 112 23136
+ 23152 657
= 23153 1
+ 22794 69
+ 22811 657
= 23156 22820
refl 23155
law 23158
subst 23157 69 3364 6506 23159
+ 1 657
= 23153 23161
= 23152 1
* 17 3364
* 1 23164
* 5 22182
= 23166 59
= 22182 1
* 3364 17
spec 6493 17 6499
* 69 17
= 22188 2648
refl 23171
law 23173
subst 23172 69 3364 6506 23174
= 1 22188
spec 6513 17 6520
subst 23176 23171 23164 23177 23174
subst 23168 23171 23169 23175 23178
subst 23168 23169 22793 23170 23179
refl 23165
law 23181
subst 23167 23164 22793 23180 23182
* 7128 3364
spec 7150 3364 7152
* 70 3364
* 148 3374
= 23187 21573
refl 23186
law 23189
subst 23188 70 7128 7157 23190
= 1 23187
spec 6496 3364 7162
subst 23192 23186 23150 23193 23190
subst 23163 23186 23184 23191 23194
subst 23163 23184 23165 23185 23195
subst 23163 23165 22794 23183 23196
refl 23151
law 23198
subst 23162 23150 22794 23197 23199
subst 23154 23155 22809 23160 23200
+ 23136 1
* 112 23202
+ 23152 601
= 23203 23204
spec 7183 23132 7184
spec 23205 5 23206
subst 23149 23151 22809 23201 23207
refl 23146
law 23209
subst 23148 23141 22809 23208 23210
+ 1 23143
= 23144 23212
refl 23142
law 23214
subst 23213 70 7128 7157 23215
subst 23145 23146 22815 23211 23216
spec 7178 23133 7185
subst 23140 23142 22815 23217 23218
subst 23140 22815 22796 22830 23219
= 22789 601
= 22788 1
+ 23133 1
+ 23137 5
= 23224 1
+ 23132 13
+ 23136 8
+ 5 23202
= 23227 23228
* 17 4539
+ 23230 8
+ 23230 1
+ 5 23232
= 23231 23233
all 23234
spec 34 23132 2994
spec 23235 1 23236
spec 23229 5 23237
+ 23132 8
+ 23136 18
= 23240 23202
refl 23239
law 23242
subst 23241 8 13 21182 23243
+ 23137 1
+ 23136 25
= 23245 23246
+ 23230 5
+ 23248 1
= 23249 23231
all 23250
spec 23 23132 2994
spec 23251 5 23252
spec 23247 1 23253
subst 23225 23239 23226 23244 23254
subst 23225 23226 23134 23238 23255
= 22788 13
= 22787 1
* 5 22803
* 17 22806
= 23260 1
+ 5 23132
spec 20368 23132 20369
* 5 7128
+ 7194 23264
* 17 2711
+ 7673 23266
= 23267 1
+ 5 23264
+ 17 23266
= 23270 25
= 23266 1
* 64 17
spec 14903 17 14904
* 59 17
* 69 112
= 23276 2648
refl 23275
law 23278
subst 23277 59 64 14939 23279
= 1 23276
spec 84 17 14944
subst 23281 23275 23264 23282 23279
subst 23272 23275 23273 23280 23283
subst 23272 23273 23132 23274 23284
refl 23269
law 23286
subst 23271 23264 23132 23285 23287
+ 1 23266
= 23267 23289
refl 23265
law 23291
subst 23290 7194 5 8382 23292
subst 23268 23269 23262 23288 23293
spec 8388 7128 8391
subst 23261 23265 23262 23294 23295
subst 23261 23262 23133 23263 23296
= 22787 70
refl 707
law 23299
subst 23298 706 22803 23008 23300
subst 23258 23259 23133 23297 23301
refl 708
law 23303
subst 23257 707 23133 23302 23304
subst 23222 23223 23134 23256 23305
refl 709
law 23307
subst 23221 708 23134 23306 23308
subst 23131 23135 22796 23220 23309
refl 710
law 23311
subst 23130 709 22796 23310 23312
subst 22791 23112 23049 23129 23313
subst 22791 23049 22797 23111 23314
subst 22791 22797 712 23048 23315
gen 23316
gen 23317
gen 23318
mp 716 22785 23319
intro 23320
* 16406 5
* 19101 1
s 23323
= 23322 23324
imp 23325 89
all 23326
imp 23327 89
imp 23328 89
all 23329
imp 23330 89
= 58 240
imp 23332 89
all 23333
spec 19835 193 2994
spec 432 1 2994
mp 432 23335 23336
imp 848 186
imp 19713 23338
spec 22446 17 22447
spec 23339 112 23340
+ 193 5
= 23342 17
spec 725 5 2994
+ 6 17
= 23345 1
+ 51 13
+ 168 5
= 1 23348
= 23348 1
+ 10989 5
= 23351 1
+ 51 18
= 23353 428
refl 7798
law 23355
subst 23354 8 13 21182 23356
+ 10989 1
+ 51 25
= 23358 23359
spec 9949 5 9950
spec 23360 1 23361
subst 23352 7798 23347 23357 23362
= 23348 13
= 168 1
+ 5 51
spec 20368 51 20369
= 1 10994
= 10994 1
s 11083
= 10999 193
refl 23370
law 23372
subst 23371 11083 5 12862 23373
addS 5 0
law 23375
subst 23369 23370 6 23374 23376
refl 23366
law 23378
subst 23368 23366 6 23377 23379
subst 23365 23366 7293 23367 23380
refl 7
law 23382
subst 23364 6 7293 23381 23383
subst 23350 9947 23347 23363 23384
subst 23349 7 23347 23385 23383
+ 428 5
spec 9949 1 9950
spec 9948 5 23388
= 23345 42
= 6 1
spec 14 51 6022
= 1 23366
= 23366 1
s 11075
= 23370 193
refl 23395
law 23397
subst 23396 11075 1 11090 23398
addS 1 0
law 23400
subst 23394 23395 193 23399 23401
refl 17099
law 23403
subst 23393 17099 193 23402 23404
subst 23391 17099 428 23392 23405
refl 23342
law 23407
subst 23390 193 428 23406 23408
subst 23346 23387 23347 23389 23409
subst 23346 23347 7 23386 23410
subst 23346 7 17 2994 23411
mp 23343 23344 23412
intro 23413
mp 727 23341 23414
mp 1311 23415 2994
mp 12454 23337 23416
* 19977 5
s 22708
= 23418 23419
imp 23420 89
all 23421
imp 23422 89
imp 23423 89
all 23424
imp 23425 89
* 16406 1
* 16405 16405
* 16405 23428
s 23429
= 23427 23430
imp 23431 89
all 23432
= 428 16405
imp 23434 89
all 23435
imp 23436 89
spec 655 684 2994
spec 18616 240 18617
mp 18606 23439 18619
mp 19882 23440 2994
mp 23437 23438 23441
* 241 902
s 23443
* 23444 5
s 22693
= 23445 23446
imp 23447 89
all 23448
imp 23449 89
imp 23450 89
all 23451
imp 23452 89
* 238 19976
* 7625 23454
+ 23455 5
* 19977 23456
= 23457 23419
imp 23458 89
all 23459
imp 23460 89
* 261 16405
* 2369 23462
+ 23463 1
spec 23451 23464 2994
* 16406 23464
* 19101 23463
s 23467
= 23466 23468
spec 23459 23463 2994
= 23457 1
* 16406 23463
+ 23472 23427
* 19977 23455
+ 23474 23418
= 23475 1
+ 23472 23430
* 19976 19976
* 19976 23478
s 23479
+ 23474 23480
= 23481 1
* 801 23463
s 23483
+ 23472 23484
* 19039 23455
s 23486
+ 23474 23487
= 23488 1
+ 16406 801
* 23490 23463
s 23491
+ 19977 19039
* 23493 23455
s 23494
* 1 23455
s 23496
= 23495 23497
= 1 19130
= 19130 1
+ 261 168
* 23501 457
s 23502
+ 238 261
* 23504 494
s 23505
= 23506 1
+ 16405 801
s 23508
= 1 23493
+ 19977 1
+ 19976 1
s 23512
= 23511 23513
spec 11 16405 2994
spec 23514 801 23515
refl 23490
law 23517
subst 23510 23490 23509 23516 23518
= 23506 193
* 23504 1
+ 249 266
= 23521 23522
+ 241 5
* 23524 1
+ 12974 59
= 23525 23526
all 23527
spec 80 261 2994
spec 23528 168 23529
spec 23523 457 23530
refl 23503
law 23532
subst 23520 23502 23508 23531 23533
subst 23507 23509 23490 23519 23534
s 4776
= 19130 23536
s 1975
= 1 23504
addS 261 17
law 23540
refl 23501
law 23542
subst 23539 23501 23538 23541 23543
= 241 193
+ 238 112
= 1 23546
refl 1975
law 23548
subst 23547 1975 127 2994 23549
refl 238
law 23551
subst 23545 127 1975 23550 23552
subst 21152 23538 23501 23544 23553
refl 19101
law 23555
subst 23537 238 23501 23554 23556
subst 23500 23503 23490 23535 23557
subst 23499 19101 23490 23558 23556
refl 23492
law 23560
subst 23498 23490 19101 23559 23561
+ 23472 23483
s 23563
+ 23474 23486
s 23565
= 23566 193
= 1 23494
* 23493 1
* 19977 1
* 19039 1
+ 23570 23571
= 23569 23572
+ 23444 5
* 23574 1
* 23444 1
+ 23576 59
= 23575 23577
all 23578
spec 80 16406 2994
spec 23579 801 23580
spec 23573 23463 23581
refl 23491
law 23583
subst 23568 23491 23563 23582 23584
refl 23564
law 23586
subst 23567 23563 23491 23585 23587
addS 23472 23483
law 23589
subst 23489 23564 23492 23588 23590
subst 23489 23492 23468 23562 23591
+ 23474 193
= 23481 23593
= 1 23486
= 23486 1
* 168 2369
* 457 23462
* 23597 23598
* 494 23454
* 1 23600
= 23601 23479
* 261 7625
= 1 23603
= 23603 1
* 261 377
* 238 18781
= 23607 249
refl 23606
law 23609
subst 23608 377 457 2994 23610
+ 23136 2711
+ 3364 23612
+ 5 23613
= 1 23607
= 23607 1
+ 5 3364
* 7668 23617
* 7670 7660
= 23619 1
+ 23617 23612
+ 7660 1
+ 17 3379
= 23622 23623
spec 8360 3364 8361
spec 23624 23612 23625
* 51 23617
* 112 23617
+ 23627 23628
* 51 7660
* 127 7660
+ 23630 23631
= 23632 1
+ 23617 23628
+ 7660 23631
= 23635 23622
= 23631 1
+ 2711 23136
= 8355 8380
spec 15 2711 2994
spec 23639 23136 23640
* 112 3364
+ 148 23642
* 127 3374
+ 146 23644
= 23645 1
+ 2711 23642
+ 6486 23644
= 23648 8355
= 23644 1
* 5 657
* 17 6171
= 23652 70
refl 23651
law 23654
subst 23653 657 3374 7763 23655
* 2711 17
* 6486 1
* 17 7180
= 23658 23659
spec 6497 112 6498
spec 23660 17 23661
* 148 17
* 146 112
= 23664 2648
refl 23663
law 23666
subst 23665 148 2711 22220 23667
= 1 23664
* 146 1
* 127 70
= 23670 23671
spec 14684 5 14685
spec 23672 17 23673
subst 23669 23663 23642 23674 23667
subst 23650 23663 23657 23668 23675
subst 23650 23657 23651 23662 23676
subst 23650 23651 23136 23656 23677
refl 23647
law 23679
subst 23649 23642 23136 23678 23680
+ 1 23644
= 23645 23682
refl 23643
law 23684
subst 23683 148 2711 22220 23685
subst 23646 23647 23638 23681 23686
* 127 25
+ 146 7180
= 23688 23689
* 240 8
+ 8756 6188
= 23691 23692
all 23693
spec 74 112 2994
spec 23694 5 23695
spec 23690 3364 23696
subst 23637 23643 23638 23687 23697
subst 23637 23638 23612 23641 23698
refl 23634
law 23700
subst 23636 23628 23612 23699 23701
+ 1 23631
= 23632 23703
= 23630 1
* 51 3364
+ 358 23706
+ 5624 22264
= 23708 1
+ 5 23706
+ 17 22264
= 23711 25
spec 56 3364 2994
refl 23710
law 23714
subst 23712 23706 3364 23713 23715
+ 1 22264
= 23708 23717
refl 23707
law 23719
subst 23718 358 5 14984 23720
subst 23709 23710 23617 23716 23721
spec 22284 3364 22285
subst 23705 23707 23617 23722 23723
refl 23629
law 23725
subst 23704 23627 23617 23724 23726
subst 23633 23634 23621 23702 23727
spec 22375 23617 22376
subst 23620 23629 23621 23728 23729
subst 23620 23621 23614 23626 23730
* 7668 377
* 7670 18781
= 23733 22373
= 18781 1
* 10989 5
* 7668 17
= 23737 1
+ 358 69
+ 5624 657
= 23740 1
+ 5 69
+ 17 657
= 23743 25
refl 23742
law 23745
subst 23744 69 3364 6506 23746
= 23740 23161
refl 23739
law 23749
subst 23748 358 5 14984 23750
subst 23741 23742 23617 23747 23751
= 22354 22357
spec 7297 17 7298
spec 23753 5 23754
subst 23738 23739 23617 23752 23755
= 18781 7128
refl 377
law 23758
subst 23757 168 10989 11012 23759
subst 23735 23736 23617 23756 23760
refl 23732
law 23762
subst 23734 377 23617 23761 23763
* 1 18781
= 23607 23765
subst 23766 261 7668 7715 23610
subst 23616 23732 23618 23764 23767
subst 23616 23618 23614 23731 23768
subst 23615 23606 23614 23769 23610
* 10989 8351
* 7668 8353
= 23772 1
+ 3364 23136
+ 8351 23774
+ 3374 23230
+ 8353 23776
= 23777 1
+ 2711 23774
+ 5 23779
+ 6486 23776
+ 17 23781
= 23782 25
= 23781 1
+ 3364 23638
+ 6486 23230
+ 3374 23786
= 23787 3379
refl 23785
law 23789
subst 23788 23638 23612 23641 23790
+ 6486 3379
+ 3374 8355
= 23792 23793
+ 1854 8
+ 1854 1
+ 5 23796
= 23795 23797
all 23798
spec 34 2711 2994
spec 23799 3364 23800
spec 23794 23136 23801
subst 23784 23785 23613 23791 23802
refl 23780
law 23804
subst 23783 23779 23613 23803 23805
spec 8357 23774 8362
subst 23778 23780 23614 23806 23807
* 51 8351
* 17 8351
+ 23809 23810
* 51 8353
* 112 8353
+ 23812 23813
= 23814 1
+ 8351 23810
+ 8353 23813
= 23817 8354
= 23813 1
+ 69 23266
* 112 6486
+ 657 23821
= 23822 1
+ 3364 23266
+ 3374 23821
= 23825 3379
= 23821 1
* 3364 112
spec 6493 112 6499
* 657 127
= 23830 5293
refl 23276
law 23832
subst 23831 69 3364 6506 23833
= 1 23830
spec 6513 112 6520
subst 23835 23276 23266 23836 23833
subst 23827 23276 23828 23834 23837
subst 23827 23828 23136 23829 23838
refl 23824
law 23840
subst 23826 23266 23136 23839 23841
+ 1 23821
= 23822 23843
refl 23820
law 23845
subst 23844 69 3364 6506 23846
subst 23823 23824 23774 23842 23847
* 112 25
+ 657 601
= 23849 23850
spec 7183 5 7184
spec 23851 2711 23852
subst 23819 23820 23774 23848 23853
refl 23816
law 23855
subst 23818 23810 23774 23854 23856
+ 1 23813
= 23814 23858
= 23812 1
+ 358 22941
* 51 6486
+ 5624 23862
= 23863 1
+ 5 22941
+ 17 23862
= 23866 25
spec 56 2711 2994
refl 23865
law 23869
subst 23867 22941 2711 23868 23870
+ 1 23862
= 23863 23872
refl 23861
law 23874
subst 23873 358 5 14984 23875
subst 23864 23865 8351 23871 23876
spec 22284 2711 22285
subst 23860 23861 8351 23877 23878
refl 23811
law 23880
subst 23859 23809 8351 23879 23881
subst 23815 23816 23775 23857 23882
spec 23753 8351 23754
subst 23773 23811 23775 23883 23884
subst 23773 23775 23614 23808 23885
* 10989 2369
* 7668 7625
= 23888 22354
= 7625 1
* 7668 5
* 7670 17
= 23892 1
+ 358 148
+ 5624 146
= 23895 1
+ 5 148
+ 17 146
= 23898 25
refl 23897
law 23900
subst 23899 148 2711 22220 23901
+ 1 146
= 23895 23903
refl 23894
law 23905
subst 23904 358 5 14984 23906
subst 23896 23897 8351 23902 23907
spec 22375 5 22376
subst 23893 23894 8351 23908 23909
= 7625 7128
refl 2369
law 23912
subst 23911 261 7668 7715 23913
subst 23890 23891 8351 23910 23914
refl 23887
law 23916
subst 23889 2369 8351 23915 23917
* 1 7625
= 23603 23919
refl 23597
law 23921
subst 23920 168 10989 11012 23922
subst 23605 23887 23771 23918 23923
subst 23605 23771 23614 23886 23924
subst 23605 23614 23606 23770 23925
subst 23605 23606 16405 23611 23926
subst 23604 23597 16405 23927 23922
* 19976 1
= 23929 23479
= 1 23600
= 23600 1
* 457 261
* 23933 16405
* 494 238
* 23935 19976
* 1 19976
= 23936 23937
spec 4777 261 4778
refl 23934
law 23940
subst 23938 23933 16405 23939 23941
= 1 23936
* 23935 1
* 494 249
= 23944 23945
spec 10678 261 10679
spec 23946 16405 23947
subst 23943 23934 23598 23948 23941
subst 23932 23934 23428 23942 23949
refl 23598
law 23951
subst 23931 23598 23428 23950 23952
refl 23429
law 23954
subst 23930 23428 23598 23953 23955
subst 23602 16405 23597 23928 23956
* 7625 1
* 19039 23958
* 23603 4775
= 23959 23960
* 19085 59
* 246 8786
= 23962 23963
all 23964
* 5538 59
* 502 70
= 23966 23967
all 23968
all 23969
spec 663 168 2994
spec 23970 457 23971
spec 23965 2369 23972
spec 23961 23462 23973
subst 23596 23599 23429 23957 23974
refl 23483
law 23976
subst 23595 23483 23429 23975 23977
refl 23477
law 23979
subst 23594 23429 23483 23978 23980
subst 23482 23485 23468 23592 23981
+ 23474 1
= 23475 23983
refl 23473
law 23985
subst 23984 23427 23430 2994 23986
subst 23476 23477 23468 23982 23987
+ 23455 1
* 19977 23989
+ 23474 23570
= 23990 23991
* 23444 8
+ 23445 23576
= 23993 23994
all 23995
spec 74 16406 2994
spec 23996 23463 23997
spec 23992 1 23998
subst 23471 23473 23468 23988 23999
mp 23469 23470 24000
intro 24001
mp 23461 23465 24002
intro 24003
mp 23453 2994 24004
intro 24005
gen 24006
mp 23433 23442 24007
intro 24008
dne 24009
mp 23426 2994 24010
intro 24011
gen 24012
mp 23334 23417 24013
intro 24014
dne 24015
mp 23331 2994 24016
intro 24017
gen 24018
mp 233 2994 24019
intro 24020
dne 24021
intro 24022
intro 24023
intro 24024
intro 24025
gen 24026
gen 24027
gen 24028
gen 24029
mp 705 23321 24030
intro 24031
* 6171 69
= 24033 1
* 112 83
* 112 69
* 127 24036
= 24037 1
* 112 14902
* 146 148
= 1 24040
spec 23672 70 23673
refl 659
law 24043
subst 24041 659 24039 24042 24044
= 24037 7180
= 24036 1
* 17 148
= 1 24048
= 24048 1
= 24048 70
refl 14902
law 24052
subst 24051 70 7128 7157 24053
subst 24050 23264 23132 23285 24054
subst 24049 14902 23132 24055 24053
* 17 64
= 23642 1
* 1 69
= 23651 59
refl 24059
law 24061
subst 24060 69 3364 6506 24062
* 7128 5
spec 7150 5 7152
* 70 5
= 23663 7128
refl 24066
law 24068
subst 24067 70 7128 7157 24069
= 1 23663
spec 6496 5 7162
subst 24071 24066 24057 24072 24069
subst 24058 24066 24064 24070 24073
subst 24058 24064 24059 24065 24074
subst 24058 24059 23132 24063 24075
= 24036 601
refl 83
law 24078
subst 24077 59 64 14939 24079
subst 24047 24057 23132 24076 24080
subst 24047 23132 14902 24056 24081
refl 24035
law 24083
subst 24046 83 14902 24082 24084
subst 24038 24039 659 24045 24085
spec 22197 59 22198
subst 24034 24035 659 24086 24087
gen 24088
gen 24089
gen 24090
gen 24091
mp 664 24032 24092
intro 24093
spec 646 1 2994
mp 592 24095 2994
* 17 22792
s 24097
= 529 24098
imp 24099 89
all 24100
imp 24101 89
s 59
* 6 24103
= 24104 650
spec 24100 24103 2994
s 64
* 193 24107
* 1 1
* 1 24109
s 24110
= 24108 24111
subst 8494 5 193 2994 8525
* 6 5
s 24114
* 16638 24115
= 24116 1
+ 24109 24110
+ 24109 24118
+ 24109 24119
+ 1 24120
+ 1 24121
+ 1 24122
+ 51 24123
+ 51 24124
* 193 193
* 193 24126
s 24127
* 6 6
* 6 24129
s 24130
= 1 24131
= 24131 1
+ 24124 51
+ 648 649
+ 648 24135
+ 648 24136
+ 5 24137
+ 5 24138
+ 5 24139
+ 51 24140
+ 24141 51
= 24142 1
+ 24123 51
+ 51 24144
+ 24140 51
+ 51 24146
= 24147 428
= 24146 1
+ 51 24122
+ 1 24150
spec 7799 24122 7801
+ 24122 51
+ 1 24153
+ 24139 51
+ 5 24155
= 24156 8
= 24155 1
+ 51 24121
+ 1 24159
spec 7799 24121 7801
+ 24121 51
+ 1 24162
+ 24138 51
+ 5 24164
= 24165 8
= 24164 1
+ 51 24120
+ 1 24168
spec 7799 24120 7801
+ 24120 51
+ 1 24171
+ 24137 51
+ 5 24173
= 24174 8
= 24173 1
+ 51 24119
+ 24109 24177
+ 648 428
+ 648 1
+ 51 24180
= 24179 24181
+ 22792 8
+ 22792 1
+ 5 24184
= 24183 24185
all 24186
spec 34 24109 2994
spec 24187 51 24188
spec 24182 24119 24189
+ 24119 51
+ 24109 24191
+ 24136 51
+ 648 24193
= 24194 24180
= 24193 1
+ 51 24118
+ 24109 24197
spec 24182 24118 24189
+ 24118 51
+ 24109 24200
+ 24135 51
+ 648 24202
= 24203 24180
= 24202 1
+ 51 24110
+ 24109 24206
spec 24182 24110 24189
+ 24110 51
+ 24109 24209
+ 649 51
+ 648 24211
= 24212 24180
+ 649 1
+ 1 649
= 24214 24215
spec 15 24110 2994
spec 24216 51 24217
refl 24210
law 24219
subst 24213 24209 24206 24218 24220
+ 24135 1
+ 648 24214
= 24222 24223
+ 22792 5
+ 24225 1
= 24226 24183
all 24227
spec 23 24109 2994
spec 24228 24110 24229
spec 24224 51 24230
subst 24205 24210 24207 24221 24231
subst 24205 24207 24197 24208 24232
refl 24201
law 24234
subst 24204 24200 24197 24233 24235
+ 24136 1
+ 648 24222
= 24237 24238
spec 24228 24118 24229
spec 24239 51 24240
subst 24196 24201 24198 24236 24241
subst 24196 24198 24177 24199 24242
refl 24192
law 24244
subst 24195 24191 24177 24243 24245
+ 24137 1
+ 648 24237
= 24247 24248
spec 24228 24119 24229
spec 24249 51 24250
subst 24176 24192 24178 24246 24251
subst 24176 24178 24168 24190 24252
refl 24172
law 24254
subst 24175 24171 24168 24253 24255
+ 24138 1
+ 5 24247
= 24257 24258
spec 22 24120 7811
spec 24259 51 24260
subst 24167 24172 24169 24256 24261
subst 24167 24169 24159 24170 24262
refl 24163
law 24264
subst 24166 24162 24159 24263 24265
+ 24139 1
+ 5 24257
= 24267 24268
spec 22 24121 7811
spec 24269 51 24270
subst 24158 24163 24160 24266 24271
subst 24158 24160 24150 24161 24272
refl 24154
law 24274
subst 24157 24153 24150 24273 24275
+ 24140 1
+ 5 24267
= 24277 24278
spec 22 24122 7811
spec 24279 51 24280
subst 24149 24154 24151 24276 24281
subst 24149 24151 24124 24152 24282
refl 24145
law 24284
subst 24148 24144 24124 24283 24285
+ 24141 1
+ 51 24277
= 24287 24288
spec 9949 24123 9950
spec 24289 51 24290
subst 24143 24145 24125 24286 24291
s 24124
= 1 24142
+ 24124 0
s 24295
+ 24141 0
s 24297
= 24298 193
add0 24124
law 24300
refl 24296
law 24302
subst 24299 24295 24124 24301 24303
addS 24124 0
law 24305
subst 24143 24296 24293 24304 24306
refl 24134
law 24308
subst 24294 24134 24293 24307 24309
= 24131 193
= 24130 1
+ 1 24109
+ 1 24313
+ 51 24314
* 428 24315
+ 5 648
+ 5 24317
+ 51 24318
* 7293 24319
= 24320 1
+ 1 24119
+ 24315 24322
+ 5 24136
+ 24319 24324
= 24325 1
+ 24314 24322
+ 51 24327
+ 24318 24324
+ 51 24329
= 24330 428
= 24329 1
+ 24313 24322
+ 1 24333
+ 24317 24324
+ 5 24335
= 24336 8
= 24335 1
+ 24109 24322
+ 1 24339
+ 648 24324
+ 5 24341
= 24342 8
+ 648 8
+ 5 24180
= 24344 24345
spec 24187 1 24188
spec 24346 24119 24347
refl 24340
law 24349
subst 24343 24339 24121 24348 24350
+ 24317 1
= 24352 24345
spec 22 24109 7811
spec 24353 24322 24354
subst 24338 24340 24122 24351 24355
refl 24334
law 24357
subst 24337 24333 24122 24356 24358
+ 24318 1
+ 5 24352
= 24360 24361
spec 22 24313 7811
spec 24362 24322 24363
subst 24332 24334 24123 24359 24364
refl 24328
law 24366
subst 24331 24327 24123 24365 24367
+ 24319 1
+ 51 24360
= 24369 24370
spec 9949 24314 9950
spec 24371 24322 24372
subst 24326 24328 24124 24368 24373
* 51 24315
* 1 24315
+ 24375 24376
* 51 24319
* 5 24319
+ 24378 24379
= 24380 1
+ 24315 24376
+ 24319 24379
= 24383 24369
= 24379 1
* 1 24314
+ 52 24386
* 5 24318
+ 7194 24388
= 24389 1
+ 1 24386
+ 5 24388
= 24392 8
= 24388 1
* 1 24313
+ 24109 24395
* 5 24317
+ 648 24397
= 24398 24180
* 5 8
+ 648 59
= 24400 24401
spec 73 1 7205
spec 24402 24109 24403
refl 24396
law 24405
subst 24399 24395 24118 24404 24406
spec 24402 24313 24403
subst 24394 24396 24119 24407 24408
refl 24391
law 24410
subst 24393 24386 24119 24409 24411
+ 1 24388
= 24389 24413
refl 24387
law 24415
subst 24414 52 1 7198 24416
subst 24390 24391 24322 24412 24417
spec 7204 24314 7206
subst 24385 24387 24322 24418 24419
refl 24382
law 24421
subst 24384 24376 24322 24420 24422
+ 1 24379
= 24380 24424
= 24378 1
* 51 24314
+ 16993 24427
* 51 24318
+ 16993 24429
= 24430 1
+ 51 24427
+ 51 24429
= 24433 428
= 24429 1
* 51 24313
+ 55 24436
* 51 24317
+ 358 24438
= 24439 1
+ 1 24436
+ 5 24438
= 24442 8
= 24438 1
* 51 24109
+ 55 24445
* 51 648
+ 358 24447
= 24448 1
+ 1 24445
+ 5 24447
= 24451 8
spec 56 24109 2994
refl 24450
law 24454
subst 24452 24445 24109 24453 24455
+ 1 24447
= 24448 24457
refl 24446
law 24459
subst 24458 55 1 15354 24460
subst 24449 24450 24313 24456 24461
spec 14840 1 14841
spec 14839 24109 24463
subst 24444 24446 24313 24462 24464
refl 24441
law 24466
subst 24443 24436 24313 24465 24467
+ 1 24438
= 24439 24469
refl 24437
law 24471
subst 24470 55 1 15354 24472
subst 24440 24441 24314 24468 24473
spec 14839 24313 24463
subst 24435 24437 24314 24474 24475
refl 24432
law 24477
subst 24434 24427 24314 24476 24478
+ 1 24429
= 24430 24480
refl 24428
law 24482
subst 24481 16993 51 17073 24483
subst 24431 24432 24315 24479 24484
spec 22959 24314 22960
subst 24426 24428 24315 24485 24486
refl 24377
law 24488
subst 24425 24375 24315 24487 24489
subst 24381 24382 24323 24423 24490
spec 7297 1 7298
spec 7296 24315 24492
subst 24321 24377 24323 24491 24493
subst 24321 24323 24124 24374 24494
* 428 24126
* 7293 24129
= 24497 7294
= 24129 1
* 428 428
* 7293 7293
= 24501 1
+ 428 24313
spec 9948 24313 23388
* 1 428
+ 22957 24505
* 51 7293
* 5 7293
+ 24507 24508
= 24509 1
+ 428 24505
+ 7293 24508
= 24512 9947
= 24508 1
+ 52 24109
+ 7194 648
+ 1 648
= 24516 24517
refl 24515
law 24519
subst 24518 52 1 7198 24520
spec 7204 1 7206
subst 24514 24515 24313 24521 24522
refl 24511
law 24524
subst 24513 24505 24313 24523 24525
+ 1 24508
= 24509 24527
= 24507 1
+ 16993 358
= 24530 1
+ 51 55
+ 51 358
= 24533 428
refl 24532
law 24535
subst 24534 55 1 15354 24536
+ 1 358
= 24530 24538
refl 22958
law 24540
subst 24539 16993 51 17073 24541
subst 24531 24532 428 24537 24542
spec 22959 1 22960
subst 24529 22958 428 24543 24544
refl 24506
law 24546
subst 24528 22957 428 24545 24547
subst 24510 24511 24503 24526 24548
spec 7296 428 24492
subst 24502 24506 24503 24549 24550
subst 24502 24503 24315 24504 24551
* 428 193
* 7293 6
= 24554 7294
refl 24553
law 24556
subst 24555 193 428 23406 24557
* 1 6
= 24129 24559
refl 24126
law 24561
subst 24560 193 428 23406 24562
subst 24499 24553 24500 24558 24563
subst 24499 24500 24315 24552 24564
refl 24496
law 24566
subst 24498 24126 24315 24565 24567
* 1 24129
= 24130 24569
refl 24127
law 24571
subst 24570 193 428 23406 24572
subst 24312 24496 24316 24568 24573
subst 24312 24316 24124 24495 24574
refl 24128
law 24576
subst 24311 24127 24124 24575 24577
subst 24133 24293 24134 24310 24578
subst 24133 24134 24125 24292 24579
subst 24132 24128 24125 24580 24577
+ 51 428
+ 51 24313
* 24582 24583
+ 51 7293
+ 51 24317
* 24585 24586
= 24587 1
+ 1 24322
+ 51 24589
+ 24583 24590
+ 5 24324
+ 51 24592
+ 24586 24593
= 24594 1
+ 24313 24590
+ 51 24596
+ 24317 24593
+ 51 24598
= 24599 428
= 24598 1
+ 24109 24590
+ 1 24602
+ 648 24593
+ 5 24604
= 24605 8
= 24604 1
+ 24109 24589
+ 51 24608
+ 648 24592
+ 51 24610
= 24611 428
= 24610 1
spec 24346 24322 24347
subst 24613 24340 24122 24351 24614
refl 24609
law 24616
subst 24612 24608 24122 24615 24617
spec 24182 24589 24189
subst 24607 24609 24150 24618 24619
refl 24603
law 24621
subst 24606 24602 24150 24620 24622
spec 24353 24590 24354
subst 24601 24603 24151 24623 24624
subst 24601 24151 24124 24152 24625
refl 24597
law 24627
subst 24600 24596 24124 24626 24628
+ 24586 1
+ 51 24352
= 24630 24631
spec 9949 24313 9950
spec 24632 24590 24633
subst 24595 24597 24125 24629 24634
* 51 24583
* 428 24583
+ 24636 24637
* 51 24586
* 7293 24586
+ 24639 24640
= 24641 1
+ 24583 24637
+ 24586 24640
= 24644 24630
= 24640 1
+ 1 24118
+ 24583 24647
+ 5 24135
+ 24586 24649
= 24650 1
+ 24313 24647
+ 51 24652
+ 24317 24649
+ 51 24654
= 24655 428
= 24654 1
+ 24109 24647
+ 1 24658
+ 648 24649
+ 5 24660
= 24661 8
spec 24346 24118 24347
refl 24659
law 24664
subst 24662 24658 24322 24663 24665
spec 24353 24647 24354
subst 24657 24659 24589 24666 24667
refl 24653
law 24669
subst 24656 24652 24589 24668 24670
spec 24632 24647 24633
subst 24651 24653 24590 24671 24672
* 1 24583
+ 24636 24674
* 5 24586
+ 24639 24676
= 24677 1
+ 24583 24674
+ 24586 24676
= 24680 24630
= 24676 1
+ 52 24395
+ 7194 24397
= 24684 1
+ 1 24395
+ 5 24397
= 24687 8
refl 24686
law 24689
subst 24688 24395 24118 24404 24690
+ 1 24397
= 24684 24692
refl 24683
law 24694
subst 24693 52 1 7198 24695
subst 24685 24686 24647 24691 24696
spec 7204 24313 7206
subst 24682 24683 24647 24697 24698
refl 24679
law 24700
subst 24681 24674 24647 24699 24701
+ 1 24676
= 24677 24703
= 24639 1
+ 16993 24436
+ 16993 24438
= 24707 1
+ 51 24436
+ 51 24438
= 24710 428
refl 24709
law 24712
subst 24711 24436 24313 24465 24713
= 24707 24469
refl 24706
law 24716
subst 24715 16993 51 17073 24717
subst 24708 24709 24583 24714 24718
spec 22959 24313 22960
subst 24705 24706 24583 24719 24720
refl 24675
law 24722
subst 24704 24636 24583 24721 24723
subst 24678 24679 24648 24702 24724
spec 7296 24583 24492
subst 24646 24675 24648 24725 24726
subst 24646 24648 24590 24673 24727
refl 24643
law 24729
subst 24645 24637 24590 24728 24730
+ 1 24640
= 24641 24732
refl 24638
law 24734
subst 24733 24636 24583 24721 24735
subst 24642 24643 24591 24731 24736
* 24585 1
+ 55 7294
= 24738 24739
spec 7297 428 7298
spec 24740 24583 24741
subst 24588 24638 24591 24737 24742
subst 24588 24591 24125 24635 24743
* 193 1
s 24745
* 24582 24746
* 24585 24115
= 24748 24738
= 24115 1
+ 24313 51
+ 24317 51
= 24752 1
+ 51 24109
+ 1 24754
spec 7799 24109 7801
+ 24109 51
+ 1 24757
+ 648 51
+ 5 24759
= 24760 8
= 24180 24517
spec 15 24109 2994
spec 24762 51 24763
refl 24758
law 24765
subst 24761 24757 24754 24764 24766
spec 24353 51 24354
subst 24753 24758 24755 24767 24768
subst 24753 24755 24583 24756 24769
s 24313
= 1 24752
+ 24313 0
s 24773
+ 24317 0
s 24775
= 24776 193
add0 24313
law 24778
refl 24774
law 24780
subst 24777 24773 24313 24779 24781
addS 24313 0
law 24783
subst 24753 24774 24771 24782 24784
refl 24751
law 24786
subst 24772 24751 24771 24785 24787
= 24115 193
= 24114 1
* 428 1
* 7293 5
= 24792 1
+ 55 24109
+ 358 648
= 24795 24517
refl 24794
law 24797
subst 24796 55 1 15354 24798
spec 7296 1 24492
subst 24793 24794 24313 24799 24800
= 24114 64
refl 24745
law 24803
subst 24802 193 428 23406 24804
subst 24790 24791 24313 24801 24805
refl 24746
law 24807
subst 24789 24745 24313 24806 24808
subst 24750 24771 24751 24788 24809
subst 24750 24751 24583 24770 24810
refl 24747
law 24812
subst 24749 24746 24583 24811 24813
* 1 24115
= 24116 24815
s 193
= 16638 1
+ 428 51
+ 7293 51
= 24820 1
+ 51 17099
+ 51 23366
= 24823 428
refl 24822
law 24825
subst 24824 17099 428 23392 24826
spec 9948 51 23388
subst 24821 24822 24582 24827 24828
s 428
= 1 24820
+ 428 0
s 24832
+ 7293 0
s 24834
= 24835 193
add0 428
law 24837
refl 24833
law 24839
subst 24836 24832 428 24838 24840
addS 428 0
law 24842
subst 24821 24833 24830 24841 24843
refl 24819
law 24845
subst 24831 24819 24830 24844 24846
= 16638 193
refl 24817
law 24849
subst 24848 193 428 23406 24850
subst 24818 24830 24819 24847 24851
subst 24818 24819 24582 24829 24852
* 24817 24746
refl 24854
law 24855
subst 24816 24817 24582 24853 24856
subst 24117 24747 24584 24814 24857
subst 24117 24584 24125 24744 24858
subst 24117 24125 24128 24581 24859
subst 24112 193 5 24113 24860
mp 24105 24106 24861
intro 24862
mp 24102 2994 24863
intro 24864
gen 24865
mp 196 24096 24866
intro 24867
dne 24868
intro 24869
gen 24870
mp 656 24094 24871
intro 24872
spec 8607 1 8608
mp 592 24874 2994
mp 8605 24875 11437
intro 24876
mp 192 11449 24877
intro 24878
gen 24879
mp 647 24873 24880
intro 24881
imp 12014 631
imp 592 24883
all 24884
imp 24885 635
imp 24886 89
imp 24887 89
imp 592 24888
imp 24889 89
imp 24890 89
all 24891
imp 24892 89
imp 643 24893
all 24894
imp 11372 631
imp 592 24896
all 24897
imp 24898 200
imp 24899 89
imp 24900 89
imp 592 24901
imp 24902 89
imp 24903 89
all 24904
imp 24905 89
ind 643
= 59 168
imp 24908 89
all 24909
imp 24910 89
imp 11372 24911
imp 592 24912
all 24913
imp 102 89
imp 24914 24915
imp 24916 89
imp 24917 89
imp 432 24918
imp 24919 89
spec 24904 193 2994
mp 432 2994 23336
= 428 0
imp 24923 89
all 24924
imp 24925 89
spec 181 0 2994
imp 108 592
imp 588 24928
all 24929
spec 125 51 2994
spec 24930 1 24931
spec 24929 0 24932
mp 592 24933 2994
mp 11372 24934 2994
mp 24926 24927 24935
intro 24936
dne 24937
intro 24938
intro 24939
gen 24940
mp 24914 2994 24941
mp 102 24942 20337
intro 24943
mp 24917 24922 24944
intro 24945
mp 24920 24921 24946
intro 24947
mp 24906 24907 24948
= 8 238
imp 24950 89
all 24951
imp 24952 89
imp 24953 631
imp 592 24954
all 24955
imp 24956 6016
imp 24957 89
imp 24958 89
imp 592 24959
imp 24960 89
imp 24961 89
all 24962
imp 24963 89
* 5 168
= 428 24965
imp 24966 89
all 24967
imp 24968 89
= 59 7599
imp 24970 89
all 24971
imp 24972 89
imp 12014 24973
imp 592 24974
all 24975
= 113 24965
imp 24977 89
all 24978
imp 24979 89
imp 24980 89
imp 24976 24981
imp 24982 89
imp 24983 89
imp 24969 24984
imp 24985 89
spec 24962 24559 2994
= 428 168
imp 24988 89
all 24989
imp 24990 89
spec 599 1 2994
spec 598 6 24992
mp 592 24993 2994
spec 432 5 2994
mp 24991 24994 24995
mp 24969 2994 24996
= 1 168
imp 24998 89
= 70 112
imp 25000 89
all 25001
imp 25002 89
= 70 148
imp 25004 89
all 25005
imp 25006 89
imp 25003 25007
spec 612 1 2994
spec 611 5 25009
spec 25008 168 25010
imp 672 720
imp 592 25012
spec 25013 1 2994
mp 592 25014 2994
spec 614 17 22674
spec 209 168 22672
mp 12014 25017 2994
mp 24999 25018 2994
mp 278 25016 25019
mp 627 25015 25020
mp 631 25011 25021
mp 24973 2994 25022
intro 25023
= 64 24965
spec 24971 5 2994
= 7128 7599
subst 2997 1 168 2994 3017
= 266 10911
spec 66 168 2994
spec 25029 5 25030
subst 25027 168 1 25028 25031
mp 25025 25026 25032
intro 25033
mp 24973 2994 25034
intro 25035
mp 24999 25024 25036
intro 25037
dne 25038
intro 25039
intro 25040
gen 25041
mp 24976 2994 25042
= 8 24965
imp 25044 89
all 25045
imp 25046 89
spec 19523 1 19524
spec 20502 24559 25048
mp 121 25049 2994
spec 622 1 2994
spec 621 6 25051
mp 24991 25052 24995
mp 25047 25050 25053
mp 24980 25043 25054
intro 25055
mp 24983 24997 25056
intro 25057
mp 24986 24987 25058
intro 25059
intro 25060
mp 121 2994 2994
intro 25062
intro 25063
mp 636 2994 25064
intro 25065
dne 25066
mp 121 25061 25067
intro 25068
mp 634 2994 2994
intro 25070
intro 25071
mp 636 2994 25072
intro 25073
dne 25074
mp 634 25069 25075
intro 25076
mp 637 2994 2994
intro 25078
intro 25079
mp 639 2994 25080
intro 25081
dne 25082
mp 637 25077 25083
intro 25084
mp 639 2994 19691
intro 25086
dne 25087
mp 592 25085 25088
intro 25089
mp 640 25090 2994
mp 24964 2994 25091
intro 25092
gen 25093
mp 642 2994 25094
intro 25095
dne 25096
intro 25097
gen 25098
mp 24895 24949 25099
gen 25100
mp 645 24882 25101
intro 25102
+ 7673 1
= 25104 69
imp 25105 89
all 25106
imp 25107 89
= 25 7673
imp 25109 89
all 25110
imp 25111 89
= 113 7675
imp 25113 89
all 25114
imp 25115 89
+ 7675 1
= 25117 5
imp 25118 89
all 25119
imp 25120 89
imp 25121 121
imp 25116 25122
spec 20503 7194 20504
spec 25123 59 25124
= 5 7194
spec 2993 7194 2995
= 1 7673
refl 7194
law 25129
subst 25128 7194 5 8382 25130
mp 25126 25127 25131
mp 25112 25125 25132
= 25117 148
imp 25134 89
all 25135
imp 25136 89
imp 592 25137
imp 12231 25138
= 147 6514
imp 25140 89
all 25141
imp 25142 89
imp 108 25143
imp 12287 25144
all 25145
= 2436 112
imp 25147 89
all 25148
imp 25149 89
+ 6548 1
= 25151 148
imp 25152 89
all 25153
imp 25154 89
imp 108 25155
imp 25150 25156
all 25157
all 25158
spec 157 5 2994
spec 25159 5 25160
spec 25146 51 25161
spec 25139 1 25162
mp 12627 25163 19724
mp 592 25164 2994
mp 25108 25133 25165
intro 25166
gen 25167
gen 25168
mp 623 25103 25169
intro 25170
+ 10994 1
= 25172 23366
imp 25173 89
all 25174
imp 25175 89
= 13666 18
imp 25177 89
all 25178
imp 25179 89
imp 25180 20500
all 25181
spec 166 5 2994
spec 25182 1 25183
spec 164 51 25184
= 169 23366
imp 25186 89
all 25187
imp 25188 89
= 25172 168
imp 25190 89
all 25191
imp 25192 89
+ 7691 1
= 25194 261
imp 25195 89
all 25196
imp 25197 89
= 25194 5
imp 25199 89
all 25200
imp 25201 89
imp 5735 25202
imp 25198 25203
+ 7696 1
= 25205 17
imp 25206 89
all 25207
imp 25208 89
= 25205 5
imp 25210 89
all 25211
imp 25212 89
imp 108 25213
imp 25209 25214
all 25215
spec 125 23366 2994
spec 25216 6 25217
spec 25204 17099 25218
= 23366 6
imp 23369 25202
spec 110 23366 2994
spec 25221 6 25222
refl 6
law 25224
subst 24998 6 7293 23381 25225
subst 23369 7293 6 25226 23367
mp 25220 25223 25227
mp 25193 25219 25228
= 7 23366
imp 25230 89
all 25231
imp 25232 89
= 400 168
imp 25234 89
all 25235
imp 25236 89
imp 186 5735
imp 25237 25238
spec 5748 193 5749
spec 25239 17099 25240
mp 173 25241 2994
= 193 17099
imp 23391 186
spec 110 193 2994
spec 25244 17099 25245
subst 23393 17099 428 23392 23404
subst 23391 428 17099 25247 23406
mp 25243 25246 25248
mp 25233 25242 25249
mp 25189 25229 25250
mp 25176 25185 25251
intro 25252
gen 25253
gen 25254
mp 616 25171 25255
intro 25256
= 7180 657
imp 25258 89
all 25259
imp 25260 89
* 112 64
= 25262 69
spec 25259 64 2994
= 6528 1
* 601 5
= 6547 7128
refl 25266
law 25268
subst 25267 601 17 2994 25269
= 1 6547
spec 14684 1 14685
spec 6517 5 25272
subst 25271 25266 25262 25273 25269
subst 25265 25266 69 25270 25274
mp 25263 25264 25275
intro 25276
mp 25261 2994 25277
intro 25278
gen 25279
mp 604 2994 25280
intro 25281
dne 25282
intro 25283
gen 25284
gen 25285
gen 25286
mp 613 25257 25287
intro 25288
+ 16993 1
= 25290 69
imp 25291 89
all 25292
imp 25293 89
= 428 16993
imp 25295 89
all 25296
imp 25297 89
= 25290 5
imp 25299 89
all 25300
imp 25301 89
imp 25302 592
imp 25298 25303
spec 24930 16993 24931
spec 25304 59 25305
= 51 16993
= 51 1
imp 25308 592
spec 110 51 2994
spec 25309 16993 25310
= 1 16993
refl 16993
law 25313
subst 25312 16993 51 17073 25314
mp 25307 25311 25315
mp 25298 25306 25316
= 25290 148
imp 25318 89
all 25319
imp 25320 89
imp 592 25321
imp 782 25322
= 20560 6514
imp 25324 89
all 25325
imp 25326 89
imp 108 25327
imp 668 25328
all 25329
spec 20575 5 20576
spec 25330 51 25331
spec 25323 1 25332
mp 588 25333 2994
mp 592 25334 2994
mp 25294 25317 25335
intro 25336
intro 25337
gen 25338
gen 25339
mp 600 25289 25340
intro 25341
= 51 388
imp 25343 89
all 25344
imp 25345 89
imp 25346 89
imp 386 25347
imp 25348 89
imp 16964 25349
imp 376 25350
all 25351
all 25352
imp 25353 16983
imp 25354 89
imp 25355 89
imp 16957 25356
imp 25357 89
imp 25358 89
all 25359
imp 25360 89
spec 582 51 2994
= 379 17026
imp 25363 89
all 25364
imp 25365 89
+ 17031 377
= 51 25367
imp 25368 89
all 25369
imp 25370 89
imp 25371 89
imp 25366 25372
imp 25373 89
imp 17022 25374
imp 376 25375
all 25376
all 25377
imp 25378 17044
imp 25379 89
imp 25380 89
imp 17007 25381
imp 25382 89
spec 25359 51 2994
mp 25378 2994 17140
mp 17007 25385 17117
intro 25386
mp 25380 17118 25387
intro 25388
mp 25383 25384 25389
intro 25390
mp 25361 25362 25391
intro 25392
mp 584 25342 25393
intro 25394
imp 204 89
spec 236 1 2994
spec 235 5 25397
mp 25396 25398 2994
mp 186 2994 25399
intro 25400
dne 25401
intro 25402
gen 25403
gen 25404
mp 572 25395 25405
intro 25406
imp 18579 5251
imp 25408 89
imp 25409 89
imp 372 25410
imp 25411 89
imp 25412 89
all 25413
imp 25414 89
imp 25415 89
all 25416
imp 25417 89
imp 18590 104
imp 25418 25419
all 25420
all 25421
imp 567 25422
all 25423
imp 424 104
imp 1676 25425
all 25426
all 25427
ind 567
spec 426 5 2994
mp 1676 25430 2994
subst 2992 51 1 18571 25431
intro 25432
intro 25433
gen 25434
gen 25435
mp 25428 25429 25436
= 17 266
imp 25438 89
imp 1146 25439
imp 25440 89
imp 25441 89
all 25442
imp 18746 5078
imp 25444 89
imp 25445 89
imp 372 25446
imp 25447 89
imp 25448 89
all 25449
imp 25450 89
imp 25451 89
all 25452
imp 25453 89
= 5 249
imp 25455 89
imp 6060 25456
imp 25457 89
imp 25458 89
all 25459
imp 25460 89
imp 25454 25461
spec 538 17 2994
spec 25462 5 25463
mp 25418 25464 2994
= 17 249
imp 25466 89
imp 6060 25467
imp 25468 89
imp 25469 89
all 25470
imp 18746 5054
imp 25472 89
imp 25473 89
imp 372 25474
imp 25475 89
imp 25476 89
all 25477
imp 25478 89
imp 25479 89
all 25480
imp 25481 89
imp 2826 5118
imp 25483 89
imp 25484 89
imp 372 25485
imp 25486 89
imp 25487 89
all 25488
imp 25489 89
imp 25490 89
all 25491
imp 25492 89
= 5 12974
imp 25494 89
imp 8585 25495
imp 25496 89
imp 25497 89
all 25498
imp 25499 89
imp 25493 25500
spec 538 112 2994
spec 25501 5 25502
mp 25482 25503 2994
= 5538 1
mp 25466 2994 2994
intro 25506
intro 25507
mp 25468 2994 25508
intro 25509
dne 25510
subst 5440 17 249 25511 5448
= 5538 12974
imp 8585 2992
imp 1917 25514
imp 9448 104
imp 1372 25516
all 25517
spec 25518 5 2994
spec 25515 1 25519
= 112 246
imp 25521 89
imp 1941 25522
mp 1941 2994 2994
intro 25524
intro 25525
mp 25523 2994 25526
intro 25527
dne 25528
mp 1941 25520 25529
mp 6060 2994 2994
intro 25531
intro 25532
mp 25468 2994 25533
intro 25534
dne 25535
mp 6060 25530 25536
refl 246
law 25538
subst 25513 5 1 25537 25539
subst 25505 249 17 25512 25540
mp 25521 2994 2994
intro 25542
intro 25543
mp 25523 2994 25544
intro 25545
dne 25546
subst 4772 246 17 25541 25547
mp 5438 2994 25548
intro 25549
gen 25550
mp 25471 25504 25551
intro 25552
dne 25553
mp 37 2994 25554
intro 25555
gen 25556
mp 25443 25465 25557
intro 25558
dne 25559
intro 25560
intro 25561
gen 25562
gen 25563
intro 25564
gen 25565
mp 25424 25437 25566
mp 568 25407 25567
intro 25568
imp 25443 89
= 112 249
imp 25571 89
imp 6060 25572
imp 25573 89
imp 25574 89
all 25575
imp 25576 89
= 127 12974
imp 25578 89
imp 8585 25579
imp 25580 89
imp 25581 89
all 25582
imp 25583 89
spec 25582 1 2994
= 457 388
imp 25586 89
all 25587
imp 25588 89
imp 25589 89
imp 386 25590
imp 25591 89
imp 5590 25592
imp 1116 25593
all 25594
all 25595
imp 25596 5614
imp 25597 89
imp 25598 89
imp 5583 25599
imp 25600 89
imp 25601 89
all 25602
imp 25603 89
spec 6058 17 2994
= 379 5640
imp 25606 89
all 25607
imp 25608 89
+ 5645 377
= 240 25610
imp 25611 89
all 25612
imp 25613 89
imp 25614 89
imp 25609 25615
imp 25616 89
imp 959 25617
imp 498 25618
all 25619
all 25620
imp 25621 5553
imp 25622 89
imp 25623 89
imp 5638 25624
imp 25625 89
spec 25602 5 2994
= 18880 5684
imp 25628 89
all 25629
imp 25630 89
+ 5689 2369
= 457 25632
imp 25633 89
all 25634
imp 25635 89
imp 25636 89
imp 25631 25637
imp 25638 89
imp 5681 25639
imp 5668 25640
= 379 5701
imp 25642 89
all 25643
imp 25644 89
+ 5706 377
= 494 25646
imp 25647 89
all 25648
imp 25649 89
imp 25650 89
imp 25645 25651
imp 25652 89
imp 815 25653
imp 2823 25654
all 25655
spec 25656 5 2994
spec 25641 1 25657
mp 2680 25658 5754
mp 959 25659 2994
intro 25660
intro 25661
gen 25662
gen 25663
mp 25621 2994 25664
mp 5552 25665 2994
intro 25666
mp 25623 5664 25667
intro 25668
mp 25626 25627 25669
intro 25670
mp 25604 25605 25671
intro 25672
mp 6060 2994 25673
+ 503 1
= 25675 5772
imp 25676 89
all 25677
imp 25678 89
+ 5777 502
= 112 25680
imp 25681 89
all 25682
imp 25683 89
imp 25684 89
imp 25679 25685
imp 25686 89
spec 5826 249 5895
mp 5797 25688 2994
+ 1121 1
= 25690 5799
imp 25691 89
all 25692
imp 25693 89
+ 5804 1120
= 127 25695
imp 25696 89
all 25697
imp 25698 89
imp 25699 89
imp 25694 25700
imp 25701 89
imp 5920 25702
imp 5905 25703
imp 2680 25618
all 25705
spec 25706 127 2994
spec 25704 1 25707
mp 5901 25708 5939
mp 5552 25709 2994
mp 25687 25689 25710
mp 25571 25674 25711
intro 25712
mp 25574 25585 25713
intro 25714
mp 25584 2994 25715
intro 25716
gen 25717
mp 5554 5568 25718
intro 25719
dne 25720
intro 25721
mp 483 2994 5956
intro 25723
dne 25724
mp 481 25722 25725
intro 25726
mp 465 2994 2994
intro 25728
intro 25729
mp 483 2994 25730
intro 25731
dne 25732
mp 465 25727 25733
intro 25734
mp 484 2994 2994
intro 25736
intro 25737
mp 486 2994 25738
intro 25739
dne 25740
mp 484 25735 25741
intro 25742
mp 486 2994 5980
intro 25744
dne 25745
mp 372 25743 25746
intro 25747
mp 487 25748 2994
mp 25577 2994 25749
intro 25750
gen 25751
mp 489 2994 25752
intro 25753
dne 25754
mp 25570 2994 25755
intro 25756
gen 25757
mp 492 2994 25758
intro 25759
dne 25760
intro 25761
gen 25762
gen 25763
mp 539 25569 25764
intro 25765
imp 316 89
all 25767
+ 759 5
= 25769 17
imp 25770 89
all 25771
imp 25772 89
imp 25773 89
imp 340 25774
imp 25775 89
imp 25776 89
all 25777
imp 25778 89
* 193 5
spec 444 25780 2994
spec 25779 17 25781
imp 348 89
all 25783
imp 25784 89
spec 25783 1 2994
= 25769 240
imp 25787 89
all 25788
imp 25789 89
imp 25790 89
imp 340 25791
imp 25792 89
imp 25793 348
* 685 1
+ 25795 5
= 25796 457
imp 25797 89
all 25798
imp 25799 89
imp 25800 89
imp 16124 25801
imp 25802 89
imp 25803 16133
all 25804
= 309 494
imp 25806 89
all 25807
imp 25808 89
imp 25809 89
imp 298 25810
imp 25811 89
= 494 300
imp 25813 89
all 25814
imp 25815 89
imp 25816 89
imp 298 25817
imp 25818 89
imp 25812 25819
all 25820
all 25821
spec 449 112 2994
spec 25822 17 25823
spec 25805 5 25824
spec 25794 1 25825
mp 316 25826 2994
mp 307 25786 25827
intro 25828
mp 25785 2994 25829
intro 25830
gen 25831
mp 25768 25782 25832
intro 25833
dne 25834
gen 25835
gen 25836
gen 25837
mp 456 25766 25838
intro 25839
mp 298 2994 2994
intro 25841
intro 25842
mp 315 2994 25843
intro 25844
dne 25845
mp 298 2994 25846
mp 313 2994 2994
intro 25848
intro 25849
mp 315 2994 25850
intro 25851
dne 25852
spec 331 1 2994
+ 20445 17
= 25855 42
= 759 328
spec 66 294 2994
spec 25857 1 25858
refl 309
law 25860
subst 25856 308 299 25859 25861
= 1 25855
subst 25863 309 127 2994 25861
subst 3405 309 300 25862 25864
mp 301 25854 25865
intro 25866
mp 333 2994 25867
intro 25868
gen 25869
mp 312 25853 25870
intro 25871
dne 25872
mp 304 25847 25873
intro 25874
intro 25875
gen 25876
gen 25877
gen 25878
gen 25879
mp 450 25840 25880
intro 25881
= 279 168
imp 25883 89
all 25884
imp 25885 89
imp 25886 89
imp 278 25887
imp 25888 89
imp 25889 89
all 25890
imp 25891 89
imp 443 25892
all 25893
= 7 168
imp 25895 89
all 25896
imp 25897 89
+ 529 5
= 25899 0
imp 25900 89
all 25901
imp 25902 89
imp 25903 89
imp 25898 25904
imp 25905 89
imp 25906 89
all 25907
imp 25908 89
ind 443
+ 58 0
= 25911 0
imp 25912 89
all 25913
imp 25914 89
imp 25915 89
imp 432 25916
imp 25917 89
spec 25907 0 2994
* 193 0
+ 25920 0
= 25921 0
spec 25913 0 2994
* 6 0
+ 25924 0
= 25925 1
mul0 193
law 25927
add0 25920
law 25929
subst 25926 25920 0 25928 25930
mp 25922 25923 25931
intro 25932
mp 25915 24922 25933
intro 25934
mp 25918 25919 25935
intro 25936
mp 25909 25910 25937
+ 249 5
= 25939 261
imp 25940 89
all 25941
imp 25942 89
imp 25943 89
imp 12491 25944
imp 25945 89
imp 25946 89
all 25947
imp 25948 89
mp 437 2994 2994
intro 25950
intro 25951
mp 439 2994 25952
intro 25953
dne 25954
+ 12974 5
= 25956 238
imp 25957 89
all 25958
imp 25959 89
imp 25960 89
imp 22551 25961
imp 25962 89
imp 25963 89
all 25964
imp 25965 89
= 6 261
imp 25967 89
= 11946 238
imp 25969 89
all 25970
imp 25971 89
+ 249 168
= 25973 261
imp 25974 89
all 25975
imp 25976 89
imp 25977 89
imp 25972 25978
imp 25979 89
spec 25964 6 2994
imp 23365 89
imp 25982 12009
imp 5735 25983
spec 210 6 2994
spec 25984 261 25985
mp 19730 25986 2994
mp 25968 25987 2994
mp 25972 2994 25988
+ 266 6
= 25990 168
spec 25975 1 2994
+ 246 168
= 25993 1
s 279
+ 246 17
s 25996
= 25997 193
refl 25995
law 25999
subst 25998 279 17 2994 26000
addS 266 5
law 26002
subst 25994 25995 168 26001 26003
mp 25991 25992 26004
intro 26005
mp 25977 25989 26006
intro 26007
mp 25980 25981 26008
intro 26009
mp 25966 2994 26010
intro 26011
+ 249 0
= 26013 261
imp 26014 89
all 26015
imp 26016 89
imp 26017 89
imp 18610 26018
imp 26019 89
spec 25964 0 2994
spec 432 112 2994
mp 18610 2994 26022
* 261 193
+ 26024 0
= 26025 168
spec 26015 193 2994
* 238 6
+ 26028 0
= 26029 1
+ 266 261
+ 246 238
= 26032 1
+ 64 1
+ 64 168
= 26034 26035
= 1 238
subst 24998 6 261 2994 25225
refl 261
law 26039
subst 26037 261 6 26038 26040
+ 58 6
refl 26042
law 26043
subst 26036 6 261 26041 26044
subst 26033 25990 168 26004 26045
mulS 261 1
law 26047
add0 26024
law 26049
subst 26030 26024 26031 26048 26050
subst 26030 26031 168 26046 26051
mp 26026 26027 26052
intro 26053
mp 26017 26023 26054
intro 26055
mp 26020 26021 26056
intro 26057
mp 25966 2994 26058
intro 26059
mp 25968 26012 26060
intro 26061
dne 26062
mp 25966 2994 26063
intro 26064
gen 26065
mp 436 25955 26066
intro 26067
dne 26068
intro 26069
mp 278 2994 2994
intro 26071
intro 26072
mp 439 2994 26073
intro 26074
dne 26075
mp 278 26070 26076
mp 25949 2994 26077
intro 26078
gen 26079
mp 442 2994 26080
intro 26081
dne 26082
intro 26083
gen 26084
mp 25894 25938 26085
gen 26086
mp 445 25882 26087
intro 26088
imp 97 432
spec 175 0 2994
spec 26090 1 26091
mp 97 26092 11403
gen 26093
mp 433 26089 26094
intro 26095
mp 414 2994 17225
intro 26097
dne 26098
mp 412 17222 26099
intro 26100
mp 399 2994 2994
intro 26102
intro 26103
mp 414 2994 26104
intro 26105
dne 26106
mp 399 26101 26107
intro 26108
mp 415 2994 2994
intro 26110
intro 26111
mp 417 2994 26112
intro 26113
dne 26114
mp 415 26109 26115
intro 26116
mp 417 2994 5980
intro 26118
dne 26119
mp 372 26117 26120
intro 26121
mp 418 26122 2994
mp 17154 2994 26123
intro 26124
gen 26125
mp 420 2994 26126
intro 26127
dne 26128
mp 17153 2994 26129
intro 26130
gen 26131
mp 423 2994 26132
intro 26133
dne 26134
intro 26135
gen 26136
mp 427 26096 26137
intro 26138
+ 759 17
= 26140 240
imp 26141 89
all 26142
imp 26143 89
imp 26144 89
imp 327 26145
imp 26146 89
+ 20601 112
= 26148 457
imp 26149 89
all 26150
imp 26151 89
imp 26152 89
imp 20426 26153
imp 26154 89
= 7 19803
imp 26156 89
all 26157
imp 26158 89
+ 20601 5
= 26160 457
imp 26161 89
all 26162
imp 26163 89
imp 26164 89
imp 26159 26165
imp 26166 89
imp 26167 2992
imp 26155 26168
+ 20613 17
= 26170 494
imp 26171 89
all 26172
imp 26173 89
imp 26174 89
imp 19842 26175
imp 26176 89
= 7 19838
imp 26178 89
all 26179
imp 26180 89
+ 20613 5
= 26182 494
imp 26183 89
all 26184
imp 26185 89
imp 26186 89
imp 26181 26187
imp 26188 89
imp 26189 104
imp 26177 26190
all 26191
= 267 902
imp 26193 89
all 26194
imp 26195 89
imp 26196 89
imp 265 26197
imp 26198 89
= 279 902
imp 26200 89
all 26201
imp 26202 89
imp 26203 89
imp 278 26204
imp 26205 89
imp 26206 104
imp 26199 26207
all 26208
all 26209
spec 291 127 2994
spec 26210 293 26211
spec 26192 5 26212
spec 26169 1 26213
+ 19808 5
= 457 26215
imp 26216 89
all 26217
imp 26218 89
imp 26219 89
imp 26159 26220
imp 26221 89
imp 26222 26167
+ 20635 5
= 26224 494
imp 26225 89
all 26226
imp 26227 89
imp 26228 89
imp 806 26229
imp 26230 89
imp 815 26231
all 26232
= 902 300
imp 26234 89
all 26235
imp 26236 89
imp 26237 89
imp 298 26238
imp 26239 89
= 309 902
imp 26241 89
all 26242
imp 26243 89
imp 26244 89
imp 298 26245
imp 26246 89
imp 26240 26247
all 26248
all 26249
spec 320 127 2994
spec 26250 112 26251
spec 26233 17 26252
spec 26223 5 26253
mp 336 26254 2994
mp 26147 26214 26255
spec 26223 1 26253
mp 348 26257 2994
mp 25793 26256 26258
intro 26259
intro 26260
gen 26261
gen 26262
gen 26263
gen 26264
gen 26265
mp 355 26139 26266
intro 26267
mp 306 2994 25843
intro 26269
dne 26270
mp 298 2994 26271
spec 26142 1 2994
= 25855 1
subst 26274 300 127 20367 25862
mp 310 26273 26275
intro 26276
mp 26144 2994 26277
intro 26278
gen 26279
mp 303 20360 26280
intro 26281
dne 26282
mp 313 26272 26283
intro 26284
intro 26285
gen 26286
gen 26287
gen 26288
gen 26289
mp 321 26268 26290
intro 26291
imp 251 89
all 26293
= 247 25996
= 7692 7730
imp 26296 17978
spec 18440 17 18441
spec 26297 246 26298
+ 5538 127
= 26300 1
+ 12974 112
+ 5538 112
= 26302 26303
imp 627 2992
imp 121 26305
spec 214 5 2994
spec 26306 1 26307
= 400 241
imp 26309 89
all 26310
imp 26311 89
+ 502 112
= 26313 457
+ 12974 127
= 26315 457
imp 26316 204
imp 26314 26317
imp 11782 26318
+ 1120 127
= 26320 494
+ 13969 240
= 26322 494
imp 26323 204
imp 26321 26324
imp 11889 26325
all 26326
= 2719 1222
imp 26328 89
all 26329
imp 26330 89
+ 1626 240
= 26332 902
+ 13718 17
= 26334 902
imp 26335 204
imp 26333 26336
imp 26331 26337
all 26338
all 26339
+ 1223 112
= 26341 935
* 1222 1
+ 26343 17
= 26344 935
imp 26345 204
imp 26342 26346
imp 12176 26347
all 26348
all 26349
all 26350
= 247 1036
= 250 1036
imp 26353 204
imp 26352 26354
imp 245 26355
all 26356
all 26357
all 26358
all 26359
spec 259 240 2994
spec 26360 127 26361
spec 26351 17 26362
spec 26340 112 26363
spec 26327 1 26364
spec 26319 5 26365
mp 26312 26366 2994
mp 251 26367 2994
mp 248 26368 2994
mp 108 26308 26369
= 26300 457
= 26302 457
imp 26372 627
imp 26371 26373
imp 7917 26374
+ 1120 240
= 26376 494
+ 13969 127
= 26378 494
imp 26379 204
imp 26377 26380
imp 8013 26381
all 26382
+ 1626 457
= 26384 902
imp 26385 26336
imp 12083 26386
all 26387
all 26388
spec 26351 112 26362
spec 26389 17 26390
spec 26383 5 26391
spec 26375 1 26392
mp 245 26393 2994
mp 248 26394 2994
mp 251 26395 2994
mp 204 26370 26396
subst 8494 5 1 26397 8525
subst 2997 1 5 26398 3017
refl 25996
law 26400
subst 26304 5 1 26399 26401
= 1 26313
refl 250
law 26404
subst 26403 250 240 2994 26405
subst 6173 250 25996 26402 26406
subst 26301 240 25996 26407 2994
mp 26295 26299 26408
mp 5438 2994 26409
intro 26410
gen 26411
mp 26294 2994 26412
intro 26413
dne 26414
mp 37 2994 26415
intro 26416
gen 26417
mp 270 2994 26418
intro 26419
dne 26420
intro 26421
mp 283 2994 2994
intro 26423
intro 26424
mp 285 2994 26425
intro 26426
dne 26427
mp 283 26422 26428
intro 26429
mp 285 2994 26073
intro 26431
dne 26432
mp 278 26430 26433
intro 26434
mp 286 26435 2994
intro 26436
mp 271 2994 2994
intro 26438
intro 26439
mp 273 2994 26440
intro 26441
dne 26442
mp 271 26437 26443
intro 26444
mp 265 2994 2994
intro 26446
intro 26447
mp 273 2994 26448
intro 26449
dne 26450
mp 265 26445 26451
intro 26452
mp 274 26453 2994
intro 26454
intro 26455
gen 26456
gen 26457
gen 26458
gen 26459
mp 292 26292 26460
intro 26461
s 26300
+ 26463 1
= 26464 26300
imp 26465 89
all 26466
imp 26467 89
spec 181 247 2994
+ 26313 1
= 26470 26300
imp 26471 89
all 26472
imp 26473 89
= 26464 26313
imp 26475 89
all 26476
imp 26477 89
+ 5906 240
s 26479
+ 26480 1
+ 6174 127
= 26481 26482
imp 26483 89
all 26484
imp 26485 89
+ 26482 1
= 26487 5
imp 26488 89
all 26489
imp 26490 89
= 26481 5
imp 26492 89
all 26493
imp 26494 89
imp 26491 26495
imp 26486 26496
* 1022 127
+ 26498 457
s 26499
+ 26500 1
= 26501 17
imp 26502 89
all 26503
imp 26504 89
= 26501 5
imp 26506 89
all 26507
imp 26508 89
imp 108 26509
imp 26505 26510
all 26511
s 247
spec 125 26513 2994
spec 26512 250 26514
spec 26497 247 26515
+ 5538 241
+ 26517 1
= 26518 26313
imp 26519 89
all 26520
imp 26521 89
= 26464 26517
imp 26523 89
all 26524
imp 26525 89
+ 5906 458
= 26481 26527
imp 26528 89
all 26529
imp 26530 89
+ 26527 1
= 26532 5
imp 26533 89
all 26534
imp 26535 89
imp 26536 26495
imp 26531 26537
spec 26512 26032 26514
spec 26538 250 26539
+ 5538 238
+ 26541 1
= 26542 26517
imp 26543 89
all 26544
imp 26545 89
= 26464 26541
imp 26547 89
all 26548
imp 26549 89
+ 5906 241
= 26481 26551
imp 26552 89
all 26553
imp 26554 89
+ 26551 1
= 26556 5
imp 26557 89
all 26558
imp 26559 89
imp 26560 26495
imp 26555 26561
+ 246 261
spec 26512 26563 26514
spec 26562 26032 26564
= 26513 26563
= 26463 1
imp 26567 26495
spec 110 26513 2994
spec 26568 26563 26569
= 1 26541
addS 246 112
law 26572
refl 26563
law 26574
subst 26571 26563 26513 26573 26575
mp 26566 26570 26576
mp 26550 26565 26577
+ 5538 1
= 26579 5538
imp 26580 89
all 26581
imp 26582 89
+ 5906 1
= 26584 5906
imp 26585 89
all 26586
imp 26587 89
+ 5906 5
= 26556 26589
imp 26590 89
all 26591
imp 26592 89
imp 8564 26593
imp 26588 26594
+ 26498 1
= 26596 26498
imp 26597 89
all 26598
imp 26599 89
+ 26498 17
+ 26601 1
+ 26498 5
= 26602 26603
imp 26604 89
all 26605
imp 26606 89
imp 108 26607
imp 26600 26608
all 26609
+ 16791 1
= 26611 112
imp 26612 89
all 26613
imp 26614 89
+ 16791 17
+ 26616 1
= 26617 135
imp 26618 89
all 26619
imp 26620 89
imp 108 26621
imp 26615 26622
all 26623
all 26624
spec 144 246 2994
spec 26625 246 26626
spec 26610 261 26627
spec 26595 238 26628
spec 92 246 2994
mp 26583 26629 26630
mp 245 26631 2994
mp 26546 26578 26632
mp 26526 26540 26633
+ 502 1
= 26635 26313
imp 26636 89
all 26637
imp 26638 89
= 26518 502
imp 26640 89
all 26641
imp 26642 89
= 26532 6174
imp 26644 89
all 26645
imp 26646 89
+ 6174 1
= 26648 5
imp 26649 89
all 26650
imp 26651 89
imp 26652 26536
imp 26647 26653
+ 26498 1022
+ 26655 1
= 26656 17
imp 26657 89
all 26658
imp 26659 89
= 26656 5
imp 26661 89
all 26662
imp 26663 89
imp 108 26664
imp 26660 26665
all 26666
spec 125 26032 2994
spec 26667 249 26668
spec 26654 250 26669
* 241 168
+ 26671 1
= 26672 502
imp 26673 89
all 26674
imp 26675 89
= 26518 26671
imp 26677 89
all 26678
imp 26679 89
* 458 261
= 26532 26681
imp 26682 89
all 26683
imp 26684 89
+ 26681 1
= 26686 5
imp 26687 89
all 26688
imp 26689 89
imp 26690 26536
imp 26685 26691
spec 26667 26028 26668
spec 26692 249 26693
= 26032 26028
= 26517 1
imp 26696 26536
spec 110 26032 2994
spec 26697 26028 26698
= 1 26671
mulS 238 5
law 26701
refl 26028
law 26703
subst 26700 26028 26032 26702 26704
mp 26695 26699 26705
mp 26680 26694 26706
= 26686 1120
imp 26708 89
all 26709
imp 26710 89
imp 5735 26711
imp 5905 26712
= 1023 1022
imp 26714 89
all 26715
imp 26716 89
+ 8672 1
= 26718 1626
imp 26719 89
all 26720
imp 26721 89
imp 108 26722
imp 26717 26723
all 26724
* 1222 17
+ 26726 1
= 26727 148
imp 26728 89
all 26729
imp 26730 89
imp 108 26731
imp 8096 26732
all 26733
all 26734
spec 157 238 2994
spec 26735 238 26736
spec 26725 6 26737
spec 26713 1 26738
mp 5901 26739 5939
mp 186 26740 2994
mp 26676 26707 26741
mp 26643 26670 26742
= 250 250
spec 26637 17 2994
mp 26744 26745 26405
intro 26746
mp 26639 26743 26747
mp 26522 26634 26748
mp 26478 26516 26749
= 250 247
= 26313 1
imp 26752 26491
spec 110 250 2994
spec 26753 247 26754
= 1 26300
refl 247
law 26757
subst 26756 247 240 2994 26758
subst 26752 240 247 26759 2994
mp 26751 26755 26760
mp 26474 26750 26761
mp 26468 26469 26762
intro 26763
mp 186 26764 25399
intro 26765
dne 26766
intro 26767
intro 26768
intro 26769
gen 26770
gen 26771
gen 26772
gen 26773
gen 26774
gen 26775
mp 260 26462 26776
intro 26777
imp 2997 89
spec 209 5 22672
mp 204 26780 11047
subst 2997 1 5 2994 3017
mp 104 2996 26782
mp 108 2994 26783
intro 26784
mp 26779 26781 26785
intro 26786
gen 26787
gen 26788
mp 237 26778 26789
intro 26790
= 221 220
* 112 193
= 220 26793
imp 26794 12053
imp 1311 26795
= 26793 221
= 112 5
imp 26797 26798
imp 20500 26799
all 26800
spec 226 5 2994
spec 26801 17 26802
spec 26796 1 26803
mp 683 26804 6020
* 112 6
= 1 26806
refl 220
law 26808
subst 26807 220 221 2994 26809
mp 26792 26805 26810
subst 8494 5 17 26811 8525
mp 37 2994 26812
intro 26813
= 26793 220
imp 26815 5438
imp 132 26816
* 127 193
= 26818 221
= 127 5
imp 26819 26820
imp 19520 26821
all 26822
spec 226 17 2994
spec 26823 5 26824
spec 26817 1 26825
mp 117 26826 2994
mp 222 26827 2994
mp 37 2994 26828
intro 26829
mp 6005 26814 26830
intro 26831
dne 26832
intro 26833
gen 26834
gen 26835
gen 26836
mp 230 26791 26837
intro 26838
= 24559 0
= 127 128
= 1 7701
refl 7699
law 26843
subst 26842 7699 112 7705 26844
subst 26841 0 1 11437 26845
subst 4772 113 17 2994 26846
intro 26847
= 26034 0
= 3365 0
imp 26850 191
spec 218 64 2994
spec 26851 1 26852
+ 3364 5
= 26854 1
= 1 24965
mulS 1 5
law 26857
refl 24559
law 26859
subst 26856 24559 26034 26858 26860
subst 26855 24559 0 2994 26861
mp 26849 26853 26862
mp 191 26848 26863
intro 26864
+ 26806 24559
+ 26806 0
= 26866 26867
+ 1 24965
= 26869 11075
= 24965 0
imp 26870 26871
+ 1 7599
= 26873 13
= 7599 5
imp 26874 26875
all 26876
spec 46 24559 2994
spec 26877 0 26878
spec 26872 26806 26879
* 127 168
+ 26881 24965
= 26882 1
* 113 6
* 7259 168
= 26885 1
* 17 6
* 112 168
= 26888 1
+ 26881 0
= 1 26890
add0 26806
law 26892
refl 26867
law 26894
subst 26891 26867 26806 26893 26895
= 1 26881
refl 26806
law 26898
subst 26897 26806 26887 2994 26899
subst 26889 26806 26867 26896 26900
= 26885 2370
refl 26884
law 26903
subst 26902 113 17 2994 26904
subst 26886 26887 26867 26901 26905
+ 2711 112
+ 64 26907
+ 1 26908
= 1 26885
* 7730 7293
* 7733 10989
= 26912 1
+ 1 64
+ 26914 26907
+ 23617 1
+ 5 3365
= 26916 26917
spec 22 64 7811
spec 26918 26907 26919
* 1 7293
* 112 7293
+ 26921 26922
* 5 10989
* 127 10989
+ 26924 26925
= 26926 1
+ 26914 26922
+ 23617 26925
= 26929 26916
= 26925 1
+ 112 2711
spec 7693 2711 7694
+ 7675 148
* 127 51
+ 26935 146
= 26936 1
+ 112 148
+ 127 146
= 26939 128
refl 26938
law 26941
subst 26940 148 2711 22220 26942
= 26936 23903
spec 53 112 2994
refl 26934
law 26946
subst 26944 7675 112 26945 26947
subst 26937 26938 26932 26943 26948
* 127 428
+ 26935 7180
= 26950 26951
spec 23694 51 23695
spec 26952 5 26953
subst 26931 26934 26932 26949 26954
subst 26931 26932 26907 26933 26955
refl 26928
law 26957
subst 26930 26922 26907 26956 26958
+ 1 26925
= 26926 26960
= 26924 1
+ 52 64
+ 7194 3364
+ 1 3364
= 26964 26965
refl 26963
law 26967
subst 26966 52 1 7198 26968
spec 7204 5 7206
subst 26962 26963 26914 26969 26970
refl 26923
law 26972
subst 26961 26921 26914 26971 26973
subst 26927 26928 26915 26959 26974
spec 7769 7293 7771
subst 26913 26923 26915 26975 26976
subst 26913 26915 26909 26920 26977
* 7730 6
* 7733 168
= 26980 7767
refl 26979
law 26982
subst 26981 6 7293 23381 26983
subst 26902 113 7730 7835 26904
subst 26886 26979 26911 26984 26985
subst 26886 26911 26909 26978 26986
subst 26910 26884 26909 26987 26904
+ 26907 26914
+ 6486 127
+ 26990 23617
= 26991 1
+ 64 112
+ 1 26993
+ 2711 26994
+ 3364 127
+ 5 26996
+ 6486 26997
= 26998 1
+ 2711 26993
+ 1 27000
+ 6486 26996
+ 5 27002
= 27003 8
+ 6486 3365
+ 3364 8355
= 27005 27006
spec 23799 64 23800
spec 27007 112 27008
refl 27001
law 27010
subst 27004 27000 26908 27009 27011
spec 23799 1 23800
spec 22826 26993 27013
subst 26999 27001 26909 27012 27014
+ 112 26914
+ 2711 27016
+ 127 23617
+ 6486 27018
= 27019 8355
= 27018 1
+ 112 64
+ 1 27022
+ 127 3364
+ 5 27024
= 27025 8
spec 7693 64 7694
refl 27023
law 27028
subst 27026 27022 26993 27027 27029
spec 7744 64 21387
subst 27021 27023 26994 27030 27031
refl 27017
law 27033
subst 27020 27016 26994 27032 27034
+ 26990 1
+ 6486 128
= 27036 27037
+ 1854 5
+ 27039 1
= 27040 23795
all 27041
spec 23 2711 2994
spec 27042 112 27043
spec 27038 26914 27044
subst 26992 27017 26995 27035 27045
subst 26992 26995 26909 27015 27046
+ 26907 24559
+ 26990 24965
= 27049 27036
= 24965 1
= 24965 59
subst 27052 6 7293 23381 26860
subst 27051 26921 26914 26971 27053
refl 27048
law 27055
subst 27050 24559 26914 27054 27056
= 26882 26869
= 26881 1
= 26881 7180
subst 27060 6 7293 23381 26899
subst 27059 26922 26907 26956 27061
refl 26866
law 27063
subst 27058 26806 26907 27062 27064
subst 26883 27048 26989 27057 27065
subst 26883 26989 26909 27047 27066
subst 26883 26909 26884 26988 27067
subst 26883 26884 26867 26906 27068
mp 26868 26880 27069
mp 26840 26865 27070
mp 5438 2994 27071
intro 27072
gen 27073
mp 116 2994 27074
intro 27075
dne 27076
intro 27077
intro 27078
gen 27079
gen 27080
gen 27081
mp 227 26839 27082
intro 27083
+ 5 193
= 27085 0
= 193 0
imp 27086 27087
imp 217 27088
all 27089
= 11075 0
imp 27091 1890
ind 217
mp 27092 27093 11096
= 9 0
nz 8
law 27096
s 18
= 27098 1
+ 17 6
= 1 27100
addS 5 1
law 27102
refl 27085
law 27104
subst 27101 27085 9 27103 27105
subst 27099 27085 0 2994 27106
mp 27095 27097 27107
intro 27108
dne 27109
intro 27110
intro 27111
gen 27112
mp 27090 27094 27113
gen 27114
mp 219 27084 27115
intro 27116
spec 16619 1 16620
mp 108 27118 2994
mp 187 27119 2994
mp 186 15975 27120
mp 204 27121 2994
mp 12622 15971 27122
intro 27123
dne 27124
intro 27125
intro 27126
gen 27127
gen 27128
mp 215 27117 27129
intro 27130
spec 1303 1 2994
= 12066 1
= 1 133
refl 135
law 27135
subst 27134 135 17 2994 27136
subst 5440 17 135 27137 5448
= 12066 128
+ 112 193
+ 127 6
= 1 27141
= 27141 1
+ 112 428
+ 127 7293
= 27145 1
+ 51 113
+ 51 7259
= 27148 428
refl 27147
law 27150
subst 27149 113 7730 7835 27151
+ 127 428
+ 51 128
= 27153 27154
spec 21379 51 21380
spec 27155 1 27156
subst 27146 27147 7731 27152 27157
= 27141 128
refl 27140
law 27160
subst 27159 193 428 23406 27161
subst 27143 27144 7731 27158 27162
subst 27142 27140 7731 27163 27161
+ 7668 1
+ 7670 5
= 27166 1
+ 7670 1
= 27168 27154
spec 9949 112 9950
spec 27169 1 27170
subst 27167 27147 7731 27152 27171
= 12066 13
refl 400
law 27174
subst 27173 261 7668 7715 27175
subst 27133 27165 7731 27172 27176
subst 27133 7731 27140 27164 27177
subst 27139 193 5 24113 27178
subst 27133 135 17 27138 27179
mp 1264 27132 27180
intro 27181
mp 1305 2994 27182
intro 27183
gen 27184
mp 196 11450 27185
intro 27186
dne 27187
mp 1267 2994 27188
intro 27189
= 112 113
= 1 7699
refl 10998
law 27193
subst 27192 10998 17 11002 27194
subst 27191 0 1 11437 27195
subst 12055 25 5 2994 27196
mp 37 2994 27197
intro 27198
dne 27199
mp 1267 2994 27200
intro 27201
mp 192 27190 27202
intro 27203
dne 27204
mp 1267 2994 27205
intro 27206
gen 27207
mp 107 2994 27208
intro 27209
dne 27210
intro 27211
intro 27212
gen 27213
gen 27214
mp 211 27131 27215
intro 27216
imp 569 11955
all 27218
imp 206 27219
all 27220
imp 97 89
imp 27222 11372
all 27223
ind 206
mp 97 2994 11403
intro 27226
dne 27227
intro 27228
gen 27229
mp 27224 27225 27230
spec 175 1 2994
spec 174 17 27232
spec 6017 1 2994
= 239 6
imp 27235 89
all 27236
imp 27237 89
imp 848 27238
spec 175 17 2994
spec 27239 1 27240
mp 121 27241 2994
subst 5745 193 5 24113 27242
mp 1267 2994 27243
intro 27244
mp 635 27234 27245
mp 627 27233 27246
subst 24953 193 5 24113 27247
mp 11260 2994 27248
intro 27249
gen 27250
mp 196 11450 27251
intro 27252
dne 27253
mp 11955 2994 27254
intro 27255
spec 97 6 2994
subst 12014 0 1 11437 27257
mp 11955 2994 27258
intro 27259
mp 192 27256 27260
intro 27261
dne 27262
intro 27263
gen 27264
intro 27265
gen 27266
mp 27221 27231 27267
mp 207 27217 27268
intro 27269
imp 27087 89
= 6 193
imp 27272 89
all 27273
imp 27274 89
imp 27271 27275
imp 198 27276
all 27277
imp 1890 89
= 0 193
imp 27280 89
all 27281
imp 27282 89
imp 27279 27283
ind 198
mp 1890 2994 11095
intro 27286
dne 27287
intro 27288
mp 27284 27285 27289
= 193 193
spec 27273 1 2994
refl 193
law 27293
mp 27291 27292 27294
intro 27295
intro 27296
intro 27297
gen 27298
mp 27278 27290 27299
mp 199 27270 27300
intro 27301
spec 110 1 2994
spec 109 5 27303
subst 8494 5 1 2994 8525
mp 2997 27304 27305
mp 204 15976 27306
mp 12622 15971 27307
intro 27308
intro 27309
gen 27310
gen 27311
mp 190 27302 27312
intro 27313
nz 1
law 27315
= 27085 11083
+ 1 6
= 27318 11075
= 6 0
imp 27319 27320
+ 1 168
= 27322 13
= 168 5
imp 27323 27324
all 27325
spec 46 193 2994
spec 27326 0 27327
spec 27321 5 27328
= 27100 1
= 1 10998
refl 11083
law 27332
subst 27331 11083 5 12862 27333
subst 23350 5 11083 27334 2994
+ 17 7293
= 27336 1
+ 17 428
= 27338 23359
spec 21224 51 21225
spec 27339 1 27340
subst 27337 7798 23347 23357 27341
= 27100 25
subst 27343 193 428 23406 27105
subst 27330 7797 23347 27342 27344
subst 27330 23347 7 23386 27345
subst 27330 7 11083 27335 27346
mp 27317 27329 27347
mp 27087 27316 27348
mp 89 2994 27349
intro 27350
gen 27351
mp 179 2994 27352
intro 27353
dne 27354
intro 27355
gen 27356
mp 182 27314 27357
intro 27358
spec 25235 1 2994
+ 261 5
= 27361 193
= 1 135
refl 25
law 27364
subst 27363 25 5 2994 27365
subst 8494 5 25 27366 8525
= 27361 1
+ 51 42
s 25
s 135
= 1 27371
= 27371 1
+ 42 51
+ 5 112
+ 27375 51
= 27376 1
+ 1 10989
spec 7799 17 7801
+ 1 10994
+ 5 7691
= 27381 8
refl 27380
law 27383
subst 27382 10994 10989 10995 27384
+ 27375 1
= 27386 21222
spec 22 17 7811
spec 27387 51 27388
subst 27377 27380 27378 27385 27389
subst 27377 27378 27369 27379 27390
s 42
= 1 27376
+ 42 0
s 27394
+ 27375 0
s 27396
= 27397 193
add0 42
law 27399
refl 27395
law 27401
subst 27398 27394 42 27400 27402
addS 42 0
law 27404
subst 27377 27395 27392 27403 27405
refl 27374
law 27407
subst 27393 27374 27392 27406 27408
= 27371 193
spec 8417 1 8418
refl 27370
law 27412
subst 27410 25 42 27411 27413
subst 27373 27392 27374 27409 27414
subst 27373 27374 27369 27391 27415
subst 27372 27370 27369 27416 27413
+ 7668 5
= 27418 1
+ 51 135
= 27420 428
refl 23359
law 27422
subst 27421 25 42 27411 27423
= 27165 27147
spec 9949 17 9950
spec 27425 1 27426
subst 27419 23359 27369 27424 27427
= 27361 13
refl 169
law 27430
subst 27429 168 10989 11012 27431
subst 27368 23358 27369 27428 27432
subst 27368 27369 27370 27417 27433
subst 27362 25 5 27367 27434
mp 170 27360 27435
intro 27436
mp 25237 2994 27437
intro 27438
gen 27439
mp 107 2994 27440
intro 27441
dne 27442
intro 27443
gen 27444
gen 27445
mp 176 27359 27446
intro 27447
spec 130 1 2994
+ 113 5
= 27450 18
= 13666 113
= 7259 112
imp 27452 27453
= 19247 8
= 19246 5
imp 27455 27456
all 27457
spec 40 113 2994
spec 27458 17 27459
spec 27454 5 27460
+ 7259 17
= 27462 1
+ 1 27375
+ 133 5
= 1 27465
= 27465 1
+ 17 127
+ 27468 5
= 27469 1
+ 5 7730
spec 32 112 21240
+ 17 7259
= 27473 25
refl 21222
law 27475
subst 27474 113 7730 7835 27476
+ 27468 1
+ 17 128
= 27478 27479
spec 8360 112 8361
spec 27480 1 27481
subst 27470 21222 27471 27477 27482
subst 27470 27471 27464 27472 27483
= 27465 13
spec 7693 5 7694
refl 159
law 27487
subst 27485 135 27375 27486 27488
subst 27467 27386 27464 27484 27489
subst 27466 159 27464 27490 27488
+ 7730 5
+ 7733 17
= 27493 1
+ 1 135
+ 5 133
= 27496 8
refl 27495
law 27498
subst 27497 135 27375 27486 27499
spec 7810 5 7812
subst 27494 27495 27464 27500 27501
= 27462 42
refl 27450
law 27504
subst 27503 113 7730 7835 27505
subst 27463 27492 27464 27502 27506
subst 27463 27464 159 27491 27507
subst 27463 159 18 2994 27508
mp 27451 27461 27509
mp 114 27449 27510
intro 27511
mp 132 2994 27512
intro 27513
gen 27514
mp 162 2994 27515
intro 27516
dne 27517
intro 27518
gen 27519
gen 27520
gen 27521
mp 167 27448 27522
intro 27523
+ 6532 1
= 27525 146
imp 27526 89
all 27527
imp 27528 89
+ 14689 1
= 27530 6532
imp 27531 89
all 27532
imp 27533 89
+ 2711 7180
+ 6532 27535
= 27536 146
spec 27532 27535 2994
+ 6486 64
+ 14689 27539
= 27540 2648
= 1 20822
refl 764
law 27543
subst 27542 764 127 2994 27544
subst 7629 127 764 27545 7655
* 20822 5
+ 6486 27547
+ 14689 27548
* 20822 1
= 27549 27550
subst 7630 113 17 2994 7652
subst 5440 17 113 27552 5448
= 27549 1
+ 2711 1854
+ 5327 27555
+ 64 27556
* 764 113
* 20822 7259
= 1 27559
= 27559 1
+ 5 240
* 27562 7730
+ 17 457
* 27564 7733
= 27565 1
+ 64 2711
+ 5327 1854
+ 27567 27568
+ 3364 6486
+ 1757 5004
+ 27570 27571
= 27572 1
+ 2711 27568
+ 64 27574
+ 6486 27571
+ 3364 27576
= 27577 3365
+ 6486 20896
+ 1757 8355
= 27579 27580
spec 23799 5327 23800
spec 27581 1854 27582
refl 27575
law 27584
subst 27578 27574 27556 27583 27585
+ 27570 1
= 27587 27006
spec 15809 2711 15810
spec 27588 27568 27589
subst 27573 27575 27557 27586 27590
* 5 7730
* 240 7730
+ 27592 27593
* 17 7733
* 457 7733
+ 27595 27596
= 27597 1
+ 27567 27593
+ 27570 27596
= 27600 27587
= 27596 1
+ 6188 6532
+ 6559 14689
= 27604 1
+ 5327 6532
+ 1757 14689
= 27607 20896
refl 27606
law 27609
subst 27608 6532 1854 14692 27610
+ 1 14689
= 27604 27612
refl 27603
law 27614
subst 27613 6188 5327 14736 27615
subst 27605 27606 27568 27611 27616
* 457 8
+ 6559 7231
= 27618 27619
spec 8903 1 8904
spec 27620 112 27621
subst 27602 27603 27568 27617 27622
refl 27599
law 27624
subst 27601 27593 27568 27623 27625
+ 1 27596
= 27597 27627
= 27595 1
+ 59 2711
+ 69 6486
= 27631 8380
refl 27630
law 27633
subst 27632 59 64 14939 27634
spec 72 112 15338
subst 27629 27630 27567 27635 27636
refl 27594
law 27638
subst 27628 27592 27567 27637 27639
subst 27598 27599 27569 27626 27640
* 27564 1
+ 70 7231
= 27642 27643
spec 8404 240 8405
spec 27644 7730 27645
subst 27566 27594 27569 27641 27646
subst 27566 27569 27557 27591 27647
* 27562 113
* 27564 7259
= 27650 27642
refl 27649
law 27652
subst 27651 113 7730 7835 27653
* 1 7259
= 27559 27655
spec 4488 5 4489
refl 27558
law 27658
subst 27656 764 27562 27657 27659
subst 27561 27649 27563 27654 27660
subst 27561 27563 27557 27648 27661
subst 27560 27558 27557 27662 27659
+ 5327 2711
+ 64 27664
+ 1854 27665
+ 1757 6486
+ 3364 27667
+ 5004 27668
= 27669 1
+ 1854 27664
+ 64 27671
+ 5004 27667
+ 3364 27673
= 27674 3365
= 27673 1
+ 1854 2711
+ 5327 27677
+ 5004 6486
+ 1757 27679
= 27680 20896
+ 5004 1
+ 1 5004
= 27682 27683
spec 15 1854 2994
spec 27684 2711 27685
refl 27678
law 27687
subst 27681 27677 27555 27686 27688
+ 5004 20896
+ 1757 27682
= 27690 27691
+ 8679 8
+ 8679 1
+ 5 27694
= 27693 27695
all 27696
spec 34 1854 2994
spec 27697 5327 27698
spec 27692 2711 27699
subst 27676 27678 27556 27689 27700
refl 27672
law 27702
subst 27675 27671 27556 27701 27703
+ 5004 3365
+ 3364 27682
= 27705 27706
spec 27697 64 27698
spec 27707 27664 27708
subst 27670 27672 27557 27704 27709
* 764 1
+ 2711 27711
+ 1854 27712
+ 5004 27548
= 27714 27682
= 27548 1
+ 64 5327
+ 2711 27717
+ 3364 1757
+ 6486 27719
= 27720 1
+ 2711 5327
+ 64 27722
+ 6486 1757
+ 3364 27724
= 27725 3365
spec 23639 5327 23640
refl 27723
law 27728
subst 27726 27722 27664 27727 27729
spec 27007 5327 27008
subst 27721 27723 27665 27730 27731
= 27548 8355
= 27547 1
* 27562 1
* 27564 5
= 27736 1
+ 59 6188
+ 69 6559
= 27739 1
+ 64 6188
+ 3364 6559
= 27742 3365
refl 27741
law 27744
subst 27743 6188 5327 14736 27745
= 27739 15352
refl 27738
law 27748
subst 27747 59 64 14939 27749
subst 27740 27741 27717 27746 27750
spec 27644 1 27645
subst 27737 27738 27717 27751 27752
= 27547 64
refl 27711
law 27755
subst 27754 764 27562 27657 27756
subst 27734 27735 27717 27753 27757
refl 27712
law 27759
subst 27733 27711 27717 27758 27760
subst 27716 27718 27665 27732 27761
refl 27713
law 27763
subst 27715 27712 27665 27762 27764
+ 1 27548
= 27549 27766
+ 6532 27712
refl 27768
law 27769
subst 27767 6532 1854 14692 27770
subst 27554 27713 27666 27765 27771
subst 27554 27666 27557 27710 27772
subst 27554 27557 27558 27663 27773
subst 27551 113 17 27553 27774
subst 27541 764 127 27546 27775
mp 27537 27538 27776
intro 27777
mp 27534 2994 27778
intro 27779
gen 27780
mp 116 2994 27781
intro 27782
dne 27783
mp 27529 2994 27784
intro 27785
gen 27786
mp 131 2994 27787
intro 27788
dne 27789
intro 27790
intro 27791
gen 27792
gen 27793
gen 27794
gen 27795
mp 158 27524 27796
intro 27797
+ 1177 1
= 27799 133
imp 27800 89
all 27801
imp 27802 89
+ 6583 1
= 27804 1177
imp 27805 89
all 27806
imp 27807 89
+ 1177 8
= 27809 133
spec 27806 8 2994
+ 6583 18
= 27812 7730
+ 20822 1
= 27812 27814
= 27812 1
+ 112 240
+ 5 27817
+ 1 27818
+ 764 113
+ 20822 7259
= 1 27821
= 27821 1
+ 27562 7730
+ 27564 7733
= 27825 1
+ 1 27817
+ 5 27827
spec 32 27817 21240
+ 240 7730
+ 5 27830
+ 457 7733
+ 17 27832
= 27833 25
= 27832 1
+ 1 1177
+ 5 6583
= 27837 8
spec 4488 112 4489
refl 27836
law 27840
subst 27838 1177 27817 27839 27841
spec 13361 1 13362
spec 9890 112 27843
subst 27835 27836 27827 27842 27844
refl 27831
law 27846
subst 27834 27830 27827 27845 27847
+ 27564 1
+ 17 1030
= 27849 27850
spec 8360 240 8361
spec 27851 7730 27852
subst 27826 27831 27828 27848 27853
subst 27826 27828 27819 27829 27854
+ 27562 113
+ 27564 7259
= 27857 27849
refl 27856
law 27859
subst 27858 113 7730 7835 27860
+ 1 7259
= 27821 27862
refl 27820
law 27864
subst 27863 764 27562 27657 27865
subst 27823 27856 27824 27861 27866
subst 27823 27824 27819 27855 27867
subst 27822 27820 27819 27868 27865
+ 27817 13
+ 127 457
+ 27871 6008
= 27872 1
+ 1 27562
+ 112 27874
+ 5 27564
+ 127 27876
= 27877 1
+ 112 27562
+ 1 27879
+ 127 27564
+ 5 27881
= 27882 8
+ 127 25
= 27884 27479
spec 21379 5 21380
spec 27885 240 27886
refl 27880
law 27888
subst 27883 27879 27818 27887 27889
spec 7744 27562 21387
subst 27878 27880 27819 27890 27891
+ 240 13
+ 112 27893
+ 457 6008
+ 127 27895
= 27896 128
= 27895 1
+ 1 764
+ 5 20822
= 27900 8
refl 27899
law 27902
subst 27901 764 27562 27657 27903
spec 9890 5 27843
subst 27898 27899 27874 27904 27905
refl 27894
law 27907
subst 27897 27893 27874 27906 27908
+ 27871 1
+ 127 1030
= 27910 27911
+ 764 1
= 27913 21376
all 27914
spec 23 112 2994
spec 27915 240 27916
spec 27912 13 27917
subst 27873 27894 27875 27909 27918
subst 27873 27875 27819 27892 27919
+ 27817 8
+ 27871 18
= 27922 27910
refl 27921
law 27924
subst 27923 8 13 21182 27925
+ 1 18
= 27812 27927
refl 27809
law 27929
subst 27928 1177 27817 27839 27930
subst 27816 27921 27870 27926 27931
subst 27816 27870 27819 27920 27932
subst 27816 27819 27820 27869 27933
subst 27815 113 17 27553 27934
subst 27813 764 127 27546 27935
mp 27810 27811 27936
intro 27937
mp 27808 2994 27938
intro 27939
gen 27940
mp 116 2994 27941
intro 27942
dne 27943
mp 27803 2994 27944
intro 27945
gen 27946
mp 131 2994 27947
intro 27948
dne 27949
intro 27950
intro 27951
gen 27952
gen 27953
gen 27954
gen 27955
mp 145 27798 27956
intro 27957
= 7742 17
spec 25148 8 2994
+ 240 18
= 27961 1
= 27961 13
= 1 19246
subst 27964 7259 112 2994 19359
subst 4771 112 7259 27965 4972
+ 1 7733
+ 19246 5
= 1 27968
= 27968 1
+ 19527 5
= 27971 1
+ 5 7692
spec 32 127 21240
+ 17 764
= 27975 25
spec 15789 1 15790
refl 7743
law 27978
subst 27976 128 7692 27977 27979
+ 19527 1
+ 17 2436
= 27981 27982
spec 8360 127 8361
spec 27983 1 27984
subst 27972 7743 27973 27980 27985
subst 27972 27973 27967 27974 27986
= 27968 13
spec 15789 5 15790
refl 13666
law 27990
subst 27988 7259 7733 27989 27991
subst 27970 7809 27967 27987 27992
subst 27969 13666 27967 27993 27991
+ 127 13
+ 240 6008
= 27996 1
+ 5 19246
= 27998 8
refl 27862
law 28000
subst 27999 7259 7733 27989 28001
spec 9891 1 9892
spec 21378 5 28003
subst 27997 27862 27967 28002 28004
= 27961 2436
refl 7742
law 28007
subst 28006 8 13 21182 28008
subst 27962 27995 27967 28005 28009
subst 27962 27967 13666 27994 28010
subst 27963 7259 112 27966 28011
subst 27962 113 17 27553 28012
mp 27959 27960 28013
intro 28014
mp 25150 2994 28015
intro 28016
gen 28017
mp 116 2994 28018
intro 28019
dne 28020
mp 20500 2994 28021
intro 28022
gen 28023
mp 116 2994 28024
intro 28025
dne 28026
intro 28027
intro 28028
gen 28029
gen 28030
gen 28031
mp 126 27958 28032
intro 28033
spec 106 0 2994
= 10998 1
subst 28036 5 1 2994 12862
mp 11084 28035 28037
intro 28038
intro 28039
gen 28040
gen 28041
mp 111 28034 28042
intro 28043
= 17099 193
spec 100 51 2994
= 1 6
subst 28047 193 428 23406 27294
subst 23394 428 193 28048 23392
mp 28045 28046 28049
intro 28050
gen 28051
mp 103 28044 28052
intro 28053
spec 95 1 2994
spec 3 1 2994
mp 3 28055 28056
intro 28057
gen 28058
mp 98 28054 28059
intro 28060
= 11075 1
spec 90 0 2994
mp 28062 28063 11090
intro 28064
gen 28065
mp 93 28061 28066
intro 28067
* 69 193
* 17 221
= 28069 28070
imp 84 28071
all 28072
* 5 11021
= 1942 28074
ind 84
* 69 0
= 28077 1
* 5 0
* 17 0
= 28080 70
= 1 28079
mul0 1
law 28083
refl 11021
law 28085
subst 28082 11021 0 28084 28086
refl 28079
law 28088
subst 28081 0 11021 28087 28089
= 1 28080
mul0 5
law 28092
subst 28091 28079 0 28093 28089
subst 8605 28079 28074 28090 28094
mul0 59
law 28096
subst 28078 0 28074 28095 28097
mp 28075 28076 28098
* 657 6
= 28100 1
+ 82 69
* 657 5
+ 28103 657
= 28104 1
+ 83 69
+ 24036 657
= 28107 1
+ 59 5
* 17 28109
+ 69 17
* 112 28111
= 28112 601
= 1 26887
mulS 5 1
law 28115
refl 221
law 28117
subst 28114 221 28109 28116 28118
refl 28110
law 28120
subst 28113 28109 221 28119 28121
= 1 28112
+ 69 1
* 112 28124
+ 24036 601
= 28125 28126
spec 7183 59 7184
spec 28127 5 28128
subst 28123 28110 28106 28129 28121
subst 28108 28110 28070 28122 28130
= 28104 23161
refl 28102
law 28133
subst 28132 82 83 2994 28134
subst 28105 28106 28070 28131 28135
mulS 69 1
law 28137
subst 28101 28102 28070 28136 28138
intro 28139
gen 28140
mp 28073 28099 28141
gen 28142
gen 28143
mp 87 28068 28144
intro 28145
* 7622 5
= 28147 1
* 1 18
* 5 7622
= 28150 1
+ 7128 64
+ 2711 3364
= 28153 1
+ 70 64
+ 148 3364
= 28156 7605
spec 66 1 2994
spec 65 5 28158
refl 28155
law 28160
subst 28157 64 59 28159 28161
= 28153 26965
spec 65 17 28158
refl 28152
law 28165
subst 28163 7128 70 28164 28166
subst 28154 28155 77 28162 28167
* 5 113
+ 2711 59
= 28169 28170
spec 73 17 7205
spec 28171 5 28172
subst 28151 28152 77 28168 28173
* 7622 1
* 1 7622
= 28175 28176
spec 66 18 2994
spec 28177 1 28178
subst 28148 28149 77 28174 28179
gen 28180
gen 28181
gen 28182
mp 81 28146 28183
intro 28184
* 17 27085
+ 69 220
= 28186 28187
imp 72 28188
all 28189
* 5 11075
+ 59 28079
= 28191 28192
ind 72
* 17 11083
= 28195 1
= 69 1
+ 59 0
+ 69 0
= 28199 28124
refl 28198
law 28201
subst 28200 0 28079 28094 28202
= 1 28199
add0 59
law 28205
subst 28204 28198 59 28206 28202
subst 28197 28198 28192 28203 28207
= 28195 70
refl 28191
law 28210
subst 28209 11075 1 11090 28211
subst 28196 59 28192 28208 28212
mp 28193 28194 28213
* 112 27100
= 28215 1
* 17 9
* 112 27098
= 28218 1
+ 68 17
* 112 18
+ 28221 112
= 28222 1
+ 71 17
+ 657 148
+ 28225 112
= 28226 1
+ 70 17
+ 69 28228
+ 148 112
+ 657 28230
= 28231 4570
mulS 17 1
law 28233
subst 26807 220 28228 28234 26809
refl 28229
law 28236
subst 28232 28228 220 28235 28237
+ 28225 1
+ 657 7605
= 28239 28240
+ 6171 5
+ 28242 1
+ 6171 8
= 28243 28244
all 28245
spec 23 69 2994
spec 28246 70 28247
spec 28241 17 28248
subst 28227 28229 28187 28238 28249
= 28222 7730
refl 28220
law 28252
subst 28251 68 71 2994 28253
subst 28223 28224 28187 28250 28254
mulS 17 8
law 28256
subst 28219 28220 28187 28255 28257
= 28215 601
refl 28186
law 28260
subst 28259 27085 9 27103 28261
subst 28216 28217 28187 28258 28262
intro 28263
gen 28264
mp 28190 28214 28265
gen 28266
gen 28267
mp 75 28185 28268
intro 28269
= 221 25780
imp 65 28271
all 28272
= 11021 48
ind 65
= 28079 1
subst 28276 0 48 8533 28084
mp 28274 28275 28277
= 26887 1
= 28111 1
+ 64 5
= 1 18919
spec 62 1 2994
spec 61 5 28283
refl 25780
law 28285
subst 28282 25780 28281 28284 28286
= 28111 42
refl 28109
law 28289
subst 28288 59 64 2994 28290
subst 28280 28281 25780 28287 28291
subst 28279 28109 25780 28292 28116
intro 28293
gen 28294
mp 28273 28278 28295
gen 28296
mp 67 28270 28297
intro 28298
* 6 193
+ 221 193
= 28300 28301
imp 61 28302
all 28303
+ 11021 0
= 25920 28305
ind 61
= 25924 1
+ 28079 0
= 1 28309
add0 11021
law 28311
refl 28305
law 28313
subst 28310 28305 11021 28312 28314
subst 8605 11021 28305 28315 28087
subst 28308 0 28305 28316 25928
mp 28306 28307 28317
* 168 6
= 28319 1
+ 377 168
= 28321 1
+ 60 6
+ 69 5
+ 28324 168
= 28325 1
+ 60 5
s 28327
+ 28324 17
s 28329
= 28330 1
+ 28109 1
s 28332
+ 28111 5
s 28334
= 28335 1
+ 28109 193
+ 28111 6
= 28338 27318
refl 28337
law 28340
subst 28339 28109 221 28119 28341
= 1 28338
addS 28109 1
law 28344
subst 28343 28337 28333 28345 28341
subst 28336 28337 28301 28342 28346
= 28330 193
+ 28324 1
+ 28124 5
= 28349 28350
+ 747 1
+ 4570 5
= 28352 28353
all 28354
spec 29 59 2994
spec 28355 1 28356
spec 28351 5 28357
refl 28328
law 28359
subst 28348 28327 28332 28358 28360
subst 28331 28333 28301 28347 28361
addS 60 5
law 28363
subst 28326 28328 28301 28362 28364
= 28321 27322
subst 28366 58 60 2994 26044
subst 28322 28323 28301 28365 28367
mulS 6 1
law 28369
subst 28320 26042 28301 28368 28370
intro 28371
gen 28372
mp 28304 28318 28373
gen 28374
mp 63 28299 28375
intro 28376
* 51 193
= 28378 193
imp 56 28379
all 28380
* 51 0
= 28382 0
ind 56
mul0 51
law 28385
mp 28383 28384 28386
* 51 6
= 28388 1
+ 55 51
+ 358 51
= 28391 1
+ 55 0
s 28393
+ 358 0
s 28395
= 28396 1
s 55
= 359 193
refl 28398
law 28400
subst 28399 55 1 2994 28401
= 28396 193
add0 55
law 28404
refl 28394
law 28406
subst 28403 28393 55 28405 28407
subst 28397 28398 193 28402 28408
addS 55 0
law 28410
subst 28392 28394 193 28409 28411
mulS 51 1
law 28413
subst 28389 28390 193 28412 28414
intro 28415
gen 28416
mp 28381 28387 28417
mp 57 28377 28418
intro 28419
= 7194 1
+ 11021 1
+ 28079 5
= 28423 1
= 28423 13
refl 28422
law 28426
subst 28425 11021 0 28084 28427
subst 28424 2 1 28056 28428
mulS 1 0
law 28430
subst 28421 28422 1 28429 28431
gen 28432
mp 54 28420 28433
intro 28434
* 0 193
= 28436 0
imp 49 28437
all 28438
* 0 0
= 28440 0
ind 49
mul0 0
law 28443
mp 28441 28442 28444
* 0 6
= 28446 1
+ 48 0
+ 8492 0
= 28449 1
add0 48
law 28451
subst 28450 48 0 2994 28452
mulS 0 1
law 28454
subst 28447 28448 0 28453 28455
intro 28456
gen 28457
mp 28439 28445 28458
mp 50 28435 28459
intro 28460
= 113 25
imp 28462 5438
= 128 8
imp 28464 26820
all 28465
spec 40 17 2994
spec 28466 5 28467
spec 28463 1 28468
= 135 1
= 27375 1
subst 28471 13 8 6023 2994
subst 28470 42 8 28472 27411
mp 36 28469 28473
intro 28474
gen 28475
gen 28476
gen 28477
mp 47 28461 28478
intro 28479
+ 17 193
= 28481 27085
imp 28482 37
imp 38 28483
all 28484
= 11083 11075
imp 28486 104
ind 38
subst 28036 11075 1 11090 2994
subst 2992 11083 1 28489 27334
intro 28490
mp 28487 28488 28491
= 27370 9
inj 25 8
law 28494
+ 112 6
= 28496 1
subst 28497 27085 9 27103 2994
= 1 28496
addS 17 1
law 28500
refl 28481
law 28502
subst 28499 28481 27370 28501 28503
subst 27373 28481 9 28498 28504
mp 28493 28495 28505
mp 36 2994 28506
intro 28507
intro 28508
gen 28509
mp 28485 28492 28510
gen 28511
gen 28512
mp 41 28480 28513
intro 28514
+ 112 18
= 28516 1
+ 7622 5
= 28518 1
+ 6008 1
+ 8348 1
= 28521 21633
spec 8360 17 8361
spec 28522 1 28523
= 28518 13
refl 19
law 28526
subst 28525 18 6008 8419 28527
subst 28519 28520 31 28524 28528
= 1 28518
+ 7622 1
= 28531 21632
spec 13668 5 13669
spec 28532 1 28533
subst 28530 19 20 28534 28527
subst 28517 19 31 28529 28535
gen 28536
gen 28537
gen 28538
mp 35 28515 28539
intro 28540
+ 17 13
+ 135 17
= 1 28543
spec 13668 1 13669
spec 8359 5 28545
refl 26
law 28547
subst 28544 26 28542 28546 28548
= 28516 113
refl 20
law 28551
subst 28550 8 13 21182 28552
subst 28517 28542 26 28549 28553
subst 28519 20 26 28554 28534
gen 28555
gen 28556
gen 28557
mp 30 28541 28558
intro 28559
+ 18 193
+ 17 27085
= 28561 28562
imp 21 28563
all 28564
+ 8 0
+ 5 11075
= 28566 28567
ind 21
+ 18 0
= 28570 1
= 18 25
= 1 11083
refl 11075
law 28574
subst 28573 11075 1 11090 28575
subst 28572 1 11075 28576 12503
add0 8
law 28578
subst 28571 8 28567 28577 28579
mp 28568 28569 28580
+ 7622 6
= 28582 1
s 19
s 28518
= 28585 1
s 20
s 28516
= 28588 1
+ 17 9
+ 112 27098
= 28591 113
refl 28590
law 28593
subst 28592 9 27085 27106 28594
= 1 28591
addS 17 8
law 28597
subst 28596 28590 28587 28598 28594
subst 28589 28590 28562 28595 28599
= 28585 193
refl 28584
law 28602
subst 28601 19 20 2994 28603
subst 28586 28587 28562 28600 28604
addS 18 1
law 28606
subst 28583 28584 28562 28605 28607
intro 28608
gen 28609
mp 28565 28581 28610
gen 28611
gen 28612
mp 24 28560 28613
intro 28614
= 27085 23342
imp 14 28616
all 28617
= 11075 2
ind 14
= 1 17464
refl 2
law 28622
subst 28621 2 1 28056 28623
subst 11084 1 2 28624 11090
mp 28619 28620 28625
s 13
= 1 23345
spec 11 1 2994
spec 10 5 28629
subst 28628 23342 28627 28630 23408
= 27098 193
refl 9
law 28633
subst 28632 8 13 2994 28634
subst 27099 28627 23342 28631 28635
subst 27330 9 23342 28636 27103
intro 28637
gen 28638
mp 28618 28626 28639
gen 28640
mp 16 28615 28641
intro 28642
+ 6 193
s 27085
= 28644 28645
imp 10 28646
all 28647
+ 193 0
= 28649 23395
ind 10
+ 6 0
= 28652 1
subst 27272 1 11075 28576 27294
add0 193
law 28655
subst 28653 193 23395 28654 28656
mp 28650 28651 28657
+ 168 6
= 28659 1
s 7
s 23348
= 28662 1
s 9
s 27098
= 28665 193
refl 28664
law 28667
subst 28666 9 27085 27106 28668
= 28662 193
refl 28661
law 28671
subst 28670 7 9 2994 28672
subst 28663 28664 28645 28669 28673
addS 6 1
law 28675
subst 28660 28661 28645 28674 28676
intro 28677
gen 28678
mp 28648 28658 28679
gen 28680
mp 12 28643 28681
intro 28682
+ 0 193
= 28684 193
imp 3 28685
all 28686
+ 0 0
= 28688 0
ind 3
mp 28689 28690 12566
+ 0 6
= 28692 1
s 2
s 17464
= 28695 193
refl 28694
law 28697
subst 28696 2 1 2994 28698
addS 0 1
law 28700
subst 28693 28694 193 28699 28701
intro 28702
gen 28703
mp 28687 28691 28704
mp 4 28683 28705"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 3
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 5 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 3 result14
    (link Peanis.Theory.pa target part14.rest 3 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) :=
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
