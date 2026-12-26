import Replay
import LegacyBlockSupport

namespace ChooseFallingLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n4
v n0
+ 0 1
v n5
z
s 4
+ 3 5
= 2 6
bot
imp 7 8
all 9
imp 10 8
v n3
v n2
+ 12 13
+ 0 5
= 14 15
imp 11 16
+ 6 1
= 18 0
imp 19 8
all 20
imp 21 8
= 13 4
imp 22 23
imp 24 8
imp 17 25
imp 26 8
s 5
+ 28 1
v n1
* 5 30
s 31
= 29 32
imp 33 8
all 34
imp 35 8
* 1 32
+ 37 5
= 13 38
imp 39 8
all 40
imp 41 8
imp 42 8
imp 36 43
imp 44 8
s 13
+ 46 1
v n8
= 47 48
imp 49 8
all 50
imp 51 8
s 30
+ 53 1
* 46 12
s 55
= 54 56
imp 57 8
all 58
imp 59 8
* 1 56
+ 61 30
= 0 62
imp 63 8
all 64
imp 65 8
imp 66 8
imp 60 67
imp 68 8
v n7
* 30 70
s 71
+ 72 1
s 46
* 74 12
s 75
= 73 76
imp 77 8
all 78
imp 79 8
* 1 76
+ 81 71
= 0 82
imp 83 8
all 84
imp 85 8
imp 86 8
imp 80 87
imp 88 8
imp 69 89
imp 52 90
all 91
all 92
s 0
+ 94 1
v n6
s 96
* 97 30
s 98
= 95 99
imp 100 8
all 101
imp 102 8
* 1 99
+ 104 0
= 13 105
imp 106 8
all 107
imp 108 8
imp 109 8
imp 103 110
imp 111 8
imp 112 8
imp 93 113
imp 114 8
imp 115 8
imp 45 116
imp 117 8
imp 118 8
all 119
imp 120 8
imp 121 8
all 122
imp 123 8
v n10
= 47 125
imp 126 8
all 127
imp 128 8
* 46 30
s 130
+ 131 1
= 132 76
imp 133 8
all 134
imp 135 8
+ 81 130
= 0 137
imp 138 8
all 139
imp 140 8
imp 141 8
imp 136 142
imp 143 8
imp 69 144
imp 129 145
all 146
all 147
s 48
* 149 30
s 150
= 95 151
imp 152 8
all 153
imp 154 8
* 1 151
+ 156 0
= 13 157
imp 158 8
all 159
imp 160 8
imp 161 8
imp 155 162
imp 163 8
imp 164 8
imp 148 165
imp 166 8
imp 167 8
imp 45 168
imp 169 8
imp 170 8
all 171
imp 172 8
imp 173 8
all 174
imp 175 8
s 70
+ 177 1
= 178 96
imp 179 8
all 180
imp 181 8
= 1 4
imp 182 183
+ 96 1
= 185 70
imp 186 8
all 187
imp 188 8
v n9
+ 190 12
= 191 125
v n15
= 47 193
imp 194 8
all 195
imp 196 8
imp 197 145
all 198
all 199
s 3
+ 201 1
v n13
s 203
* 204 30
s 205
= 202 206
imp 207 8
all 208
imp 209 8
* 1 206
+ 211 3
= 13 212
imp 213 8
all 214
imp 215 8
imp 216 8
imp 210 217
imp 218 8
imp 219 8
imp 200 220
imp 221 8
imp 222 8
imp 45 223
imp 224 8
imp 225 8
all 226
imp 227 8
imp 228 8
all 229
imp 230 8
v n14
= 47 232
imp 233 8
all 234
imp 235 8
imp 236 145
all 237
all 238
v n12
s 240
* 241 30
s 242
= 95 243
imp 244 8
all 245
imp 246 8
* 1 243
+ 248 0
= 13 249
imp 250 8
all 251
imp 252 8
imp 253 8
imp 247 254
imp 255 8
imp 256 8
imp 239 257
imp 258 8
imp 259 8
imp 45 260
imp 261 8
imp 262 8
all 263
imp 264 8
imp 265 8
all 266
imp 267 8
imp 52 145
all 269
all 270
s 12
+ 272 1
= 273 99
imp 274 8
all 275
imp 276 8
+ 104 12
= 13 278
imp 279 8
all 280
imp 281 8
imp 282 8
imp 277 283
imp 284 8
imp 285 8
imp 271 286
imp 287 8
imp 288 8
imp 45 289
imp 290 8
imp 291 8
all 292
imp 293 8
imp 294 8
all 295
imp 296 8
* 30 1
* 298 0
= 299 13
imp 300 8
imp 297 301
imp 302 8
imp 303 8
imp 268 304
imp 305 8
imp 306 8
imp 231 307
imp 308 8
imp 309 8
imp 192 310
imp 311 8
imp 312 8
all 313
imp 314 8
imp 315 8
all 316
imp 317 8
imp 318 8
all 319
imp 320 8
imp 321 8
all 322
imp 323 8
imp 189 324
imp 325 8
imp 184 326
imp 327 8
= 13 298
imp 329 8
imp 328 330
imp 331 8
imp 332 8
imp 176 333
imp 334 8
imp 335 8
all 336
imp 337 8
imp 338 8
all 339
imp 340 8
+ 13 1
= 342 30
imp 343 8
all 344
imp 345 8
imp 341 346
imp 124 347
imp 27 348
all 349
all 350
all 351
all 352
all 353"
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
= 7 17
imp 238 89
all 239
imp 240 89
imp 200 241
all 242
all 243
= 231 6
imp 245 89
all 246
imp 247 89
all 248
s 112
= 7 250
imp 251 89
all 252
imp 253 89
* 250 1
+ 255 5
= 256 17
imp 257 89
all 258
imp 259 89
imp 260 89
imp 254 261
imp 262 89
imp 263 89
all 264
imp 265 89
all 266
all 267
* 168 112
s 269
= 7 270
imp 271 89
all 272
imp 273 89
* 270 1
+ 275 5
= 276 127
imp 277 89
all 278
imp 279 89
imp 280 89
imp 274 281
imp 282 89
* 1 270
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 274 290
imp 291 89
imp 283 292
all 293
all 294
all 295
all 296
imp 292 89
all 298
imp 299 89
all 300
all 301
all 302
s 127
+ 304 1
v n5
s 306
= 305 307
imp 308 89
all 309
imp 310 89
* 304 5
+ 312 112
= 313 306
* 304 1
+ 315 17
= 316 306
imp 317 204
imp 314 318
imp 311 319
all 320
all 321
all 322
all 323
all 324
all 325
= 169 250
imp 327 89
all 328
imp 329 89
+ 255 17
= 331 127
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
= 256 127
imp 339 89
all 340
imp 341 89
imp 342 89
imp 254 343
imp 344 89
imp 345 104
imp 338 346
all 347
all 348
all 349
all 350
imp 292 283
all 352
all 353
all 354
all 355
* 250 127
s 357
= 169 358
imp 359 89
all 360
imp 361 89
* 1 358
+ 363 17
= 306 364
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
= 7 358
imp 372 89
all 373
imp 374 89
+ 363 5
= 306 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 375 381
imp 382 89
imp 383 104
imp 371 384
all 385
all 386
all 387
all 388
all 389
s 51
+ 391 1
* 51 5
s 393
= 392 394
imp 395 89
all 396
imp 397 89
* 1 394
+ 399 51
= 17 400
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
v n6
s 408
= 169 409
imp 410 89
all 411
imp 412 89
v n7
* 5 414
s 415
+ 416 1
s 168
* 418 112
s 419
= 417 420
imp 421 89
all 422
imp 423 89
* 1 420
+ 425 415
= 127 426
imp 427 89
all 428
imp 429 89
imp 430 89
imp 424 431
imp 432 89
imp 292 433
imp 413 434
all 435
all 436
+ 250 1
s 304
* 439 5
s 440
= 438 441
imp 442 89
all 443
imp 444 89
* 1 441
+ 446 112
= 17 447
imp 448 89
all 449
imp 450 89
imp 451 89
imp 445 452
imp 453 89
imp 454 89
imp 437 455
imp 456 89
imp 457 89
imp 407 458
imp 459 89
imp 460 89
all 461
imp 462 89
imp 463 89
all 464
imp 465 89
= 169 414
imp 467 89
all 468
imp 469 89
v n8
* 5 471
s 472
+ 473 1
= 474 420
imp 475 89
all 476
imp 477 89
+ 425 472
= 127 479
imp 480 89
all 481
imp 482 89
imp 483 89
imp 478 484
imp 485 89
imp 292 486
imp 470 487
all 488
all 489
* 307 5
s 491
= 438 492
imp 493 89
all 494
imp 495 89
* 1 492
+ 497 112
= 17 498
imp 499 89
all 500
imp 501 89
imp 502 89
imp 496 503
imp 504 89
imp 505 89
imp 490 506
imp 507 89
imp 508 89
imp 407 509
imp 510 89
imp 511 89
all 512
imp 513 89
imp 514 89
all 515
imp 516 89
* 1 112
= 5 518
imp 519 89
imp 517 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 466 525
all 526
all 527
all 528
* 5 0
s 530
+ 531 1
= 532 420
imp 533 89
all 534
imp 535 89
+ 425 530
= 127 537
imp 538 89
all 539
imp 540 89
imp 541 89
imp 536 542
imp 543 89
imp 292 544
imp 413 545
all 546
all 547
imp 548 455
imp 549 89
imp 550 89
imp 407 551
imp 552 89
imp 553 89
all 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 559 191
all 560
all 561
= 169 0
imp 563 89
all 564
imp 565 89
* 5 408
s 567
+ 568 1
= 569 420
imp 570 89
all 571
imp 572 89
+ 425 567
= 127 574
imp 575 89
all 576
imp 577 89
imp 578 89
imp 573 579
imp 580 89
imp 292 581
imp 566 582
all 583
all 584
= 438 394
imp 586 89
all 587
imp 588 89
+ 399 112
= 17 590
imp 591 89
all 592
imp 593 89
imp 594 89
imp 589 595
imp 596 89
imp 597 89
imp 585 598
imp 599 89
imp 600 89
imp 407 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 606 89
all 607
imp 608 89
= 1 51
imp 609 610
all 611
all 612
= 25 112
imp 614 89
all 615
imp 616 89
imp 617 201
imp 117 191
imp 619 89
imp 618 620
imp 621 89
imp 622 89
all 623
imp 624 89
all 625
all 626
* 168 5
s 628
+ 629 1
= 630 420
imp 631 89
all 632
imp 633 89
+ 425 628
= 127 635
imp 636 89
all 637
imp 638 89
imp 639 89
imp 634 640
imp 641 89
imp 292 642
imp 566 643
all 644
all 645
imp 646 598
imp 647 89
imp 648 89
imp 407 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
imp 657 610
all 658
imp 413 643
all 660
all 661
imp 662 455
imp 663 89
imp 664 89
imp 407 665
imp 666 89
imp 667 89
all 668
imp 669 89
imp 670 89
all 671
imp 672 89
imp 470 643
all 674
all 675
imp 676 506
imp 677 89
imp 678 89
imp 407 679
imp 680 89
imp 681 89
all 682
imp 683 89
imp 684 89
all 685
imp 686 89
* 168 1
= 5 688
imp 689 89
imp 687 690
imp 691 89
imp 692 89
all 693
imp 694 89
imp 673 695
all 696
all 697
= 305 492
imp 699 89
all 700
imp 701 89
+ 497 127
= 17 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
imp 710 89
imp 676 711
imp 712 89
imp 713 89
imp 407 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 687 104
imp 722 723
all 724
all 725
all 726
imp 186 89
imp 728 204
all 729
all 730
imp 407 89
imp 646 732
imp 733 89
imp 734 89
imp 407 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 740 89
all 741
imp 742 89
= 231 17
imp 744 89
all 745
imp 746 89
= 231 69
imp 748 89
all 749
imp 750 89
imp 235 751
imp 747 752
all 753
all 754
* 112 1
= 756 17
imp 757 89
all 758
imp 759 89
= 756 69
imp 761 89
all 762
imp 763 89
imp 760 764
all 765
all 766
all 767
imp 173 108
all 769
all 770
= 25 69
imp 772 89
all 773
imp 774 89
imp 235 775
all 776
all 777
= 8 112
imp 779 89
all 780
imp 781 89
= 59 17
imp 783 89
all 784
imp 785 89
imp 782 786
imp 235 787
all 788
imp 121 89
imp 789 790
imp 791 89
imp 792 89
imp 235 793
imp 794 89
imp 795 89
all 796
imp 797 89
all 798
all 799
* 5 5
* 5 801
s 802
= 58 803
imp 804 89
all 805
imp 806 89
imp 235 807
all 808
* 112 17
* 810 59
* 148 70
= 811 812
all 813
all 814
all 815
all 816
= 231 127
imp 818 89
all 819
imp 820 89
= 8 127
imp 822 89
all 823
imp 824 89
= 59 306
imp 826 89
all 827
imp 828 89
imp 825 829
imp 235 830
all 831
* 168 306
s 833
* 834 5
* 250 306
s 836
* 837 1
s 838
= 835 839
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
imp 241 846
imp 617 847
imp 832 848
imp 821 849
all 850
all 851
all 852
all 853
s 70
* 5 855
+ 856 1
* 17 857
s 858
s 69
* 860 855
= 859 861
all 862
all 863
all 864
= 59 112
imp 866 89
all 867
imp 868 89
imp 204 869
imp 235 870
all 871
= 7 112
imp 873 89
all 874
imp 875 89
* 6 127
s 877
* 878 1
* 358 17
s 880
= 879 881
imp 882 89
all 883
imp 884 89
imp 876 885
all 886
imp 887 89
all 888
imp 889 89
imp 872 890
imp 747 891
all 892
all 893
s 255
+ 810 5
* 895 896
+ 17 897
* 1 896
+ 899 17
* 900 250
+ 901 5
= 898 902
all 903
all 904
all 905
all 906
* 358 1
= 908 5
imp 909 89
all 910
imp 911 89
+ 306 5
= 913 364
imp 914 89
all 915
imp 916 89
imp 917 89
imp 362 918
imp 919 89
imp 912 920
imp 371 921
all 922
all 923
all 924
all 925
all 926
= 231 112
imp 928 89
all 929
imp 930 89
= 59 127
imp 932 89
all 933
imp 934 89
imp 782 935
imp 235 936
all 937
= 5 364
imp 939 89
all 940
imp 941 89
imp 942 89
imp 362 943
imp 944 89
= 169 306
imp 946 89
all 947
imp 948 89
* 168 408
s 950
= 7 951
imp 952 89
all 953
imp 954 89
* 1 951
+ 956 5
= 414 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 955 962
imp 963 89
= 112 957
imp 965 89
all 966
imp 967 89
imp 968 89
imp 955 969
imp 970 89
imp 964 971
imp 949 972
all 973
all 974
imp 975 89
imp 945 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 782 981
imp 938 982
imp 931 983
all 984
all 985
all 986
all 987
imp 292 825
all 989
all 990
all 991
all 992
= 128 5
imp 994 89
all 995
imp 996 89
* 168 127
s 998
= 7 999
imp 1000 89
all 1001
imp 1002 89
* 1 999
+ 1004 5
= 112 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1003 1010
imp 1011 89
imp 964 1012
imp 949 1013
all 1014
all 1015
imp 1016 89
all 1017
imp 1018 89
imp 997 1019
imp 789 1020
imp 235 1021
all 1022
all 1023
all 1024
all 1025
s 312
= 438 1027
imp 1028 89
all 1029
imp 1030 89
* 1 1027
+ 1032 112
= 17 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1031 1038
imp 1039 89
= 169 408
imp 1041 89
all 1042
imp 1043 89
* 168 414
s 1045
= 7 1046
imp 1047 89
all 1048
imp 1049 89
* 1 1046
+ 1051 5
= 471 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1050 1057
imp 1058 89
imp 1059 292
imp 1044 1060
all 1061
all 1062
imp 1063 89
imp 1040 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
all 1072
all 1073
all 1074
all 1075
* 168 471
s 1077
= 7 1078
imp 1079 89
all 1080
imp 1081 89
v n9
* 1 1078
+ 1084 5
= 1083 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1082 1090
imp 1091 89
imp 1092 964
imp 949 1093
all 1094
all 1095
= 169 112
imp 1097 89
all 1098
imp 1099 89
= 306 1005
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1003 1105
imp 1106 89
imp 1107 964
imp 1100 1108
imp 1096 1109
all 1110
all 1111
all 1112
all 1113
all 1114
all 1115
all 1116
imp 1044 643
all 1118
all 1119
imp 1040 89
imp 1120 1121
imp 1122 89
imp 1123 89
imp 407 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
* 304 112
s 1133
+ 1134 1
= 1135 441
imp 1136 89
all 1137
imp 1138 89
+ 446 1133
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1139 1145
imp 1146 89
imp 1147 89
imp 662 1148
imp 1149 89
imp 1150 89
imp 407 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1132 1159
all 1160
all 1161
imp 1132 89
all 1163
imp 1164 89
all 1165
imp 1132 235
all 1167
all 1168
s 414
+ 1170 1
= 1171 408
imp 1172 89
all 1173
imp 1174 89
= 127 0
imp 1175 1176
+ 408 1
= 1178 414
imp 1179 89
all 1180
imp 1181 89
+ 1083 112
v n10
= 1183 1184
v n15
= 169 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 643
all 1191
all 1192
+ 307 1
v n13
s 1195
* 1196 5
s 1197
= 1194 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 306
= 17 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
imp 1211 89
imp 1193 1212
imp 1213 89
imp 1214 89
imp 407 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
v n14
= 169 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 643
all 1229
all 1230
v n12
s 1232
* 1233 5
s 1234
= 305 1235
imp 1236 89
all 1237
imp 1238 89
* 1 1235
+ 1240 127
= 17 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1239 1246
imp 1247 89
imp 1248 89
imp 1231 1249
imp 1250 89
imp 1251 89
imp 407 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
= 169 471
imp 1261 89
all 1262
imp 1263 89
imp 1264 643
all 1265
all 1266
* 409 5
s 1268
= 438 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 112
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 89
imp 1267 1283
imp 1284 89
imp 1285 89
imp 407 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
* 59 471
= 1295 17
imp 1296 89
imp 1294 1297
imp 1298 89
imp 1299 89
imp 1260 1300
imp 1301 89
imp 1302 89
imp 1223 1303
imp 1304 89
imp 1305 89
imp 1185 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1182 1320
imp 1321 89
imp 1177 1322
imp 1323 89
+ 306 112
= 1325 408
v n11
= 169 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 643
all 1332
all 1333
s 1083
* 1335 5
s 1336
= 1194 1337
imp 1338 89
all 1339
imp 1340 89
* 1 1337
+ 1342 306
= 17 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1341 1348
imp 1349 89
imp 1350 89
imp 1334 1351
imp 1352 89
imp 1353 89
imp 407 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
= 169 1184
imp 1363 89
all 1364
imp 1365 89
imp 1366 643
all 1367
all 1368
s 471
* 1370 5
s 1371
= 305 1372
imp 1373 89
all 1374
imp 1375 89
* 1 1372
+ 1377 127
= 17 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1376 1383
imp 1384 89
imp 1385 89
imp 1369 1386
imp 1387 89
imp 1388 89
imp 407 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
* 59 127
= 1398 17
imp 1294 1399
imp 1397 1400
imp 1362 1401
imp 1326 1402
imp 1324 1403
all 1404
all 1405
all 1406
all 1407
all 1408
all 1409
all 1410
= 438 17
imp 1412 89
all 1413
imp 1414 89
imp 1415 191
imp 1399 89
imp 1294 1417
imp 1418 89
imp 1419 89
imp 1397 1420
imp 1421 89
imp 1422 89
imp 1362 1423
imp 1424 89
imp 1425 89
imp 1326 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 617 1440
imp 1441 89
imp 1416 1442
imp 1443 89
imp 1444 191
imp 1415 1445
all 1446
all 1447
all 1448
= 305 112
imp 1450 89
all 1451
imp 1452 89
= 5 0
imp 1453 1454
= 113 127
imp 1456 89
all 1457
imp 1458 89
+ 408 112
= 1460 414
= 169 1232
imp 1462 89
all 1463
imp 1464 89
imp 1465 643
all 1466
all 1467
s 1184
* 1469 5
s 1470
= 1194 1471
imp 1472 89
all 1473
imp 1474 89
* 1 1471
+ 1476 306
= 17 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1475 1482
imp 1483 89
imp 1484 89
imp 1468 1485
imp 1486 89
imp 1487 89
imp 407 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
= 305 1337
imp 1497 89
all 1498
imp 1499 89
+ 1342 127
= 17 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1500 1506
imp 1507 89
imp 1508 89
imp 1334 1509
imp 1510 89
imp 1511 89
imp 407 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
* 59 306
= 1521 17
imp 1522 89
imp 1294 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 1528 89
imp 1496 1529
imp 1530 89
imp 1531 89
imp 1461 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1459 1546
imp 1547 89
imp 1455 1548
imp 1549 89
imp 1453 191
imp 1520 1420
imp 1552 89
imp 1553 89
imp 1496 1554
imp 1555 89
imp 1556 89
imp 1461 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1459 1571
imp 1572 89
imp 1551 1573
imp 1574 89
imp 1575 104
imp 1550 1576
all 1577
all 1578
all 1579
all 1580
imp 1175 191
imp 1260 1420
imp 1583 89
imp 1584 89
imp 1223 1585
imp 1586 89
imp 1587 89
imp 1185 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1182 1602
imp 1603 89
imp 1582 1604
imp 1605 89
= 127 59
imp 1607 89
imp 1606 1608
imp 1609 89
imp 1610 89
imp 1397 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
= 305 1269
imp 1620 89
all 1621
imp 1622 89
+ 1274 127
= 17 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1623 1629
imp 1630 89
imp 1631 89
imp 1267 1632
imp 1633 89
imp 1634 89
imp 407 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
= 1194 127
imp 1644 89
all 1645
imp 1646 89
imp 1647 191
= 128 306
imp 1649 89
all 1650
imp 1651 89
+ 414 112
= 1653 471
= 169 1195
imp 1655 89
all 1656
imp 1657 89
imp 1658 643
all 1659
all 1660
s 1327
* 1662 5
s 1663
= 1194 1664
imp 1665 89
all 1666
imp 1667 89
* 1 1664
+ 1669 306
= 17 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1668 1675
imp 1676 89
imp 1677 89
imp 1661 1678
imp 1679 89
imp 1680 89
imp 407 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
= 305 1471
imp 1690 89
all 1691
imp 1692 89
+ 1476 127
= 17 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1693 1699
imp 1700 89
imp 1701 89
imp 1468 1702
imp 1703 89
imp 1704 89
imp 407 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 1420
imp 1714 89
imp 1715 89
imp 1689 1716
imp 1717 89
imp 1718 89
imp 1654 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1652 1733
imp 1734 89
imp 1648 1735
imp 1736 89
= 17 59
imp 1737 1738
imp 1643 1739
imp 1619 1740
all 1741
all 1742
all 1743
all 1744
all 1745
imp 1399 1324
imp 1294 1747
imp 1397 1748
imp 1362 1749
imp 1326 1750
all 1751
all 1752
all 1753
all 1754
all 1755
all 1756
all 1757
= 7 0
imp 1759 89
all 1760
imp 1761 89
= 51 0
imp 1762 1763
+ 0 112
= 1765 127
= 169 1083
imp 1767 89
all 1768
imp 1769 89
imp 1770 643
all 1771
all 1772
* 1170 5
s 1774
= 1194 1775
imp 1776 89
all 1777
imp 1778 89
* 1 1775
+ 1780 306
= 17 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1779 1786
imp 1787 89
imp 1788 89
imp 1773 1789
imp 1790 89
imp 1791 89
imp 407 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
= 305 394
imp 1801 89
all 1802
imp 1803 89
+ 399 127
= 17 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1804 1810
imp 1811 89
imp 1812 89
imp 646 1813
imp 1814 89
imp 1815 89
imp 407 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
* 59 51
= 1825 17
imp 1826 89
imp 1294 1827
imp 1828 89
imp 1829 89
imp 1824 1830
imp 1831 89
imp 1832 89
imp 1800 1833
imp 1834 89
imp 1835 89
imp 1766 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 97 1850
imp 1851 89
imp 1764 1852
imp 1853 89
all 1854
= 305 0
imp 1856 89
all 1857
imp 1858 89
imp 1859 191
= 2 127
imp 1861 89
all 1862
imp 1863 89
= 1765 414
imp 1824 1420
imp 1866 89
imp 1867 89
imp 1496 1868
imp 1869 89
imp 1870 89
imp 1865 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1864 1885
imp 1886 89
imp 1860 1887
imp 1888 89
imp 1738 89
imp 1889 1890
imp 1891 89
imp 1892 89
imp 1824 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 610
all 1902
all 1903
= 0 0
imp 186 1905
+ 127 112
= 1907 306
= 1194 1372
imp 1909 89
all 1910
imp 1911 89
+ 1377 306
= 17 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1912 1918
imp 1919 89
imp 1920 89
imp 1369 1921
imp 1922 89
imp 1923 89
imp 407 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
= 305 1775
imp 1933 89
all 1934
imp 1935 89
+ 1780 127
= 17 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1936 1942
imp 1943 89
imp 1944 89
imp 1773 1945
imp 1946 89
imp 1947 89
imp 407 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
* 59 0
= 1957 17
imp 1958 89
imp 1294 1959
imp 1960 89
imp 1961 89
imp 1956 1962
imp 1963 89
imp 1964 89
imp 1932 1965
imp 1966 89
imp 1967 89
imp 1908 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 204 1982
imp 1983 89
imp 1906 1984
imp 1985 89
imp 186 1986
all 1987
all 1988
+ 250 17
= 1990 127
imp 1647 1454
imp 1713 1526
imp 1993 89
imp 1994 89
imp 1689 1995
imp 1996 89
imp 1997 89
imp 1654 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 1652 2012
imp 2013 89
imp 1992 2014
imp 2015 89
= 1194 304
imp 2017 89
all 2018
imp 2019 89
imp 2020 191
= 305 306
imp 2022 89
all 2023
imp 2024 89
+ 1170 112
= 2026 471
= 169 1233
imp 2028 89
all 2029
imp 2030 89
imp 2031 643
all 2032
all 2033
s 1469
* 2035 5
s 2036
= 305 2037
imp 2038 89
all 2039
imp 2040 89
* 1 2037
+ 2042 127
= 17 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2041 2048
imp 2049 89
imp 2050 89
imp 2034 2051
imp 2052 89
imp 2053 89
imp 407 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 1420
imp 2063 89
imp 2064 89
imp 1689 2065
imp 2066 89
imp 2067 89
imp 2027 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2025 2082
imp 2083 89
imp 2021 2084
imp 2085 89
s 307
+ 2087 1
= 2088 304
imp 2089 89
all 2090
imp 2091 89
imp 2092 216
= 2026 1370
= 169 1196
imp 2095 89
all 2096
imp 2097 89
imp 2098 643
all 2099
all 2100
s 1662
* 2102 5
s 2103
= 1194 2104
imp 2105 89
all 2106
imp 2107 89
* 1 2104
+ 2109 306
= 17 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2108 2115
imp 2116 89
imp 2117 89
imp 2101 2118
imp 2119 89
imp 2120 89
imp 407 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
+ 306 127
* 59 2130
= 2131 17
imp 2132 89
imp 1294 2133
imp 2134 89
imp 2135 89
imp 2062 2136
imp 2137 89
imp 2138 89
imp 2129 2139
imp 2140 89
imp 2141 89
imp 2094 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 311 2156
imp 2157 89
imp 2093 2158
imp 2159 89
imp 2086 2160
imp 2016 2161
imp 1991 2162
all 2163
all 2164
all 2165
all 2166
all 2167
imp 180 1763
= 1907 127
imp 1956 1830
imp 2171 89
imp 2172 89
imp 1800 2173
imp 2174 89
imp 2175 89
imp 2170 2176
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
imp 2187 89
all 2188
imp 2189 89
imp 92 2190
imp 2191 89
imp 2169 2192
imp 2193 89
all 2194
= 305 250
imp 2196 89
all 2197
imp 2198 89
imp 2199 191
= 438 127
imp 2201 89
all 2202
imp 2203 89
+ 409 112
= 2205 414
= 169 1662
imp 2207 89
all 2208
imp 2209 89
imp 2210 643
all 2211
all 2212
s 1335
* 2214 5
s 2215
= 305 2216
imp 2217 89
all 2218
imp 2219 89
* 1 2216
+ 2221 127
= 17 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2220 2227
imp 2228 89
imp 2229 89
imp 2213 2230
imp 2231 89
imp 2232 89
imp 407 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 1420
imp 2242 89
imp 2243 89
imp 1496 2244
imp 2245 89
imp 2246 89
imp 2206 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2204 2261
imp 2262 89
imp 2200 2263
imp 2264 89
+ 439 1
= 2266 250
imp 2267 89
all 2268
imp 2269 89
imp 2270 216
= 438 304
imp 2272 89
all 2273
imp 2274 89
= 2205 1170
= 1194 2037
imp 2277 89
all 2278
imp 2279 89
+ 2042 306
= 17 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2280 2286
imp 2287 89
imp 2288 89
imp 2034 2289
imp 2290 89
imp 2291 89
imp 407 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2241 2136
imp 2301 89
imp 2302 89
imp 2300 2303
imp 2304 89
imp 2305 89
imp 2276 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2275 2320
imp 2321 89
imp 2271 2322
imp 2323 89
imp 2265 2324
imp 1550 2325
all 2326
all 2327
all 2328
all 2329
imp 1444 89
all 2331
imp 2332 89
all 2333
all 2334
= 231 1907
imp 2336 89
all 2337
imp 2338 89
+ 112 17
= 231 2340
imp 2339 2341
+ 1907 1
= 2343 51
imp 2344 89
all 2345
imp 2346 89
imp 2347 191
imp 2348 89
imp 2342 2349
imp 2350 89
imp 876 1454
= 1460 127
imp 1800 1529
imp 2354 89
imp 2355 89
imp 2353 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 121 2370
imp 2371 89
imp 2352 2372
imp 2373 89
imp 2374 89
imp 2351 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
all 2383
all 2384
= 18 112
imp 1459 2386
imp 132 1454
imp 2388 89
imp 2387 2389
imp 2390 89
imp 1459 614
imp 132 191
imp 2393 89
imp 2392 2394
imp 2395 89
imp 2396 104
imp 2391 2397
all 2398
all 2399
all 2400
all 2401
= 231 2130
imp 2403 89
all 2404
imp 2405 89
imp 2406 2336
+ 2130 1
= 2408 51
imp 2409 89
all 2410
imp 2411 89
imp 2412 191
imp 2413 89
imp 2407 2414
imp 2415 89
= 7 127
imp 2417 89
all 2418
imp 2419 89
= 17 0
imp 2420 2421
= 1653 127
* 59 408
= 2424 17
imp 2425 89
imp 1294 2426
imp 2427 89
imp 2428 89
imp 1713 2429
imp 2430 89
imp 2431 89
imp 1800 2432
imp 2433 89
imp 2434 89
imp 2423 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 997 2449
imp 2450 89
imp 2422 2451
imp 2452 89
imp 2453 89
imp 2416 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2351 2374
imp 2459 2460
all 2461
all 2462
all 2463
all 2464
imp 2420 1454
imp 1800 1995
imp 2467 89
imp 2468 89
imp 2423 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 997 2483
imp 2484 89
imp 2466 2485
imp 2486 89
imp 2487 89
imp 2416 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 104
imp 2459 2494
all 2495
all 2496
all 2497
all 2498
+ 471 414
= 231 2500
imp 2501 89
all 2502
imp 2503 89
+ 414 408
= 231 2505
imp 2504 2506
+ 2500 1
= 2508 51
imp 2509 89
all 2510
imp 2511 89
imp 2512 191
imp 2513 89
imp 2507 2514
imp 2515 89
= 7 414
imp 2517 89
all 2518
imp 2519 89
imp 2520 1454
+ 414 1
= 2522 5
imp 2523 89
all 2524
imp 2525 89
+ 1184 112
= 2527 127
= 305 1198
imp 2529 89
all 2530
imp 2531 89
+ 1203 127
= 17 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 2532 2538
imp 2539 89
imp 2540 89
imp 1193 2541
imp 2542 89
imp 2543 89
imp 407 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 1526
imp 2553 89
imp 2554 89
imp 1800 2555
imp 2556 89
imp 2557 89
imp 2528 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2526 2572
imp 2573 89
imp 2521 2574
imp 2575 89
imp 2576 89
imp 2516 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 1608
imp 2583 89
imp 2584 89
imp 1397 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
+ 408 306
= 231 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 2403
+ 2594 1
= 2600 51
imp 2601 89
all 2602
imp 2603 89
imp 2604 191
imp 2605 89
imp 2599 2606
imp 2607 89
= 7 306
imp 2609 89
all 2610
imp 2611 89
imp 2612 1454
+ 306 1
= 2614 5
imp 2615 89
all 2616
imp 2617 89
+ 471 112
= 2619 127
= 305 1664
imp 2621 89
all 2622
imp 2623 89
+ 1669 127
= 17 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 2632 89
imp 1661 2633
imp 2634 89
imp 2635 89
imp 407 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 1526
imp 2645 89
imp 2646 89
imp 1800 2647
imp 2648 89
imp 2649 89
imp 2620 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2618 2664
imp 2665 89
imp 2613 2666
imp 2667 89
imp 2668 89
imp 2608 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 1738
imp 1643 2675
imp 2593 2676
all 2677
all 2678
all 2679
all 2680
all 2681
imp 2506 89
all 2683
imp 2684 89
imp 2685 2595
+ 2505 1
= 2687 51
imp 2688 89
all 2689
imp 2690 89
imp 2691 191
imp 2692 89
imp 2686 2693
imp 2694 89
= 7 408
imp 2696 89
all 2697
imp 2698 89
imp 2699 1454
= 1178 5
imp 2701 89
all 2702
imp 2703 89
= 1183 127
imp 1260 1526
imp 2706 89
imp 2707 89
imp 1800 2708
imp 2709 89
imp 2710 89
imp 2705 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2704 2725
imp 2726 89
imp 2700 2727
imp 2728 89
imp 2729 89
imp 2695 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
= 112 59
imp 2736 89
imp 2735 2737
imp 2738 89
imp 2739 89
imp 1956 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
= 438 306
imp 2749 89
all 2750
imp 2751 89
imp 2752 191
= 2614 112
imp 2754 89
all 2755
imp 2756 89
= 2619 408
imp 2644 1420
imp 2759 89
imp 2760 89
imp 1362 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2757 2778
imp 2779 89
imp 2753 2780
imp 2781 89
imp 2782 2737
imp 2783 89
imp 2784 89
imp 1956 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2351 2793
imp 2748 2794
all 2795
all 2796
all 2797
all 2798
+ 306 0
= 231 2800
imp 2801 89
all 2802
imp 2803 89
+ 127 0
= 231 2805
imp 2804 2806
+ 2800 1
= 2808 51
imp 2809 89
all 2810
imp 2811 89
imp 2812 191
imp 2813 89
imp 2807 2814
imp 2815 89
imp 1762 1454
imp 1824 1526
imp 2818 89
imp 2819 89
imp 1800 2820
imp 2821 89
imp 2822 89
imp 1766 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 97 2837
imp 2838 89
imp 2817 2839
imp 2840 89
imp 2841 89
imp 2816 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 1890
imp 2848 89
imp 2849 89
imp 1824 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 610
all 2859
all 2860
* 5 306
s 2862
+ 2863 1
= 2864 420
imp 2865 89
all 2866
imp 2867 89
+ 425 2862
= 127 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2868 2874
imp 2875 89
imp 292 2876
imp 566 2877
all 2878
all 2879
imp 2880 732
imp 2881 89
imp 2882 89
imp 407 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
all 2891
imp 1044 434
all 2893
all 2894
imp 2895 1121
imp 2896 89
imp 2897 89
imp 407 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
* 112 306
s 2907
+ 2908 1
= 2909 441
imp 2910 89
all 2911
imp 2912 89
+ 446 2907
= 17 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2913 2919
imp 2920 89
imp 2921 89
imp 437 2922
imp 2923 89
imp 2924 89
imp 407 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2906 2933
all 2934
all 2935
all 2936
imp 2906 89
all 2938
imp 2939 89
all 2940
all 2941
imp 2674 1890
imp 2943 89
imp 2944 89
imp 1643 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
all 2956
all 2957
imp 490 711
imp 2959 89
imp 2960 89
imp 407 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 517 104
imp 2969 2970
all 2971
all 2972
all 2973
all 2974
= 169 1170
imp 2976 89
all 2977
imp 2978 89
imp 2979 487
all 2980
all 2981
* 2087 5
s 2983
= 438 2984
imp 2985 89
all 2986
imp 2987 89
* 1 2984
+ 2989 112
= 17 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2988 2995
imp 2996 89
imp 2997 89
imp 2982 2998
imp 2999 89
imp 3000 89
imp 407 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
* 5 112
= 1 3010
imp 3009 3011
imp 2969 3012
all 3013
all 3014
all 3015
all 3016
imp 2270 191
imp 2300 2244
imp 3019 89
imp 3020 89
imp 2276 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 2275 3035
imp 3036 89
imp 3018 3037
imp 3038 89
* 250 5
* 1 168
= 3040 3041
imp 3039 3042
imp 1550 3043
all 3044
all 3045
all 3046
all 3047
+ 127 51
s 3049
+ 3050 1
+ 112 51
= 3051 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 191
+ 3052 1
= 3058 3049
imp 3059 89
all 3060
imp 3061 89
+ 408 51
+ 3063 112
+ 414 51
= 3064 3065
+ 1232 51
= 169 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 643
all 3072
all 3073
+ 1184 51
s 3075
* 3076 5
s 3077
= 1194 3078
imp 3079 89
all 3080
imp 3081 89
* 1 3078
+ 3083 306
= 17 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3082 3089
imp 3090 89
imp 3091 89
imp 3074 3092
imp 3093 89
imp 3094 89
imp 407 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
+ 1327 51
= 169 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 643
all 3109
all 3110
+ 1083 51
s 3112
* 3113 5
s 3114
= 305 3115
imp 3116 89
all 3117
imp 3118 89
* 1 3115
+ 3120 127
= 17 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3119 3126
imp 3127 89
imp 3128 89
imp 3111 3129
imp 3130 89
imp 3131 89
imp 407 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 1420
imp 3141 89
imp 3142 89
imp 3103 3143
imp 3144 89
imp 3145 89
imp 3066 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3062 3160
imp 3161 89
imp 3057 3162
imp 3163 89
* 3052 5
+ 17 51
* 1 3166
= 3165 3167
imp 3164 3168
imp 1550 3169
all 3170
all 3171
all 3172
all 3173
= 169 3112
imp 3175 89
all 3176
imp 3177 89
imp 3178 643
all 3179
all 3180
s 3065
* 3182 5
s 3183
= 305 3184
imp 3185 89
all 3186
imp 3187 89
* 1 3184
+ 3189 127
= 17 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3188 3195
imp 3196 89
imp 3197 89
imp 3181 3198
imp 3199 89
imp 3200 89
imp 407 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
s 3063
+ 3210 1
+ 306 51
= 3211 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 191
+ 3212 1
= 3218 3063
imp 3219 89
all 3220
imp 3221 89
+ 471 51
+ 3223 112
= 3224 3112
+ 1224 51
= 169 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 643
all 3231
all 3232
s 3067
* 3234 5
s 3235
= 1194 3236
imp 3237 89
all 3238
imp 3239 89
* 1 3236
+ 3241 306
= 17 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3240 3247
imp 3248 89
imp 3249 89
imp 3233 3250
imp 3251 89
imp 3252 89
imp 407 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
+ 1195 51
= 169 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 643
all 3267
all 3268
s 3104
* 3270 5
s 3271
= 305 3272
imp 3273 89
all 3274
imp 3275 89
* 1 3272
+ 3277 127
= 17 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3276 3283
imp 3284 89
imp 3285 89
imp 3269 3286
imp 3287 89
imp 3288 89
imp 407 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 1420
imp 3298 89
imp 3299 89
imp 3261 3300
imp 3301 89
imp 3302 89
imp 3225 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3222 3317
imp 3318 89
imp 3217 3319
imp 3320 89
imp 3321 2737
imp 3322 89
imp 3323 89
imp 3209 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
+ 409 1
= 3333 306
imp 3334 89
all 3335
imp 3336 89
imp 3337 191
= 2614 408
imp 3339 89
all 3340
imp 3341 89
= 2619 1083
= 1194 1235
imp 3344 89
all 3345
imp 3346 89
+ 1240 306
= 17 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3347 3353
imp 3354 89
imp 3355 89
imp 1231 3356
imp 3357 89
imp 3358 89
imp 407 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 2761
imp 3368 89
imp 3369 89
imp 3343 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3342 3384
imp 3385 89
imp 3338 3386
imp 3387 89
imp 3388 1890
imp 3389 89
imp 3390 89
imp 1956 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
* 3052 1
= 5 3400
imp 3399 3401
imp 3332 3402
all 3403
all 3404
all 3405
all 3406
imp 201 622
all 3408
all 3409
all 3410
imp 1737 1890
imp 3412 89
imp 3413 89
imp 1643 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 191
imp 1415 3423
all 3424
all 3425
all 3426
= 169 1335
imp 3428 89
all 3429
imp 3430 89
imp 3431 643
all 3432
all 3433
s 1170
* 3435 5
s 3436
= 305 3437
imp 3438 89
all 3439
imp 3440 89
* 1 3437
+ 3442 127
= 17 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3441 3448
imp 3449 89
imp 3450 89
imp 3434 3451
imp 3452 89
imp 3453 89
imp 407 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
+ 414 409
= 231 3463
imp 3464 89
all 3465
imp 3466 89
+ 408 307
= 231 3468
imp 3467 3469
+ 3463 1
= 3471 51
imp 3472 89
all 3473
imp 3474 89
imp 3475 191
imp 3476 89
imp 3470 3477
imp 3478 89
= 7 409
imp 3480 89
all 3481
imp 3482 89
imp 3483 1454
= 3333 5
imp 3485 89
all 3486
imp 3487 89
+ 1335 112
= 3489 127
s 1224
= 169 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 643
all 3496
all 3497
s 1233
* 3499 5
s 3500
= 305 3501
imp 3502 89
all 3503
imp 3504 89
* 1 3501
+ 3506 127
= 17 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3505 3512
imp 3513 89
imp 3514 89
imp 3498 3515
imp 3516 89
imp 3517 89
imp 407 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 1526
imp 3527 89
imp 3528 89
imp 1800 3529
imp 3530 89
imp 3531 89
imp 3490 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3488 3546
imp 3547 89
imp 3484 3548
imp 3549 89
imp 3550 89
imp 3479 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 2737
imp 3557 89
imp 3558 89
imp 3462 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 2735 1890
imp 3568 89
imp 3569 89
imp 1956 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
* 2340 1
= 5 3579
imp 3578 3580
imp 3567 3581
all 3582
all 3583
all 3584
all 3585
imp 3578 108
imp 2969 3587
all 3588
all 3589
all 3590
all 3591
imp 3388 2737
imp 3593 89
imp 3594 89
imp 1956 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3399 104
imp 3603 3604
all 3605
all 3606
all 3607
all 3608
= 113 3049
imp 3610 89
all 3611
imp 3612 89
= 18 3052
imp 3613 3614
+ 3049 1
= 3616 112
imp 3617 89
all 3618
imp 3619 89
imp 3620 1454
imp 3621 89
imp 3615 3622
imp 3623 89
+ 306 408
= 231 3625
imp 3626 89
all 3627
imp 3628 89
+ 127 306
= 231 3630
imp 3629 3631
+ 3625 1
= 3633 51
imp 3634 89
all 3635
imp 3636 89
imp 3637 191
imp 3638 89
imp 3632 3639
imp 3640 89
imp 3641 2730
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 1890
imp 3647 89
imp 3648 89
imp 1956 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3399 3657
imp 3624 3658
imp 1459 3659
all 3660
all 3661
all 3662
all 3663
imp 1652 89
hyp
= 1 17
= 127 193
imp 3668 89
all 3669
spec 236 112 3666
= 231 307
imp 3672 89
all 3673
imp 3674 89
= 231 409
imp 3676 89
all 3677
imp 3678 89
imp 3488 235
imp 3679 3680
imp 108 235
imp 747 3682
all 3683
spec 125 51 3666
spec 3684 304 3685
spec 3681 112 3686
= 2 306
imp 3688 89
all 3689
imp 3690 89
imp 97 248
spec 175 0 3666
spec 3692 127 3693
spec 97 127 3666
mp 3691 3694 3695
mp 3675 3687 3696
imp 2618 89
imp 3698 2612
spec 243 112 3666
spec 3699 127 3700
mp 3665 3701 3666
mp 1647 3697 3702
mp 821 3671 3703
= 169 307
imp 3705 89
all 3706
imp 3707 89
imp 3708 545
all 3709
all 3710
s 250
* 3712 5
s 3713
= 1194 3714
imp 3715 89
all 3716
imp 3717 89
* 1 3714
+ 3719 306
= 17 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3718 3725
imp 3726 89
imp 3727 89
imp 3711 3728
imp 3729 89
imp 3730 89
imp 407 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
spec 561 1 3666
spec 560 17 3740
imp 949 545
all 3742
all 3743
s 3040
= 3333 3745
imp 3746 89
all 3747
imp 3748 89
* 1 3745
+ 3750 408
= 17 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3749 3756
imp 3757 89
imp 3758 89
imp 3744 3759
imp 3760 89
imp 3761 89
imp 407 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 1366 2877
all 3771
all 3772
= 3333 1372
imp 3774 89
all 3775
imp 3776 89
+ 1377 408
= 17 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3777 3783
imp 3784 89
imp 3785 89
imp 3773 3786
imp 3787 89
imp 3788 89
imp 407 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
+ 3063 1
= 3798 306
imp 3799 89
all 3800
imp 3801 89
= 2614 3063
imp 3803 89
all 3804
imp 3805 89
= 1907 3212
imp 3806 3807
= 112 0
imp 3802 3809
imp 3810 89
imp 3808 3811
mp 3810 3666 3666
intro 3813
intro 3814
mp 3812 3666 3815
intro 3816
dne 3817
= 3798 409
imp 3819 89
all 3820
imp 3821 89
+ 3065 1
= 3823 1170
imp 3824 89
all 3825
imp 3826 89
= 1171 5
imp 3828 89
all 3829
imp 3830 89
= 3823 5
imp 3832 89
all 3833
imp 3834 89
imp 3831 3835
imp 3827 3836
+ 3223 1
= 3838 17
imp 3839 89
all 3840
imp 3841 89
= 3838 5
imp 3843 89
all 3844
imp 3845 89
imp 108 3846
imp 3842 3847
all 3848
spec 125 3212 3666
spec 3849 307 3850
spec 3837 127 3851
= 3212 307
= 3063 1
imp 3854 3835
spec 110 3212 3666
spec 3855 307 3856
+ 51 306
= 1 409
= 409 1
+ 1 408
= 1178 3861
spec 15 306 3666
spec 3862 51 3863
= 1 3063
s 2800
+ 408 0
s 3867
= 3868 193
add0 306
law 3870
refl 3866
law 3872
subst 3869 2800 306 3871 3873
addS 306 0
law 3875
subst 3854 3866 307 3874 3876
refl 3212
law 3878
subst 3865 3212 307 3877 3879
subst 3860 3212 3858 3864 3880
refl 307
law 3882
subst 3859 307 3858 3881 3883
subst 3854 3858 307 3884 3864
mp 3853 3857 3885
mp 3822 3852 3886
= 2614 306
imp 3888 89
all 3889
imp 3890 89
imp 2704 3831
imp 1175 3892
+ 1370 1
= 3894 17
imp 3895 89
all 3896
imp 3897 89
= 3894 5
imp 3899 89
all 3900
imp 3901 89
imp 108 3902
imp 3898 3903
all 3904
spec 125 307 3666
spec 3905 127 3906
spec 3893 127 3907
imp 3342 89
imp 2704 89
imp 3910 2699
spec 243 127 3666
spec 3911 306 3912
mp 3909 3913 3666
mp 3337 3908 3914
= 127 127
= 306 1
imp 3917 2704
spec 110 127 3666
spec 3918 127 3919
refl 127
law 3921
mp 3916 3920 3922
mp 3891 3915 3923
mp 3337 3887 3924
mp 3802 3818 3925
subst 3797 112 0 3926 3666
subst 3770 127 193 3666 3927
mp 3739 3741 3928
mp 2421 3666 3929
intro 3930
gen 3931
mp 3670 3704 3932
intro 3933
dne 3934
refl 5
law 3936
subst 3667 5 0 3935 3937
spec 97 1 3666
subst 204 0 5 3938 3939
mp 108 3666 3940
intro 3941
+ 408 414
= 231 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 3626
+ 3943 1
= 3949 51
imp 3950 89
all 3951
imp 3952 89
imp 3953 191
imp 3954 89
imp 3948 3955
imp 3956 89
imp 3957 2577
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 1890
imp 3963 89
imp 3964 89
imp 1397 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 1264 434
all 3974
all 3975
imp 3976 1632
imp 3977 89
imp 3978 89
imp 407 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 1770 487
all 3988
all 3989
imp 3990 1789
imp 3991 89
imp 3992 89
imp 407 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
+ 414 471
= 231 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 3944
+ 4002 1
= 4008 51
imp 4009 89
all 4010
imp 4011 89
imp 4012 191
imp 4013 89
imp 4007 4014
imp 4015 89
= 7 471
imp 4017 89
all 4018
imp 4019 89
imp 4020 1454
+ 471 1
= 4022 5
imp 4023 89
all 4024
imp 4025 89
+ 1327 112
= 4027 127
v n16
= 169 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 643
all 4034
all 4035
* 3491 5
s 4037
= 305 4038
imp 4039 89
all 4040
imp 4041 89
* 1 4038
+ 4043 127
= 17 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 4042 4049
imp 4050 89
imp 4051 89
imp 4036 4052
imp 4053 89
imp 4054 89
imp 407 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 1526
imp 4064 89
imp 4065 89
imp 1800 4066
imp 4067 89
imp 4068 89
imp 4028 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4026 4083
imp 4084 89
imp 4021 4085
imp 4086 89
imp 4087 89
imp 4016 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 1890
imp 4094 89
imp 4095 89
imp 1520 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 121
imp 4001 4105
* 5 1083
s 4107
+ 4108 1
= 4109 420
imp 4110 89
all 4111
imp 4112 89
+ 425 4107
= 127 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4113 4119
imp 4120 89
imp 292 4121
imp 1366 4122
all 4123
all 4124
imp 4125 1386
imp 4126 89
imp 4127 89
imp 407 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
+ 471 1083
= 231 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 4003
+ 4137 1
= 4143 51
imp 4144 89
all 4145
imp 4146 89
imp 4147 191
imp 4148 89
imp 4142 4149
imp 4150 89
= 7 1083
imp 4152 89
all 4153
imp 4154 89
imp 4155 1454
+ 1083 1
= 4157 5
imp 4158 89
all 4159
imp 4160 89
+ 1232 112
= 4162 127
v n17
= 169 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 643
all 4169
all 4170
s 1186
* 4172 5
s 4173
= 305 4174
imp 4175 89
all 4176
imp 4177 89
* 1 4174
+ 4179 127
= 17 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4178 4185
imp 4186 89
imp 4187 89
imp 4171 4188
imp 4189 89
imp 4190 89
imp 407 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 1526
imp 4200 89
imp 4201 89
imp 1800 4202
imp 4203 89
imp 4204 89
imp 4163 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4161 4219
imp 4220 89
imp 4156 4221
imp 4222 89
imp 4223 89
imp 4151 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 1890
imp 4230 89
imp 4231 89
imp 1713 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 108
imp 4136 4241
all 4242
* 5 1184
s 4244
+ 4245 1
= 4246 420
imp 4247 89
all 4248
imp 4249 89
+ 425 4244
= 127 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4250 4256
imp 4257 89
imp 292 4258
imp 470 4259
all 4260
all 4261
imp 4262 711
imp 4263 89
imp 4264 89
imp 407 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
+ 1083 408
= 231 4274
imp 4275 89
all 4276
imp 4277 89
+ 471 306
= 231 4279
imp 4278 4280
+ 4274 1
= 4282 51
imp 4283 89
all 4284
imp 4285 89
imp 4286 191
imp 4287 89
imp 4281 4288
imp 4289 89
imp 4290 2730
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 1890
imp 4296 89
imp 4297 89
imp 1956 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 108
imp 4273 4307
all 4308
all 4309
spec 3591 17 3666
spec 4310 112 4311
spec 4243 5 4312
spec 4106 1 4313
mp 3987 4314 3666
imp 1606 1890
imp 4316 89
imp 4317 89
imp 1397 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
= 128 3212
imp 4327 89
all 4328
imp 4329 89
= 2340 3049
imp 4330 4331
= 3218 127
imp 4333 89
all 4334
imp 4335 89
imp 4336 2421
imp 4337 89
imp 4332 4338
imp 4339 89
imp 3812 89
= 3894 414
imp 4342 89
all 4343
imp 4344 89
imp 4345 191
= 2522 471
imp 4347 89
all 4348
imp 4349 89
= 2527 1327
= 1194 4038
imp 4352 89
all 4353
imp 4354 89
+ 4043 306
= 17 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 4355 4361
imp 4362 89
imp 4363 89
imp 4036 4364
imp 4365 89
imp 4366 89
imp 407 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 2552 1420
imp 4376 89
imp 4377 89
imp 4375 4378
imp 4379 89
imp 4380 89
imp 4351 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4350 4395
imp 4396 89
imp 4346 4397
imp 4398 89
imp 4399 1890
imp 4400 89
imp 4401 89
imp 1520 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 4104
imp 4341 4411
imp 3342 4412
= 1178 3065
imp 4414 89
all 4415
imp 4416 89
= 913 3063
imp 4417 4418
= 3823 408
imp 4420 89
all 4421
imp 4422 89
imp 4423 1454
imp 4424 89
imp 4419 4425
imp 4426 89
+ 1335 1
= 4428 471
imp 4429 89
all 4430
imp 4431 89
imp 4432 191
= 4022 1083
imp 4434 89
all 4435
imp 4436 89
= 4027 1232
= 1194 4174
imp 4439 89
all 4440
imp 4441 89
+ 4179 306
= 17 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 4442 4448
imp 4449 89
imp 4450 89
imp 4171 4451
imp 4452 89
imp 4453 89
imp 407 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4063 1420
imp 4463 89
imp 4464 89
imp 4462 4465
imp 4466 89
imp 4467 89
imp 4438 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4437 4482
imp 4483 89
imp 4433 4484
imp 4485 89
imp 4486 1890
imp 4487 89
imp 4488 89
imp 1713 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
+ 306 1083
= 231 4498
imp 4499 89
all 4500
imp 4501 89
+ 127 471
= 231 4503
imp 4502 4504
+ 4498 1
= 4506 51
imp 4507 89
all 4508
imp 4509 89
imp 4510 191
imp 4511 89
imp 4505 4512
imp 4513 89
imp 4514 4224
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 1890
imp 4520 89
imp 4521 89
imp 1713 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4497 4530
imp 4427 4531
imp 1182 4532
all 4533
= 113 471
imp 4535 89
all 4536
imp 4537 89
= 113 3223
imp 4539 89
all 4540
imp 4541 89
= 18 3065
imp 4542 4543
= 3838 112
imp 4545 89
all 4546
imp 4547 89
imp 4548 1454
imp 4549 89
imp 4544 4550
imp 4551 89
+ 1469 1
= 4553 306
imp 4554 89
all 4555
imp 4556 89
imp 4557 191
= 2614 1184
imp 4559 89
all 4560
imp 4561 89
= 2619 1195
v n18
= 169 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 643
all 4569
all 4570
s 4029
* 4572 5
s 4573
= 1194 4574
imp 4575 89
all 4576
imp 4577 89
* 1 4574
+ 4579 306
= 17 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4578 4585
imp 4586 89
imp 4587 89
imp 4571 4588
imp 4589 89
imp 4590 89
imp 407 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 2761
imp 4600 89
imp 4601 89
imp 4563 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4562 4616
imp 4617 89
imp 4558 4618
imp 4619 89
imp 4620 1890
imp 4621 89
imp 4622 89
imp 1956 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 3657
imp 4552 4632
imp 4538 4633
all 4634
all 4635
spec 3663 127 3666
spec 4636 112 4637
spec 4534 17 4638
spec 4413 1 4639
mp 1652 4640 3666
mp 4340 4641 3666
mp 4326 4642 3666
mp 3973 4315 4643
mp 108 3666 4644
intro 4645
mp 3665 3942 4646
intro 4647
dne 4648
intro 4649
intro 4650
intro 4651
gen 4652
gen 4653
gen 4654
gen 4655
gen 4656
intro 4657
imp 3973 89
all 4659
+ 414 306
= 231 4661
imp 4662 89
all 4663
imp 4664 89
+ 408 127
= 231 4666
imp 4665 4667
+ 4661 1
= 4669 51
imp 4670 89
all 4671
imp 4672 89
imp 4673 191
imp 4674 89
imp 4668 4675
imp 4676 89
imp 4677 2669
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 1890
imp 4683 89
imp 4684 89
imp 1643 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
spec 2957 5 3666
spec 4696 17 4697
imp 3962 2737
imp 4699 89
imp 4700 89
imp 1397 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 1606 2737
imp 4710 89
imp 4711 89
imp 1397 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4399 2737
imp 4721 89
imp 4722 89
imp 1520 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4410 104
imp 4731 4732
imp 4486 2737
imp 4734 89
imp 4735 89
imp 1713 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4497 104
imp 4744 4745
all 4746
imp 4620 2737
imp 4748 89
imp 4749 89
imp 1956 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4631 104
imp 4758 4759
all 4760
all 4761
spec 3608 127 3666
spec 4762 112 4763
spec 4747 1 4764
spec 4733 5 4765
+ 112 127
= 231 4767
imp 4768 89
all 4769
imp 4770 89
+ 51 127
+ 17 112
= 4772 4773
imp 4771 4774
+ 4767 1
= 4776 51
imp 4777 89
all 4778
imp 4779 89
imp 4780 1176
imp 4781 89
imp 4775 4782
imp 4783 89
imp 4093 2737
imp 4785 89
imp 4786 89
imp 1520 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 3631 89
all 4796
imp 4797 89
imp 4798 4768
+ 3630 1
= 4800 51
imp 4801 89
all 4802
imp 4803 89
imp 4804 191
imp 4805 89
imp 4799 4806
imp 4807 89
= 438 414
imp 4809 89
all 4810
imp 4811 89
imp 4812 191
= 2522 112
imp 4814 89
all 4815
imp 4816 89
= 2527 408
imp 1362 4378
imp 4819 89
imp 4820 89
imp 4818 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4817 4835
imp 4836 89
imp 4813 4837
imp 4838 89
imp 4839 2737
imp 4840 89
imp 4841 89
imp 1520 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4808 4850
imp 4795 4851
imp 4229 2737
imp 4853 89
imp 4854 89
imp 1713 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
= 438 471
imp 4864 89
all 4865
imp 4866 89
imp 4867 191
= 4022 112
imp 4869 89
all 4870
imp 4871 89
= 4027 408
imp 1362 4465
imp 4874 89
imp 4875 89
imp 4873 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4872 4890
imp 4891 89
imp 4868 4892
imp 4893 89
imp 4894 2737
imp 4895 89
imp 4896 89
imp 1713 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 3641 4905
imp 4863 4906
all 4907
imp 4295 2737
imp 4909 89
imp 4910 89
imp 1956 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
= 231 1460
imp 4920 89
all 4921
imp 4922 89
+ 306 17
= 231 4924
imp 4923 4925
+ 1460 1
= 4927 51
imp 4928 89
all 4929
imp 4930 89
imp 4931 191
imp 4932 89
imp 4926 4933
imp 4934 89
imp 4935 2793
imp 4919 4936
all 4937
all 4938
spec 2798 17 3666
spec 4939 112 4940
spec 4908 1 4941
spec 4852 127 4942
mp 3973 4943 3666
imp 4768 4808
= 8 3630
= 25 3625
imp 4947 89
all 4948
imp 4949 89
imp 4950 4946
= 3633 17
imp 4952 89
all 4953
imp 4954 89
imp 4955 191
imp 4956 89
imp 4951 4957
imp 4958 89
imp 4946 4959
all 4960
spec 3410 4773 3666
spec 4961 51 4962
spec 4945 127 4963
= 3858 1
= 3212 1
+ 1 127
= 128 4967
spec 15 112 3666
spec 4968 17 4969
= 1 1907
mp 4332 3666 3666
intro 4972
intro 4973
mp 4339 3666 4974
intro 4975
dne 4976
= 2614 3212
imp 4978 89
all 4979
imp 4980 89
imp 2704 2618
imp 3342 4982
= 1178 17
imp 4984 89
all 4985
imp 4986 89
imp 108 2704
imp 4987 4988
all 4989
spec 125 112 3666
spec 4990 127 4991
spec 4983 3049 4992
mp 1652 4993 3666
= 3049 3049
spec 4979 51 3666
refl 3049
law 4997
mp 4995 4996 4998
intro 4999
mp 4981 4994 5000
mp 4330 4977 5001
refl 2340
law 5003
subst 4971 2340 3049 5002 5004
subst 4966 2340 4773 4970 5005
= 1 3212
+ 1 306
= 2614 5008
spec 15 127 3666
spec 5009 51 5010
subst 5007 3049 4772 5011 4998
subst 4965 3049 4773 5006 5012
mp 4774 4964 5013
mp 4784 4944 5014
mp 4326 4766 5015
mp 4720 5016 3666
subst 4104 1 5 5017 3666
mp 4709 3666 5018
intro 5019
gen 5020
mp 4660 4698 5021
intro 5022
dne 5023
intro 5024
intro 5025
intro 5026
gen 5027
gen 5028
gen 5029
gen 5030
mp 3664 4658 5031
intro 5032
imp 1294 89
all 5034
spec 1165 17 3666
imp 3388 89
all 5037
= 1171 17
imp 5039 89
all 5040
imp 5041 89
imp 5042 191
= 25 414
imp 5044 89
all 5045
imp 5046 89
= 1325 1184
imp 1223 1423
imp 5049 89
imp 5050 89
imp 5048 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5047 5065
imp 5066 89
imp 5043 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
spec 2334 127 3666
spec 5072 112 5073
= 112 17
= 127 1
= 1 112
imp 4399 1608
imp 5078 89
imp 5079 89
imp 1520 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
= 306 59
imp 5089 89
imp 4486 5090
imp 5091 89
imp 5092 89
imp 1713 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
= 112 70
imp 1606 5102
imp 1932 5103
imp 5101 5104
= 4553 1083
imp 5106 89
all 5107
imp 5108 89
imp 5109 191
= 4157 1184
imp 5111 89
all 5112
imp 5113 89
= 4162 1195
imp 4199 1420
imp 5116 89
imp 5117 89
imp 4599 5118
imp 5119 89
imp 5120 89
imp 5115 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5114 5135
imp 5136 89
imp 5110 5137
imp 5138 89
= 408 59
imp 5140 89
imp 5139 5141
imp 5142 89
imp 5143 89
imp 2644 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 4399 1607
imp 1520 5153
imp 5152 5154
all 5155
+ 1662 1
= 5157 1184
imp 5158 89
all 5159
imp 5160 89
imp 5161 191
+ 1184 1
= 5163 1327
imp 5164 89
all 5165
imp 5166 89
+ 1195 112
= 5168 1224
v n19
= 169 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 643
all 5175
all 5176
s 4164
* 5178 5
s 5179
= 1194 5180
imp 5181 89
all 5182
imp 5183 89
* 1 5180
+ 5185 306
= 17 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5184 5191
imp 5192 89
imp 5193 89
imp 5177 5194
imp 5195 89
imp 5196 89
imp 407 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
= 305 4574
imp 5206 89
all 5207
imp 5208 89
+ 4579 127
= 17 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5209 5215
imp 5216 89
imp 5217 89
imp 4571 5218
imp 5219 89
imp 5220 89
imp 407 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 1420
imp 5230 89
imp 5231 89
imp 5205 5232
imp 5233 89
imp 5234 89
imp 5169 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5167 5249
imp 5250 89
imp 5162 5251
imp 5252 89
imp 5253 1608
imp 5254 89
imp 5255 89
imp 1260 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 4486 1738
imp 1713 5265
imp 5264 5266
all 5267
all 5268
+ 1233 1
= 5270 408
imp 5271 89
all 5272
imp 5273 89
imp 5274 191
= 1178 1232
imp 5276 89
all 5277
imp 5278 89
= 1183 1186
v n20
= 169 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 643
all 5286
all 5287
s 4564
* 5289 5
s 5290
= 1194 5291
imp 5292 89
all 5293
imp 5294 89
* 1 5291
+ 5296 306
= 17 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5295 5302
imp 5303 89
imp 5304 89
imp 5288 5305
imp 5306 89
imp 5307 89
imp 407 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 1585
imp 5317 89
imp 5318 89
imp 5280 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5279 5333
imp 5334 89
imp 5275 5335
imp 5336 89
imp 5337 1608
imp 5338 89
imp 5339 89
imp 1397 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
= 4553 127
imp 5349 89
all 5350
imp 5351 89
imp 5352 191
= 128 1184
imp 5354 89
all 5355
imp 5356 89
= 1653 1195
imp 4599 1716
imp 5359 89
imp 5360 89
imp 5358 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5357 5375
imp 5376 89
imp 5353 5377
imp 5378 89
imp 5379 1738
imp 1643 5380
imp 5348 5381
all 5382
all 5383
all 5384
spec 1745 306 3666
spec 5385 127 5386
spec 5269 17 5387
spec 5156 5 5388
spec 5105 1 5389
mp 5088 5390 3666
mp 1956 5391 3666
mp 3388 5392 3666
refl 17
law 5394
subst 5077 17 59 5393 5395
imp 4399 5090
imp 5397 89
imp 5398 89
imp 1520 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 4486 5141
imp 5408 89
imp 5409 89
imp 1713 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
= 127 70
imp 1606 5419
imp 1932 5420
imp 5418 5421
= 414 59
imp 5423 89
imp 5139 5424
imp 5425 89
imp 5426 89
imp 2644 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 4399 5089
imp 1520 5436
imp 5435 5437
all 5438
spec 5269 112 5387
spec 5439 5 5440
spec 5422 1 5441
mp 5407 5442 3666
mp 1956 5443 3666
mp 3388 5444 3666
subst 5076 59 17 5396 5445
mp 5075 3666 5446
intro 5447
gen 5448
mp 5038 5074 5449
intro 5450
dne 5451
mp 37 3666 5452
intro 5453
gen 5454
mp 5035 5036 5455
intro 5456
dne 5457
intro 5458
intro 5459
gen 5460
gen 5461
gen 5462
gen 5463
mp 3609 5033 5464
intro 5465
= 305 2984
imp 5467 89
all 5468
imp 5469 89
+ 2989 127
= 17 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5470 5476
imp 5477 89
imp 5478 89
imp 2982 5479
imp 5480 89
imp 5481 89
imp 407 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 3556 1890
imp 5491 89
imp 5492 89
imp 3462 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 108
imp 5490 5502
all 5503
all 5504
imp 3590 5505
all 5506
imp 566 434
all 5508
all 5509
imp 5510 1813
imp 5511 89
imp 5512 89
imp 407 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
= 231 3867
imp 5522 89
all 5523
imp 5524 89
imp 5525 2801
+ 3867 1
= 5527 51
imp 5528 89
all 5529
imp 5530 89
imp 5531 191
imp 5532 89
imp 5526 5533
imp 5534 89
imp 5535 2842
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 1890
imp 5541 89
imp 5542 89
imp 1824 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 108
imp 5521 5552
all 5553
all 5554
ind 3590
= 17 1
imp 5557 121
spec 110 5 3666
spec 5558 1 5559
= 1 5
+ 414 0
= 231 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 5522
+ 5562 1
= 5568 51
imp 5569 89
all 5570
imp 5571 89
imp 5572 191
imp 5573 89
imp 5567 5574
imp 5575 89
imp 5576 2842
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 1890
imp 5582 89
imp 5583 89
imp 1824 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 610
spec 2860 17 3666
spec 5593 1 5594
mp 5551 5595 3666
refl 1
law 5597
subst 5561 1 51 5596 5598
imp 566 487
all 5600
all 5601
imp 5602 598
imp 5603 89
imp 5604 89
imp 407 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 610
spec 612 17 3666
spec 5614 5 5615
mp 5521 5616 3666
subst 5557 51 1 5599 5617
mp 104 5560 5618
intro 5619
intro 5620
gen 5621
gen 5622
mp 5555 5556 5623
imp 1264 4122
all 5625
all 5626
imp 5627 1283
imp 5628 89
imp 5629 89
imp 407 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 1044 4259
all 5641
all 5642
imp 5643 1121
imp 5644 89
imp 5645 89
imp 407 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
spec 2941 112 3666
spec 5657 17 5658
+ 1083 471
= 231 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 2501
+ 5660 1
= 5666 51
imp 5667 89
all 5668
imp 5669 89
imp 5670 191
imp 5671 89
imp 5665 5672
imp 5673 89
imp 5674 4088
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 1890
imp 5680 89
imp 5681 89
imp 1520 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
+ 1184 306
= 231 5693
imp 5694 89
all 5695
imp 5696 89
+ 1083 127
= 231 5698
imp 5697 5699
+ 5693 1
= 5701 51
imp 5702 89
all 5703
imp 5704 89
imp 5705 191
imp 5706 89
imp 5700 5707
imp 5708 89
imp 5709 2669
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 1890
imp 5715 89
imp 5716 89
imp 1643 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
spec 2957 127 3666
spec 5728 112 5729
* 408 17
+ 5731 1
= 5732 112
imp 5733 89
all 5734
imp 5735 89
= 128 5731
imp 5737 89
all 5738
imp 5739 89
* 414 112
= 2614 5741
imp 5742 89
all 5743
imp 5744 89
+ 5741 1
= 5746 5
imp 5747 89
all 5748
imp 5749 89
imp 5750 2618
imp 5745 5751
* 306 5
spec 4990 5753 4991
spec 5752 17 5754
= 112 5753
imp 5076 2618
spec 110 112 3666
spec 5757 5753 5758
= 1 5731
* 408 1
* 1 408
= 5761 5762
spec 66 306 3666
spec 5763 5 5764
refl 5753
law 5766
subst 5760 5753 2862 5765 5767
imp 3431 4259
all 5769
all 5770
= 3333 3437
imp 5772 89
all 5773
imp 5774 89
+ 3442 408
= 17 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5775 5781
imp 5782 89
imp 5783 89
imp 5771 5784
imp 5785 89
imp 5786 89
imp 407 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 1770 4259
all 5796
all 5797
imp 5798 1945
imp 5799 89
imp 5800 89
imp 407 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
* 5 1327
s 5810
+ 5811 1
= 5812 420
imp 5813 89
all 5814
imp 5815 89
+ 425 5810
= 127 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5816 5822
imp 5823 89
imp 292 5824
imp 1366 5825
all 5826
all 5827
imp 5828 1921
imp 5829 89
imp 5830 89
imp 407 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
= 169 1469
imp 5840 89
all 5841
imp 5842 89
imp 5843 5825
all 5844
all 5845
s 1370
* 5847 5
s 5848
= 438 5849
imp 5850 89
all 5851
imp 5852 89
* 1 5849
+ 5854 112
= 17 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5853 5860
imp 5861 89
imp 5862 89
imp 5846 5863
imp 5864 89
imp 5865 89
imp 407 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
* 17 408
= 1 5875
imp 5874 5876
imp 5839 5877
* 5 1232
s 5879
+ 5880 1
= 5881 420
imp 5882 89
all 5883
imp 5884 89
+ 425 5879
= 127 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 5885 5891
imp 5892 89
imp 292 5893
imp 1331 5894
all 5895
all 5896
imp 5897 1509
imp 5898 89
imp 5899 89
imp 407 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 2210 5894
all 5909
all 5910
= 438 2216
imp 5912 89
all 5913
imp 5914 89
+ 2221 112
= 17 5916
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 5915 5921
imp 5922 89
imp 5923 89
imp 5911 5924
imp 5925 89
imp 5926 89
imp 407 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
= 1 415
imp 5935 5936
imp 5908 5937
all 5938
* 5 1195
s 5940
+ 5941 1
= 5942 420
imp 5943 89
all 5944
imp 5945 89
+ 425 5940
= 127 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 5946 5952
imp 5953 89
imp 292 5954
imp 470 5955
all 5956
all 5957
imp 5958 711
imp 5959 89
imp 5960 89
imp 407 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 2979 5955
all 5970
all 5971
imp 5972 2998
imp 5973 89
imp 5974 89
imp 407 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
= 1 472
imp 5983 5984
imp 5969 5985
all 5986
all 5987
spec 3016 306 3666
spec 5988 127 5989
spec 5939 5 5990
spec 5878 112 5991
mp 5809 5992 3666
mp 5795 5993 3666
subst 5076 2862 5753 5768 5994
mp 5756 5759 5995
mp 5740 5755 5996
* 2594 5
+ 5998 1
= 5999 112
imp 6000 89
all 6001
imp 6002 89
= 5732 5998
imp 6004 89
all 6005
imp 6006 89
* 2505 17
= 5746 6008
imp 6009 89
all 6010
imp 6011 89
+ 6008 1
= 6013 5
imp 6014 89
all 6015
imp 6016 89
imp 6017 5750
imp 6012 6018
* 471 127
+ 6020 1
= 6021 17
imp 6022 89
all 6023
imp 6024 89
= 6021 5
imp 6026 89
all 6027
imp 6028 89
imp 108 6029
imp 6025 6030
all 6031
* 2130 1
spec 125 5753 3666
spec 6032 6033 6034
spec 6019 17 6035
= 1178 2594
imp 6037 89
all 6038
imp 6039 89
= 2522 2505
imp 6041 89
all 6042
imp 6043 89
* 2505 5
= 5746 6045
imp 6046 89
all 6047
imp 6048 89
imp 121 6049
imp 6044 6050
= 4022 2500
imp 6052 89
all 6053
imp 6054 89
* 471 17
+ 6056 1
* 2500 5
= 6057 6058
imp 6059 89
all 6060
imp 6061 89
imp 108 6062
imp 6055 6063
all 6064
= 4157 112
imp 6066 89
all 6067
imp 6068 89
* 1083 17
+ 6070 1
= 6071 148
imp 6072 89
all 6073
imp 6074 89
imp 108 6075
imp 6069 6076
all 6077
all 6078
spec 157 306 3666
spec 6079 2130 6080
spec 6065 5 6081
spec 6051 1 6082
= 2130 2130
spec 6038 127 3666
refl 2130
law 6086
mp 6084 6085 6087
intro 6088
mp 6040 6083 6089
+ 1184 1083
= 231 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 5661
+ 6091 1
= 6097 51
imp 6098 89
all 6099
imp 6100 89
imp 6101 191
imp 6102 89
imp 6096 6103
imp 6104 89
imp 6105 4224
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 1890
imp 6111 89
imp 6112 89
imp 1713 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 121
imp 5839 6122
+ 1327 1184
= 231 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 6092
+ 6124 1
= 6130 51
imp 6131 89
all 6132
imp 6133 89
imp 6134 191
imp 6135 89
imp 6129 6136
imp 6137 89
= 7 1184
imp 6139 89
all 6140
imp 6141 89
imp 6142 1454
= 5163 5
imp 6144 89
all 6145
imp 6146 89
= 5168 127
imp 5229 1526
imp 6149 89
imp 6150 89
imp 1800 6151
imp 6152 89
imp 6153 89
imp 6148 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6147 6168
imp 6169 89
imp 6143 6170
imp 6171 89
imp 6172 89
imp 6138 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 1890
imp 6179 89
imp 6180 89
imp 2644 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 108
imp 5908 6190
all 6191
spec 6192 5 3666
spec 6123 1 6193
mp 5809 6194 3666
mp 5690 6195 3666
mp 108 6090 6196
mp 6007 6036 6197
= 6033 17
= 5998 1
imp 6200 6017
spec 110 6033 3666
spec 6201 17 6202
+ 1083 1370
= 231 6204
imp 6205 89
all 6206
imp 6207 89
+ 471 1170
= 231 6209
imp 6208 6210
+ 6204 1
= 6212 51
imp 6213 89
all 6214
imp 6215 89
imp 6216 191
imp 6217 89
imp 6211 6218
imp 6219 89
= 7 1370
imp 6221 89
all 6222
imp 6223 89
imp 6224 1454
+ 1662 112
= 6226 127
= 169 4572
imp 6228 89
all 6229
imp 6230 89
imp 6231 643
all 6232
all 6233
s 3491
* 6235 5
s 6236
= 305 6237
imp 6238 89
all 6239
imp 6240 89
* 1 6237
+ 6242 127
= 17 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6241 6248
imp 6249 89
imp 6250 89
imp 6234 6251
imp 6252 89
imp 6253 89
imp 407 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 1526
imp 6263 89
imp 6264 89
imp 1800 6265
imp 6266 89
imp 6267 89
imp 6227 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 3902 6282
imp 6283 89
imp 6225 6284
imp 6285 89
imp 6286 89
imp 6220 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 1608
imp 6293 89
imp 6294 89
imp 2241 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
+ 1184 1335
= 231 6304
imp 6305 89
all 6306
imp 6307 89
imp 6308 6205
+ 6304 1
= 6310 51
imp 6311 89
all 6312
imp 6313 89
imp 6314 191
imp 6315 89
imp 6309 6316
imp 6317 89
= 7 1335
imp 6319 89
all 6320
imp 6321 89
imp 6322 1454
= 4428 5
imp 6324 89
all 6325
imp 6326 89
+ 1233 112
= 6328 127
= 169 5178
imp 6330 89
all 6331
imp 6332 89
imp 6333 643
all 6334
all 6335
s 4172
* 6337 5
s 6338
= 305 6339
imp 6340 89
all 6341
imp 6342 89
* 1 6339
+ 6344 127
= 17 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6343 6350
imp 6351 89
imp 6352 89
imp 6336 6353
imp 6354 89
imp 6355 89
imp 407 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 1526
imp 6365 89
imp 6366 89
imp 1800 6367
imp 6368 89
imp 6369 89
imp 6329 6370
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
imp 6381 89
all 6382
imp 6383 89
imp 6327 6384
imp 6385 89
imp 6323 6386
imp 6387 89
imp 6388 89
imp 6318 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 5090
imp 6395 89
imp 6396 89
imp 2062 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
* 2594 1
= 112 6406
imp 6121 6407
imp 6405 6408
= 305 2104
imp 6410 89
all 6411
imp 6412 89
+ 2109 127
= 17 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6413 6419
imp 6420 89
imp 6421 89
imp 2101 6422
imp 6423 89
imp 6424 89
imp 407 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
+ 1327 1469
= 231 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 6305
+ 6434 1
= 6440 51
imp 6441 89
all 6442
imp 6443 89
imp 6444 191
imp 6445 89
imp 6439 6446
imp 6447 89
= 7 1469
imp 6449 89
all 6450
imp 6451 89
imp 6452 1454
= 4553 5
imp 6454 89
all 6455
imp 6456 89
+ 1196 112
= 6458 127
= 169 5289
imp 6460 89
all 6461
imp 6462 89
imp 6463 643
all 6464
all 6465
s 4572
* 6467 5
s 6468
= 305 6469
imp 6470 89
all 6471
imp 6472 89
* 1 6469
+ 6474 127
= 17 6475
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
imp 6473 6480
imp 6481 89
imp 6482 89
imp 6466 6483
imp 6484 89
imp 6485 89
imp 407 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 1526
imp 6495 89
imp 6496 89
imp 1800 6497
imp 6498 89
imp 6499 89
imp 6459 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6457 6514
imp 6515 89
imp 6453 6516
imp 6517 89
imp 6518 89
imp 6448 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 2737
imp 6525 89
imp 6526 89
imp 6433 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
* 2505 1
= 5 6536
imp 6189 6537
imp 6535 6538
all 6539
+ 1232 409
= 231 6541
imp 6542 89
all 6543
imp 6544 89
+ 1327 307
= 231 6546
imp 6545 6547
+ 6541 1
= 6549 51
imp 6550 89
all 6551
imp 6552 89
imp 6553 191
imp 6554 89
imp 6548 6555
imp 6556 89
imp 6557 3551
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 2737
imp 6563 89
imp 6564 89
imp 3462 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
+ 1232 408
= 231 6574
imp 6575 89
all 6576
imp 6577 89
+ 1327 306
= 231 6579
imp 6578 6580
+ 6574 1
= 6582 51
imp 6583 89
all 6584
imp 6585 89
imp 6586 191
imp 6587 89
imp 6581 6588
imp 6589 89
imp 6590 2730
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 1890
imp 6596 89
imp 6597 89
imp 1956 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
+ 471 17
* 6607 1
= 5 6608
imp 6606 6609
imp 6573 6610
all 6611
all 6612
spec 3585 306 3666
spec 6613 127 6614
spec 6540 17 6615
spec 6409 1 6616
mp 6303 6617 3666
mp 5690 6618 3666
subst 5077 17 6033 6619 5395
mp 6199 6203 6620
mp 6003 6198 6621
mp 5736 5997 6622
mp 132 3666 6623
intro 6624
gen 6625
mp 5692 5730 6626
intro 6627
dne 6628
mp 117 3666 6629
intro 6630
gen 6631
mp 5640 5659 6632
intro 6633
dne 6634
intro 6635
intro 6636
gen 6637
gen 6638
intro 6639
gen 6640
mp 5507 5624 6641
gen 6642
mp 3592 5466 6643
intro 6644
= 2340 0
imp 6646 89
= 1907 193
imp 6648 89
all 6649
spec 198 2340 3666
mp 6647 6651 3666
* 1907 5
= 17 6653
= 112 1
+ 1 51
* 6656 5
* 2130 17
= 1 6658
* 1 17
+ 5 51
* 6661 17
= 6660 6662
= 1 2130
refl 1907
law 6665
subst 6664 1907 193 3666 6666
* 6 17
= 6668 1
+ 64 5
= 1 6662
= 6662 1
* 231 5
+ 51 5
* 6674 17
= 6675 1
+ 5 64
= 25 42
spec 15 5 3666
spec 6678 64 6679
+ 393 64
* 51 17
* 5 17
+ 6682 6683
+ 1 6683
= 6684 6685
spec 56 5 3666
refl 6681
law 6688
subst 6686 393 5 6687 6689
* 6674 1
+ 55 59
= 6691 6692
all 6693
spec 80 51 3666
spec 6694 1 6695
spec 6693 5 6696
subst 6676 6681 6677 6690 6697
subst 6676 6677 6670 6680 6698
= 6662 6660
spec 15 1 3666
spec 14 51 6701
refl 6657
law 6703
subst 6700 6656 231 6702 6704
subst 6672 6673 6670 6699 6705
subst 6671 6657 6670 6706 6704
= 6668 6660
= 6 1
= 1 6661
= 6661 1
+ 1 0
s 6712
+ 5 0
s 6714
= 6715 193
add0 1
law 6717
refl 6713
law 6719
subst 6716 6712 1 6718 6720
addS 1 0
law 6722
subst 6711 6713 193 6721 6723
refl 6656
law 6725
subst 6710 6656 193 6724 6726
subst 6709 6656 231 6702 6727
* 193 5
refl 6729
law 6730
subst 6708 193 231 6728 6731
subst 6669 6673 6670 6699 6732
subst 6669 6670 6657 6707 6733
subst 6663 193 1907 6667 6734
refl 6653
law 6736
subst 6659 6653 6657 6735 6737
= 438 408
imp 6739 89
all 6740
imp 6741 89
imp 6742 191
= 1178 112
imp 6744 89
all 6745
imp 6746 89
= 1183 408
imp 1362 1585
imp 6749 89
imp 6750 89
imp 6748 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6747 6765
imp 6766 89
imp 6743 6767
imp 6768 89
imp 6769 2737
imp 6770 89
imp 6771 89
imp 1397 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
= 169 3075
imp 6781 89
all 6782
imp 6783 89
imp 6784 643
all 6785
all 6786
s 3223
* 6788 5
s 6789
= 305 6790
imp 6791 89
all 6792
imp 6793 89
* 1 6790
+ 6795 127
= 17 6796
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 6794 6801
imp 6802 89
imp 6803 89
imp 6787 6804
imp 6805 89
imp 6806 89
imp 407 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
s 3052
+ 6816 1
= 6817 3063
imp 6818 89
all 6819
imp 6820 89
imp 6821 191
= 3798 3052
imp 6823 89
all 6824
imp 6825 89
+ 3112 112
= 6827 3063
= 1194 3115
imp 6829 89
all 6830
imp 6831 89
+ 3120 306
= 17 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6832 6838
imp 6839 89
imp 6840 89
imp 3111 6841
imp 6842 89
imp 6843 89
imp 407 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
= 305 3236
imp 6853 89
all 6854
imp 6855 89
+ 3241 127
= 17 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6856 6862
imp 6863 89
imp 6864 89
imp 3233 6865
imp 6866 89
imp 6867 89
imp 407 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 1420
imp 6877 89
imp 6878 89
imp 6852 6879
imp 6880 89
imp 6881 89
imp 6828 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6826 6896
imp 6897 89
imp 6822 6898
imp 6899 89
imp 6900 1608
imp 6901 89
imp 6902 89
imp 6815 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
= 3051 3065
imp 6912 89
all 6913
imp 6914 89
imp 6915 191
= 3823 3049
imp 6917 89
all 6918
imp 6919 89
+ 3075 112
= 6921 3065
+ 1186 51
= 169 6923
imp 6924 89
all 6925
imp 6926 89
imp 6927 643
all 6928
all 6929
s 3262
* 6931 5
s 6932
= 305 6933
imp 6934 89
all 6935
imp 6936 89
* 1 6933
+ 6938 127
= 17 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 6937 6944
imp 6945 89
imp 6946 89
imp 6930 6947
imp 6948 89
imp 6949 89
imp 407 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 1420
imp 6959 89
imp 6960 89
imp 3103 6961
imp 6962 89
imp 6963 89
imp 6922 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6920 6978
imp 6979 89
imp 6916 6980
imp 6981 89
imp 6982 5090
imp 6983 89
imp 6984 89
imp 3140 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
= 305 414
imp 6994 89
all 6995
imp 6996 89
imp 6997 191
= 2522 127
imp 6999 89
all 7000
imp 7001 89
= 2527 414
imp 1496 4378
imp 7004 89
imp 7005 89
imp 7003 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7002 7020
imp 7021 89
imp 6998 7022
imp 7023 89
imp 7024 1890
imp 7025 89
imp 7026 89
imp 1520 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
* 6661 1
= 112 7036
imp 7035 7037
imp 6993 7038
= 305 3078
imp 7040 89
all 7041
imp 7042 89
+ 3083 127
= 17 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7043 7049
imp 7050 89
imp 7051 89
imp 3074 7052
imp 7053 89
imp 7054 89
imp 407 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
s 3212
+ 7064 1
= 7065 3223
imp 7066 89
all 7067
imp 7068 89
imp 7069 191
= 3838 3212
imp 7071 89
all 7072
imp 7073 89
+ 3104 112
= 7075 3223
= 1194 3272
imp 7077 89
all 7078
imp 7079 89
+ 3277 306
= 17 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 7080 7086
imp 7087 89
imp 7088 89
imp 3269 7089
imp 7090 89
imp 7091 89
imp 407 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
+ 4029 51
= 169 7101
imp 7102 89
all 7103
imp 7104 89
imp 7105 643
all 7106
all 7107
s 3226
* 7109 5
s 7110
= 305 7111
imp 7112 89
all 7113
imp 7114 89
* 1 7111
+ 7116 127
= 17 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7115 7122
imp 7123 89
imp 7124 89
imp 7108 7125
imp 7126 89
imp 7127 89
imp 407 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 7136 1420
imp 7137 89
imp 7138 89
imp 7100 7139
imp 7140 89
imp 7141 89
imp 7076 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7074 7156
imp 7157 89
imp 7070 7158
imp 7159 89
imp 7160 2737
imp 7161 89
imp 7162 89
imp 7063 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
= 1194 471
imp 7172 89
all 7173
imp 7174 89
imp 7175 191
= 4022 306
imp 7177 89
all 7178
imp 7179 89
= 4027 471
imp 1689 4465
imp 7182 89
imp 7183 89
imp 7181 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7180 7198
imp 7199 89
imp 7176 7200
imp 7201 89
imp 7202 1890
imp 7203 89
imp 7204 89
imp 1713 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
* 3166 1
= 5 7214
imp 7213 7215
imp 7171 7216
all 7217
spec 3406 1 3666
spec 3405 112 7219
spec 7218 17 7220
spec 7039 5 7221
= 438 3065
imp 7223 89
all 7224
imp 7225 89
imp 7226 191
= 3823 112
imp 7228 89
all 7229
imp 7230 89
= 6921 408
imp 1362 6961
imp 7233 89
imp 7234 89
imp 7232 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7231 7249
imp 7250 89
imp 7227 7251
imp 7252 89
imp 7253 5090
imp 7254 89
imp 7255 89
imp 3140 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
subst 6710 6656 231 6702 6726
subst 6709 231 6656 7265 6728
subst 6710 193 1907 6667 7266
s 2500
+ 7268 1
= 7269 112
imp 7270 89
all 7271
imp 7272 89
imp 7273 191
= 113 2500
imp 7275 89
all 7276
imp 7277 89
= 1460 6124
+ 4029 1186
= 169 7280
imp 7281 89
all 7282
imp 7283 89
imp 7284 643
all 7285
all 7286
+ 1224 1195
s 7288
* 7289 5
s 7290
= 1194 7291
imp 7292 89
all 7293
imp 7294 89
* 1 7291
+ 7296 306
= 17 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7295 7302
imp 7303 89
imp 7304 89
imp 7287 7305
imp 7306 89
imp 7307 89
imp 407 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 1554
imp 7317 89
imp 7318 89
imp 7279 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7278 7333
imp 7334 89
imp 7274 7335
imp 7336 89
imp 7337 5090
imp 7338 89
imp 7339 89
imp 722 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
= 304 1
+ 51 112
= 1 3049
spec 4968 51 4969
refl 3052
law 7353
subst 7351 3052 7350 7352 7354
= 3049 1
+ 112 0
s 7357
s 2805
= 7359 193
add0 112
law 7361
refl 7358
law 7363
subst 7360 7357 112 7362 7364
addS 112 0
law 7366
subst 7356 7358 250 7365 7367
subst 7351 3052 250 7368 7354
subst 7349 3052 7350 7352 7369
subst 7349 7350 3052 7355 7370
+ 306 304
= 231 7372
imp 7373 89
all 7374
imp 7375 89
+ 51 1907
+ 127 250
= 7377 7378
imp 7376 7379
+ 7372 1
= 7381 51
imp 7382 89
all 7383
imp 7384 89
= 1907 0
imp 7385 7386
imp 7387 89
imp 7380 7388
imp 7389 89
imp 5843 643
all 7391
all 7392
= 305 5849
imp 7394 89
all 7395
imp 7396 89
+ 5854 127
= 17 7398
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 7397 7403
imp 7404 89
imp 7405 89
imp 7393 7406
imp 7407 89
imp 7408 89
imp 407 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 6210 89
all 7418
imp 7419 89
imp 7420 3464
+ 6209 1
= 7422 51
imp 7423 89
all 7424
imp 7425 89
imp 7426 191
imp 7427 89
imp 7421 7428
imp 7429 89
= 7 1170
imp 7431 89
all 7432
imp 7433 89
imp 7434 1454
+ 1469 112
= 7436 127
= 169 4172
imp 7438 89
all 7439
imp 7440 89
imp 7441 643
all 7442
all 7443
s 1196
* 7445 5
s 7446
= 305 7447
imp 7448 89
all 7449
imp 7450 89
* 1 7447
+ 7452 127
= 17 7453
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7451 7458
imp 7459 89
imp 7460 89
imp 7444 7461
imp 7462 89
imp 7463 89
imp 407 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 1526
imp 7473 89
imp 7474 89
imp 1800 7475
imp 7476 89
imp 7477 89
imp 7437 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 3831 7492
imp 7493 89
imp 7435 7494
imp 7495 89
imp 7496 89
imp 7430 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 1608
imp 7503 89
imp 7504 89
imp 7417 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 6292 5090
imp 7514 89
imp 7515 89
imp 2241 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 3469 89
all 7525
imp 7526 89
imp 7527 7373
+ 3468 1
= 7529 51
imp 7530 89
all 7531
imp 7532 89
imp 7533 191
imp 7534 89
imp 7528 7535
imp 7536 89
= 438 1170
imp 7538 89
all 7539
imp 7540 89
imp 7541 191
= 1171 112
imp 7543 89
all 7544
imp 7545 89
= 7436 408
imp 7472 1420
imp 7548 89
imp 7549 89
imp 1362 7550
imp 7551 89
imp 7552 89
imp 7547 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7546 7567
imp 7568 89
imp 7542 7569
imp 7570 89
imp 7571 5090
imp 7572 89
imp 7573 89
imp 2241 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7537 7582
imp 7524 7583
imp 6394 2737
imp 7585 89
imp 7586 89
imp 2062 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
= 438 1370
imp 7596 89
all 7597
imp 7598 89
imp 7599 191
= 3894 112
imp 7601 89
all 7602
imp 7603 89
= 6226 408
imp 6262 1420
imp 7606 89
imp 7607 89
imp 1362 7608
imp 7609 89
imp 7610 89
imp 7605 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7604 7625
imp 7626 89
imp 7600 7627
imp 7628 89
imp 7629 2737
imp 7630 89
imp 7631 89
imp 2062 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 3479 7640
imp 7595 7641
all 7642
+ 1327 408
= 231 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 5694
+ 7644 1
= 7650 51
imp 7651 89
all 7652
imp 7653 89
imp 7654 191
imp 7655 89
imp 7649 7656
imp 7657 89
imp 7658 2730
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 2737
imp 7664 89
imp 7665 89
imp 1956 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
= 231 2619
imp 7675 89
all 7676
imp 7677 89
+ 414 17
= 231 7679
imp 7678 7680
+ 2619 1
= 7682 51
imp 7683 89
all 7684
imp 7685 89
imp 7686 191
imp 7687 89
imp 7681 7688
imp 7689 89
imp 7690 2793
imp 7674 7691
all 7692
all 7693
spec 2798 127 3666
spec 7694 250 7695
spec 7643 17 7696
spec 7584 1907 7697
mp 7513 7698 3666
imp 7373 7537
= 8 3468
= 25 3463
imp 7702 89
all 7703
imp 7704 89
imp 7705 7701
= 3471 17
imp 7707 89
all 7708
imp 7709 89
imp 7710 191
imp 7711 89
imp 7706 7712
imp 7713 89
imp 7701 7714
all 7715
spec 3410 7378 3666
spec 7716 51 7717
spec 7700 1907 7718
+ 51 2130
= 7720 1
+ 51 4767
= 1 7372
= 7372 1
+ 127 7350
+ 306 4772
= 7726 1
= 7720 231
spec 5009 112 5010
refl 7377
law 7730
subst 7728 1907 4767 7729 7731
+ 306 231
+ 51 2614
= 7733 7734
+ 408 8
+ 5 1178
= 7736 7737
all 7738
spec 34 127 3666
spec 7739 51 7740
spec 7735 112 7741
subst 7727 7377 7722 7732 7742
= 7372 2614
refl 7378
law 7745
subst 7744 250 7350 7370 7746
subst 7724 7725 7722 7743 7747
subst 7723 7378 7722 7748 7746
subst 7721 7722 7378 7749 7732
mp 7379 7719 7750
mp 7390 7699 7751
subst 7348 250 3052 7371 7752
subst 7264 1907 6656 7267 7753
mp 6911 7222 7754
imp 2582 2737
imp 7756 89
imp 7757 89
imp 1397 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 5679 1608
imp 7767 89
imp 7768 89
imp 1520 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 4839 1608
imp 7778 89
imp 7779 89
imp 1520 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 2608 7788
imp 7777 7789
imp 6110 2737
imp 7791 89
imp 7792 89
imp 1713 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 2695 4905
imp 7801 7802
all 7803
spec 7694 112 7695
spec 7804 5 7805
spec 7790 1 7806
mp 7766 7807 3666
imp 2403 2608
= 8 2594
= 25 2505
imp 7811 89
all 7812
imp 7813 89
imp 7814 7810
= 2687 17
imp 7816 89
all 7817
imp 7818 89
imp 7819 191
imp 7820 89
imp 7815 7821
imp 7822 89
imp 7810 7823
all 7824
spec 3410 1907 3666
spec 7825 51 7826
spec 7809 1 7827
= 6674 1
subst 6664 1907 6656 7267 6666
subst 7829 6656 1907 7830 7265
mp 2336 7828 7831
mp 2416 7808 7832
mp 6780 7755 7833
subst 6655 6657 6653 6738 7834
mp 6654 3666 7835
intro 7836
gen 7837
mp 6650 6652 7838
intro 7839
dne 7840
mp 3580 3666 7841
intro 7842
= 1 6653
= 64 0
subst 4971 2340 0 3666 5004
spec 49 1 3666
subst 7845 0 2340 7846 7847
refl 3579
law 7849
subst 7844 3579 0 7848 7850
s 2594
+ 7852 1
= 7853 307
imp 7854 89
all 7855
imp 7856 89
imp 7857 191
= 1194 2594
imp 7859 89
all 7860
imp 7861 89
+ 1370 112
= 7863 5660
= 169 7288
imp 7865 89
all 7866
imp 7867 89
imp 7868 643
all 7869
all 7870
+ 1232 1327
s 7872
* 7873 5
s 7874
= 1194 7875
imp 7876 89
all 7877
imp 7878 89
* 1 7875
+ 7880 306
= 17 7881
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 7879 7886
imp 7887 89
imp 7888 89
imp 7871 7889
imp 7890 89
imp 7891 89
imp 407 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 6433 1420
imp 7901 89
imp 7902 89
imp 7900 7903
imp 7904 89
imp 7905 89
imp 7864 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7862 7920
imp 7921 89
imp 7858 7922
imp 7923 89
imp 7924 2737
imp 7925 89
imp 7926 89
imp 3462 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
s 1907
+ 7936 1
= 7937 250
imp 7938 89
all 7939
imp 7940 89
s 2130
+ 7942 1
= 7943 304
imp 7944 89
all 7945
imp 7946 89
s 2505
+ 7948 1
= 7949 409
imp 7950 89
all 7951
imp 7952 89
imp 7953 191
= 3333 2505
imp 7955 89
all 7956
imp 7957 89
= 3489 6091
+ 1186 1224
= 169 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 643
all 7965
all 7966
+ 1195 1232
s 7968
* 7969 5
s 7970
= 1194 7971
imp 7972 89
all 7973
imp 7974 89
* 1 7971
+ 7976 306
= 17 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7975 7982
imp 7983 89
imp 7984 89
imp 7967 7985
imp 7986 89
imp 7987 89
imp 407 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 3526 1420
imp 7997 89
imp 7998 89
imp 7996 7999
imp 8000 89
imp 8001 89
imp 7959 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 7958 8016
imp 8017 89
imp 7954 8018
imp 8019 89
imp 8020 1890
imp 8021 89
imp 8022 89
imp 7417 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 191
imp 7947 8032
= 7853 17
imp 8034 89
all 8035
imp 8036 89
= 7269 127
imp 8038 89
all 8039
imp 8040 89
imp 8041 191
= 128 2500
imp 8043 89
all 8044
imp 8045 89
= 1653 6124
imp 7316 1716
imp 8048 89
imp 8049 89
imp 8047 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8046 8064
imp 8065 89
imp 8042 8066
imp 8067 89
imp 8068 1890
imp 8069 89
imp 8070 89
imp 1643 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 8079 191
imp 8037 8080
all 8081
spec 3426 2340 3666
spec 8082 168 8083
spec 8033 5 8084
= 7 304
imp 8086 89
all 8087
imp 8088 89
spec 248 17 3666
subst 8089 0 2340 7846 8090
mp 7941 8085 8091
= 231 7378
imp 8093 89
all 8094
imp 8095 89
+ 51 2340
+ 112 168
= 8097 8098
imp 8096 8099
+ 7378 1
= 8101 51
imp 8102 89
all 8103
imp 8104 89
imp 8105 6646
imp 8106 89
imp 8100 8107
imp 8108 89
imp 7376 8093
imp 7385 191
imp 8111 89
imp 8110 8112
imp 8113 89
= 438 409
imp 8115 89
all 8116
imp 8117 89
imp 8118 191
= 3333 112
imp 8120 89
all 8121
imp 8122 89
= 3489 408
imp 1362 7999
imp 8125 89
imp 8126 89
imp 8124 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8123 8141
imp 8142 89
imp 8119 8143
imp 8144 89
imp 8145 1608
imp 8146 89
imp 8147 89
imp 7417 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8114 8156
imp 7513 8157
imp 6292 2737
imp 8159 89
imp 8160 89
imp 2241 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 7571 2737
imp 8170 89
imp 8171 89
imp 2241 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 7537 8180
imp 8169 8181
all 8182
+ 1184 408
= 231 8184
imp 8185 89
all 8186
imp 8187 89
+ 1083 306
= 231 8189
imp 8188 8190
+ 8184 1
= 8192 51
imp 8193 89
all 8194
imp 8195 89
imp 8196 191
imp 8197 89
imp 8191 8198
imp 8199 89
imp 8200 2730
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 2737
imp 8206 89
imp 8207 89
imp 1956 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
= 231 1653
imp 8217 89
all 8218
imp 8219 89
+ 408 17
= 231 8221
imp 8220 8222
+ 1653 1
= 8224 51
imp 8225 89
all 8226
imp 8227 89
imp 8228 191
imp 8229 89
imp 8223 8230
imp 8231 89
imp 8232 2793
imp 8216 8233
all 8234
all 8235
spec 2798 112 3666
spec 8236 168 8237
spec 8183 5 8238
spec 8158 2340 8239
mp 3567 8240 3666
imp 8093 8114
= 8 7372
= 25 3468
imp 8244 89
all 8245
imp 8246 89
imp 8247 8243
= 7529 17
imp 8249 89
all 8250
imp 8251 89
imp 8252 191
imp 8253 89
imp 8248 8254
imp 8255 89
imp 8243 8256
all 8257
spec 3410 8098 3666
spec 8258 51 8259
spec 8242 2340 8260
= 7377 1
+ 51 4773
= 1 7378
= 7378 1
+ 51 17
+ 112 8266
= 7725 1
= 7377 231
refl 8097
law 8270
subst 8269 2340 4773 4970 8271
+ 127 231
+ 51 128
= 8273 8274
+ 306 8
+ 5 2614
= 8276 8277
all 8278
spec 34 112 3666
spec 8279 51 8280
spec 8275 17 8281
subst 8268 8097 8263 8272 8282
= 7378 128
= 250 1
+ 1 112
= 113 8286
spec 15 17 3666
spec 8287 51 8288
= 1 3052
= 3052 1
+ 17 0
s 8292
= 7358 193
add0 17
law 8295
refl 8293
law 8297
subst 8294 8292 17 8296 8298
addS 17 0
law 8300
subst 8291 8293 168 8299 8301
refl 3166
law 8303
subst 8290 3166 168 8302 8304
subst 8285 3166 8266 8289 8305
refl 8098
law 8307
subst 8284 168 8266 8306 8308
subst 8265 8267 8263 8283 8309
subst 8264 8098 8263 8310 8308
subst 8262 8263 8098 8311 8272
mp 8099 8261 8312
mp 8109 8241 8313
mp 7935 8092 8314
subst 5557 0 3579 7851 8315
mp 3580 3666 8316
intro 8317
mp 6647 7843 8318
intro 8319
dne 8320
intro 8321
intro 8322
gen 8323
gen 8324
gen 8325
gen 8326
mp 3586 6645 8327
intro 8328
imp 687 89
all 8330
spec 1165 5 3666
* 1 0
mul0 1
law 8334
imp 1453 1905
imp 1520 1962
imp 8337 89
imp 8338 89
imp 1496 8339
imp 8340 89
imp 8341 89
imp 1461 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 1459 8356
imp 8357 89
imp 8336 8358
imp 8359 89
imp 3388 2736
imp 1956 8361
imp 5407 8362
all 8363
imp 4486 1608
imp 8365 89
imp 8366 89
imp 1713 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 1606 1738
imp 1397 8376
imp 8375 8377
all 8378
all 8379
= 4553 408
imp 8381 89
all 8382
imp 8383 89
imp 8384 191
= 1178 1184
imp 8386 89
all 8387
imp 8388 89
= 1183 1195
imp 4599 1585
imp 8391 89
imp 8392 89
imp 8390 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8389 8407
imp 8408 89
imp 8385 8409
imp 8410 89
imp 8411 1608
imp 8412 89
imp 8413 89
imp 1397 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
= 3894 127
imp 8423 89
all 8424
imp 8425 89
imp 8426 191
= 128 471
imp 8428 89
all 8429
imp 8430 89
= 1653 1327
imp 4375 1716
imp 8433 89
imp 8434 89
imp 8432 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8431 8449
imp 8450 89
imp 8427 8451
imp 8452 89
imp 8453 1738
imp 1643 8454
imp 8422 8455
all 8456
all 8457
all 8458
spec 1745 112 3666
spec 8459 17 8460
spec 8380 5 8461
spec 8364 1 8462
spec 1741 0 8463
mp 3603 8464 3666
mp 687 8465 3666
= 1194 5
imp 8467 89
all 8468
imp 8469 89
imp 8470 1905
= 8 306
imp 8472 89
all 8473
imp 8474 89
= 1907 471
imp 1689 1965
imp 8477 89
imp 8478 89
imp 8476 8479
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
imp 8475 8493
imp 8494 89
imp 8471 8495
imp 8496 89
imp 8470 8497
spec 1988 112 3666
spec 8498 17 8499
mp 1453 8500 3666
mp 8360 8466 8501
subst 5557 8333 0 8335 8502
mp 1454 3666 8503
intro 8504
gen 8505
mp 8331 8332 8506
intro 8507
dne 8508
intro 8509
intro 8510
gen 8511
gen 8512
gen 8513
mp 3427 8329 8514
intro 8515
imp 2396 89
all 8517
= 25 306
imp 8519 89
all 8520
imp 8521 89
imp 8522 822
= 2614 17
imp 8524 89
all 8525
imp 8526 89
imp 8527 191
imp 8528 89
imp 8523 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
spec 626 17 3666
spec 8534 5 8535
imp 1652 1456
= 2614 127
imp 8538 89
all 8539
imp 8540 89
imp 8541 191
imp 8542 89
imp 8537 8543
imp 8544 89
= 25 18
= 13 42
= 5 17
imp 8547 8548
spec 46 1 3666
spec 45 5 8550
spec 8549 17 8551
= 135 1
= 1 2340
refl 18
law 8555
subst 8554 18 112 3666 8556
mp 2392 3666 3666
intro 8558
intro 8559
mp 2395 3666 8560
intro 8561
dne 8562
spec 1457 5 3666
mp 2386 8564 3666
intro 8565
mp 1459 8563 8566
subst 8553 112 18 8557 8567
mp 8546 8552 8568
subst 8545 1 5 8569 3666
mp 2391 3666 8570
intro 8571
gen 8572
mp 8518 8536 8573
intro 8574
dne 8575
intro 8576
gen 8577
gen 8578
gen 8579
mp 3411 8516 8580
intro 8581
* 3049 5
= 17 8583
* 3212 17
= 112 8585
+ 3182 1
= 8587 3063
imp 8588 89
all 8589
imp 8590 89
imp 8591 191
= 3798 3065
imp 8593 89
all 8594
imp 8595 89
= 6827 3075
= 1194 6933
imp 8598 89
all 8599
imp 8600 89
+ 6938 306
= 17 8602
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 8601 8607
imp 8608 89
imp 8609 89
imp 6930 8610
imp 8611 89
imp 8612 89
imp 407 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8621 6879
imp 8622 89
imp 8623 89
imp 8597 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 8596 8638
imp 8639 89
imp 8592 8640
imp 8641 89
imp 8642 89
all 8643
+ 6788 1
= 8645 17
imp 8646 89
all 8647
imp 8648 89
imp 8649 191
= 25 3223
imp 8651 89
all 8652
imp 8653 89
= 1325 3104
= 1194 7111
imp 8656 89
all 8657
imp 8658 89
+ 7116 306
= 17 8660
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
imp 8659 8665
imp 8666 89
imp 8667 89
imp 7108 8668
imp 8669 89
imp 8670 89
imp 407 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 1423
imp 8680 89
imp 8681 89
imp 8655 8682
imp 8683 89
imp 8684 89
all 8685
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
imp 8654 8696
imp 8697 89
imp 8650 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
spec 2334 3212 3666
spec 8703 3049 8704
* 3063 112
= 127 8706
* 307 17
* 8708 1
* 409 112
* 8710 5
= 8711 1
* 1 307
* 17 8713
* 5 409
* 112 8715
= 8716 1
* 5 3063
* 17 8718
* 3065 127
= 1 8720
* 3065 1
* 17 3065
* 112 8723
= 8722 8724
= 1 127
imp 1175 1454
imp 1223 2708
imp 8728 89
imp 8729 89
imp 1185 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 1182 8744
imp 8745 89
imp 8727 8746
imp 8747 89
= 3333 1337
imp 8749 89
all 8750
imp 8751 89
+ 1342 408
= 17 8753
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 8752 8758
imp 8759 89
imp 8760 89
imp 1334 8761
imp 8762 89
imp 8763 89
imp 407 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
= 127 756
imp 4399 8773
imp 8772 8774
imp 5152 8775
imp 5253 5424
imp 8777 89
imp 8778 89
imp 1260 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 4486 5089
imp 1713 8788
imp 8787 8789
all 8790
= 5270 1327
imp 8792 89
all 8793
imp 8794 89
imp 8795 191
+ 1327 1
= 8797 1232
imp 8798 89
all 8799
imp 8800 89
+ 1224 112
= 8802 1186
= 305 5180
imp 8804 89
all 8805
imp 8806 89
+ 5185 127
= 17 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8807 8813
imp 8814 89
imp 8815 89
imp 5177 8816
imp 8817 89
imp 8818 89
imp 407 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 1420
imp 8828 89
imp 8829 89
imp 5316 8830
imp 8831 89
imp 8832 89
imp 8803 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8801 8847
imp 8848 89
imp 8796 8849
imp 8850 89
imp 8851 1608
imp 8852 89
imp 8853 89
imp 2552 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
imp 5139 1738
imp 2644 8863
imp 8862 8864
all 8865
all 8866
+ 1196 1
= 8868 408
imp 8869 89
all 8870
imp 8871 89
imp 8872 191
= 1178 1195
imp 8874 89
all 8875
imp 8876 89
= 1183 4029
v n21
= 169 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 643
all 8884
all 8885
s 5170
* 8887 5
s 8888
= 1194 8889
imp 8890 89
all 8891
imp 8892 89
* 1 8889
+ 8894 306
= 17 8895
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 8893 8900
imp 8901 89
imp 8902 89
imp 8886 8903
imp 8904 89
imp 8905 89
imp 407 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8914 1585
imp 8915 89
imp 8916 89
imp 8878 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8877 8931
imp 8932 89
imp 8873 8933
imp 8934 89
imp 8935 1608
imp 8936 89
imp 8937 89
imp 1397 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
= 5157 127
imp 8947 89
all 8948
imp 8949 89
imp 8950 191
= 128 1327
imp 8952 89
all 8953
imp 8954 89
= 1653 1224
imp 5205 1716
imp 8957 89
imp 8958 89
imp 8956 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8955 8973
imp 8974 89
imp 8951 8975
imp 8976 89
imp 8977 1738
imp 1643 8978
imp 8946 8979
all 8980
all 8981
all 8982
spec 1745 408 3666
spec 8983 306 8984
spec 8867 112 8985
spec 8791 17 8986
spec 8776 5 8987
mp 5101 8988 3666
mp 1932 8989 3666
mp 8748 8990 3666
refl 112
law 8992
subst 8726 112 69 8991 8993
* 3065 810
= 8995 1
* 5 5875
+ 6683 8997
= 1 8724
= 8724 1
+ 5 567
* 17 9001
* 17 414
+ 17 9003
* 112 9004
= 9005 1
* 17 567
+ 69 9007
* 112 9003
+ 810 9009
= 9010 1
+ 6683 9007
* 17 112
+ 9013 9009
+ 9013 1
= 9014 9015
= 9009 1
* 6683 408
* 9013 1
* 17 756
= 9019 9020
* 148 1
* 112 59
= 9022 9023
all 9024
spec 86 5 3666
spec 9025 17 9026
spec 9021 408 9027
* 69 408
* 810 414
* 1 414
= 9030 9031
= 756 518
spec 66 17 3666
spec 9033 5 9034
refl 9029
law 9036
subst 9032 69 6683 9035 9037
= 1 9030
* 810 1
* 112 70
= 9040 9041
* 127 5
* 9043 1
* 127 59
= 9044 9045
all 9046
spec 86 17 3666
spec 9047 5 9048
spec 9042 408 9049
subst 9039 9029 9007 9050 9037
subst 9017 9029 9018 9038 9051
subst 9017 9018 8997 9028 9052
refl 9012
law 9054
subst 9016 9007 8997 9053 9055
+ 1 9009
= 9010 9057
refl 9008
law 9059
subst 9058 69 6683 9035 9060
subst 9011 9012 8998 9056 9061
* 112 25
+ 810 756
= 9063 9064
* 127 8
* 127 1
+ 9043 9067
= 9066 9068
all 9069
spec 74 17 3666
spec 9070 5 9071
spec 9065 567 9072
subst 9006 9008 8998 9062 9073
= 8724 756
= 8723 1
+ 51 408
* 5 9077
+ 51 414
* 17 9079
= 9080 1
* 5 51
+ 9082 567
* 17 51
+ 9084 9003
+ 1 9003
= 9085 9086
spec 53 5 3666
refl 9083
law 9089
subst 9087 9082 5 9088 9090
* 17 231
+ 9084 70
= 9092 9093
* 112 8
+ 148 756
= 9095 9096
all 9097
spec 74 5 3666
spec 9098 51 9099
spec 9094 408 9100
subst 9081 9083 9001 9091 9101
= 8723 70
+ 1 414
= 2522 9104
spec 15 408 3666
spec 9105 51 9106
refl 8718
law 9108
subst 9103 3063 9077 9107 9109
subst 9076 9078 9001 9102 9110
refl 8719
law 9112
subst 9075 8718 9001 9111 9113
subst 9000 9002 8998 9074 9114
subst 8999 8719 8998 9115 9113
* 9077 6683
* 9079 9013
= 9118 1
* 51 6683
* 408 6683
+ 9120 9121
* 51 9013
* 414 9013
+ 9123 9124
= 9125 1
+ 6683 9121
+ 9013 9124
= 9128 9015
= 9124 1
* 5 5731
* 17 5741
= 9132 70
* 414 1
= 9134 9031
spec 66 408 3666
spec 9135 17 9136
refl 9131
law 9138
subst 9133 5731 5875 9137 9139
* 567 17
* 9003 1
* 17 9134
= 9142 9143
spec 9025 408 9026
spec 9144 17 9145
* 408 5
* 9147 17
* 414 17
* 9149 112
= 9150 518
spec 9135 5 9136
refl 9148
law 9153
subst 9151 9147 567 9152 9154
= 1 9150
* 9149 1
* 414 70
= 9157 9158
* 471 5
* 9160 1
* 471 59
= 9161 9162
all 9163
spec 86 408 3666
spec 9164 5 9165
spec 9159 17 9166
subst 9156 9148 9121 9167 9154
subst 9130 9148 9141 9155 9168
subst 9130 9141 9131 9146 9169
subst 9130 9131 8997 9140 9170
refl 9127
law 9172
subst 9129 9121 8997 9171 9173
+ 1 9124
= 9125 9175
spec 56 6683 3666
refl 9122
law 9178
subst 9176 9120 6683 9177 9179
subst 9126 9127 8998 9174 9180
* 9079 1
+ 55 9134
= 9182 9183
spec 6694 408 6695
spec 9184 6683 9185
subst 9119 9122 8998 9181 9186
* 9077 69
* 9079 810
= 9189 9182
refl 9188
law 9191
subst 9190 69 6683 9035 9192
* 1 810
= 8995 9194
* 3063 69
refl 9196
law 9197
subst 9195 3063 9077 9107 9198
subst 8996 9188 9117 9193 9199
subst 8996 9117 8998 9187 9200
subst 8996 8998 8719 9116 9201
subst 8725 69 112 8994 9202
refl 8706
law 9204
subst 8721 8706 8719 9203 9205
= 8716 756
= 8715 1
* 1 3212
= 8718 1
* 3063 5
* 3065 17
= 9212 1
= 1 8723
subst 9214 8718 9001 9111 9109
* 9077 5
* 9079 17
= 9217 1
+ 393 9147
+ 6682 9149
= 9220 1
+ 5 9147
+ 17 9149
= 9223 25
refl 9222
law 9225
subst 9224 9147 567 9152 9226
+ 1 9149
= 9220 9228
refl 9219
law 9230
subst 9229 393 5 6687 9231
subst 9221 9222 9001 9227 9232
spec 9184 5 9185
subst 9218 9219 9001 9233 9234
= 9212 6660
refl 9211
law 9237
subst 9236 3063 9077 9107 9238
subst 9213 9216 9001 9235 9239
subst 9213 9001 8718 9215 9240
= 1 9212
imp 4345 2421
imp 2552 2429
imp 9244 89
imp 9245 89
imp 4375 9246
imp 9247 89
imp 9248 89
imp 4351 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 4350 9263
imp 9264 89
imp 9243 9265
imp 9266 89
= 8645 3065
imp 9268 89
all 9269
imp 9270 89
imp 9271 191
= 3823 3223
imp 9273 89
all 9274
imp 9275 89
= 6921 3104
imp 8679 6961
imp 9278 89
imp 9279 89
imp 9277 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 9276 9294
imp 9295 89
imp 9272 9296
imp 9297 89
* 1 3063
= 9212 9299
imp 9298 9300
imp 9267 9301
imp 4432 1454
imp 4462 4066
imp 9304 89
imp 9305 89
imp 4438 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 4437 9320
imp 9321 89
imp 9303 9322
imp 9323 89
+ 3113 1
= 9325 3223
imp 9326 89
all 9327
imp 9328 89
imp 9329 191
= 3838 3112
imp 9331 89
all 9332
imp 9333 89
= 7075 3067
+ 4164 51
= 169 9336
imp 9337 89
all 9338
imp 9339 89
imp 9340 643
all 9341
all 9342
s 6923
* 9344 5
s 9345
= 1194 9346
imp 9347 89
all 9348
imp 9349 89
* 1 9346
+ 9351 306
= 17 9352
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 9350 9357
imp 9358 89
imp 9359 89
imp 9343 9360
imp 9361 89
imp 9362 89
imp 407 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 7139
imp 9372 89
imp 9373 89
imp 9335 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9334 9388
imp 9389 89
imp 9330 9390
imp 9391 89
* 3223 5
* 1 3065
= 9393 9394
imp 9392 9395
imp 9324 9396
all 9397
= 4553 112
imp 9399 89
all 9400
imp 9401 89
imp 9402 1454
= 113 1184
imp 9404 89
all 9405
imp 9406 89
= 1460 1195
imp 4599 1529
imp 9409 89
imp 9410 89
imp 9408 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9407 9425
imp 9426 89
imp 9403 9427
imp 9428 89
+ 3076 1
= 9430 3052
imp 9431 89
all 9432
imp 9433 89
imp 9434 191
= 3058 3075
imp 9436 89
all 9437
imp 9438 89
= 3064 3262
+ 4564 51
= 169 9441
imp 9442 89
all 9443
imp 9444 89
imp 9445 643
all 9446
all 9447
s 7101
* 9449 5
s 9450
= 1194 9451
imp 9452 89
all 9453
imp 9454 89
* 1 9451
+ 9456 306
= 17 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 9455 9462
imp 9463 89
imp 9464 89
imp 9448 9465
imp 9466 89
imp 9467 89
imp 407 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 3143
imp 9477 89
imp 9478 89
imp 9440 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9439 9493
imp 9494 89
imp 9435 9495
imp 9496 89
* 3112 5
= 9498 3167
imp 9497 9499
imp 9429 9500
all 9501
all 9502
spec 3173 408 3666
spec 9503 306 9504
spec 9398 5 9505
spec 9302 1 9506
mp 8748 9507 3666
mp 8642 9508 3666
subst 9242 9211 9209 9509 9238
subst 9210 9211 8718 9241 9510
* 1 306
+ 1 9512
= 1 8718
* 1 3858
= 9078 1
+ 52 9512
+ 1 567
= 9083 9518
spec 53 1 3666
refl 9517
law 9521
subst 9519 52 1 9520 9522
* 5 231
+ 9082 59
= 9524 9525
spec 74 1 3666
spec 73 51 9527
spec 9526 306 9528
subst 9516 9517 9513 9523 9529
= 8718 59
refl 9209
law 9532
subst 9531 3212 3858 3864 9533
subst 9210 9515 9513 9530 9534
subst 9514 9209 9513 9535 9533
= 8715 59
refl 8713
law 9538
subst 9537 307 3858 3881 9539
subst 9208 9515 9513 9530 9540
subst 9208 9513 9209 9536 9541
subst 9208 9209 8718 9511 9542
refl 8714
law 9544
subst 9207 8713 8718 9543 9545
subst 8717 8719 8706 9206 9546
* 17 306
* 1 9548
+ 6660 9549
= 1 8716
* 17 9513
* 112 9001
= 9553 1
* 17 9512
+ 70 9555
* 112 567
+ 148 9557
= 9558 1
+ 6660 9555
+ 3010 9557
+ 3010 1
= 9561 9562
= 9557 1
* 6660 306
* 3010 1
* 5 756
= 9566 9567
spec 86 1 3666
spec 85 17 9569
spec 9568 306 9570
* 70 306
* 148 408
= 9573 5762
spec 9033 1 9034
refl 9572
law 9576
subst 9574 70 6660 9575 9577
= 1 9573
spec 9047 1 9048
spec 9024 306 9580
subst 9579 9572 9555 9581 9577
subst 9564 9572 9565 9578 9582
subst 9564 9565 9549 9571 9583
refl 9560
law 9585
subst 9563 9555 9549 9584 9586
+ 1 9557
= 9558 9588
refl 9556
law 9590
subst 9589 70 6660 9575 9591
subst 9559 9560 9550 9587 9592
spec 9070 1 9071
spec 9097 9512 9594
subst 9554 9556 9550 9593 9595
subst 9207 8713 9513 9541 9545
subst 8717 9552 9550 9596 9597
subst 9551 8714 9550 9598 9545
+ 17 9548
* 9600 1
* 112 408
+ 112 9602
* 9603 5
= 9604 1
* 9548 1
+ 70 9606
* 9602 5
+ 148 9608
= 9609 1
+ 6660 9606
+ 3010 9608
= 9612 9562
= 9608 1
* 306 1
* 17 9615
* 112 9147
= 9617 756
spec 5763 1 5764
refl 9616
law 9620
subst 9618 9615 9512 9619 9621
* 9602 1
* 112 5761
= 9623 9624
spec 9047 306 9048
spec 9625 1 9626
subst 9614 9616 9555 9622 9627
subst 9614 9555 9549 9584 9628
refl 9611
law 9630
subst 9613 9606 9549 9629 9631
+ 1 9608
= 9609 9633
refl 9607
law 9635
subst 9634 70 6660 9575 9636
subst 9610 9611 9550 9632 9637
* 9603 1
+ 756 9623
= 9639 9640
+ 127 5
* 9642 1
+ 9067 59
= 9643 9644
all 9645
spec 80 17 3666
spec 9646 9548 9647
spec 9641 1 9648
subst 9605 9607 9550 9638 9649
= 8711 64
= 8710 1
* 3858 17
* 9077 112
= 9654 1
* 306 17
+ 6682 9656
* 51 112
* 408 112
+ 9658 9659
= 9660 1
+ 17 9656
+ 112 9659
= 9663 113
spec 5763 17 5764
refl 9662
law 9666
subst 9664 9656 9548 9665 9667
+ 1 9659
= 9660 9669
spec 56 17 3666
refl 9657
law 9672
subst 9670 6682 17 9671 9673
subst 9661 9662 9600 9668 9674
* 9077 1
+ 55 5761
= 9676 9677
spec 6694 306 6695
spec 9678 17 9679
subst 9655 9657 9600 9675 9680
= 8710 518
refl 8708
law 9683
subst 9682 307 3858 3881 9684
subst 9652 9653 9600 9681 9685
refl 8709
law 9687
subst 9651 8708 9600 9686 9688
subst 8712 9601 9550 9650 9689
subst 8712 9550 8714 9599 9690
subst 8712 8714 8706 9547 9691
* 1370 306
s 9693
+ 9694 1
= 9695 6790
imp 9696 89
all 9697
imp 9698 89
+ 6795 9693
= 17 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
imp 9699 9705
imp 9706 89
imp 9707 89
imp 6787 9708
imp 9709 89
imp 9710 89
imp 407 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 9392 5141
imp 9720 89
imp 9721 89
imp 7063 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
= 9430 3112
imp 9731 89
all 9732
imp 9733 89
imp 9734 191
+ 3112 1
= 9736 3075
imp 9737 89
all 9738
imp 9739 89
+ 3067 112
= 9741 3262
= 305 9346
imp 9743 89
all 9744
imp 9745 89
+ 9351 127
= 17 9747
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
imp 9746 9752
imp 9753 89
imp 9754 89
imp 9343 9755
imp 9756 89
imp 9757 89
imp 407 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 1420
imp 9767 89
imp 9768 89
imp 9476 9769
imp 9770 89
imp 9771 89
imp 9742 9772
imp 9773 89
imp 9774 89
all 9775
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
imp 9740 9786
imp 9787 89
imp 9735 9788
imp 9789 89
imp 9790 5424
imp 9791 89
imp 9792 89
imp 3297 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
* 1335 408
s 9802
+ 9803 1
= 9804 3115
imp 9805 89
all 9806
imp 9807 89
+ 3120 9802
= 17 9809
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 9808 9814
imp 9815 89
imp 9816 89
imp 3111 9817
imp 9818 89
imp 9819 89
imp 407 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
* 8710 1
= 306 9829
imp 9298 9830
imp 9828 9831
imp 9801 9832
+ 3270 1
= 9834 3075
imp 9835 89
all 9836
imp 9837 89
imp 9838 191
+ 3075 1
= 9840 3104
imp 9841 89
all 9842
imp 9843 89
+ 3262 112
= 9845 3226
+ 5170 51
= 169 9847
imp 9848 89
all 9849
imp 9850 89
imp 9851 643
all 9852
all 9853
s 9336
* 9855 5
s 9856
= 1194 9857
imp 9858 89
all 9859
imp 9860 89
* 1 9857
+ 9862 306
= 17 9863
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 9861 9868
imp 9869 89
imp 9870 89
imp 9854 9871
imp 9872 89
imp 9873 89
imp 407 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
= 305 9451
imp 9883 89
all 9884
imp 9885 89
+ 9456 127
= 17 9887
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
imp 9886 9892
imp 9893 89
imp 9894 89
imp 9448 9895
imp 9896 89
imp 9897 89
imp 407 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 1420
imp 9907 89
imp 9908 89
imp 9882 9909
imp 9910 89
imp 9911 89
imp 9846 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9844 9926
imp 9927 89
imp 9839 9928
imp 9929 89
= 471 59
imp 9931 89
imp 9930 9932
imp 9933 89
imp 9934 89
imp 6876 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 9392 5140
imp 7063 9944
imp 9943 9945
all 9946
+ 3234 1
= 9948 3104
imp 9949 89
all 9950
imp 9951 89
imp 9952 191
+ 3104 1
= 9954 3067
imp 9955 89
all 9956
imp 9957 89
+ 3226 112
= 9959 6923
+ 5281 51
= 169 9961
imp 9962 89
all 9963
imp 9964 89
imp 9965 643
all 9966
all 9967
s 9441
* 9969 5
s 9970
= 1194 9971
imp 9972 89
all 9973
imp 9974 89
* 1 9971
+ 9976 306
= 17 9977
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
imp 9975 9982
imp 9983 89
imp 9984 89
imp 9968 9985
imp 9986 89
imp 9987 89
imp 407 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
= 305 9857
imp 9997 89
all 9998
imp 9999 89
+ 9862 127
= 17 10001
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
imp 10000 10006
imp 10007 89
imp 10008 89
imp 9854 10009
imp 10010 89
imp 10011 89
imp 407 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 1420
imp 10021 89
imp 10022 89
imp 9996 10023
imp 10024 89
imp 10025 89
imp 9960 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 9958 10040
imp 10041 89
imp 9953 10042
imp 10043 89
imp 10044 1608
imp 10045 89
imp 10046 89
imp 6958 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 9790 1738
imp 3297 10056
imp 10055 10057
all 10058
all 10059
+ 6931 1
= 10061 408
imp 10062 89
all 10063
imp 10064 89
imp 10065 191
= 1178 3262
imp 10067 89
all 10068
imp 10069 89
= 1183 7101
+ 8879 51
= 169 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 643
all 10077
all 10078
s 9847
* 10080 5
s 10081
= 1194 10082
imp 10083 89
all 10084
imp 10085 89
* 1 10082
+ 10087 306
= 17 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10086 10093
imp 10094 89
imp 10095 89
imp 10079 10096
imp 10097 89
imp 10098 89
imp 407 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 10107 1585
imp 10108 89
imp 10109 89
imp 10071 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10070 10124
imp 10125 89
imp 10066 10126
imp 10127 89
imp 10128 1608
imp 10129 89
imp 10130 89
imp 1397 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
= 9834 127
imp 10140 89
all 10141
imp 10142 89
imp 10143 191
= 128 3104
imp 10145 89
all 10146
imp 10147 89
= 1653 3226
imp 9882 1716
imp 10150 89
imp 10151 89
imp 10149 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10148 10166
imp 10167 89
imp 10144 10168
imp 10169 89
imp 10170 1738
imp 1643 10171
imp 10139 10172
all 10173
all 10174
all 10175
spec 1745 3063 3666
spec 10176 3212 10177
spec 10060 127 10178
spec 9947 8708 10179
spec 9833 1 10180
mp 9730 10181 3666
imp 949 643
all 10183
all 10184
= 9804 3745
imp 10186 89
all 10187
imp 10188 89
+ 3750 9802
= 17 10190
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 10189 10195
imp 10196 89
imp 10197 89
imp 10185 10198
imp 10199 89
imp 10200 89
imp 407 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
subst 3865 3212 3858 3864 3879
subst 3860 3858 3212 10210 3881
= 438 1337
imp 10212 89
all 10213
imp 10214 89
+ 1342 112
= 17 10216
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 10215 10221
imp 10222 89
imp 10223 89
imp 1334 10224
imp 10225 89
imp 10226 89
imp 407 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
* 1335 112
s 10236
+ 10237 1
= 10238 2216
imp 10239 89
all 10240
imp 10241 89
+ 2221 10236
= 17 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
imp 10242 10248
imp 10249 89
imp 10250 89
imp 2213 10251
imp 10252 89
imp 10253 89
imp 407 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10235 10262
spec 1161 306 3666
spec 10263 17 10264
mp 1932 10265 3666
subst 10209 307 3212 10211 10266
mp 9719 10182 10267
mp 8642 10268 3666
subst 3917 8709 8706 9692 10269
mp 8707 3666 10270
intro 10271
gen 10272
mp 8644 8705 10273
intro 10274
dne 10275
mp 8586 3666 10276
intro 10277
gen 10278
mp 5038 5074 10279
intro 10280
dne 10281
mp 8584 3666 10282
intro 10283
gen 10284
mp 5035 5036 10285
intro 10286
dne 10287
intro 10288
intro 10289
gen 10290
gen 10291
gen 10292
gen 10293
mp 3407 8582 10294
intro 10295
* 3049 17
= 10297 1
* 304 17
= 10299 1
* 5 250
= 10301 1
+ 1 6660
* 5 3052
= 1 10304
= 10304 1
* 1 8266
* 5 7350
= 10308 1
+ 52 6660
+ 9082 3010
+ 1 3010
= 10311 10312
refl 10310
law 10314
subst 10313 52 1 9520 10315
spec 9526 17 9528
subst 10309 10310 10303 10316 10317
= 10304 59
refl 3167
law 10320
subst 10319 3166 8266 8289 10321
subst 10306 10307 10303 10318 10322
subst 10305 3167 10303 10323 10321
= 10301 59
refl 3041
law 10326
subst 10325 168 8266 8306 10327
subst 10302 10307 10303 10318 10328
subst 10302 10303 3167 10324 10329
imp 1647 2421
imp 1689 2432
imp 10332 89
imp 10333 89
imp 1654 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 1652 10348
imp 10349 89
imp 10331 10350
imp 10351 89
imp 2092 191
imp 2129 2065
imp 10354 89
imp 10355 89
imp 2094 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 311 10370
imp 10371 89
imp 10353 10372
imp 10373 89
* 1 250
= 10299 10375
imp 10374 10376
imp 10352 10377
imp 3337 1454
imp 3367 2647
imp 10380 89
imp 10381 89
imp 3343 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 3342 10396
imp 10397 89
imp 10379 10398
imp 10399 89
s 409
+ 10401 1
= 10402 307
imp 10403 89
all 10404
imp 10405 89
imp 10406 191
= 1194 409
imp 10408 89
all 10409
imp 10410 89
= 7863 1335
= 1194 3501
imp 10413 89
all 10414
imp 10415 89
+ 3506 306
= 17 10417
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 10416 10422
imp 10423 89
imp 10424 89
imp 3498 10425
imp 10426 89
imp 10427 89
imp 407 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 7903
imp 10437 89
imp 10438 89
imp 10412 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10411 10453
imp 10454 89
imp 10407 10455
imp 10456 89
* 1 304
= 491 10458
imp 10457 10459
imp 10400 10460
all 10461
imp 7546 1454
= 113 414
imp 10464 89
all 10465
imp 10466 89
= 1460 1184
imp 1223 1529
imp 10469 89
imp 10470 89
imp 10468 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10467 10485
imp 10486 89
imp 10463 10487
imp 10488 89
+ 3435 1
= 10490 250
imp 10491 89
all 10492
imp 10493 89
imp 10494 191
= 2205 1469
= 1194 7447
imp 10497 89
all 10498
imp 10499 89
+ 7452 306
= 17 10501
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
imp 10500 10506
imp 10507 89
imp 10508 89
imp 7444 10509
imp 10510 89
imp 10511 89
imp 407 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 2244
imp 10521 89
imp 10522 89
imp 10496 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
imp 7541 10537
imp 10538 89
imp 10495 10539
imp 10540 89
= 1268 3041
imp 10541 10542
imp 10489 10543
all 10544
all 10545
spec 3047 112 3666
spec 10546 17 10547
spec 10462 5 10548
spec 10378 1 10549
mp 1550 10550 3666
= 2088 5
imp 10552 89
all 10553
imp 10554 89
imp 10555 1454
= 8 307
imp 10557 89
all 10558
imp 10559 89
= 1907 1370
imp 1956 1526
imp 10562 89
imp 10563 89
imp 2129 10564
imp 10565 89
imp 10566 89
imp 10561 10567
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10560 10581
imp 10582 89
imp 10556 10583
imp 10584 89
= 1 250
refl 168
law 10587
subst 10586 168 8266 8306 10588
subst 8291 8266 168 10589 8289
= 7 3049
imp 10591 89
all 10592
imp 10593 89
imp 10594 1454
= 3616 5
imp 10596 89
all 10597
imp 10598 89
+ 3065 112
= 10600 127
imp 7063 1526
imp 10602 89
imp 10603 89
imp 1800 10604
imp 10605 89
imp 10606 89
imp 10601 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
imp 10599 10621
imp 10622 89
imp 10595 10623
imp 10624 89
= 1 304
refl 250
law 10627
subst 10626 250 7350 7370 10628
subst 7356 7350 250 10629 7352
subst 10625 3052 250 10630 3666
subst 10585 3166 168 10590 10631
mp 3039 10551 10632
subst 10300 3041 3167 10330 10633
+ 5 3010
= 1 10299
* 7350 5
* 4772 17
= 10638 1
+ 393 148
+ 6682 146
= 10641 1
+ 5 148
+ 17 146
= 10644 25
* 1 127
= 9067 10646
spec 66 112 3666
spec 10647 5 10648
refl 10643
law 10650
subst 10645 148 3010 10649 10651
+ 1 146
= 10641 10653
refl 10640
law 10655
subst 10654 393 5 6687 10656
subst 10642 10643 10635 10652 10657
* 4772 1
+ 55 9067
= 10659 10660
spec 6694 112 6695
spec 10661 5 10662
subst 10639 10640 10635 10658 10663
= 10299 6660
refl 3040
law 10666
subst 10665 250 7350 7370 10667
subst 10300 10637 10635 10664 10668
subst 10636 3040 10635 10669 10667
= 10297 6660
refl 3165
law 10672
subst 10671 3052 7350 7352 10673
subst 10298 10637 10635 10664 10674
subst 10298 10635 3040 10670 10675
subst 10298 3040 3167 10634 10676
intro 10677
intro 10678
gen 10679
gen 10680
gen 10681
gen 10682
mp 3174 10296 10683
intro 10684
imp 1453 89
imp 8470 89
imp 10687 8475
spec 730 112 3666
spec 10688 17 10689
mp 10686 10690 3666
= 10299 10301
= 438 1372
imp 10693 89
all 10694
imp 10695 89
+ 1377 112
= 17 10697
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 10696 10702
imp 10703 89
imp 10704 89
imp 1369 10705
imp 10706 89
imp 10707 89
imp 407 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
spec 1165 127 3666
* 307 112
* 17 304
= 10720 10721
* 409 127
* 112 307
= 10723 10724
* 1170 306
* 127 409
= 10726 10727
= 69 193
imp 10729 89
all 10730
= 59 0
imp 10732 89
spec 198 59 3666
= 0 59
= 0 1
imp 10736 89
imp 235 10737
spec 189 0 3666
spec 10738 59 10739
= 231 148
imp 10741 89
all 10742
imp 10743 89
imp 235 10744
imp 931 10745
spec 754 5 3666
spec 10746 1 10747
= 438 1471
imp 10749 89
all 10750
imp 10751 89
+ 1476 112
= 17 10753
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
imp 10752 10758
imp 10759 89
imp 10760 89
imp 1468 10761
imp 10762 89
imp 10763 89
imp 407 10764
imp 10765 89
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
imp 10772 235
spec 1168 408 3666
spec 10773 5 10774
mp 1520 10775 3666
mp 747 10748 10776
= 438 1775
imp 10778 89
all 10779
imp 10780 89
+ 1780 112
= 17 10782
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
imp 10781 10787
imp 10788 89
imp 10789 89
imp 1773 10790
imp 10791 89
imp 10792 89
imp 407 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10801 235
spec 1168 112 3666
spec 10802 1 10803
mp 1294 10804 3666
mp 235 10777 10805
mp 751 10740 10806
= 1 69
refl 59
law 10809
subst 10808 59 0 3666 10810
mp 10735 10807 10811
intro 10812
mp 10733 10734 10813
* 1370 408
* 306 1170
= 10815 10816
* 10815 193
* 10816 193
= 10818 10819
* 1335 414
* 10821 193
* 408 1370
* 10823 193
= 10822 10824
= 10821 10823
imp 10825 10826
* 1469 471
* 10828 193
= 10829 221
= 10828 5
imp 10830 10831
all 10832
spec 229 10815 3666
spec 10833 10816 10834
spec 10827 1 10835
* 10821 1
* 10823 1
= 10837 10838
* 10821 810
= 10840 1
* 1370 9029
* 10816 69
* 1335 9030
= 10844 1
* 1370 112
* 1335 127
= 10847 1
* 1170 17
* 10849 5
* 10850 306
* 10846 17
* 10852 408
= 10853 1
* 5 9548
* 306 414
* 17 10856
* 5 10857
+ 10855 10858
* 10823 810
= 1 10860
= 10860 1
+ 306 10856
* 10863 6683
* 408 471
+ 408 10865
* 10866 9013
= 10867 1
* 306 6683
* 10856 6683
+ 10869 10870
* 408 9013
* 10865 9013
+ 10872 10873
= 10874 1
+ 10855 10870
* 17 9602
+ 10877 10873
+ 10877 1
= 10878 10879
= 10873 1
* 5 9003
* 306 10882
* 112 471
* 17 10884
* 408 10885
= 10886 1
* 306 9003
* 5 10888
* 408 10884
* 17 10890
= 10891 70
= 10890 1
* 9548 414
spec 9625 414 9626
* 9656 414
* 9659 471
* 1 471
= 10897 10898
refl 10896
law 10900
subst 10899 9656 9548 9665 10901
= 1 10897
* 9659 1
* 408 756
= 10904 10905
* 414 5
* 10907 1
* 414 59
= 10908 10909
all 10910
spec 86 306 3666
spec 10911 17 10912
spec 10906 414 10913
subst 10903 10896 10888 10914 10901
subst 10893 10896 10894 10902 10915
subst 10893 10894 10857 10895 10916
refl 10889
law 10918
subst 10892 10888 10857 10917 10919
* 2862 9003
* 5875 1
* 17 5761
= 10922 10923
spec 9025 306 9026
spec 10924 9003 10925
* 5753 9003
* 5731 10884
* 1 10884
= 10928 10929
refl 10927
law 10931
subst 10930 5753 2862 5765 10932
= 1 10928
* 5731 1
* 408 70
= 10935 10936
spec 10911 5 10912
spec 10937 9003 10938
subst 10934 10927 10883 10939 10932
subst 10887 10927 10921 10933 10940
subst 10887 10921 10889 10926 10941
subst 10887 10889 10858 10920 10942
* 414 6683
* 306 10944
* 471 9013
* 408 10946
= 10947 5761
= 10946 1
* 5 9149
* 471 112
* 17 10951
= 10952 70
* 471 1
= 10954 10898
spec 66 414 3666
spec 10955 17 10956
refl 10950
law 10958
subst 10953 9149 9003 10957 10959
* 415 17
* 17 471
* 10962 1
* 17 10954
= 10963 10964
spec 9025 414 9026
spec 10965 17 10966
* 10907 17
* 6056 112
= 10969 518
spec 10955 5 10956
refl 10968
law 10972
subst 10970 10907 415 10971 10973
= 1 10969
* 6056 1
* 471 70
= 10976 10977
* 1083 5
* 10979 1
* 1083 59
= 10980 10981
all 10982
spec 86 414 3666
spec 10983 5 10984
spec 10978 17 10985
subst 10975 10968 10944 10986 10973
subst 10949 10968 10961 10974 10987
subst 10949 10961 10950 10967 10988
subst 10949 10950 10882 10960 10989
refl 10945
law 10991
subst 10948 10944 10882 10990 10992
* 10865 1
* 408 10954
= 10994 10995
spec 10911 414 10912
spec 10996 6683 10997
subst 10881 10945 10883 10993 10998
subst 10881 10883 10858 10943 10999
refl 10876
law 11001
subst 10880 10870 10858 11000 11002
+ 1 10873
= 10874 11004
= 10872 1
* 5 9656
* 17 9659
= 11008 70
refl 11007
law 11010
subst 11009 9656 9548 9665 11011
* 2862 17
spec 10924 17 10925
* 5753 17
* 5731 112
= 11016 518
refl 11015
law 11018
subst 11017 5753 2862 5765 11019
= 1 11016
spec 10937 17 10938
subst 11021 11015 10869 11022 11019
subst 11006 11015 11013 11020 11023
subst 11006 11013 11007 11014 11024
subst 11006 11007 10855 11012 11025
refl 10871
law 11027
subst 11005 10869 10855 11026 11028
subst 10875 10876 10859 11003 11029
* 10866 1
+ 5761 10994
= 11031 11032
+ 414 5
* 11034 1
+ 9134 59
= 11035 11036
all 11037
spec 80 306 3666
spec 11038 10856 11039
spec 11033 6683 11040
subst 10868 10871 10859 11030 11041
* 10863 69
* 10866 810
= 11044 11031
refl 11043
law 11046
subst 11045 69 6683 9035 11047
= 10860 9194
= 10823 1
* 306 9079
+ 51 471
* 408 11052
= 11053 1
* 306 51
+ 11055 10856
* 408 51
+ 11057 10865
+ 1 10865
= 11058 11059
spec 53 306 3666
refl 11056
law 11062
subst 11060 11055 306 11061 11063
* 408 231
+ 11057 5761
= 11065 11066
* 414 8
+ 10907 9134
= 11068 11069
all 11070
spec 74 306 3666
spec 11071 51 11072
spec 11067 414 11073
subst 11054 11056 10863 11064 11074
= 10823 5761
= 1370 1
+ 1 471
= 4022 11078
spec 15 414 3666
spec 11079 51 11080
= 1 3223
= 3223 1
s 5562
+ 471 0
s 11085
= 11086 193
add0 414
law 11088
refl 11084
law 11090
subst 11087 5562 414 11089 11091
addS 414 0
law 11093
subst 11083 11084 1170 11092 11094
refl 3065
law 11096
subst 11082 3065 1170 11095 11097
subst 11077 3065 9079 11081 11098
refl 10816
law 11100
subst 11076 1170 9079 11099 11101
subst 11050 11051 10863 11075 11102
refl 10843
law 11104
subst 11049 10816 10863 11103 11105
subst 10862 11043 10864 11048 11106
subst 10862 10864 10859 11042 11107
subst 10861 10843 10859 11108 11105
+ 6683 10882
* 11110 306
+ 9013 10885
* 11112 408
= 11113 1
* 6683 306
* 10882 306
+ 11115 11116
* 9013 408
* 10885 408
+ 11118 11119
= 11120 1
+ 10855 11116
+ 10877 11119
= 11123 10879
= 11119 1
* 9003 306
* 5 11126
* 10884 408
* 17 11128
= 11129 70
= 11128 1
* 414 306
* 17 11132
* 471 408
* 112 11134
= 11135 756
spec 10955 306 10956
refl 11133
law 11138
subst 11136 11132 10856 11137 11139
* 10884 1
* 112 10954
= 11141 11142
spec 9047 414 9048
spec 11143 306 11144
subst 11131 11133 10857 11140 11145
refl 11127
law 11147
subst 11130 11126 10857 11146 11148
* 10885 1
* 17 11141
= 11150 11151
spec 9025 9003 9026
spec 11152 306 11153
subst 11125 11127 10858 11149 11154
refl 11122
law 11156
subst 11124 11116 10858 11155 11157
+ 1 11119
= 11120 11159
spec 9021 306 9027
refl 11117
law 11162
subst 11160 11115 10855 11161 11163
subst 11121 11122 10859 11158 11164
* 11112 1
+ 9019 11150
= 11166 11167
* 112 127
+ 11169 5
* 11170 1
* 11169 1
+ 11172 59
= 11171 11173
all 11174
spec 80 6683 3666
spec 11175 10882 11176
spec 11168 306 11177
subst 11114 11117 10859 11165 11178
= 10853 5762
= 10852 1
* 9004 5
+ 112 10884
* 11183 17
= 11184 1
* 9003 5
+ 69 11186
* 10884 17
+ 810 11188
= 11189 1
+ 6683 11186
+ 9013 11188
= 11192 9015
= 11188 1
* 17 415
* 112 10962
= 11196 1
* 6683 414
spec 9021 414 9027
* 69 414
* 810 471
= 11201 10898
refl 11200
law 11203
subst 11202 69 6683 9035 11204
= 1 11201
spec 9042 414 9049
subst 11206 11200 11195 11207 11204
subst 11197 11200 11198 11205 11208
subst 11197 11198 10882 11199 11209
* 17 10907
* 112 6056
= 11212 756
refl 11211
law 11214
subst 11213 10907 415 10971 11215
spec 11143 5 11144
subst 11194 11211 11195 11216 11217
subst 11194 11195 10882 11210 11218
refl 11191
law 11220
subst 11193 11186 10882 11219 11221
+ 1 11188
= 11189 11223
refl 11187
law 11225
subst 11224 69 6683 9035 11226
subst 11190 11191 11110 11222 11227
* 11183 1
+ 756 11141
= 11229 11230
spec 9646 9003 9647
spec 11231 5 11232
subst 11185 11187 11110 11228 11233
= 10852 6660
= 10846 1
* 11052 112
= 11237 1
+ 9658 10951
= 11239 1
+ 112 10951
= 11241 113
refl 9223
law 11243
subst 11242 9149 9003 10957 11244
+ 1 10951
= 11239 11246
refl 9220
law 11248
subst 11247 6682 17 9671 11249
subst 11240 9223 9004 11245 11250
* 11052 1
+ 55 10954
= 11252 11253
spec 6694 414 6695
spec 11254 17 11255
subst 11238 9220 9004 11251 11256
= 10846 518
refl 10849
law 11259
subst 11258 1170 9079 11099 11260
subst 11236 9217 9004 11257 11261
refl 10850
law 11263
subst 11235 10849 9004 11262 11264
subst 11181 11182 11110 11234 11265
refl 10851
law 11267
subst 11180 10850 11110 11266 11268
subst 10854 11111 10859 11179 11269
subst 10854 10859 10843 11109 11270
= 1 10853
* 1469 306
s 11273
+ 11274 1
= 11275 2037
imp 11276 89
all 11277
imp 11278 89
+ 2042 11273
= 17 11280
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 11279 11285
imp 11286 89
imp 11287 89
imp 2034 11288
imp 11289 89
imp 11290 89
imp 407 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
* 1662 408
s 11300
+ 11301 1
= 11302 2104
imp 11303 89
all 11304
imp 11305 89
+ 2109 11300
= 17 11307
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 11306 11312
imp 11313 89
imp 11314 89
imp 2101 11315
imp 11316 89
imp 11317 89
imp 407 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
+ 1170 127
= 11327 1370
+ 2214 1
= 11329 1370
imp 11330 89
all 11331
imp 11332 89
= 306 0
imp 11333 11334
= 3894 1335
imp 11336 89
all 11337
imp 11338 89
= 6226 1233
= 1194 6339
imp 11341 89
all 11342
imp 11343 89
+ 6344 306
= 17 11345
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
imp 11344 11350
imp 11351 89
imp 11352 89
imp 6336 11353
imp 11354 89
imp 11355 89
imp 407 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
* 59 1083
= 11365 17
imp 11366 89
imp 1294 11367
imp 11368 89
imp 11369 89
imp 6262 11370
imp 11371 89
imp 11372 89
imp 11364 11373
imp 11374 89
imp 11375 89
imp 11340 11376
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
imp 11339 11390
imp 11391 89
imp 11335 11392
imp 11393 89
+ 2035 1
= 11395 1335
imp 11396 89
all 11397
imp 11398 89
= 408 0
imp 11399 11400
= 4428 1469
imp 11402 89
all 11403
imp 11404 89
= 6328 1196
= 1194 6469
imp 11407 89
all 11408
imp 11409 89
+ 6474 306
= 17 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11410 11416
imp 11417 89
imp 11418 89
imp 6466 11419
imp 11420 89
imp 11421 89
imp 407 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
* 59 1184
= 11431 17
imp 11432 89
imp 1294 11433
imp 11434 89
imp 11435 89
imp 6364 11436
imp 11437 89
imp 11438 89
imp 11430 11439
imp 11440 89
imp 11441 89
imp 11406 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 11405 11456
imp 11457 89
imp 11401 11458
imp 11459 89
+ 1370 306
= 11461 1335
* 1233 414
s 11463
+ 11464 1
= 11465 3501
imp 11466 89
all 11467
imp 11468 89
+ 3506 11463
= 17 11470
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
imp 11469 11475
imp 11476 89
imp 11477 89
imp 3498 11478
imp 11479 89
imp 11480 89
imp 407 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
* 10846 1
* 11490 408
= 11491 10847
imp 10716 11492
imp 11326 11493
imp 11489 11494
imp 11462 11495
imp 11460 11496
+ 2102 1
= 11498 1469
imp 11499 89
all 11500
imp 11501 89
= 414 0
imp 11502 11503
= 4553 1662
imp 11505 89
all 11506
imp 11507 89
= 6458 3491
= 169 8887
imp 11510 89
all 11511
imp 11512 89
imp 11513 643
all 11514
all 11515
s 5178
* 11517 5
s 11518
= 1194 11519
imp 11520 89
all 11521
imp 11522 89
* 1 11519
+ 11524 306
= 17 11525
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11523 11530
imp 11531 89
imp 11532 89
imp 11516 11533
imp 11534 89
imp 11535 89
imp 407 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
* 59 1327
= 11545 17
imp 11546 89
imp 1294 11547
imp 11548 89
imp 11549 89
imp 6494 11550
imp 11551 89
imp 11552 89
imp 11544 11553
imp 11554 89
imp 11555 89
imp 11509 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 11508 11570
imp 11571 89
imp 11504 11572
imp 11573 89
+ 1335 408
= 11575 1469
* 1196 471
s 11577
+ 11578 1
= 11579 7447
imp 11580 89
all 11581
imp 11582 89
+ 7452 11577
= 17 11584
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
imp 11583 11589
imp 11590 89
imp 11591 89
imp 7444 11592
imp 11593 89
imp 11594 89
imp 407 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
* 59 414
= 11604 11273
imp 10235 11605
imp 3526 11606
imp 11603 11607
imp 11576 11608
imp 11574 11609
all 11610
+ 3499 1
= 11612 1662
imp 11613 89
all 11614
imp 11615 89
= 471 0
imp 11616 11617
= 5157 1233
imp 11619 89
all 11620
imp 11621 89
+ 3491 112
= 11623 4172
s 5281
= 169 11625
imp 11626 89
all 11627
imp 11628 89
imp 11629 643
all 11630
all 11631
s 5289
* 11633 5
s 11634
= 1194 11635
imp 11636 89
all 11637
imp 11638 89
* 1 11635
+ 11640 306
= 17 11641
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
imp 11639 11646
imp 11647 89
imp 11648 89
imp 11632 11649
imp 11650 89
imp 11651 89
imp 407 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
= 305 11519
imp 11661 89
all 11662
imp 11663 89
+ 11524 127
= 17 11665
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
imp 11664 11670
imp 11671 89
imp 11672 89
imp 11516 11673
imp 11674 89
imp 11675 89
imp 407 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
* 59 1232
= 11685 17
imp 11686 89
imp 1294 11687
imp 11688 89
imp 11689 89
imp 11684 11690
imp 11691 89
imp 11692 89
imp 11660 11693
imp 11694 89
imp 11695 89
imp 11624 11696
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
imp 11707 89
all 11708
imp 11709 89
imp 11622 11710
imp 11711 89
imp 11618 11712
imp 11713 89
+ 1469 414
= 11715 1662
= 1194 6237
imp 11717 89
all 11718
imp 11719 89
+ 6242 306
= 17 11721
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
imp 11720 11726
imp 11727 89
imp 11728 89
imp 6234 11729
imp 11730 89
imp 11731 89
imp 407 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 10772 1296
imp 7472 11741
imp 11740 11742
imp 11716 11743
imp 11714 11744
all 11745
all 11746
+ 7445 1
= 11748 1233
imp 11749 89
all 11750
imp 11751 89
= 1083 0
imp 11752 11753
= 5270 1196
imp 11755 89
all 11756
imp 11757 89
+ 4172 112
= 11759 4572
s 8879
= 169 11761
imp 11762 89
all 11763
imp 11764 89
imp 11765 643
all 11766
all 11767
s 8887
* 11769 5
s 11770
= 1194 11771
imp 11772 89
all 11773
imp 11774 89
* 1 11771
+ 11776 306
= 17 11777
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 11775 11782
imp 11783 89
imp 11784 89
imp 11768 11785
imp 11786 89
imp 11787 89
imp 407 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
= 305 11635
imp 11797 89
all 11798
imp 11799 89
+ 11640 127
= 17 11801
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
imp 11800 11806
imp 11807 89
imp 11808 89
imp 11632 11809
imp 11810 89
imp 11811 89
imp 407 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
* 59 1195
= 11821 17
imp 11822 89
imp 1294 11823
imp 11824 89
imp 11825 89
imp 11820 11826
imp 11827 89
imp 11828 89
imp 11796 11829
imp 11830 89
imp 11831 89
imp 11760 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 11758 11846
imp 11847 89
imp 11754 11848
imp 11849 89
imp 1294 11366
imp 6262 11851
imp 11364 11852
imp 11340 11853
imp 11850 11854
all 11855
all 11856
all 11857
+ 6235 1
= 11859 1196
imp 11860 89
all 11861
imp 11862 89
imp 11863 1176
= 8868 3491
imp 11865 89
all 11866
imp 11867 89
+ 4572 112
= 11869 5178
v n22
s 11871
= 169 11872
imp 11873 89
all 11874
imp 11875 89
imp 11876 643
all 11877
all 11878
s 11625
* 11880 5
s 11881
= 1194 11882
imp 11883 89
all 11884
imp 11885 89
* 1 11882
+ 11887 306
= 17 11888
imp 11889 89
all 11890
imp 11891 89
imp 11892 89
imp 11886 11893
imp 11894 89
imp 11895 89
imp 11879 11896
imp 11897 89
imp 11898 89
imp 407 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
= 305 11771
imp 11908 89
all 11909
imp 11910 89
+ 11776 127
= 17 11912
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 11911 11917
imp 11918 89
imp 11919 89
imp 11768 11920
imp 11921 89
imp 11922 89
imp 407 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11931 1300
imp 11932 89
imp 11933 89
imp 11907 11934
imp 11935 89
imp 11936 89
imp 11870 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 11868 11951
imp 11952 89
imp 11864 11953
imp 11954 89
imp 6364 1400
imp 11430 11956
imp 11406 11957
imp 11955 11958
all 11959
all 11960
all 11961
all 11962
+ 6337 1
= 11964 408
imp 11965 89
all 11966
imp 11967 89
imp 11968 1176
= 1178 4172
imp 11970 89
all 11971
imp 11972 89
= 1183 5289
v n23
s 11975
= 169 11976
imp 11977 89
all 11978
imp 11979 89
imp 11980 643
all 11981
all 11982
s 11761
* 11984 5
s 11985
= 1194 11986
imp 11987 89
all 11988
imp 11989 89
* 1 11986
+ 11991 306
= 17 11992
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
imp 11990 11997
imp 11998 89
imp 11999 89
imp 11983 12000
imp 12001 89
imp 12002 89
imp 407 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 12011 1303
imp 12012 89
imp 12013 89
imp 11974 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 11973 12028
imp 12029 89
imp 11969 12030
imp 12031 89
= 1325 3491
imp 11544 1401
imp 12033 12034
imp 12032 12035
all 12036
all 12037
all 12038
all 12039
all 12040
spec 1410 1370 3666
spec 12041 1170 12042
spec 11963 306 12043
spec 11858 127 12044
spec 11747 10846 12045
spec 11611 10849 12046
spec 11497 5 12047
mp 11394 12048 3666
= 11461 1
+ 414 127
s 12051
s 4279
= 12053 193
refl 12052
law 12055
subst 12054 12051 471 3666 12056
+ 127 414
+ 51 12058
= 1 12053
= 12053 1
+ 12058 51
+ 306 471
+ 12063 51
= 12064 1
+ 127 9079
spec 7735 414 7741
+ 127 3065
+ 306 3223
= 12069 2614
refl 12068
law 12071
subst 12070 3065 9079 11081 12072
+ 12063 1
+ 306 4022
= 12074 12075
+ 408 5
+ 12077 1
= 12078 7736
all 12079
spec 23 127 3666
spec 12080 414 12081
spec 12076 51 12082
subst 12065 12068 12066 12073 12083
subst 12065 12066 12059 12067 12084
s 12058
= 1 12064
+ 12058 0
s 12088
+ 12063 0
s 12090
= 12091 193
add0 12058
law 12093
refl 12089
law 12095
subst 12092 12088 12058 12094 12096
addS 12058 0
law 12098
subst 12065 12089 12086 12097 12099
refl 12062
law 12101
subst 12087 12062 12086 12100 12102
spec 11079 127 11080
subst 12054 12051 12058 12104 12056
subst 12061 12086 12062 12103 12105
subst 12061 12062 12059 12085 12106
subst 12060 12052 12059 12107 12056
+ 9079 127
+ 11052 306
= 12110 1
+ 51 12051
+ 51 4279
= 12113 231
refl 12112
law 12115
subst 12114 12051 12058 12104 12116
+ 11052 1
+ 51 4022
= 12118 12119
+ 6674 1
+ 51 8
= 12121 12122
all 12123
spec 23 51 3666
spec 12124 414 12125
spec 12120 127 12126
subst 12111 12112 12059 12117 12127
= 11461 5008
refl 11327
law 12130
subst 12129 1170 9079 11099 12131
subst 12050 12109 12059 12128 12132
subst 12050 12059 12052 12108 12133
subst 12050 12052 1370 12057 12134
mp 11328 12049 12135
= 3333 1664
imp 12137 89
all 12138
imp 12139 89
+ 1669 408
= 17 12141
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
imp 12140 12146
imp 12147 89
imp 12148 89
imp 1661 12149
imp 12150 89
imp 12151 89
imp 407 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
= 438 1235
imp 12161 89
all 12162
imp 12163 89
+ 1240 112
= 17 12165
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
imp 12164 12170
imp 12171 89
imp 12172 89
imp 1231 12173
imp 12174 89
imp 12175 89
imp 407 12176
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
* 1233 112
s 12185
+ 12186 1
= 12187 3501
imp 12188 89
all 12189
imp 12190 89
+ 3506 12185
= 17 12192
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
imp 12191 12197
imp 12198 89
imp 12199 89
imp 3498 12200
imp 12201 89
imp 12202 89
imp 407 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12184 12211
spec 1161 471 3666
spec 12212 112 12213
mp 12160 12214 3666
mp 11326 12136 12215
= 438 1664
imp 12217 89
all 12218
imp 12219 89
+ 1669 112
= 17 12221
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
imp 12220 12226
imp 12227 89
imp 12228 89
imp 1661 12229
imp 12230 89
imp 12231 89
imp 407 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
* 1662 112
s 12241
+ 12242 1
= 12243 2104
imp 12244 89
all 12245
imp 12246 89
+ 2109 12241
= 17 12248
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12247 12253
imp 12254 89
imp 12255 89
imp 2101 12256
imp 12257 89
imp 12258 89
imp 407 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 12240 12267
spec 1161 414 3666
spec 12268 17 12269
mp 1496 12270 3666
mp 11299 12216 12271
mp 1956 12272 3666
subst 11272 10851 10846 12273 11268
subst 10848 10851 10843 11271 12274
* 1335 1
= 10844 12276
= 12051 471
imp 4432 11400
imp 4063 11436
imp 12280 89
imp 12281 89
imp 4462 12282
imp 12283 89
imp 12284 89
imp 4438 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 4437 12299
imp 12300 89
imp 12279 12301
imp 12302 89
imp 5109 11503
imp 4199 11550
imp 12305 89
imp 12306 89
imp 4599 12307
imp 12308 89
imp 12309 89
imp 5115 12310
imp 12311 89
imp 12312 89
all 12313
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
imp 5114 12324
imp 12325 89
imp 12304 12326
imp 12327 89
= 4279 1083
= 1171 1235
imp 12330 89
all 12331
imp 12332 89
+ 1240 414
= 17 12334
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
imp 12333 12339
imp 12340 89
imp 12341 89
imp 1231 12342
imp 12343 89
imp 12344 89
imp 407 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
* 756 414
= 12354 127
imp 10716 12355
imp 12160 12356
imp 12353 12357
imp 12329 12358
imp 12328 12359
imp 5161 11617
imp 5229 11690
imp 12362 89
imp 12363 89
imp 5205 12364
imp 12365 89
imp 12366 89
imp 5169 12367
imp 12368 89
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 5167 12381
imp 12382 89
imp 12361 12383
imp 12384 89
= 4274 1184
= 3894 1198
imp 12387 89
all 12388
imp 12389 89
+ 1203 471
= 17 12391
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
imp 12390 12396
imp 12397 89
imp 12398 89
imp 1193 12399
imp 12400 89
imp 12401 89
imp 407 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
= 1295 306
imp 10235 12411
imp 1260 12412
imp 12410 12413
imp 12386 12414
imp 12385 12415
all 12416
imp 8795 11753
imp 8827 11826
imp 12419 89
imp 12420 89
imp 5316 12421
imp 12422 89
imp 12423 89
imp 8803 12424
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
imp 8801 12438
imp 12439 89
imp 12418 12440
imp 12441 89
+ 1184 414
= 12443 1327
imp 10772 11366
imp 2552 12445
imp 4375 12446
imp 12444 12447
imp 12442 12448
all 12449
all 12450
= 8868 1232
imp 12452 89
all 12453
imp 12454 89
= 1184 0
imp 12455 12456
+ 1232 1
= 12458 1195
imp 12459 89
all 12460
imp 12461 89
+ 1186 112
= 12463 4029
= 305 5291
imp 12465 89
all 12466
imp 12467 89
+ 5296 127
= 17 12469
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
imp 12468 12474
imp 12475 89
imp 12476 89
imp 5288 12477
imp 12478 89
imp 12479 89
imp 407 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
* 59 1224
= 12489 17
imp 12490 89
imp 1294 12491
imp 12492 89
imp 12493 89
imp 12488 12494
imp 12495 89
imp 12496 89
imp 8914 12497
imp 12498 89
imp 12499 89
imp 12464 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
imp 12462 12514
imp 12515 89
imp 12457 12516
imp 12517 89
imp 1294 11432
imp 4063 12519
imp 4462 12520
imp 4438 12521
imp 12518 12522
all 12523
all 12524
all 12525
+ 3491 1
= 12527 1195
imp 12528 89
all 12529
imp 12530 89
imp 12531 1176
+ 1195 1
= 12533 1224
imp 12534 89
all 12535
imp 12536 89
+ 4029 112
= 12538 4164
= 169 11871
imp 12540 89
all 12541
imp 12542 89
imp 12543 643
all 12544
all 12545
* 11625 5
s 12547
= 1194 12548
imp 12549 89
all 12550
imp 12551 89
* 1 12548
+ 12553 306
= 17 12554
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
imp 12552 12559
imp 12560 89
imp 12561 89
imp 12546 12562
imp 12563 89
imp 12564 89
imp 407 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
= 305 8889
imp 12574 89
all 12575
imp 12576 89
+ 8894 127
= 17 12578
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
imp 12577 12583
imp 12584 89
imp 12585 89
imp 8886 12586
imp 12587 89
imp 12588 89
imp 407 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 12597 1300
imp 12598 89
imp 12599 89
imp 12573 12600
imp 12601 89
imp 12602 89
imp 12539 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 12537 12617
imp 12618 89
imp 12532 12619
imp 12620 89
imp 4199 1400
imp 4599 12622
imp 5115 12623
imp 12621 12624
all 12625
all 12626
all 12627
all 12628
+ 4172 1
= 12630 408
imp 12631 89
all 12632
imp 12633 89
imp 12634 1176
= 1178 1186
imp 12636 89
all 12637
imp 12638 89
= 1183 4564
= 169 11975
imp 12641 89
all 12642
imp 12643 89
imp 12644 643
all 12645
all 12646
* 11761 5
s 12648
= 1194 12649
imp 12650 89
all 12651
imp 12652 89
* 1 12649
+ 12654 306
= 17 12655
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
imp 12653 12660
imp 12661 89
imp 12662 89
imp 12647 12663
imp 12664 89
imp 12665 89
imp 407 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 1303
imp 12675 89
imp 12676 89
imp 12640 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12639 12691
imp 12692 89
imp 12635 12693
imp 12694 89
= 1325 1224
imp 5205 1401
imp 12696 12697
imp 12695 12698
all 12699
all 12700
all 12701
all 12702
all 12703
spec 1410 471 3666
spec 12704 414 12705
spec 12629 408 12706
spec 12526 127 12707
spec 12451 112 12708
spec 12417 17 12709
spec 12360 5 12710
mp 12303 12711 3666
mp 12278 12712 3666
mp 12160 12713 3666
mp 1496 12714 3666
mp 1956 12715 3666
refl 10842
law 12717
subst 12277 9029 112 12716 12718
subst 10845 10846 10843 12275 12719
* 17 10865
* 5 12721
+ 8997 12722
= 1 10844
* 11052 8997
+ 51 1083
* 112 414
* 17 12727
* 12726 12728
= 12729 1
* 51 8997
* 471 8997
+ 12731 12732
* 51 12728
* 1083 12728
+ 12734 12735
= 12736 1
+ 8997 12732
+ 12728 12735
+ 12728 1
= 12739 12740
= 12735 1
* 471 5875
* 5 12743
* 1083 12727
* 17 12745
= 12746 70
= 12745 1
* 17 11134
* 1083 414
* 112 12750
= 12751 756
* 1083 1
* 1 1083
= 12753 12754
spec 66 471 3666
spec 12755 408 12756
refl 12749
law 12758
subst 12752 11134 10865 12757 12759
* 10962 408
* 112 1083
* 12762 1
* 112 12753
= 12763 12764
spec 9047 471 9048
spec 12765 408 12766
* 6056 408
* 1083 112
* 12769 414
= 12770 9031
spec 12755 17 12756
refl 12768
law 12773
subst 12771 6056 10962 12772 12774
= 1 12770
* 12769 1
* 1083 756
= 12777 12778
* 1184 5
* 12780 1
* 1184 59
= 12781 12782
all 12783
spec 86 471 3666
spec 12784 17 12785
spec 12779 408 12786
subst 12776 12768 12743 12787 12774
subst 12748 12768 12761 12775 12788
subst 12748 12761 12749 12767 12789
subst 12748 12749 12721 12760 12790
refl 12744
law 12792
subst 12747 12743 12721 12791 12793
* 472 5875
* 17 1083
* 12796 1
* 17 12753
= 12797 12798
spec 9025 471 9026
spec 12799 5875 12800
* 9160 5875
* 6070 12727
* 1 12727
= 12803 12804
spec 12755 5 12756
refl 12802
law 12807
subst 12805 9160 472 12806 12808
= 1 12803
* 6070 1
* 1083 70
= 12811 12812
spec 12784 5 12785
spec 12813 5875 12814
subst 12810 12802 12732 12815 12808
subst 12742 12802 12795 12809 12816
subst 12742 12795 12744 12801 12817
subst 12742 12744 12722 12794 12818
refl 12738
law 12820
subst 12741 12732 12722 12819 12821
+ 1 12735
= 12736 12823
spec 56 8997 3666
refl 12733
law 12826
subst 12824 12731 8997 12825 12827
subst 12737 12738 12723 12822 12828
* 12726 1
+ 55 12753
= 12830 12831
spec 6694 471 6695
spec 12832 8997 12833
subst 12730 12733 12723 12829 12834
* 11052 9029
* 12726 9030
= 12837 12830
= 9030 1
subst 12839 9018 8997 9028 9038
refl 12836
law 12841
subst 12838 9029 8997 12840 12842
* 1 9030
= 10844 12844
= 1335 1
+ 1 1083
= 4157 12847
spec 15 471 3666
spec 12848 51 12849
= 1 3112
= 3112 1
+ 1083 0
s 12853
= 12854 193
add0 471
law 12856
refl 11086
law 12858
subst 12855 11085 471 12857 12859
addS 471 0
law 12861
subst 12852 11086 1370 12860 12862
refl 3223
law 12864
subst 12851 3223 1370 12863 12865
subst 12846 3223 11052 12850 12866
subst 12845 1370 11052 12867 12718
subst 10845 12836 12725 12843 12868
subst 10845 12725 12723 12835 12869
subst 12724 10842 12723 12870 12718
* 10866 6683
* 414 1083
+ 414 12873
* 12874 9013
= 12875 1
* 10865 6683
+ 9121 12877
* 12873 9013
+ 9124 12879
= 12880 1
+ 8997 12877
+ 12728 12879
= 12883 12740
= 12879 1
* 5 10962
* 408 12886
* 17 12762
* 414 12888
= 12889 1
* 408 10962
* 5 12891
* 414 12762
* 17 12893
= 12894 70
= 12893 1
* 5875 471
* 12727 1
* 112 9134
= 12898 12899
spec 9047 408 9048
spec 12900 471 12901
* 5731 471
* 5741 1083
= 12904 12754
refl 12903
law 12906
subst 12905 5731 5875 9137 12907
= 1 12904
* 5741 1
* 414 756
= 12910 12911
spec 9164 17 9165
spec 12912 471 12913
subst 12909 12903 12891 12914 12907
subst 12896 12903 12897 12908 12915
subst 12896 12897 12721 12902 12916
refl 12892
law 12918
subst 12895 12891 12721 12917 12919
* 567 10962
spec 9144 10962 9145
* 9147 10962
* 9149 12762
* 1 12762
= 12924 12925
refl 12923
law 12927
subst 12926 9147 567 9152 12928
= 1 12924
spec 9159 10962 9166
subst 12930 12923 12887 12931 12928
subst 12890 12923 12921 12929 12932
subst 12890 12921 12892 12922 12933
subst 12890 12892 12722 12920 12934
* 471 6683
* 408 12936
* 1083 9013
* 414 12938
= 12939 9134
= 12938 1
* 5 6056
* 17 12769
= 12943 70
refl 12942
law 12945
subst 12944 6056 10962 12772 12946
* 472 17
spec 12799 17 12800
* 9160 17
* 6070 112
= 12951 518
refl 12950
law 12953
subst 12952 9160 472 12806 12954
= 1 12951
spec 12813 17 12814
subst 12956 12950 12936 12957 12954
subst 12941 12950 12948 12955 12958
subst 12941 12948 12942 12949 12959
subst 12941 12942 12886 12947 12960
refl 12937
law 12962
subst 12940 12936 12886 12961 12963
* 12873 1
* 414 12753
= 12965 12966
spec 9164 471 9165
spec 12967 6683 12968
subst 12885 12937 12887 12964 12969
subst 12885 12887 12722 12935 12970
refl 12882
law 12972
subst 12884 12877 12722 12971 12973
+ 1 12879
= 12880 12975
refl 12878
law 12977
subst 12976 9121 8997 9171 12978
subst 12881 12882 12723 12974 12979
* 12874 1
+ 9134 12965
= 12981 12982
+ 471 5
* 12984 1
+ 10954 59
= 12985 12986
all 12987
spec 80 408 3666
spec 12988 10865 12989
spec 12983 6683 12990
subst 12876 12878 12723 12980 12991
* 10866 69
* 12874 810
= 12994 12981
refl 12993
law 12996
subst 12995 69 6683 9035 12997
= 10840 9194
= 10821 1
* 11052 408
* 12726 414
= 13002 1
* 51 408
+ 13004 11134
* 51 414
+ 13006 12750
= 13007 1
+ 408 11134
+ 414 12750
= 13010 2522
refl 13009
law 13012
subst 13011 11134 10865 12757 13013
+ 1 12750
= 13007 13015
spec 56 408 3666
refl 13005
law 13018
subst 13016 13004 408 13017 13019
subst 13008 13009 10866 13014 13020
spec 12832 408 12833
subst 13003 13005 10866 13021 13022
= 10821 9031
refl 10815
law 13025
subst 13024 1370 11052 12867 13026
subst 13000 13001 10866 13023 13027
* 10815 69
refl 13029
law 13030
subst 12999 10815 10866 13028 13031
subst 10841 12993 12872 12998 13032
subst 10841 12872 12723 12992 13033
subst 10841 12723 10842 12871 13034
subst 10841 10842 10843 12720 13035
subst 10839 69 193 3666 13036
mp 10820 10836 13037
mp 10817 3666 13038
intro 13039
gen 13040
mp 10731 10814 13041
intro 13042
dne 13043
mp 10728 3666 13044
intro 13045
gen 13046
mp 5035 5036 13047
intro 13048
dne 13049
mp 10725 3666 13050
intro 13051
gen 13052
mp 10718 10719 13053
intro 13054
dne 13055
mp 10722 3666 13056
intro 13057
gen 13058
mp 10718 10719 13059
intro 13060
dne 13061
mp 10692 3666 13062
intro 13063
gen 13064
mp 1458 10691 13065
intro 13066
dne 13067
mp 3042 3666 13068
intro 13069
= 315 10301
imp 1737 191
imp 1647 13072
= 3333 17
imp 13074 89
all 13075
imp 13076 89
imp 13077 191
= 25 408
imp 13079 89
all 13080
imp 13081 89
= 1325 1083
imp 3367 1423
imp 13084 89
imp 13085 89
imp 13083 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 13082 13100
imp 13101 89
imp 13078 13102
imp 13103 89
imp 13104 191
imp 13077 13105
all 13106
spec 1448 112 3666
spec 13107 17 13108
spec 13073 5 13109
mp 1453 13110 3666
mp 1550 13111 3666
subst 3667 5 0 13112 3937
* 304 0
= 13114 10375
imp 10374 191
imp 2092 13116
= 10402 17
imp 13118 89
all 13119
imp 13120 89
imp 13121 191
= 25 409
imp 13123 89
all 13124
imp 13125 89
= 1325 1335
imp 10436 1423
imp 13128 89
imp 13129 89
imp 13127 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
imp 13126 13144
imp 13145 89
imp 13122 13146
imp 13147 89
imp 13148 191
imp 13121 13149
all 13150
spec 1448 250 3666
spec 13151 168 13152
spec 13117 1 13153
= 2088 6
imp 13155 89
all 13156
imp 13157 89
imp 8470 13158
spec 175 250 3666
spec 13159 17 13160
mp 1453 13161 3666
mp 2270 13154 13162
mp 3039 13163 3666
subst 5561 1 0 13164 5598
= 13114 1
* 0 168
* 0 250
= 1 13168
= 13168 1
* 0 8266
spec 49 8266 3666
= 13168 48
refl 13167
law 13174
subst 13173 168 8266 8306 13175
subst 13170 13171 0 13172 13176
subst 13169 13167 0 13177 13175
* 7350 0
mul0 7350
law 13180
= 13114 8333
* 250 0
refl 13183
law 13184
subst 13182 250 7350 7370 13185
subst 13166 13179 0 13181 13186
subst 13166 0 13167 13178 13187
subst 13115 0 1 13165 13188
subst 13071 0 5 13113 13189
mp 3042 3666 13190
intro 13191
mp 10686 13070 13192
intro 13193
dne 13194
intro 13195
intro 13196
gen 13197
gen 13198
gen 13199
gen 13200
mp 3048 10685 13201
intro 13202
* 127 408
s 13204
+ 13205 1
= 13206 2984
imp 13207 89
all 13208
imp 13209 89
+ 2989 13204
= 17 13211
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
imp 13210 13216
imp 13217 89
imp 13218 89
imp 2982 13219
imp 13220 89
imp 13221 89
imp 407 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
= 169 1370
imp 13231 89
all 13232
imp 13233 89
imp 13234 4122
all 13235
all 13236
* 10401 5
s 13238
= 305 13239
imp 13240 89
all 13241
imp 13242 89
* 1 13239
+ 13244 127
= 17 13245
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 13243 13250
imp 13251 89
imp 13252 89
imp 13237 13253
imp 13254 89
imp 13255 89
imp 407 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
= 438 13239
imp 13265 89
all 13266
imp 13267 89
+ 13244 112
= 17 13269
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 13268 13274
imp 13275 89
imp 13276 89
imp 13237 13277
imp 13278 89
imp 13279 89
imp 407 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 104
imp 13264 13289
imp 5771 3451
imp 13291 89
imp 13292 89
imp 407 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
= 438 3437
imp 13302 89
all 13303
imp 13304 89
+ 3442 112
= 17 13306
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
imp 13305 13311
imp 13312 89
imp 13313 89
imp 5771 13314
imp 13315 89
imp 13316 89
imp 407 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 13325 104
imp 13301 13326
all 13327
imp 470 5825
all 13329
all 13330
imp 13331 711
imp 13332 89
imp 13333 89
imp 407 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 13331 506
imp 13343 89
imp 13344 89
imp 407 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 104
imp 13342 13354
all 13355
all 13356
spec 2974 112 3666
spec 13357 168 13358
spec 13328 1 13359
spec 13290 3010 13360
mp 3009 13361 3666
s 12727
+ 13363 1
= 13364 13239
imp 13365 89
all 13366
imp 13367 89
+ 13244 12727
= 17 13369
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
imp 13368 13374
imp 13375 89
imp 13376 89
imp 13237 13377
imp 13378 89
imp 13379 89
imp 407 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
all 13386
imp 13387 89
imp 5638 13388
imp 413 4259
all 13390
all 13391
s 10884
+ 13393 1
= 13394 441
imp 13395 89
all 13396
imp 13397 89
+ 446 10884
= 17 13399
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
imp 13398 13404
imp 13405 89
imp 13406 89
imp 13392 13407
imp 13408 89
imp 13409 89
imp 407 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
imp 5654 13418
all 13419
spec 2936 112 3666
spec 13420 17 13421
spec 13389 5 13422
mp 2969 13423 3666
mp 13230 13362 13424
intro 13425
intro 13426
gen 13427
gen 13428
gen 13429
gen 13430
mp 3017 13203 13431
intro 13432
imp 3009 104
imp 5490 13434
all 13435
all 13436
imp 2973 13437
all 13438
imp 5510 598
imp 13440 89
imp 13441 89
imp 407 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 13450 104
imp 5521 13451
all 13452
all 13453
ind 2973
spec 5614 1 5615
mp 13450 13456 3666
subst 5561 1 51 13457 5598
subst 5557 51 1 13458 5617
intro 13459
intro 13460
gen 13461
gen 13462
mp 13454 13455 13463
= 17 10646
imp 13465 89
imp 5638 13466
imp 13467 89
imp 13468 89
all 13469
imp 5798 10790
imp 13471 89
imp 13472 89
imp 407 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
= 5 9512
imp 13482 89
imp 13481 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 13288 13488
imp 13392 455
imp 13490 89
imp 13491 89
imp 407 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
= 5 5762
imp 13501 89
imp 13353 13502
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
imp 13500 13507
all 13508
spec 528 112 3666
spec 13509 17 13510
spec 13489 5 13511
mp 5490 13512 3666
= 17 9512
imp 13514 89
imp 13481 13515
imp 13516 89
imp 13517 89
all 13518
imp 5828 10705
imp 13520 89
imp 13521 89
imp 407 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13530 13502
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 13325 13535
imp 413 5825
all 13537
all 13538
imp 13539 455
imp 13540 89
imp 13541 89
imp 407 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
imp 470 5894
all 13551
all 13552
imp 13553 506
imp 13554 89
imp 13555 89
imp 407 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
= 5 9031
imp 13565 89
imp 13564 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13550 13571
all 13572
spec 528 127 3666
spec 13573 112 13574
spec 13536 5 13575
mp 13264 13576 3666
= 5875 1
mp 13514 3666 3666
intro 13579
intro 13580
mp 13516 3666 13581
intro 13582
dne 13583
subst 5077 17 9512 13584 5395
= 5875 5762
imp 13530 5557
imp 5839 13587
imp 5897 10224
imp 13589 89
imp 13590 89
imp 407 13591
imp 13592 89
imp 13593 89
all 13594
imp 13595 89
imp 13596 89
all 13597
imp 13598 89
imp 13599 104
imp 5908 13600
all 13601
spec 13602 5 3666
spec 13588 1 13603
= 112 2862
imp 13605 89
imp 5809 13606
mp 5809 3666 3666
intro 13608
intro 13609
mp 13607 3666 13610
intro 13611
dne 13612
mp 5809 13604 13613
mp 13481 3666 3666
intro 13615
intro 13616
mp 13516 3666 13617
intro 13618
dne 13619
mp 13481 13614 13620
refl 2862
law 13622
subst 13586 5 1 13621 13623
subst 13578 9512 17 13585 13624
mp 13605 3666 3666
intro 13626
intro 13627
mp 13607 3666 13628
intro 13629
dne 13630
subst 5076 2862 17 13625 13631
mp 5075 3666 13632
intro 13633
gen 13634
mp 13519 13577 13635
intro 13636
dne 13637
mp 37 3666 13638
intro 13639
gen 13640
mp 13470 13513 13641
intro 13642
dne 13643
intro 13644
intro 13645
gen 13646
gen 13647
intro 13648
gen 13649
mp 13439 13464 13650
gen 13651
mp 2975 13433 13652
intro 13653
spec 1165 1 3666
imp 3578 89
all 13656
imp 13657 89
imp 2493 89
all 13659
imp 4935 2375
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
spec 2384 17 3666
spec 13668 5 13669
imp 2582 1890
imp 13671 89
imp 13672 89
imp 1397 13673
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
all 13682
imp 13683 89
= 810 59
imp 13685 89
imp 2735 13686
imp 13687 89
imp 13688 89
imp 1956 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
spec 13682 59 3666
= 1194 1269
imp 13699 89
all 13700
imp 13701 89
+ 1274 306
= 17 13703
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 13702 13708
imp 13709 89
imp 13710 89
imp 1267 13711
imp 13712 89
imp 13713 89
imp 407 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
= 69 70
imp 13723 89
imp 2674 13724
imp 13725 89
imp 13726 89
imp 13722 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
spec 13695 5 3666
= 59 59
imp 13734 89
imp 2493 13735
imp 13736 89
imp 13737 89
imp 722 13738
imp 13739 89
spec 13730 1 3666
mp 722 3666 3666
mp 2493 3666 3666
mp 13734 13743 10810
intro 13744
mp 13737 13742 13745
intro 13746
mp 13740 13741 13747
intro 13748
mp 13732 13733 13749
intro 13750
mp 13697 13698 13751
intro 13752
mp 13684 3666 13753
intro 13754
gen 13755
mp 13660 13670 13756
intro 13757
dne 13758
mp 13658 3666 13759
intro 13760
gen 13761
mp 1164 13655 13762
intro 13763
dne 13764
gen 13765
gen 13766
mp 2958 13654 13767
intro 13768
imp 466 89
all 13770
imp 13771 89
imp 2940 13772
all 13773
imp 609 89
all 13775
imp 13776 89
ind 2940
spec 13775 51 3666
spec 2891 1 3666
mp 2891 13779 13780
intro 13781
mp 13777 13778 13782
imp 3009 89
all 13784
imp 13785 89
spec 13784 6660 3666
s 9602
+ 13788 1
= 13789 2984
imp 13790 89
all 13791
imp 13792 89
+ 2989 9602
= 17 13794
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
imp 13793 13799
imp 13800 89
imp 13801 89
imp 2982 13802
imp 13803 89
imp 13804 89
imp 407 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
imp 517 13813
imp 1044 4122
all 13815
all 13816
imp 13817 1121
imp 13818 89
imp 13819 89
imp 407 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 413 4122
all 13829
all 13830
= 13364 441
imp 13832 89
all 13833
imp 13834 89
+ 446 12727
= 17 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 13835 13841
imp 13842 89
imp 13843 89
imp 13831 13844
imp 13845 89
imp 13846 89
imp 407 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 13828 13855
all 13856
spec 2936 17 3666
spec 13857 5 13858
spec 13814 1 13859
mp 2906 13860 3666
mp 2933 13787 13861
intro 13862
mp 13786 3666 13863
intro 13864
gen 13865
mp 2939 3666 13866
intro 13867
dne 13868
intro 13869
gen 13870
mp 13774 13783 13871
gen 13872
mp 2942 13769 13873
intro 13874
s 10856
+ 13876 1
= 13877 13239
imp 13878 89
all 13879
imp 13880 89
+ 13244 10856
= 17 13882
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
imp 13881 13887
imp 13888 89
imp 13889 89
imp 13237 13890
imp 13891 89
imp 13892 89
imp 407 13893
imp 13894 89
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
= 7 834
imp 13902 89
all 13903
imp 13904 89
* 1 834
+ 13906 5
= 408 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 13905 13912
imp 13913 89
imp 13914 292
imp 13234 13915
all 13916
all 13917
imp 13918 89
imp 13889 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
all 13925
imp 964 292
imp 3431 13927
all 13928
all 13929
imp 13930 89
imp 13313 13931
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
* 17 127
= 1083 1052
imp 13941 89
all 13942
imp 13943 89
imp 13944 89
imp 1050 13945
imp 13946 89
imp 13947 292
imp 1044 13948
all 13949
all 13950
imp 13951 89
imp 1040 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
all 13958
imp 13959 89
all 13960
all 13961
spec 1075 5 3666
spec 13962 1 13963
spec 1073 250 13964
spec 13939 13940 13965
s 10865
+ 13967 1
= 13968 3437
imp 13969 89
all 13970
imp 13971 89
+ 3442 10865
= 17 13973
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
imp 13972 13978
imp 13979 89
imp 13980 89
imp 5771 13981
imp 13982 89
imp 13983 89
imp 407 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
s 12873
+ 13993 1
= 13994 5849
imp 13995 89
all 13996
imp 13997 89
+ 5854 12873
= 17 13999
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
imp 13998 14004
imp 14005 89
imp 14006 89
imp 5846 14007
imp 14008 89
imp 14009 89
imp 407 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
= 112 400
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
imp 398 14023
imp 14024 89
= 306 285
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
imp 274 14030
imp 14031 89
= 306 4251
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
imp 4250 14037
imp 14038 89
imp 14032 14039
imp 3431 14040
all 14041
all 14042
= 112 13973
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
imp 13972 14048
imp 14049 89
imp 14050 89
imp 14043 14051
imp 14052 89
imp 14053 89
imp 14025 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
spec 14016 5 3666
spec 14057 1 3666
s 9658
= 392 14062
imp 14063 89
all 14064
imp 14065 89
* 1 14062
+ 14067 51
= 127 14068
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 14066 14073
imp 14074 89
= 231 1170
imp 14076 89
all 14077
imp 14078 89
* 51 127
s 14080
= 7 14081
imp 14082 89
all 14083
imp 14084 89
* 1 14081
+ 14086 5
= 306 14087
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
imp 14085 14092
imp 14093 89
s 6682
= 7 14095
imp 14096 89
all 14097
imp 14098 89
* 1 14095
+ 14100 5
= 112 14101
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 14099 14106
imp 14107 89
imp 14094 14108
imp 14079 14109
spec 13917 0 3666
spec 14110 51 14111
spec 248 306 3666
mp 3679 14112 14113
mp 14075 14114 3666
mp 407 3666 14115
= 5 414
imp 14117 89
* 418 306
s 14119
= 4109 14120
imp 14121 89
all 14122
imp 14123 89
* 1 14120
+ 14125 4107
= 408 14126
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 14124 14131
imp 14132 89
+ 418 1
= 14134 1370
imp 14135 89
all 14136
imp 14137 89
+ 3712 1
= 14139 1335
imp 14140 89
all 14141
imp 14142 89
* 3712 408
s 14144
= 7 14145
imp 14146 89
all 14147
imp 14148 89
* 1 14145
+ 14150 5
= 414 14151
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 14149 14156
imp 14157 89
* 3712 127
s 14159
= 7 14160
imp 14161 89
all 14162
imp 14163 89
* 1 14160
+ 14165 5
= 306 14166
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
imp 14164 14171
imp 14172 89
imp 14158 14173
imp 14143 14174
imp 1059 13914
imp 5843 14176
all 14177
spec 14178 6 3666
spec 14175 10898 14179
= 438 5
imp 14181 89
all 14182
imp 14183 89
= 14139 6
imp 14185 89
all 14186
imp 14187 89
imp 14184 14188
spec 175 6 3666
spec 14189 414 14190
mp 1264 14191 3666
mp 14138 14180 14192
= 438 1083
imp 14194 89
all 14195
imp 14196 89
* 250 408
s 14198
= 7 14199
imp 14200 89
all 14201
imp 14202 89
* 1 14199
+ 14204 5
= 414 14205
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
imp 14203 14210
imp 14211 89
= 4246 14145
imp 14213 89
all 14214
imp 14215 89
+ 14150 4244
= 414 14217
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
imp 14216 14222
imp 14223 89
imp 14212 14224
imp 14197 14225
* 418 414
s 14227
= 5812 14228
imp 14229 89
all 14230
imp 14231 89
* 1 14228
+ 14233 5810
= 471 14234
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
imp 14232 14239
imp 14240 89
imp 1059 14241
imp 1366 14242
all 14243
spec 14244 5 3666
spec 14226 1 14245
mp 1264 14246 3666
all 14178
imp 2210 1093
all 14249
all 14250
= 438 1335
imp 14252 89
all 14253
imp 14254 89
imp 383 14212
imp 14255 14256
imp 14251 14257
* 168 1083
s 14259
= 7 14260
imp 14261 89
all 14262
imp 14263 89
* 1 14260
+ 14265 5
= 1184 14266
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 14264 14271
imp 14272 89
imp 14273 1059
imp 2031 14274
all 14275
all 14276
imp 13914 1059
imp 5843 14278
imp 14277 14279
all 14280
* 168 1184
s 14282
= 7 14283
imp 14284 89
all 14285
imp 14286 89
* 1 14283
+ 14288 5
= 1327 14289
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
imp 14287 14294
imp 14295 89
imp 14296 1092
imp 949 14297
all 14298
all 14299
imp 964 1092
imp 1100 14301
imp 14300 14302
all 14303
all 14304
* 168 1327
s 14306
= 7 14307
imp 14308 89
all 14309
imp 14310 89
* 1 14307
+ 14312 5
= 1232 14313
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
imp 14311 14318
imp 14319 89
= 1184 957
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 955 14325
imp 14326 89
imp 14320 14327
imp 949 14328
all 14329
all 14330
= 471 1005
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
imp 1003 14336
imp 14337 89
imp 14338 14273
imp 1100 14339
imp 14331 14340
all 14341
all 14342
all 14343
* 168 1232
s 14345
= 7 14346
imp 14347 89
all 14348
imp 14349 89
* 1 14346
+ 14351 5
= 1195 14352
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
imp 14350 14357
imp 14358 89
imp 14359 964
imp 949 14360
all 14361
all 14362
imp 1107 14296
imp 1100 14364
imp 14363 14365
all 14366
all 14367
all 14368
all 14369
= 1224 1085
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
imp 1082 14375
imp 14376 89
imp 14377 964
imp 949 14378
all 14379
all 14380
= 1232 957
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
imp 955 14386
imp 14387 89
imp 1107 14388
imp 1100 14389
imp 14381 14390
all 14391
all 14392
all 14393
all 14394
all 14395
spec 1116 306 3666
spec 14396 127 14397
spec 14370 112 14398
spec 14344 17 14399
spec 14305 1170 14400
spec 14281 5 14401
spec 14258 1 14402
mp 14248 14403 3666
mp 13234 14404 3666
mp 292 14405 3666
mp 13914 14247 14406
mp 14133 14193 14407
intro 14408
= 25 471
imp 14410 89
all 14411
imp 14412 89
imp 5557 89
imp 14414 14184
imp 121 14415
spec 210 5 3666
spec 14416 414 14417
= 438 6
imp 14419 89
all 14420
imp 14421 89
imp 14422 121
spec 770 5 3666
spec 14423 414 14424
mp 13234 14425 3666
mp 14413 14418 14426
mp 14118 14427 3666
mp 1264 14409 14428
mp 4121 3666 14429
intro 14430
* 17 1184
s 14432
+ 14433 1
s 6
* 14435 127
s 14436
= 14434 14437
imp 14438 89
all 14439
imp 14440 89
* 1 14437
+ 14442 14432
= 306 14443
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
imp 14441 14448
imp 14449 89
subst 3667 5 414 3666 3937
* 2214 127
s 14452
= 4246 14453
imp 14454 89
all 14455
imp 14456 89
* 1 14453
+ 14458 4244
= 306 14459
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 14457 14464
imp 14465 89
s 10846
= 7 14467
imp 14468 89
all 14469
imp 14470 89
* 1 14467
+ 14472 5
= 127 14473
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
imp 14471 14478
imp 14479 89
= 1171 14467
imp 14481 89
all 14482
imp 14483 89
+ 14472 414
= 127 14485
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
imp 14484 14490
imp 14491 89
s 10847
= 3894 14493
imp 14494 89
all 14495
imp 14496 89
* 1 14493
+ 14498 471
= 306 14499
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 14497 14504
imp 14505 89
= 7 14493
imp 14507 89
all 14508
imp 14509 89
+ 14498 5
= 306 14511
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
imp 14510 14516
imp 14517 89
= 414 1
imp 14518 14519
imp 14506 14520
= 169 11274
imp 14522 89
all 14523
imp 14524 89
* 1 11274
+ 14526 17
= 408 14527
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 14525 14532
imp 14533 89
= 7 11274
imp 14535 89
all 14536
imp 14537 89
+ 14526 5
= 408 14539
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 14538 14544
imp 14545 89
imp 14546 104
imp 14534 14547
all 14548
= 169 14199
imp 14550 89
all 14551
imp 14552 89
+ 14204 17
= 414 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 14553 14559
imp 14560 89
imp 14212 104
imp 14561 14562
all 14563
all 14564
= 471 364
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
imp 362 14570
imp 14571 89
= 471 376
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
imp 375 14577
imp 14578 89
imp 14579 104
imp 14572 14580
all 14581
all 14582
all 14583
spec 389 112 3666
spec 14584 17 14585
spec 14565 414 14586
spec 14549 408 14587
spec 14521 1 14588
= 1171 9694
imp 14590 89
all 14591
imp 14592 89
* 1 9694
+ 14594 414
= 408 14595
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
imp 14593 14600
imp 14601 89
= 3894 1370
imp 14603 89
all 14604
imp 14605 89
= 4428 1335
imp 14607 89
all 14608
imp 14609 89
= 7 9803
imp 14611 89
all 14612
imp 14613 89
* 1 9803
+ 14615 5
= 414 14616
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 14614 14621
imp 14622 89
imp 14623 14518
imp 14610 14624
spec 14178 414 3666
spec 14625 408 14626
spec 92 1170 3666
mp 14606 14627 14628
mp 14602 14629 3666
mp 14492 14589 14630
= 169 878
imp 14632 89
all 14633
imp 14634 89
* 1 878
+ 14636 17
= 306 14637
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 14635 14642
imp 14643 89
subst 14644 5 414 3666 3666
mp 14480 14631 14645
subst 14466 408 1 14646 3666
subst 14450 414 5 14451 14647
mp 4121 3666 14648
intro 14649
mp 14118 14431 14650
intro 14651
dne 14652
intro 14653
intro 14654
gen 14655
gen 14656
mp 13237 3666 14657
mp 13889 14658 3666
intro 14659
mp 13892 14116 14660
intro 14661
mp 13895 14061 14662
intro 14663
mp 14059 14060 14664
intro 14665
intro 14666
mp 13918 3666 3666
intro 14668
intro 14669
mp 13920 3666 14670
intro 14671
dne 14672
mp 13918 14667 14673
intro 14674
mp 13889 3666 3666
intro 14676
intro 14677
mp 13920 3666 14678
intro 14679
dne 14680
mp 13889 14675 14681
intro 14682
mp 13921 14683 3666
mp 14018 3666 14684
intro 14685
gen 14686
mp 13923 3666 14687
intro 14688
dne 14689
mp 13992 3666 14690
intro 14691
gen 14692
mp 13926 13966 14693
intro 14694
dne 14695
intro 14696
mp 1040 3666 3666
intro 14698
intro 14699
mp 2896 3666 14700
intro 14701
dne 14702
mp 1040 14697 14703
intro 14704
mp 2895 3666 3666
intro 14706
intro 14707
mp 2896 3666 14708
intro 14709
dne 14710
mp 2895 14705 14711
intro 14712
mp 2897 3666 3666
intro 14714
intro 14715
mp 2899 3666 14716
intro 14717
dne 14718
mp 2897 14713 14719
intro 14720
mp 407 3666 3666
intro 14722
intro 14723
mp 2899 3666 14724
intro 14725
dne 14726
mp 407 14721 14727
intro 14728
mp 2900 14729 3666
mp 13901 3666 14730
intro 14731
gen 14732
mp 2902 3666 14733
intro 14734
dne 14735
mp 13230 3666 14736
intro 14737
gen 14738
mp 2905 3666 14739
intro 14740
dne 14741
intro 14742
gen 14743
gen 14744
gen 14745
mp 2937 13875 14746
intro 14747
= 51 400
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 398 14753
imp 14754 89
= 51 285
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
imp 274 14760
imp 14761 89
* 5 127
s 14763
+ 14764 1
= 14765 420
imp 14766 89
all 14767
imp 14768 89
+ 425 14763
= 51 14770
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
imp 14769 14775
imp 14776 89
imp 14762 14777
imp 566 14778
all 14779
all 14780
imp 14755 89
imp 14781 14782
imp 14783 89
imp 14784 89
imp 14755 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
spec 2889 51 3666
* 51 51
s 14792
= 392 14793
imp 14794 89
all 14795
imp 14796 89
* 1 14793
+ 14798 51
= 51 14799
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
imp 14797 14804
imp 14805 89
* 168 51
s 14807
= 7 14808
imp 14809 89
all 14810
imp 14811 89
* 1 14808
+ 14813 5
= 51 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 14812 14819
imp 14820 89
s 3010
+ 14822 1
* 418 51
s 14824
= 14823 14825
imp 14826 89
all 14827
imp 14828 89
* 1 14825
+ 14830 3010
= 51 14831
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
imp 14829 14836
imp 14837 89
imp 14821 14838
imp 566 14839
all 14840
all 14841
imp 14806 89
imp 14842 14843
imp 14844 89
imp 14845 89
imp 14806 14846
imp 14847 89
spec 14788 51 3666
+ 391 0
= 14850 14793
spec 14795 0 3666
= 14850 1
+ 51 51
= 1 14793
= 14793 1
= 1 14854
= 14854 1
+ 51 0
s 14859
= 14860 193
add0 51
law 14862
refl 14860
law 14864
subst 14861 14859 51 14863 14865
addS 51 0
law 14867
subst 14858 14860 391 14866 14868
refl 14854
law 14870
subst 14857 14854 391 14869 14871
= 14793 193
spec 56 51 3666
refl 14793
law 14875
subst 14873 14792 51 14874 14876
subst 14856 391 14854 14872 14877
subst 14855 14793 14854 14878 14876
+ 14854 0
add0 14854
law 14881
= 14850 6712
refl 14850
law 14884
subst 14883 391 14854 14872 14885
subst 14853 14880 14854 14882 14886
subst 14853 14854 14793 14879 14887
mp 14851 14852 14888
intro 14889
mp 14797 3666 14890
* 0 14793
+ 14892 51
= 51 14893
spec 14801 0 3666
= 1 14893
= 14893 1
+ 0 51
spec 3 51 3666
= 14893 6656
= 14892 1
* 0 14854
spec 49 14854 3666
= 14892 48
refl 14892
law 14905
subst 14904 14793 14854 14878 14906
subst 14901 14902 0 14903 14907
refl 14893
law 14909
subst 14900 14892 0 14908 14910
subst 14897 14898 51 14899 14911
subst 14896 14893 51 14912 14910
mp 14894 14895 14913
intro 14914
mp 14803 14891 14915
intro 14916
mp 14806 3666 14917
= 169 17
imp 14919 89
all 14920
imp 14921 89
spec 181 5 3666
= 2 17
imp 14924 89
all 14925
imp 14926 89
= 438 0
imp 14928 89
all 14929
imp 14930 89
imp 97 14184
imp 14931 14932
= 305 17
imp 14934 89
all 14935
imp 14936 89
= 305 5
imp 14938 89
all 14939
imp 14940 89
imp 108 14941
imp 14937 14942
all 14943
spec 125 6 3666
spec 14944 0 14945
spec 14933 5 14946
mp 566 14947 3666
spec 97 5 3666
mp 14927 14948 14949
mp 14922 14923 14950
intro 14951
dne 14952
intro 14953
intro 14954
gen 14955
gen 14956
mp 14842 3666 14957
mp 14806 14958 14917
intro 14959
mp 14845 14918 14960
intro 14961
mp 14848 14849 14962
intro 14963
mp 14790 14791 14964
intro 14965
gen 14966
mp 2892 14748 14967
intro 14968
imp 931 744
= 113 51
imp 14971 89
all 14972
imp 14973 89
imp 14974 191
imp 14975 89
imp 14970 14976
imp 14977 89
imp 14978 89
all 14979
= 25 127
imp 14981 89
all 14982
imp 14983 89
imp 14984 779
= 128 17
imp 14986 89
all 14987
imp 14988 89
imp 14989 191
imp 14990 89
imp 14985 14991
imp 14992 89
imp 14993 89
all 14994
imp 14995 89
spec 626 5 3666
spec 14996 51 14997
= 5 51
imp 14931 191
= 2 112
imp 15001 89
all 15002
imp 15003 89
= 1765 408
imp 1362 1868
imp 15006 89
imp 15007 89
imp 15005 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
imp 15004 15022
imp 15023 89
imp 15000 15024
imp 15025 89
imp 15026 2737
imp 15027 89
imp 15028 89
imp 1824 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
all 15035
imp 15036 89
spec 1903 1 3666
spec 1902 5 15038
= 231 7357
imp 15040 89
all 15041
imp 15042 89
= 231 8292
imp 15043 15044
+ 7357 1
= 15046 51
imp 15047 89
all 15048
imp 15049 89
imp 15050 191
imp 15051 89
imp 15045 15052
imp 15053 89
imp 5540 2737
imp 15055 89
imp 15056 89
imp 1824 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
imp 5581 1608
imp 15066 89
imp 15067 89
imp 1824 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 2806 89
all 15077
imp 15078 89
imp 15079 15040
+ 2805 1
= 15081 51
imp 15082 89
all 15083
imp 15084 89
imp 15085 191
imp 15086 89
imp 15080 15087
imp 15088 89
imp 15026 1608
imp 15090 89
imp 15091 89
imp 1824 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
imp 15089 15100
imp 15076 15101
= 231 11085
imp 15103 89
all 15104
imp 15105 89
imp 15106 5563
+ 11085 1
= 15108 51
imp 15109 89
all 15110
imp 15111 89
imp 15112 191
imp 15113 89
imp 15107 15114
imp 15115 89
imp 15116 2842
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
imp 15121 2737
imp 15122 89
imp 15123 89
imp 1824 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 2816 15037
imp 15132 15133
all 15134
spec 4939 0 4940
spec 15135 5 15136
spec 15102 1 15137
mp 15065 15138 3666
imp 235 7829
= 8 51
imp 15141 89
all 15142
imp 15143 89
imp 15144 1454
imp 15145 89
imp 15140 15146
imp 15147 89
= 1 7357
refl 8292
law 15150
subst 15149 8292 17 8296 15151
subst 15148 17 8292 15152 3666
mp 15054 15139 15153
mp 15037 15039 15154
mp 14999 3666 15155
intro 15156
gen 15157
mp 14980 14998 15158
intro 15159
dne 15160
intro 15161
gen 15162
gen 15163
mp 2861 14969 15164
intro 15165
= 305 408
imp 15167 89
all 15168
imp 15169 89
imp 15170 191
= 1178 127
imp 15172 89
all 15173
imp 15174 89
= 1183 414
imp 1496 1585
imp 15177 89
imp 15178 89
imp 15176 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 15175 15193
imp 15194 89
imp 15171 15195
imp 15196 89
imp 15197 1608
imp 15198 89
imp 15199 89
imp 1397 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 2735 89
all 15209
imp 7690 2375
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
spec 2384 127 3666
spec 15218 112 15219
= 1194 414
imp 15221 89
all 15222
imp 15223 89
imp 15224 191
= 2522 306
imp 15226 89
all 15227
imp 15228 89
= 2527 471
imp 1689 4378
imp 15231 89
imp 15232 89
imp 15230 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
imp 15229 15247
imp 15248 89
imp 15225 15249
imp 15250 89
imp 15251 5090
imp 15252 89
imp 15253 89
imp 1520 15254
imp 15255 89
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 5419 89
imp 15197 15263
imp 15264 89
imp 15265 89
imp 1932 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
spec 15260 5 3666
spec 15269 1 3666
mp 1956 3666 3666
= 8266 2130
imp 2598 15275
imp 2604 2421
imp 15277 89
imp 15276 15278
imp 15279 89
imp 2520 2421
imp 1800 9246
imp 15282 89
imp 15283 89
imp 2528 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 2526 15298
imp 15299 89
imp 15281 15300
imp 15301 89
imp 15302 89
imp 2516 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 2695 2729
imp 15308 15309
imp 4020 2421
imp 4063 2429
imp 15312 89
imp 15313 89
imp 1800 15314
imp 15315 89
imp 15316 89
imp 4028 15317
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
imp 4026 15331
imp 15332 89
imp 15311 15333
imp 15334 89
imp 15335 89
imp 5674 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
imp 2516 2576
imp 15341 15342
all 15343
+ 1184 127
= 231 15345
imp 15346 89
all 15347
imp 15348 89
= 231 1183
imp 15349 15350
+ 15345 1
= 15352 51
imp 15353 89
all 15354
imp 15355 89
imp 15356 191
imp 15357 89
imp 15351 15358
imp 15359 89
imp 15360 2454
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 15350 89
all 15366
imp 15367 89
= 231 6607
imp 15368 15369
+ 1183 1
= 15371 51
imp 15372 89
all 15373
imp 15374 89
imp 15375 191
imp 15376 89
imp 15370 15377
imp 15378 89
imp 15379 2374
imp 15365 15380
all 15381
all 15382
spec 2464 306 3666
spec 15383 127 15384
spec 15344 1 15385
spec 15310 17 15386
mp 2735 15387 3666
mp 15280 15388 3666
mp 2782 3666 15389
imp 5679 5090
imp 15391 89
imp 15392 89
imp 1520 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 6110 5141
imp 15402 89
imp 15403 89
imp 1713 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
imp 2582 5419
imp 1932 15413
imp 15412 15414
imp 6178 5424
imp 15416 89
imp 15417 89
imp 2644 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
imp 5679 5089
imp 1520 15427
imp 15426 15428
all 15429
= 231 7872
imp 15431 89
all 15432
imp 15433 89
imp 15434 6125
+ 7872 1
= 15436 51
imp 15437 89
all 15438
imp 15439 89
imp 15440 191
imp 15441 89
imp 15435 15442
imp 15443 89
= 7 1327
imp 15445 89
all 15446
imp 15447 89
imp 15448 1454
= 8797 5
imp 15450 89
all 15451
imp 15452 89
= 8802 127
imp 8827 1526
imp 15455 89
imp 15456 89
imp 1800 15457
imp 15458 89
imp 15459 89
imp 15454 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 15453 15474
imp 15475 89
imp 15449 15476
imp 15477 89
imp 15478 89
imp 15444 15479
imp 15480 89
imp 15481 89
all 15482
imp 15483 89
imp 15484 1608
imp 15485 89
imp 15486 89
imp 1260 15487
imp 15488 89
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
all 15493
imp 15494 89
imp 6110 1738
imp 1713 15496
imp 15495 15497
all 15498
all 15499
+ 1195 414
= 231 15501
imp 15502 89
all 15503
imp 15504 89
imp 15505 6575
+ 15501 1
= 15507 51
imp 15508 89
all 15509
imp 15510 89
imp 15511 191
imp 15512 89
imp 15506 15513
imp 15514 89
imp 15515 2577
imp 15516 89
imp 15517 89
all 15518
imp 15519 89
imp 15520 1608
imp 15521 89
imp 15522 89
imp 1397 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 6580 89
all 15532
imp 15533 89
imp 15534 15346
+ 6579 1
= 15536 51
imp 15537 89
all 15538
imp 15539 89
imp 15540 191
imp 15541 89
imp 15535 15542
imp 15543 89
imp 15544 2669
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 15549 1738
imp 1643 15550
imp 15531 15551
all 15552
all 15553
all 15554
spec 2681 306 3666
spec 15555 127 15556
spec 15500 112 15557
spec 15430 5 15558
spec 15415 1 15559
mp 15401 15560 3666
mp 1956 15561 3666
mp 2735 15562 3666
mp 2736 15390 15563
intro 15564
mp 2784 15274 15565
intro 15566
mp 2787 15273 15567
intro 15568
mp 15271 15272 15569
intro 15570
mp 15262 3666 15571
intro 15572
gen 15573
mp 15210 15220 15574
intro 15575
dne 15576
mp 15208 3666 15577
intro 15578
gen 15579
mp 5035 5036 15580
intro 15581
dne 15582
intro 15583
intro 15584
gen 15585
gen 15586
gen 15587
gen 15588
mp 2799 15166 15589
intro 15590
= 112 69
= 127 810
* 127 112
= 64 15594
imp 1369 3786
imp 15596 89
imp 15597 89
imp 407 15598
imp 15599 89
imp 15600 89
all 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 10235 5557
imp 1362 15607
imp 10772 104
imp 1713 15609
all 15610
spec 726 306 3666
spec 15611 5 15612
spec 15608 112 15613
mp 1397 15614 3666
mp 15606 15615 3666
subst 3667 5 112 15616 3937
= 9067 15594
imp 2520 3809
= 11604 17
imp 15620 89
imp 1294 15621
imp 15622 89
imp 15623 89
imp 2552 15624
imp 15625 89
imp 15626 89
imp 1800 15627
imp 15628 89
imp 15629 89
imp 2528 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
imp 2526 15644
imp 15645 89
imp 15619 15646
imp 15647 89
imp 15648 89
imp 2516 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
imp 5679 104
imp 15341 15655
imp 4155 2421
imp 4199 2429
imp 15658 89
imp 15659 89
imp 1800 15660
imp 15661 89
imp 15662 89
imp 4163 15663
imp 15664 89
imp 15665 89
all 15666
imp 15667 89
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 4161 15677
imp 15678 89
imp 15657 15679
imp 15680 89
imp 15681 89
imp 6105 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
imp 6110 104
imp 15687 15688
all 15689
+ 1327 127
= 231 15691
imp 15692 89
all 15693
imp 15694 89
= 231 2527
imp 15695 15696
+ 15691 1
= 15698 51
imp 15699 89
all 15700
imp 15701 89
imp 15702 191
imp 15703 89
imp 15697 15704
imp 15705 89
imp 15706 2454
imp 15707 89
imp 15708 89
all 15709
imp 15710 89
imp 15706 2488
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15716 104
imp 15711 15717
all 15718
all 15719
spec 2498 408 3666
spec 15720 306 15721
spec 15690 1 15722
spec 15656 17 15723
mp 2582 15724 3666
mp 15654 15725 3666
subst 5561 1 17 15726 5598
refl 810
law 15728
subst 15618 17 1 15727 15729
subst 15595 112 5 15617 15730
subst 3917 59 810 15731 3666
intro 15732
mp 1607 3666 3666
intro 15734
intro 15735
mp 2583 3666 15736
intro 15737
dne 15738
mp 1607 15733 15739
intro 15740
mp 2582 3666 3666
intro 15742
intro 15743
mp 2583 3666 15744
intro 15745
dne 15746
mp 2582 15741 15747
intro 15748
mp 2584 3666 3666
intro 15750
intro 15751
mp 2586 3666 15752
intro 15753
dne 15754
mp 2584 15749 15755
intro 15756
mp 1397 3666 3666
intro 15758
intro 15759
mp 2586 3666 15760
intro 15761
dne 15762
mp 1397 15757 15763
intro 15764
mp 2587 15765 3666
mp 15593 3666 15766
intro 15767
gen 15768
mp 2589 3666 15769
intro 15770
dne 15771
mp 15592 3666 15772
intro 15773
gen 15774
mp 2592 3666 15775
intro 15776
dne 15777
intro 15778
intro 15779
intro 15780
gen 15781
gen 15782
gen 15783
gen 15784
gen 15785
mp 2682 15591 15786
intro 15787
imp 949 3809
= 2619 306
imp 2644 15624
imp 15791 89
imp 15792 89
imp 1932 15793
imp 15794 89
imp 15795 89
imp 15790 15796
imp 15797 89
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 8527 15810
imp 15811 89
imp 15789 15812
imp 15813 89
imp 949 191
imp 1932 2761
imp 15816 89
imp 15817 89
imp 15790 15818
imp 15819 89
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
all 15830
imp 15831 89
imp 8527 15832
imp 15833 89
imp 15815 15834
imp 15835 89
imp 15836 6655
imp 15814 15837
imp 6742 1454
imp 1362 2708
imp 15840 89
imp 15841 89
imp 6748 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
imp 6747 15856
imp 15857 89
imp 15839 15858
imp 15859 89
imp 6769 104
imp 15860 15861
all 15862
spec 1580 1 3666
spec 1579 112 15864
spec 15863 17 15865
spec 15838 5 15866
mp 2453 15867 3666
imp 2612 2421
imp 2644 2429
imp 15870 89
imp 15871 89
imp 1800 15872
imp 15873 89
imp 15874 89
imp 2620 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
all 15887
imp 15888 89
imp 2618 15889
imp 15890 89
imp 15869 15891
imp 15892 89
imp 15893 89
imp 2608 15894
imp 15895 89
imp 15896 89
all 15897
imp 15898 89
imp 2699 3809
imp 1260 15624
imp 15901 89
imp 15902 89
imp 1800 15903
imp 15904 89
imp 15905 89
imp 2705 15906
imp 15907 89
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
all 15918
imp 15919 89
imp 2704 15920
imp 15921 89
imp 15900 15922
imp 15923 89
imp 15924 89
imp 2695 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 2608 15893
imp 15930 15931
all 15310
imp 5699 89
all 15934
imp 15935 89
imp 15936 7675
+ 5698 1
= 15938 51
imp 15939 89
all 15940
imp 15941 89
imp 15942 191
imp 15943 89
imp 15937 15944
imp 15945 89
imp 15946 2454
imp 15947 89
imp 15948 89
all 15949
imp 15950 89
imp 7690 2374
imp 15951 15952
all 15953
all 15954
spec 2464 127 3666
spec 15955 112 15956
spec 15933 5 15957
spec 15932 1 15958
mp 15899 15959 3666
mp 2416 15960 3666
mp 2487 15868 15961
intro 15962
mp 2453 3666 3666
intro 15964
intro 15965
mp 2455 3666 15966
intro 15967
dne 15968
mp 2453 15963 15969
intro 15970
mp 2416 3666 3666
intro 15972
intro 15973
mp 2455 3666 15974
intro 15975
dne 15976
mp 2416 15971 15977
intro 15978
mp 2456 15979 3666
mp 37 3666 15980
intro 15981
gen 15982
mp 2458 3666 15983
intro 15984
dne 15985
intro 15986
intro 15987
gen 15988
gen 15989
gen 15990
gen 15991
mp 2499 15788 15992
intro 15993
= 169 127
imp 15995 89
all 15996
imp 15997 89
imp 15998 2421
= 1653 306
imp 1932 2432
imp 16001 89
imp 16002 89
imp 16000 16003
imp 16004 89
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
imp 14989 16017
imp 16018 89
imp 15999 16019
imp 16020 89
imp 2612 3809
imp 1800 15793
imp 16023 89
imp 16024 89
imp 2620 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
all 16037
imp 16038 89
imp 2618 16039
imp 16040 89
imp 16022 16041
imp 16042 89
= 6674 1907
imp 2406 16044
imp 2412 1454
imp 16046 89
imp 16045 16047
imp 16048 89
= 6674 2130
imp 2598 16050
imp 2604 1454
imp 16052 89
imp 16051 16053
imp 16054 89
imp 2608 104
imp 16055 16056
= 6674 2594
imp 2685 16058
imp 2691 1454
imp 16060 89
imp 16059 16061
imp 16062 89
imp 2695 104
imp 16063 16064
all 16065
= 18 2505
imp 7278 16067
= 2508 112
imp 16069 89
all 16070
imp 16071 89
imp 16072 1454
imp 16073 89
imp 16068 16074
imp 16075 89
imp 7278 7811
imp 16072 191
imp 16078 89
imp 16077 16079
imp 16080 89
imp 16081 104
imp 16076 16082
all 16083
all 16084
spec 2401 1907 3666
spec 16085 51 16086
spec 16066 1 16087
spec 16057 5 16088
mp 2416 16089 3666
mp 16049 16090 3666
subst 16043 1 5 16091 3666
intro 16092
mp 2453 16093 15969
intro 16094
mp 2416 16095 15977
intro 16096
mp 2456 16097 3666
mp 16021 3666 16098
intro 16099
gen 16100
mp 2458 3666 16101
intro 16102
dne 16103
intro 16104
intro 16105
gen 16106
gen 16107
gen 16108
gen 16109
mp 2465 15994 16110
intro 16111
imp 132 89
= 18 25
= 8286 13
= 112 5
imp 16115 16116
all 16117
spec 46 5 3666
spec 16118 1 16119
spec 44 17 16120
= 2340 1
= 1 135
imp 3698 8475
spec 206 112 3666
spec 16124 17 16125
mp 16113 16126 3666
mp 1459 8563 16127
refl 25
law 16129
subst 16123 25 112 16128 16130
mp 2387 3666 3666
intro 16132
intro 16133
mp 2390 3666 16134
intro 16135
dne 16136
mp 1459 16137 16127
subst 16122 112 25 16131 16138
mp 16114 16121 16139
mp 104 3666 16140
intro 16141
mp 2393 3666 3666
intro 16143
intro 16144
mp 2395 3666 16145
intro 16146
dne 16147
mp 132 16148 3666
subst 5561 1 0 16149 5598
mp 2388 3666 3666
intro 16151
intro 16152
mp 2390 3666 16153
intro 16154
dne 16155
mp 132 16156 3666
subst 5557 0 1 16150 16157
mp 104 3666 16158
intro 16159
mp 16113 16142 16160
intro 16161
dne 16162
intro 16163
intro 16164
gen 16165
gen 16166
gen 16167
gen 16168
mp 2402 16112 16169
intro 16170
imp 2341 89
all 16172
imp 16173 89
= 231 18
imp 16174 16175
+ 2340 1
= 16177 51
imp 16178 89
all 16179
imp 16180 89
imp 16181 191
imp 16182 89
imp 16176 16183
imp 16184 89
imp 16185 89
all 16186
= 25 1907
imp 16188 89
all 16189
imp 16190 89
= 8 2340
imp 16191 16192
= 2343 17
imp 16194 89
all 16195
imp 16196 89
imp 16197 191
imp 16198 89
imp 16193 16199
imp 16200 89
imp 16201 89
all 16202
imp 16203 89
spec 626 8 3666
spec 16204 51 16205
imp 13660 89
imp 1100 191
= 1460 306
imp 1932 1554
imp 16210 89
imp 16211 89
imp 16209 16212
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 117 16226
imp 16227 89
imp 16208 16228
imp 16229 89
imp 16230 89
all 16231
spec 2334 1 3666
spec 2333 5 16233
imp 2674 89
all 16235
imp 16236 89
spec 16235 1 3666
= 6674 2340
imp 2339 16239
imp 2347 1454
imp 16241 89
imp 16240 16242
imp 16243 89
imp 16244 16231
imp 16245 89
spec 2491 5 3666
mp 16244 3666 3666
mp 16230 16248 3666
intro 16249
mp 16246 16247 16250
intro 16251
mp 2493 16238 16252
intro 16253
mp 16237 3666 16254
intro 16255
gen 16256
mp 16232 16234 16257
intro 16258
dne 16259
mp 16207 3666 16260
intro 16261
gen 16262
mp 16187 16206 16263
intro 16264
dne 16265
gen 16266
gen 16267
mp 2385 16171 16268
intro 16269
= 14139 17
imp 16271 89
all 16272
imp 16273 89
imp 16274 191
= 25 250
imp 16276 89
all 16277
imp 16278 89
= 1325 409
= 1194 2216
imp 16281 89
all 16282
imp 16283 89
+ 2221 306
= 17 16285
imp 16286 89
all 16287
imp 16288 89
imp 16289 89
imp 16284 16290
imp 16291 89
imp 16292 89
imp 2213 16293
imp 16294 89
imp 16295 89
imp 407 16296
imp 16297 89
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
all 16302
imp 16303 89
imp 16304 1423
imp 16305 89
imp 16306 89
imp 16280 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16279 16321
imp 16322 89
imp 16275 16323
imp 16324 89
imp 16325 89
all 16326
imp 16327 89
all 16328
imp 2334 16329
all 16330
imp 747 191
= 25 0
imp 16333 89
all 16334
imp 16335 89
= 1325 0
= 1194 394
imp 16338 89
all 16339
imp 16340 89
+ 399 306
= 17 16342
imp 16343 89
all 16344
imp 16345 89
imp 16346 89
imp 16341 16347
imp 16348 89
imp 16349 89
imp 646 16350
imp 16351 89
imp 16352 89
imp 407 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
imp 16361 1423
imp 16362 89
imp 16363 89
imp 16337 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16336 16378
imp 16379 89
imp 16332 16380
imp 16381 89
imp 16382 89
all 16383
imp 16384 89
all 16385
ind 2334
imp 235 1905
imp 216 89
all 16389
imp 16390 89
imp 16361 1965
imp 16392 89
imp 16393 89
imp 7386 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
imp 16391 16408
imp 16409 89
imp 16388 16410
imp 16411 89
spec 16383 0 3666
imp 235 16412
spec 1988 0 3666
spec 16414 1 16415
imp 10737 235
imp 97 16417
spec 210 0 3666
spec 16418 1 16419
mp 97 16420 3939
refl 0
law 16422
subst 191 0 1 3666 16423
mp 191 3666 16424
intro 16425
mp 10737 16421 16426
mp 235 16416 16427
mp 16412 16413 16428
intro 16429
mp 16385 3666 16430
intro 16431
imp 235 1763
imp 16361 2173
imp 16434 89
imp 16435 89
imp 7386 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
imp 16391 16450
imp 16451 89
imp 16433 16452
imp 16453 89
spec 16383 51 3666
subst 5561 1 0 3666 5598
spec 1854 0 3666
subst 16454 0 1 16456 16457
mp 16454 16455 16458
intro 16459
mp 16385 3666 16460
intro 16461
mp 192 16432 16462
intro 16463
dne 16464
gen 16465
mp 16386 16387 16466
spec 198 1 3666
mp 192 16468 3666
= 2266 112
imp 16470 89
all 16471
imp 16472 89
imp 16473 191
= 113 304
imp 16475 89
all 16476
imp 16477 89
= 1460 1170
imp 2300 1554
imp 16480 89
imp 16481 89
imp 16479 16482
imp 16483 89
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
all 16494
imp 16495 89
imp 16478 16496
imp 16497 89
imp 16474 16498
imp 16499 89
imp 16500 89
all 16501
imp 16502 89
imp 14937 191
= 1325 414
imp 1496 1423
imp 16506 89
imp 16507 89
imp 16505 16508
imp 16509 89
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
imp 14984 16522
imp 16523 89
imp 16504 16524
imp 16525 89
imp 16526 89
all 16527
= 1194 17
imp 16529 89
all 16530
imp 16531 89
imp 16532 191
= 1325 471
imp 1689 1423
imp 16535 89
imp 16536 89
imp 16534 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
imp 8522 16551
imp 16552 89
imp 16533 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
spec 16558 1 3666
= 2088 127
imp 16560 89
all 16561
imp 16562 89
imp 16563 191
= 128 307
imp 16565 89
all 16566
imp 16567 89
= 1653 1370
imp 2129 1716
imp 16570 89
imp 16571 89
imp 16569 16572
imp 16573 89
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
all 16584
imp 16585 89
imp 16568 16586
imp 16587 89
imp 16564 16588
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
= 1194 250
imp 16594 89
all 16595
imp 16596 89
imp 16597 191
= 2205 471
imp 1689 2244
imp 16600 89
imp 16601 89
imp 16599 16602
imp 16603 89
imp 16604 89
all 16605
imp 16606 89
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 2752 16616
imp 16617 89
imp 16598 16618
imp 16619 89
imp 16620 89
all 16621
imp 13104 89
all 16623
imp 16624 89
spec 16625 6 3666
= 10402 306
imp 16627 89
all 16628
imp 16629 89
imp 16630 191
= 2614 409
imp 16632 89
all 16633
imp 16634 89
= 2619 1335
imp 10436 2761
imp 16637 89
imp 16638 89
imp 16636 16639
imp 16640 89
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
imp 16635 16653
imp 16654 89
imp 16631 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
imp 16563 216
imp 1713 2136
imp 16662 89
imp 16663 89
imp 2129 16664
imp 16665 89
imp 16666 89
imp 16569 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
all 16679
imp 16680 89
imp 16568 16681
imp 16682 89
imp 16661 16683
imp 16684 89
spec 16658 8 3666
= 10402 5
imp 16687 89
all 16688
imp 16689 89
= 18 0
imp 16690 16691
= 8 409
imp 16693 89
all 16694
imp 16695 89
= 1907 1335
* 59 2594
= 16698 17
imp 16699 89
imp 1294 16700
imp 16701 89
imp 16702 89
imp 1956 16703
imp 16704 89
imp 16705 89
imp 10436 16706
imp 16707 89
imp 16708 89
imp 16697 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
all 16715
imp 16716 89
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16696 16723
imp 16724 89
imp 16692 16725
imp 16726 89
subst 8726 112 168 3666 8993
= 1194 112
imp 16729 89
all 16730
imp 16731 89
imp 16732 1454
= 113 306
imp 16734 89
all 16735
imp 16736 89
= 1460 471
imp 1689 1529
imp 16739 89
imp 16740 89
imp 16738 16741
imp 16742 89
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
imp 16737 16755
imp 16756 89
imp 16733 16757
imp 16758 89
= 3333 127
imp 16760 89
all 16761
imp 16762 89
imp 16763 2421
= 128 408
imp 16765 89
all 16766
imp 16767 89
= 1653 1083
imp 3367 2432
imp 16770 89
imp 16771 89
imp 16769 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
all 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 16768 16786
imp 16787 89
imp 16764 16788
imp 16789 89
= 3333 304
imp 16791 89
all 16792
imp 16793 89
imp 16794 191
= 2026 1083
imp 3367 2065
imp 16797 89
imp 16798 89
imp 16796 16799
imp 16800 89
imp 16801 89
all 16802
imp 16803 89
imp 16804 89
all 16805
imp 16806 89
imp 16807 89
all 16808
imp 16809 89
imp 16810 89
all 16811
imp 16812 89
imp 15170 16813
imp 16814 89
imp 16795 16815
imp 16816 89
= 10402 304
imp 16818 89
all 16819
imp 16820 89
imp 16821 16333
= 305 409
imp 16823 89
all 16824
imp 16825 89
= 2026 1335
* 59 4666
= 16828 17
imp 16829 89
imp 1294 16830
imp 16831 89
imp 16832 89
imp 2062 16833
imp 16834 89
imp 16835 89
imp 10436 16836
imp 16837 89
imp 16838 89
imp 16827 16839
imp 16840 89
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
all 16851
imp 16852 89
imp 16826 16853
imp 16854 89
imp 16822 16855
imp 16856 89
imp 16817 16857
imp 16790 16858
= 1171 306
imp 16860 89
all 16861
imp 16862 89
imp 16863 1454
= 2614 414
imp 16865 89
all 16866
imp 16867 89
= 2619 1184
imp 1223 2647
imp 16870 89
imp 16871 89
imp 16869 16872
imp 16873 89
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
all 16881
imp 16882 89
imp 16883 89
all 16884
imp 16885 89
imp 16868 16886
imp 16887 89
imp 16864 16888
imp 16889 89
= 1171 307
imp 16891 89
all 16892
imp 16893 89
imp 16894 191
= 7863 1184
imp 1223 7903
imp 16897 89
imp 16898 89
imp 16896 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
imp 15224 16913
imp 16914 89
imp 16895 16915
imp 16916 89
= 10490 307
imp 16918 89
all 16919
imp 16920 89
imp 16921 216
= 1194 1170
imp 16923 89
all 16924
imp 16925 89
= 7863 1469
imp 6433 2136
imp 16928 89
imp 16929 89
imp 10520 16930
imp 16931 89
imp 16932 89
imp 16927 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 16944 89
all 16945
imp 16946 89
imp 16926 16947
imp 16948 89
imp 16922 16949
imp 16950 89
imp 16917 16951
imp 16890 16952
all 16953
imp 7604 1454
= 1460 1327
imp 4375 1529
imp 16957 89
imp 16958 89
imp 16956 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
all 16965
imp 16966 89
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
imp 4538 16973
imp 16974 89
imp 16955 16975
imp 16976 89
= 3894 250
imp 16978 89
all 16979
imp 16980 89
imp 16981 191
= 2205 1327
imp 4375 2244
imp 16984 89
imp 16985 89
imp 16983 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
all 16998
imp 16999 89
imp 4867 17000
imp 17001 89
imp 16982 17002
imp 17003 89
+ 5847 1
= 17005 250
imp 17006 89
all 17007
imp 17008 89
imp 17009 216
= 2205 1662
imp 11740 2303
imp 17012 89
imp 17013 89
imp 17011 17014
imp 17015 89
imp 17016 89
all 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
all 17026
imp 17027 89
imp 7599 17028
imp 17029 89
imp 17010 17030
imp 17031 89
imp 17004 17032
imp 16977 17033
all 17034
all 17035
spec 2329 127 3666
spec 17036 17 17037
spec 16954 5 17038
spec 16859 1 17039
mp 16759 17040 3666
mp 16620 17041 3666
subst 16727 168 112 16728 17042
mp 16685 16686 17043
intro 17044
mp 16660 3666 17045
intro 17046
gen 17047
mp 16622 16626 17048
intro 17049
dne 17050
mp 16593 3666 17051
intro 17052
gen 17053
mp 16528 16559 17054
intro 17055
dne 17056
mp 16503 3666 17057
intro 17058
gen 17059
mp 196 16469 17060
intro 17061
dne 17062
mp 16328 3666 17063
intro 17064
= 14134 5
imp 17066 89
all 17067
imp 17068 89
imp 17069 1763
= 8 168
imp 17071 89
all 17072
imp 17073 89
= 1907 307
= 1194 5849
imp 17076 89
all 17077
imp 17078 89
+ 5854 306
= 17 17080
imp 17081 89
all 17082
imp 17083 89
imp 17084 89
imp 17079 17085
imp 17086 89
imp 17087 89
imp 7393 17088
imp 17089 89
imp 17090 89
imp 407 17091
imp 17092 89
imp 17093 89
all 17094
imp 17095 89
imp 17096 89
all 17097
imp 17098 89
imp 17099 2173
imp 17100 89
imp 17101 89
imp 17075 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
imp 17107 89
all 17108
imp 17109 89
imp 17110 89
all 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17074 17116
imp 17117 89
imp 17070 17118
imp 17119 89
spec 16326 51 3666
= 14139 5
imp 17122 89
all 17123
imp 17124 89
imp 17125 1763
= 8 250
imp 17127 89
all 17128
imp 17129 89
= 1907 409
imp 16304 2173
imp 17132 89
imp 17133 89
imp 17131 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
imp 17130 17148
imp 17149 89
imp 17126 17150
imp 17151 89
spec 1854 6 3666
subst 17152 0 1 16456 17153
mp 17120 17121 17154
intro 17155
mp 16328 3666 17156
intro 17157
mp 192 17065 17158
intro 17159
dne 17160
gen 17161
intro 17162
gen 17163
mp 16331 16467 17164
mp 2335 16270 17165
intro 17166
imp 5075 89
= 17 112
imp 17169 89
imp 6655 89
imp 17171 14941
imp 997 17172
spec 210 17 3666
spec 17173 112 17174
mp 1459 17175 10691
subst 5077 17 112 3666 5395
mp 5075 3666 17177
intro 17178
mp 17170 17176 17179
imp 2092 16691
imp 2062 16703
imp 17182 89
imp 17183 89
imp 2129 17184
imp 17185 89
imp 17186 89
imp 2094 17187
imp 17188 89
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
imp 311 17201
imp 17202 89
imp 17181 17203
imp 17204 89
imp 2020 1454
imp 2062 1526
imp 17207 89
imp 17208 89
imp 1689 17209
imp 17210 89
imp 17211 89
imp 2027 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
imp 2025 17226
imp 17227 89
imp 17206 17228
imp 17229 89
+ 304 5
= 17231 306
imp 3337 3809
imp 3367 15793
imp 17234 89
imp 17235 89
imp 3343 17236
imp 17237 89
imp 17238 89
all 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
imp 3342 17250
imp 17251 89
imp 17233 17252
imp 17253 89
= 3333 307
imp 17255 89
all 17256
imp 17257 89
imp 17258 191
= 1194 408
imp 17260 89
all 17261
imp 17262 89
= 7863 1083
imp 3367 7903
imp 17265 89
imp 17266 89
imp 17264 17267
imp 17268 89
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
all 17279
imp 17280 89
imp 17263 17281
imp 17282 89
imp 17259 17283
imp 17284 89
= 113 0
imp 10406 17286
* 59 12051
= 17288 17
imp 17289 89
imp 1294 17290
imp 17291 89
imp 17292 89
imp 6433 17293
imp 17294 89
imp 17295 89
imp 10436 17296
imp 17297 89
imp 17298 89
imp 10412 17299
imp 17300 89
imp 17301 89
all 17302
imp 17303 89
imp 17304 89
all 17305
imp 17306 89
imp 17307 89
all 17308
imp 17309 89
imp 17310 89
all 17311
imp 17312 89
imp 10411 17313
imp 17314 89
imp 17287 17315
imp 17316 89
imp 17285 17317
imp 17254 17318
imp 17232 17319
+ 307 17
= 17321 408
= 1171 409
imp 17323 89
all 17324
imp 17325 89
imp 17326 191
= 3333 414
imp 17328 89
all 17329
imp 17330 89
= 3489 1184
imp 1223 7999
imp 17333 89
imp 17334 89
imp 17332 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
imp 17346 89
all 17347
imp 17348 89
imp 17331 17349
imp 17350 89
imp 17327 17351
imp 17352 89
= 10490 409
imp 17354 89
all 17355
imp 17356 89
imp 17357 216
= 3333 1170
imp 17359 89
all 17360
imp 17361 89
= 3489 1469
imp 3526 2136
imp 17364 89
imp 17365 89
imp 10520 17366
imp 17367 89
imp 17368 89
imp 17363 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
all 17381
imp 17382 89
imp 17362 17383
imp 17384 89
imp 17358 17385
imp 17386 89
imp 17353 17387
imp 8748 17388
imp 17322 17389
all 17390
+ 409 17
= 17392 414
imp 4345 1454
imp 4375 2555
imp 17395 89
imp 17396 89
imp 4351 17397
imp 17398 89
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
all 17403
imp 17404 89
imp 17405 89
all 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
imp 4350 17411
imp 17412 89
imp 17394 17413
imp 17414 89
= 3894 1170
imp 17416 89
all 17417
imp 17418 89
imp 17419 191
= 1171 471
imp 17421 89
all 17422
imp 17423 89
= 7436 1327
imp 4375 7550
imp 17426 89
imp 17427 89
imp 17425 17428
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
all 17440
imp 17441 89
imp 17424 17442
imp 17443 89
imp 17420 17444
imp 17445 89
= 17005 1170
imp 17447 89
all 17448
imp 17449 89
imp 17450 216
= 1171 1370
imp 17452 89
all 17453
imp 17454 89
= 7436 1662
imp 7472 2136
imp 17457 89
imp 17458 89
imp 11740 17459
imp 17460 89
imp 17461 89
imp 17456 17462
imp 17463 89
imp 17464 89
all 17465
imp 17466 89
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
imp 17473 89
all 17474
imp 17475 89
imp 17455 17476
imp 17477 89
imp 17451 17478
imp 17479 89
imp 17446 17480
imp 17415 17481
imp 17393 17482
all 17483
all 17484
= 1990 471
= 4428 127
imp 17487 89
all 17488
imp 17489 89
imp 17490 1454
= 128 1083
imp 17492 89
all 17493
imp 17494 89
= 1653 1232
imp 4462 1995
imp 17497 89
imp 17498 89
imp 17496 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
imp 17495 17513
imp 17514 89
imp 17491 17515
imp 17516 89
= 4428 304
imp 17518 89
all 17519
imp 17520 89
imp 17521 191
= 305 1083
imp 17523 89
all 17524
imp 17525 89
= 2026 1232
imp 4462 2065
imp 17528 89
imp 17529 89
imp 17527 17530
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
imp 17526 17544
imp 17545 89
imp 17522 17546
imp 17547 89
= 11329 304
imp 17549 89
all 17550
imp 17551 89
imp 17552 216
= 305 1335
imp 17554 89
all 17555
imp 17556 89
= 2026 1233
imp 11364 2139
imp 17559 89
imp 17560 89
imp 17558 17561
imp 17562 89
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
all 17573
imp 17574 89
imp 17557 17575
imp 17576 89
imp 17553 17577
imp 17578 89
imp 17548 17579
imp 17517 17580
imp 17486 17581
all 17582
all 17583
all 17584
spec 2167 127 3666
spec 17585 112 17586
spec 17485 1 17587
spec 17391 17 17588
spec 17320 5 17589
mp 2201 17590 3666
mp 10352 17591 3666
mp 17230 17592 3666
mp 17205 3666 17593
intro 17594
gen 17595
mp 2203 17180 17596
intro 17597
dne 17598
mp 2324 3666 17599
intro 17600
= 1 18
= 13 51
= 438 112
imp 17604 89
all 17605
imp 17606 89
imp 17607 1763
= 113 112
imp 17609 89
all 17610
imp 17611 89
= 1460 408
imp 1520 1830
imp 17614 89
imp 17615 89
imp 1362 17616
imp 17617 89
imp 17618 89
imp 17613 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
imp 17627 89
all 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
imp 17612 17633
imp 17634 89
imp 17608 17635
imp 17636 89
imp 17607 1454
imp 1362 1529
imp 17639 89
imp 17640 89
imp 17613 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
all 17647
imp 17648 89
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
all 17653
imp 17654 89
imp 17612 17655
imp 17656 89
imp 17638 17657
imp 17658 89
= 305 127
imp 17660 89
all 17661
imp 17662 89
imp 17663 2421
= 128 127
imp 17665 89
all 17666
imp 17667 89
= 1653 414
imp 1496 2432
imp 17670 89
imp 17671 89
imp 17669 17672
imp 17673 89
imp 17674 89
all 17675
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
imp 17668 17686
imp 17687 89
imp 17664 17688
imp 17689 89
imp 17663 191
imp 1496 1716
imp 17692 89
imp 17693 89
imp 17669 17694
imp 17695 89
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 17668 17708
imp 17709 89
imp 17691 17710
imp 17711 89
imp 17712 5557
imp 17690 17713
= 1194 306
imp 17715 89
all 17716
imp 17717 89
imp 17718 1454
= 2619 471
imp 1689 2647
imp 17721 89
imp 17722 89
imp 17720 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 17734 89
all 17735
imp 17736 89
imp 3891 17737
imp 17738 89
imp 17719 17739
imp 17740 89
imp 17718 191
imp 1689 2761
imp 17743 89
imp 17744 89
imp 17720 17745
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
imp 3891 17759
imp 17760 89
imp 17742 17761
imp 17762 89
imp 17763 104
imp 17741 17764
all 17765
imp 8123 1454
= 113 408
imp 17768 89
all 17769
imp 17770 89
= 1460 1083
imp 3367 1529
imp 17773 89
imp 17774 89
imp 17772 17775
imp 17776 89
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
all 17787
imp 17788 89
imp 17771 17789
imp 17790 89
imp 17767 17791
imp 17792 89
imp 8123 191
imp 3367 1554
imp 17795 89
imp 17796 89
imp 17772 17797
imp 17798 89
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
all 17809
imp 17810 89
imp 17771 17811
imp 17812 89
imp 17794 17813
imp 17814 89
imp 17815 104
imp 17793 17816
all 17817
all 17818
spec 1580 17 3666
spec 17819 17 17820
spec 17766 5 17821
spec 17714 51 17822
subst 2453 112 17 3666 3666
mp 17659 17823 17824
spec 2194 17 3666
mp 17637 17825 17826
subst 3667 5 51 17827 3937
= 231 51
imp 2086 191
imp 2020 17830
spec 13107 168 13108
spec 17831 1 17832
subst 8726 112 17 3666 8993
spec 92 168 3666
subst 8089 17 112 17834 17835
mp 2199 17833 17836
mp 2265 17837 3666
subst 5561 1 0 17838 5598
subst 17829 0 1 17839 14863
subst 17603 51 5 17828 17840
refl 8
law 17842
subst 17602 8 51 17841 17843
imp 8089 1763
= 2026 127
imp 2062 1830
imp 17847 89
imp 17848 89
imp 1800 17849
imp 17850 89
imp 17851 89
imp 17846 17852
imp 17853 89
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
all 17858
imp 17859 89
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
all 17864
imp 17865 89
imp 14941 17866
imp 17867 89
imp 17845 17868
imp 17869 89
= 250 193
subst 17871 17 112 17834 10588
spec 2194 168 3666
subst 17870 168 250 17872 17873
subst 10374 51 8 17844 17874
mp 2324 3666 17875
intro 17876
mp 17168 17601 17877
intro 17878
dne 17879
mp 2324 3666 17880
intro 17881
= 13 0
= 2 0
= 113 250
imp 17885 89
all 17886
imp 17887 89
imp 997 8470
imp 1647 17889
imp 108 3488
imp 13077 17891
all 17892
spec 125 250 3666
spec 17893 17 17894
spec 17890 168 17895
mp 1453 17896 3666
spec 102 17 3666
mp 17888 17897 17898
mp 2199 17833 17899
mp 2265 17900 3666
subst 5561 1 0 17901 5598
add0 0
law 17903
subst 17884 0 1 17902 17904
subst 17883 0 5 13113 17905
subst 17602 8 0 17906 17843
imp 10555 1905
imp 2129 1965
imp 17909 89
imp 17910 89
imp 10561 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
imp 17919 89
all 17920
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
imp 10560 17925
imp 17926 89
imp 17908 17927
imp 17928 89
imp 10555 17929
spec 1988 250 3666
spec 17930 168 17931
mp 2270 17932 13162
subst 10374 0 8 17907 17933
mp 2324 3666 17934
intro 17935
mp 10686 17882 17936
intro 17937
dne 17938
intro 17939
intro 17940
gen 17941
gen 17942
gen 17943
gen 17944
mp 2330 17167 17945
intro 17946
imp 14922 1763
= 25 17
imp 17949 89
all 17950
imp 17951 89
= 1325 306
imp 1397 1830
imp 17954 89
imp 17955 89
imp 1932 17956
imp 17957 89
imp 17958 89
imp 17953 17959
imp 17960 89
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
all 17971
imp 17972 89
imp 17952 17973
imp 17974 89
imp 17948 17975
imp 17976 89
* 52 51
= 17978 1
= 6714 5
= 8292 17
= 1825 5
imp 17982 17637
imp 657 17983
imp 722 17984
imp 722 17985
imp 17981 17986
= 7357 112
imp 17663 1763
imp 1713 1830
imp 17990 89
imp 17991 89
imp 1496 17992
imp 17993 89
imp 17994 89
imp 17669 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
imp 18003 89
all 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 17668 18009
imp 18010 89
imp 17989 18011
imp 18012 89
imp 1826 18013
imp 657 18014
imp 1643 18015
imp 13722 18016
imp 17988 18017
all 18018
= 2805 127
imp 17718 1763
imp 2644 1830
imp 18022 89
imp 18023 89
imp 1689 18024
imp 18025 89
imp 18026 89
imp 17720 18027
imp 18028 89
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
all 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
imp 3891 18041
imp 18042 89
imp 18021 18043
imp 18044 89
imp 1826 18045
imp 657 18046
imp 1956 18047
imp 1800 18048
imp 18020 18049
all 18050
all 18051
= 3333 408
imp 18053 89
all 18054
imp 18055 89
imp 18056 1763
= 1178 408
imp 18058 89
all 18059
imp 18060 89
= 1183 1083
imp 1260 1830
imp 18063 89
imp 18064 89
imp 3367 18065
imp 18066 89
imp 18067 89
imp 18062 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
all 18077
imp 18078 89
imp 18079 89
all 18080
imp 18081 89
imp 18061 18082
imp 18083 89
imp 18057 18084
imp 18085 89
imp 1826 18086
imp 1294 18087
imp 1397 18088
imp 1932 18089
imp 17953 18090
all 18091
all 18092
all 18093
= 1171 414
imp 18095 89
all 18096
imp 18097 89
imp 18098 1176
= 2522 414
imp 18100 89
all 18101
imp 18102 89
= 2527 1184
imp 2552 1300
imp 18105 89
imp 18106 89
imp 1223 18107
imp 18108 89
imp 18109 89
imp 18104 18110
imp 18111 89
imp 18112 89
all 18113
imp 18114 89
imp 18115 89
all 18116
imp 18117 89
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
all 18122
imp 18123 89
imp 18103 18124
imp 18125 89
imp 18099 18126
imp 18127 89
imp 1399 18128
imp 1294 18129
imp 1520 18130
imp 1362 18131
imp 17613 18132
all 18133
all 18134
all 18135
all 18136
= 3894 408
imp 18138 89
all 18139
imp 18140 89
imp 18141 1176
= 1178 471
imp 18143 89
all 18144
imp 18145 89
= 1183 1327
imp 4375 1303
imp 18148 89
imp 18149 89
imp 18147 18150
imp 18151 89
imp 18152 89
all 18153
imp 18154 89
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
all 18159
imp 18160 89
imp 18161 89
all 18162
imp 18163 89
imp 18146 18164
imp 18165 89
imp 18142 18166
imp 18167 89
imp 1399 18168
imp 1294 18169
imp 1397 18170
imp 1496 18171
imp 16505 18172
all 18173
all 18174
all 18175
all 18176
all 18177
spec 1757 5 3666
spec 18178 5 18179
spec 18137 51 18180
spec 18094 0 18181
spec 18052 1 18182
spec 18019 1 18183
spec 17987 51 18184
add0 5
law 18186
mp 17980 18185 18187
mp 1132 18188 3666
mp 1132 18189 3666
mp 743 18190 3666
* 9082 51
= 18192 1
= 18192 52
refl 17978
law 18195
subst 18194 52 1 9520 18196
subst 18193 52 1 9520 18197
mp 17979 18191 18198
mp 17977 3666 18199
intro 18200
gen 18201
mp 1164 13655 18202
intro 18203
dne 18204
gen 18205
mp 2195 17947 18206
intro 18207
imp 10406 16691
imp 6433 16703
imp 18210 89
imp 18211 89
imp 10436 18212
imp 18213 89
imp 18214 89
imp 10412 18215
imp 18216 89
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
all 18221
imp 18222 89
imp 18223 89
all 18224
imp 18225 89
imp 18226 89
all 18227
imp 18228 89
imp 10411 18229
imp 18230 89
imp 18209 18231
imp 18232 89
imp 17357 6646
* 59 2505
= 18235 17
imp 18236 89
imp 1294 18237
imp 18238 89
imp 18239 89
imp 3526 18240
imp 18241 89
imp 18242 89
imp 10520 18243
imp 18244 89
imp 18245 89
imp 17363 18246
imp 18247 89
imp 18248 89
all 18249
imp 18250 89
imp 18251 89
all 18252
imp 18253 89
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
all 18258
imp 18259 89
imp 17362 18260
imp 18261 89
imp 18234 18262
imp 18263 89
imp 17450 7386
* 59 2500
= 18266 17
imp 18267 89
imp 1294 18268
imp 18269 89
imp 18270 89
imp 7472 18271
imp 18272 89
imp 18273 89
imp 11740 18274
imp 18275 89
imp 18276 89
imp 17456 18277
imp 18278 89
imp 18279 89
all 18280
imp 18281 89
imp 18282 89
all 18283
imp 18284 89
imp 18285 89
all 18286
imp 18287 89
imp 18288 89
all 18289
imp 18290 89
imp 17455 18291
imp 18292 89
imp 18265 18293
imp 18294 89
* 307 1
* 1268 18296
* 18297 1907
= 18298 10849
+ 14467 1
= 18300 5849
imp 18301 89
all 18302
imp 18303 89
+ 5854 10846
= 17 18305
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
imp 18304 18310
imp 18311 89
imp 18312 89
imp 7393 18313
imp 18314 89
imp 18315 89
imp 407 18316
imp 18317 89
imp 18318 89
all 18319
imp 18320 89
imp 18321 89
all 18322
imp 18323 89
+ 14493 1
= 18325 2216
imp 18326 89
all 18327
imp 18328 89
+ 2221 10847
= 17 18330
imp 18331 89
all 18332
imp 18333 89
imp 18334 89
imp 18329 18335
imp 18336 89
imp 18337 89
imp 2213 18338
imp 18339 89
imp 18340 89
imp 407 18341
imp 18342 89
imp 18343 89
all 18344
imp 18345 89
imp 18346 89
all 18347
imp 18348 89
+ 409 307
= 18350 1170
+ 1170 409
= 18352 1370
imp 2213 5924
imp 18354 89
imp 18355 89
imp 407 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
* 10849 1
* 18365 2130
= 18366 10846
= 2130 0
imp 11333 18368
* 59 5660
= 18370 17
imp 18371 89
imp 1294 18372
imp 18373 89
imp 18374 89
imp 6262 18375
imp 18376 89
imp 18377 89
imp 11364 18378
imp 18379 89
imp 18380 89
imp 11340 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
imp 11339 18395
imp 18396 89
imp 18369 18397
imp 18398 89
imp 18367 18399
imp 18364 18400
imp 11299 18401
imp 11326 18402
imp 18353 18403
+ 1370 1170
= 18405 1335
= 438 2037
imp 18407 89
all 18408
imp 18409 89
+ 2042 112
= 17 18411
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
imp 18410 18416
imp 18417 89
imp 18418 89
imp 2034 18419
imp 18420 89
imp 18421 89
imp 407 18422
imp 18423 89
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
= 16698 10847
= 2594 0
imp 11399 18432
* 59 6091
= 18434 17
imp 18435 89
imp 1294 18436
imp 18437 89
imp 18438 89
imp 6364 18439
imp 18440 89
imp 18441 89
imp 11430 18442
imp 18443 89
imp 18444 89
imp 11406 18445
imp 18446 89
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
all 18451
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
imp 18456 89
all 18457
imp 18458 89
imp 11405 18459
imp 18460 89
imp 18433 18461
imp 18462 89
imp 18431 18463
imp 18430 18464
imp 6433 18465
imp 11489 18466
imp 18406 18467
all 18468
+ 1335 1370
= 18470 1469
= 438 2104
imp 18472 89
all 18473
imp 18474 89
+ 2109 112
= 17 18476
imp 18477 89
all 18478
imp 18479 89
imp 18480 89
imp 18475 18481
imp 18482 89
imp 18483 89
imp 2101 18484
imp 18485 89
imp 18486 89
imp 407 18487
imp 18488 89
imp 18489 89
all 18490
imp 18491 89
imp 18492 89
all 18493
imp 18494 89
= 2505 0
imp 11502 18496
* 59 6124
= 18498 17
imp 18499 89
imp 1294 18500
imp 18501 89
imp 18502 89
imp 6494 18503
imp 18504 89
imp 18505 89
imp 11544 18506
imp 18507 89
imp 18508 89
imp 11509 18509
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
imp 18514 89
all 18515
imp 18516 89
imp 18517 89
all 18518
imp 18519 89
imp 18520 89
all 18521
imp 18522 89
imp 11508 18523
imp 18524 89
imp 18497 18525
imp 18526 89
imp 18236 18527
imp 18495 18528
imp 3526 18529
imp 10520 18530
imp 18471 18531
all 18532
all 18533
= 2500 0
imp 11616 18535
* 59 7872
= 18537 17
imp 18538 89
imp 1294 18539
imp 18540 89
imp 18541 89
imp 11684 18542
imp 18543 89
imp 18544 89
imp 11660 18545
imp 18546 89
imp 18547 89
imp 11624 18548
imp 18549 89
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
all 18560
imp 18561 89
imp 11622 18562
imp 18563 89
imp 18536 18564
imp 18565 89
imp 18267 18566
imp 1294 18567
imp 7472 18568
imp 11740 18569
imp 17456 18570
all 18571
all 18572
all 18573
imp 11752 1176
imp 11820 1300
imp 18576 89
imp 18577 89
imp 11796 18578
imp 18579 89
imp 18580 89
imp 11760 18581
imp 18582 89
imp 18583 89
all 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 18592 89
all 18593
imp 18594 89
imp 11758 18595
imp 18596 89
imp 18575 18597
imp 18598 89
imp 1399 18599
imp 1294 18600
imp 6262 18601
imp 11364 18602
imp 11340 18603
all 18604
all 18605
all 18606
all 18607
= 1325 1196
= 11859 408
imp 18610 89
all 18611
imp 18612 89
imp 18613 1176
= 1178 3491
imp 18615 89
all 18616
imp 18617 89
= 1183 5178
imp 11907 1303
imp 18620 89
imp 18621 89
imp 18619 18622
imp 18623 89
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
all 18631
imp 18632 89
imp 18633 89
all 18634
imp 18635 89
imp 18618 18636
imp 18637 89
imp 18614 18638
imp 18639 89
imp 1399 18640
imp 1294 18641
imp 1397 18642
imp 11430 18643
imp 18609 18644
all 18645
all 18646
all 18647
all 18648
all 18649
spec 1757 1170 3666
spec 18650 409 18651
spec 18608 1907 18652
spec 18574 307 18653
spec 18534 10849 18654
spec 18469 1268 18655
spec 18404 18296 18656
= 18352 1
+ 409 306
s 18659
+ 1170 408
s 18661
= 18662 193
refl 18660
law 18664
subst 18663 18659 414 3666 18665
+ 51 3625
+ 51 18667
= 1 18662
= 18662 1
+ 18667 51
+ 51 3943
+ 18672 51
= 18673 1
+ 3625 51
+ 51 18675
+ 3943 51
+ 51 18677
= 18678 231
= 18677 1
+ 306 9077
+ 408 231
+ 51 1178
= 18682 18683
+ 414 8
+ 5 2522
= 18685 18686
all 18687
spec 34 306 3666
spec 18688 51 18689
spec 18684 408 18690
+ 306 3063
+ 408 3065
= 18693 1178
refl 18692
law 18695
subst 18694 3063 9077 9107 18696
+ 408 2522
= 3949 18698
+ 11034 1
= 18700 18685
all 18701
spec 23 306 3666
spec 18702 408 18703
spec 18699 51 18704
subst 18680 18692 18681 18697 18705
subst 18680 18681 18667 18691 18706
refl 18676
law 18708
subst 18679 18675 18667 18707 18709
+ 18672 1
+ 51 3949
= 18711 18712
spec 12124 3625 12125
spec 18713 51 18714
subst 18674 18676 18668 18710 18715
s 18667
= 1 18673
+ 18667 0
s 18719
+ 18672 0
s 18721
= 18722 193
add0 18667
law 18724
refl 18720
law 18726
subst 18723 18719 18667 18725 18727
addS 18667 0
law 18729
subst 18674 18720 18717 18728 18730
refl 18671
law 18732
subst 18718 18671 18717 18731 18733
= 18661 1
+ 9077 306
+ 9079 408
= 18737 1
+ 51 2594
+ 51 2505
= 18740 231
spec 9105 306 9106
refl 18739
law 18743
subst 18741 2594 3625 18742 18744
+ 9079 1
+ 51 2522
= 18746 18747
spec 12124 408 12125
spec 18748 306 18749
subst 18738 18739 18667 18745 18750
= 18661 3861
= 1170 1
= 1 3065
= 3065 1
= 11084 193
add0 408
law 18757
refl 3868
law 18759
subst 18756 3867 408 18758 18760
addS 408 0
law 18762
subst 18755 3868 409 18761 18763
refl 3063
law 18765
subst 18754 3063 409 18764 18766
subst 18753 3063 9077 9107 18767
refl 18659
law 18769
subst 18752 409 9077 18768 18770
subst 18735 18736 18667 18751 18771
subst 18663 18659 18667 18772 18665
subst 18670 18717 18671 18734 18773
subst 18670 18671 18668 18716 18774
subst 18669 18660 18668 18775 18665
+ 9077 3858
+ 9079 9077
= 18778 1
+ 408 3858
+ 51 18780
+ 414 9077
+ 51 18782
= 18783 231
= 18782 1
+ 414 231
= 18786 18747
+ 471 8
+ 5 4022
= 18788 18789
all 18790
spec 34 408 3666
spec 18791 51 18792
spec 18787 306 18793
subst 18785 18739 18667 18745 18794
refl 18781
law 18796
subst 18784 18780 18667 18795 18797
spec 18748 3858 18749
subst 18779 18781 18668 18798 18799
+ 9077 307
+ 9079 409
= 18802 18746
refl 18801
law 18804
subst 18803 307 3858 3881 18805
+ 1 409
= 18352 18807
refl 18350
law 18809
subst 18808 409 9077 18768 18810
subst 18658 18801 18777 18806 18811
subst 18658 18777 18668 18800 18812
subst 18658 18668 18660 18776 18813
subst 18658 18660 1170 18666 18814
mp 18351 18657 18815
mp 11299 18816 12271
* 1469 112
s 18818
+ 18819 1
= 18820 2037
imp 18821 89
all 18822
imp 18823 89
+ 2042 18818
= 17 18825
imp 18826 89
all 18827
imp 18828 89
imp 18829 89
imp 18824 18830
imp 18831 89
imp 18832 89
imp 2034 18833
imp 18834 89
imp 18835 89
imp 407 18836
imp 18837 89
imp 18838 89
all 18839
imp 18840 89
imp 18841 89
all 18842
imp 18843 89
imp 10772 18844
spec 1161 408 3666
spec 18845 5 18846
mp 1520 18847 3666
mp 18349 18817 18848
spec 10263 1 10264
mp 10716 18850 3666
mp 18324 18849 18851
* 10849 1268
* 18853 2130
= 18854 1
* 5 18296
* 18856 127
* 409 18857
* 1268 1
* 18859 112
* 307 18860
+ 18858 18861
* 17 1268
* 18863 306
* 1170 18864
* 10850 127
* 409 18866
+ 18865 18867
= 18868 1
* 409 17
+ 18870 8708
* 1170 112
+ 18872 8710
* 193 112
= 18873 18874
= 1 471
= 1 18661
subst 18877 18659 414 3666 18770
refl 414
law 18879
subst 18876 414 18659 18878 18880
= 18873 1
+ 9548 5875
+ 17 18883
+ 17 18884
* 18660 17
* 18662 112
= 1 18887
= 18887 1
* 18668 17
+ 51 18672
* 18891 112
= 18892 1
* 18667 17
+ 6682 18894
* 18672 112
+ 9658 18896
= 18897 1
+ 17 18894
+ 112 18896
= 18900 113
= 18896 1
* 3625 17
+ 6682 18903
* 3943 112
+ 9658 18905
= 18906 1
+ 17 18903
+ 112 18905
= 18909 113
= 18905 1
+ 9656 5731
+ 9659 5741
= 18913 1
+ 9548 5731
+ 9602 5741
+ 9602 1
= 18916 18917
refl 18915
law 18919
subst 18918 5731 5875 9137 18920
+ 1 5741
= 18913 18922
refl 18912
law 18924
subst 18923 9656 9548 9665 18925
subst 18914 18915 18883 18921 18926
* 3943 1
+ 5761 9134
= 18928 18929
spec 11038 408 11039
spec 18930 17 18931
subst 18911 18912 18883 18927 18932
refl 18908
law 18934
subst 18910 18903 18883 18933 18935
+ 1 18905
= 18906 18937
refl 18904
law 18939
subst 18938 6682 17 9671 18940
subst 18907 18908 18884 18936 18941
* 18672 1
+ 55 18928
= 18943 18944
spec 6694 3625 6695
spec 18945 17 18946
subst 18902 18904 18884 18942 18947
refl 18899
law 18949
subst 18901 18894 18884 18948 18950
+ 1 18896
= 18897 18952
refl 18895
law 18954
subst 18953 6682 17 9671 18955
subst 18898 18899 18885 18951 18956
* 18891 1
+ 55 18943
= 18958 18959
spec 6694 18667 6695
spec 18960 17 18961
subst 18893 18895 18885 18957 18962
= 18887 518
refl 18886
law 18965
subst 18964 18660 18668 18775 18966
subst 18889 18890 18885 18963 18967
subst 18888 18886 18885 18968 18966
+ 17 5875
+ 18970 9600
+ 112 12727
+ 18972 9603
= 18973 1
+ 5875 9600
+ 17 18975
+ 12727 9603
+ 112 18977
= 18978 113
= 18977 1
+ 5875 9548
+ 17 18981
+ 12727 9602
+ 112 18983
= 18984 113
+ 12727 1
+ 1 12727
= 18986 18987
spec 15 5875 3666
spec 18988 9548 18989
refl 18982
law 18991
subst 18985 18981 18883 18990 18992
+ 12727 113
+ 112 18986
= 18994 18995
* 127 471
+ 18997 8
+ 18997 1
+ 5 18999
= 18998 19000
all 19001
spec 34 5875 3666
spec 19002 17 19003
spec 18996 9548 19004
subst 18980 18982 18884 18993 19005
refl 18976
law 19007
subst 18979 18975 18884 19006 19008
+ 18972 1
= 19010 18995
+ 9642 1
+ 127 8
= 19012 19013
all 19014
spec 23 17 3666
spec 19015 5875 19016
spec 19011 9600 19017
subst 18974 18976 18885 19009 19018
+ 18970 8708
+ 18972 8710
= 19021 19010
refl 19020
law 19023
subst 19022 8708 9600 9686 19024
+ 1 8710
= 18873 19026
= 18872 1
* 9077 17
* 9079 112
= 19030 1
+ 6682 5731
+ 9658 5741
= 19033 1
+ 17 5731
+ 112 5741
= 19036 113
refl 19035
law 19038
subst 19037 5731 5875 9137 19039
= 19033 18922
refl 19032
law 19042
subst 19041 6682 17 9671 19043
subst 19034 19035 18970 19040 19044
spec 9184 17 9185
subst 19031 19032 18970 19045 19046
= 18872 518
refl 18870
law 19049
subst 19048 409 9077 18768 19050
subst 19028 19029 18970 19047 19051
refl 18871
law 19053
subst 19027 18870 18970 19052 19054
subst 18882 19020 18971 19025 19055
subst 18882 18971 18885 19019 19056
subst 18882 18885 18886 18969 19057
subst 18875 18659 414 18881 19058
* 1170 1
+ 19060 18867
= 19061 18873
= 1 18864
= 3468 414
imp 4345 1176
imp 4375 18107
imp 19066 89
imp 19067 89
imp 4351 19068
imp 19069 89
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
imp 4350 19082
imp 19083 89
imp 19065 19084
imp 19085 89
imp 4432 11334
imp 4063 11370
imp 19088 89
imp 19089 89
imp 4462 19090
imp 19091 89
imp 19092 89
imp 4438 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
imp 19098 89
all 19099
imp 19100 89
imp 19101 89
all 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
imp 4437 19107
imp 19108 89
imp 19087 19109
imp 19110 89
= 3463 471
= 9572 112
imp 18364 19113
imp 1496 19114
imp 12160 19115
imp 19112 19116
imp 19111 19117
imp 5109 11400
imp 4199 11436
imp 19120 89
imp 19121 89
imp 4599 19122
imp 19123 89
imp 19124 89
imp 5115 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
imp 5114 19139
imp 19140 89
imp 19119 19141
imp 19142 89
= 6209 1083
= 2424 127
imp 18430 19145
imp 2644 19146
imp 12353 19147
imp 19144 19148
imp 19143 19149
all 19150
imp 5161 11503
imp 5229 11550
imp 19153 89
imp 19154 89
imp 5205 19155
imp 19156 89
imp 19157 89
imp 5169 19158
imp 19159 89
imp 19160 89
all 19161
imp 19162 89
imp 19163 89
all 19164
imp 19165 89
imp 19166 89
all 19167
imp 19168 89
imp 19169 89
all 19170
imp 19171 89
imp 5167 19172
imp 19173 89
imp 19152 19174
imp 19175 89
= 6204 1184
imp 18495 15620
imp 1260 19178
imp 1223 19179
imp 19177 19180
imp 19176 19181
all 19182
all 19183
imp 8795 11617
imp 8827 11690
imp 19186 89
imp 19187 89
imp 5316 19188
imp 19189 89
imp 19190 89
imp 8803 19191
imp 19192 89
imp 19193 89
all 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
imp 19199 89
all 19200
imp 19201 89
imp 19202 89
all 19203
imp 19204 89
imp 8801 19205
imp 19206 89
imp 19185 19207
imp 19208 89
imp 1294 1296
imp 2552 19210
imp 4375 19211
imp 4351 19212
imp 19209 19213
all 19214
all 19215
all 19216
imp 12455 1176
imp 12488 1300
imp 19219 89
imp 19220 89
imp 8914 19221
imp 19222 89
imp 19223 89
imp 12464 19224
imp 19225 89
imp 19226 89
all 19227
imp 19228 89
imp 19229 89
all 19230
imp 19231 89
imp 19232 89
all 19233
imp 19234 89
imp 19235 89
all 19236
imp 19237 89
imp 12462 19238
imp 19239 89
imp 19218 19240
imp 19241 89
imp 4063 1400
imp 4462 19243
imp 4438 19244
imp 19242 19245
all 19246
all 19247
all 19248
all 19249
= 12527 408
imp 19251 89
all 19252
imp 19253 89
imp 19254 1176
= 1178 1224
imp 19256 89
all 19257
imp 19258 89
= 1183 4164
imp 12573 1303
imp 19261 89
imp 19262 89
imp 19260 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
all 19269
imp 19270 89
imp 19271 89
all 19272
imp 19273 89
imp 19274 89
all 19275
imp 19276 89
imp 19259 19277
imp 19278 89
imp 19255 19279
imp 19280 89
= 1325 1195
imp 4599 1401
imp 19282 19283
imp 19281 19284
all 19285
all 19286
all 19287
all 19288
all 19289
spec 1410 414 3666
spec 19290 408 19291
spec 19250 127 19292
spec 19217 307 19293
spec 19184 17 19294
spec 19151 5 19295
spec 19118 18296 19296
mp 19086 19297 3666
= 3463 1
subst 18877 18659 18667 18772 18770
= 3463 2522
refl 3468
law 19302
subst 19301 307 3858 3881 19303
subst 19299 18780 18667 18795 19304
subst 19299 18667 18659 19300 19305
subst 19299 18659 414 3666 19306
mp 19064 19298 19307
mp 1496 19308 3666
mp 1520 19309 3666
mp 18324 19310 18851
refl 18857
law 19312
subst 19063 18857 17 19311 19313
* 409 1
+ 18872 19315
= 19316 18873
= 1 18866
= 18659 414
imp 17419 3809
imp 7472 15624
imp 19321 89
imp 19322 89
imp 4375 19323
imp 19324 89
imp 19325 89
imp 17425 19326
imp 19327 89
imp 19328 89
all 19329
imp 19330 89
imp 19331 89
all 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
imp 19337 89
all 19338
imp 19339 89
imp 17424 19340
imp 19341 89
imp 19320 19342
imp 19343 89
= 4428 1370
imp 19345 89
all 19346
imp 19347 89
imp 19348 1176
= 3894 1083
imp 19350 89
all 19351
imp 19352 89
= 6226 1232
imp 6262 1300
imp 19355 89
imp 19356 89
imp 4462 19357
imp 19358 89
imp 19359 89
imp 19354 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
all 19372
imp 19373 89
imp 19353 19374
imp 19375 89
imp 19349 19376
imp 19377 89
= 18661 471
* 18365 127
= 19380 112
imp 10235 19381
imp 11299 19382
imp 12160 19383
imp 19379 19384
imp 19378 19385
= 4553 1335
imp 19387 89
all 19388
imp 19389 89
imp 19390 11334
= 4428 1184
imp 19392 89
all 19393
imp 19394 89
= 6328 1195
imp 6364 11370
imp 19397 89
imp 19398 89
imp 4599 19399
imp 19400 89
imp 19401 89
imp 19396 19402
imp 19403 89
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
all 19408
imp 19409 89
imp 19410 89
all 19411
imp 19412 89
imp 19413 89
all 19414
imp 19415 89
imp 19395 19416
imp 19417 89
imp 19391 19418
imp 19419 89
+ 1370 414
= 19421 1083
= 1521 127
imp 10772 19423
imp 6433 19424
imp 12353 19425
imp 19422 19426
imp 19420 19427
all 19428
= 5157 1469
imp 19430 89
all 19431
imp 19432 89
imp 19433 11400
= 4553 1327
imp 19435 89
all 19436
imp 19437 89
= 6458 1224
imp 6494 11436
imp 19440 89
imp 19441 89
imp 5205 19442
imp 19443 89
imp 19444 89
imp 19439 19445
imp 19446 89
imp 19447 89
all 19448
imp 19449 89
imp 19450 89
all 19451
imp 19452 89
imp 19453 89
all 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
imp 19438 19459
imp 19460 89
imp 19434 19461
imp 19462 89
+ 1335 471
= 19464 1184
imp 12240 2425
imp 3526 19466
imp 1223 19467
imp 19465 19468
imp 19463 19469
all 19470
all 19471
= 5270 1662
imp 19473 89
all 19474
imp 19475 89
imp 19476 11503
= 5157 1232
imp 19478 89
all 19479
imp 19480 89
= 11623 1186
imp 11684 11550
imp 19483 89
imp 19484 89
imp 5316 19485
imp 19486 89
imp 19487 89
imp 19482 19488
imp 19489 89
imp 19490 89
all 19491
imp 19492 89
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
all 19500
imp 19501 89
imp 19481 19502
imp 19503 89
imp 19477 19504
imp 19505 89
imp 1294 15620
imp 7472 19507
imp 4375 19508
imp 17425 19509
imp 19506 19510
all 19511
all 19512
all 19513
= 8868 1233
imp 19515 89
all 19516
imp 19517 89
imp 19518 1176
= 5270 1195
imp 19520 89
all 19521
imp 19522 89
= 11759 4029
imp 8914 18578
imp 19525 89
imp 19526 89
imp 19524 19527
imp 19528 89
imp 19529 89
all 19530
imp 19531 89
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
all 19536
imp 19537 89
imp 19538 89
all 19539
imp 19540 89
imp 19523 19541
imp 19542 89
imp 19519 19543
imp 19544 89
imp 6262 1400
imp 4462 19546
imp 19354 19547
imp 19545 19548
all 19549
all 19550
all 19551
all 19552
spec 19290 409 19291
spec 19553 112 19554
spec 19514 306 19555
spec 19472 17 19556
spec 19429 1268 19557
spec 19386 1 19558
mp 19344 19559 3666
mp 19319 19560 3666
mp 1496 19561 3666
mp 18349 19562 18848
mp 10716 19563 3666
refl 18860
law 19565
subst 19318 18860 17 19564 19566
subst 19317 17 18860 19567 19054
subst 19062 17 18857 19314 19568
subst 18869 18871 10849 19059 19569
* 1 3010
* 5 2907
* 1 19572
* 306 408
* 112 19574
* 5 19575
* 1 19576
* 5 9602
* 1 19578
* 1 14763
* 127 306
* 5 19581
* 1 19582
* 127 19574
* 5 19584
* 1 19585
* 5 13204
* 1 19587
+ 19586 19588
+ 19583 19589
+ 19580 19590
+ 19579 19591
+ 19577 19592
+ 19573 19593
+ 19571 19594
= 1 18868
+ 19577 19579
+ 19573 19597
+ 19571 19598
+ 19591 19599
* 17 19574
* 5 19601
* 408 414
* 306 19603
* 17 19604
* 5 19605
+ 19606 10858
+ 19602 19607
+ 10855 19608
* 5 13940
* 17 13204
* 5 19611
* 127 19603
* 17 19613
* 5 19614
* 127 414
* 17 19616
* 5 19617
+ 19615 19618
+ 19612 19619
+ 19610 19620
+ 19609 19621
= 19622 1
+ 19579 19590
+ 19577 19624
+ 19573 19625
+ 19571 19626
+ 19580 19627
+ 19618 19608
+ 19615 19629
+ 19612 19630
+ 19610 19631
+ 10855 19632
= 19633 1
+ 19580 19626
+ 19571 19635
+ 10855 19631
+ 19610 19637
+ 19610 1
= 19638 19639
= 19637 1
+ 19580 19625
+ 19573 19642
+ 10855 19630
+ 19612 19644
+ 19612 1
= 19645 19646
= 19644 1
+ 19580 19624
+ 19577 19649
+ 10855 19629
+ 19615 19651
+ 19615 1
= 19652 19653
+ 19618 1
+ 10855 19655
+ 10855 1
+ 19618 19657
= 19656 19658
+ 10877 8
+ 5 10879
= 19660 19661
all 19662
spec 34 19580 3666
spec 19663 19579 19664
spec 19659 19590 19665
refl 19650
law 19667
subst 19654 19649 19592 19666 19668
+ 10855 19653
+ 19615 19657
= 19670 19671
spec 19663 19577 19664
spec 19672 19624 19673
subst 19648 19650 19593 19669 19674
refl 19643
law 19676
subst 19647 19642 19593 19675 19677
+ 10855 19646
+ 19612 19657
= 19679 19680
spec 19663 19573 19664
spec 19681 19625 19682
subst 19641 19643 19594 19678 19683
refl 19636
law 19685
subst 19640 19635 19594 19684 19686
+ 10855 19639
+ 19610 19657
= 19688 19689
spec 19663 19571 19664
spec 19690 19626 19691
subst 19634 19636 19595 19687 19692
+ 19590 19599
+ 19580 19694
+ 19608 19621
+ 10855 19696
= 19697 19657
= 19696 1
+ 19579 19589
+ 19577 19700
+ 19573 19701
+ 19571 19702
+ 19583 19703
+ 19618 19607
+ 19615 19705
+ 19612 19706
+ 19610 19707
+ 19602 19708
= 19709 1
+ 19583 19702
+ 19571 19711
+ 19602 19707
+ 19610 19713
= 19714 19639
= 19713 1
+ 19583 19701
+ 19573 19717
+ 19602 19706
+ 19612 19719
= 19720 19646
= 19719 1
+ 19583 19700
+ 19577 19723
+ 19602 19705
+ 19615 19725
= 19726 19653
+ 19602 19655
+ 19602 1
+ 19618 19729
= 19728 19730
* 112 19603
* 17 19732
+ 19733 8
+ 19733 1
+ 5 19735
= 19734 19736
all 19737
spec 34 19583 3666
spec 19738 19579 19739
spec 19731 19589 19740
refl 19724
law 19742
subst 19727 19723 19624 19741 19743
+ 19602 19653
+ 19615 19729
= 19745 19746
spec 19738 19577 19739
spec 19747 19700 19748
subst 19722 19724 19625 19744 19749
refl 19718
law 19751
subst 19721 19717 19625 19750 19752
+ 19602 19646
+ 19612 19729
= 19754 19755
spec 19738 19573 19739
spec 19756 19701 19757
subst 19716 19718 19626 19753 19758
refl 19712
law 19760
subst 19715 19711 19626 19759 19761
+ 19602 19639
+ 19610 19729
= 19763 19764
spec 19738 19571 19739
spec 19765 19702 19766
subst 19710 19712 19627 19762 19767
+ 19589 19599
+ 19583 19769
+ 19607 19621
+ 19602 19771
= 19772 19729
= 19771 1
+ 19579 19588
+ 19577 19775
+ 19573 19776
+ 19571 19777
+ 19586 19778
+ 19618 10858
+ 19615 19780
+ 19612 19781
+ 19610 19782
+ 19606 19783
= 19784 1
+ 19586 19777
+ 19571 19786
+ 19606 19782
+ 19610 19788
= 19789 19639
= 19788 1
+ 19586 19776
+ 19573 19792
+ 19606 19781
+ 19612 19794
= 19795 19646
= 19794 1
+ 19586 19775
+ 19577 19798
+ 19606 19780
+ 19615 19800
= 19801 19653
+ 19606 19655
+ 19606 1
+ 19618 19804
= 19803 19805
* 414 471
* 408 19807
* 112 19808
* 17 19809
+ 19810 8
+ 19810 1
+ 5 19812
= 19811 19813
all 19814
spec 34 19586 3666
spec 19815 19579 19816
spec 19806 19588 19817
refl 19799
law 19819
subst 19802 19798 19700 19818 19820
+ 19606 19653
+ 19615 19804
= 19822 19823
spec 19815 19577 19816
spec 19824 19775 19825
subst 19797 19799 19701 19821 19826
refl 19793
law 19828
subst 19796 19792 19701 19827 19829
+ 19606 19646
+ 19612 19804
= 19831 19832
spec 19815 19573 19816
spec 19833 19776 19834
subst 19791 19793 19702 19830 19835
refl 19787
law 19837
subst 19790 19786 19702 19836 19838
+ 19606 19639
+ 19610 19804
= 19840 19841
spec 19815 19571 19816
spec 19842 19777 19843
subst 19785 19787 19703 19839 19844
+ 19588 19599
+ 19586 19846
+ 10858 19621
+ 19606 19848
= 19849 19804
= 19848 1
+ 19588 19598
+ 19571 19852
+ 10858 19620
+ 19610 19854
= 19855 19639
= 19854 1
+ 19588 19597
+ 19573 19858
+ 10858 19619
+ 19612 19860
= 19861 19646
= 19860 1
+ 19588 19579
+ 19577 19864
+ 10858 19618
+ 19615 19866
= 19867 19653
+ 10858 1
+ 1 10858
= 19869 19870
spec 15 19588 3666
spec 19871 19579 19872
refl 19865
law 19874
subst 19868 19864 19775 19873 19875
+ 10858 19653
+ 19615 19869
= 19877 19878
* 112 10865
* 17 19880
+ 19881 8
+ 19881 1
+ 5 19883
= 19882 19884
all 19885
spec 34 19588 3666
spec 19886 19577 19887
spec 19879 19579 19888
subst 19863 19865 19776 19876 19889
refl 19859
law 19891
subst 19862 19858 19776 19890 19892
+ 10858 19646
+ 19612 19869
= 19894 19895
spec 19886 19573 19887
spec 19896 19597 19897
subst 19857 19859 19777 19893 19898
refl 19853
law 19900
subst 19856 19852 19777 19899 19901
+ 10858 19639
+ 19610 19869
= 19903 19904
spec 19886 19571 19887
spec 19905 19598 19906
subst 19851 19853 19778 19902 19907
refl 19847
law 19909
subst 19850 19846 19778 19908 19910
+ 19607 1
+ 19606 19869
= 19912 19913
+ 19810 5
+ 19915 1
= 19916 19811
all 19917
spec 23 19586 3666
spec 19918 19588 19919
spec 19914 19599 19920
subst 19774 19847 19779 19911 19921
subst 19774 19779 19703 19845 19922
refl 19770
law 19924
subst 19773 19769 19703 19923 19925
+ 19608 1
+ 19602 19912
= 19927 19928
+ 19733 5
+ 19930 1
= 19931 19734
all 19932
spec 23 19583 3666
spec 19933 19589 19934
spec 19929 19599 19935
subst 19699 19770 19704 19926 19936
subst 19699 19704 19627 19768 19937
refl 19695
law 19939
subst 19698 19694 19627 19938 19940
+ 19609 1
+ 10855 19927
= 19942 19943
+ 10877 5
+ 19945 1
= 19946 19660
all 19947
spec 23 19580 3666
spec 19948 19590 19949
spec 19944 19599 19950
subst 19623 19695 19628 19941 19951
subst 19623 19628 19595 19693 19952
+ 19591 18861
+ 19609 18867
= 19955 19942
= 18867 1
+ 19571 19579
* 3858 19958
+ 19610 19618
* 9077 19960
= 19961 1
+ 19573 19577
+ 19958 19963
+ 19612 19615
+ 19960 19965
= 19966 1
+ 19579 19963
+ 19571 19968
+ 19618 19965
+ 19610 19970
= 19971 19639
= 19970 1
+ 19579 19577
+ 19573 19974
+ 19618 19615
+ 19612 19976
= 19977 19646
+ 1 19618
= 19655 19979
spec 15 19579 3666
spec 19980 19577 19981
refl 19975
law 19983
subst 19978 19974 19597 19982 19984
+ 19618 19646
+ 19612 19655
= 19986 19987
* 306 471
* 112 19989
* 17 19990
+ 19991 8
+ 19991 1
+ 5 19993
= 19992 19994
all 19995
spec 34 19579 3666
spec 19996 19573 19997
spec 19988 19577 19998
subst 19973 19975 19598 19985 19999
refl 19969
law 20001
subst 19972 19968 19598 20000 20002
+ 19960 1
+ 19610 19655
= 20004 20005
* 17 2907
+ 20007 5
+ 20008 1
+ 20007 8
= 20009 20010
all 20011
spec 23 19571 3666
spec 20012 19579 20013
spec 20006 19963 20014
subst 19967 19969 19599 20003 20015
* 51 19958
* 306 19958
+ 20017 20018
* 51 19960
* 408 19960
+ 20020 20021
= 20022 1
+ 19958 20018
+ 19960 20021
= 20025 20004
= 20021 1
* 306 19571
* 306 19579
+ 20028 20029
* 408 19610
* 408 19618
+ 20031 20032
= 20033 1
+ 19573 20029
+ 19612 20032
= 20036 19646
= 20032 1
* 306 19578
* 1 20039
* 408 19617
* 5 20041
= 20042 59
= 20041 1
* 306 9602
* 5 20045
* 408 19616
* 17 20047
= 20048 70
= 20047 1
* 2907 408
* 13204 1
* 127 5761
= 20052 20053
* 5753 1
* 306 59
= 20055 20056
all 20057
spec 86 112 3666
spec 20058 306 20059
spec 20054 408 20060
* 306 112
* 20062 408
* 408 127
* 20064 414
= 20065 9031
spec 5763 112 5764
refl 20063
law 20068
subst 20066 20062 2907 20067 20069
= 1 20065
* 20064 1
* 408 9067
= 20072 20073
spec 10911 112 10912
spec 20074 408 20075
subst 20071 20063 20045 20076 20069
subst 20050 20063 20051 20070 20077
subst 20050 20051 19575 20061 20078
refl 20046
law 20080
subst 20049 20045 19575 20079 20081
* 2862 9602
spec 10924 9602 10925
* 5753 9602
* 5731 19616
* 1 19616
= 20086 20087
refl 20085
law 20089
subst 20088 5753 2862 5765 20090
= 1 20086
spec 10937 9602 10938
subst 20092 20085 20039 20093 20090
subst 20044 20085 20083 20091 20094
subst 20044 20083 20046 20084 20095
subst 20044 20046 19576 20082 20096
refl 20040
law 20098
subst 20043 20039 19576 20097 20099
* 9512 19578
* 567 1
* 5 5761
= 20102 20103
spec 85 306 9569
spec 20104 19578 20105
* 9615 19578
* 9147 19617
* 1 19617
= 20108 20109
refl 20107
law 20111
subst 20110 9615 9512 9619 20112
= 1 20108
* 9147 1
* 408 59
= 20115 20116
spec 10911 1 10912
spec 20117 19578 20118
subst 20114 20107 20029 20119 20112
subst 20038 20107 20101 20113 20120
subst 20038 20101 20040 20106 20121
subst 20038 20040 19577 20100 20122
refl 20035
law 20124
subst 20037 20029 19577 20123 20125
+ 1 20032
= 20033 20127
= 20031 1
* 306 3010
* 1 20130
* 408 13940
* 5 20132
= 20133 59
= 20132 1
* 5 20062
* 17 20064
= 20137 70
refl 20136
law 20139
subst 20138 20062 2907 20067 20140
* 2862 112
spec 10924 112 10925
* 5753 112
* 5731 127
= 20145 10646
refl 20144
law 20147
subst 20146 5753 2862 5765 20148
= 1 20145
spec 10937 112 10938
subst 20150 20144 20130 20151 20148
subst 20135 20144 20142 20149 20152
subst 20135 20142 20136 20143 20153
subst 20135 20136 19572 20141 20154
refl 20131
law 20156
subst 20134 20130 19572 20155 20157
* 9512 3010
spec 20104 3010 20105
* 9615 3010
* 9147 13940
* 1 13940
= 20162 20163
refl 20161
law 20165
subst 20164 9615 9512 9619 20166
= 1 20162
spec 20117 3010 20118
subst 20168 20161 20028 20169 20166
subst 20129 20161 20159 20167 20170
subst 20129 20159 20131 20160 20171
subst 20129 20131 19573 20158 20172
refl 20030
law 20174
subst 20128 20028 19573 20173 20175
subst 20034 20035 19963 20126 20176
* 408 19639
+ 20031 5761
= 20178 20179
spec 11071 19571 11072
spec 20180 19579 20181
subst 20027 20030 19963 20177 20182
refl 20024
law 20184
subst 20026 20018 19963 20183 20185
+ 1 20021
= 20022 20187
= 20020 1
* 51 19571
* 51 19579
+ 20190 20191
* 51 19610
* 51 19618
+ 20193 20194
= 20195 1
+ 19571 20191
+ 19610 20194
= 20198 19639
spec 56 19579 3666
refl 20197
law 20201
subst 20199 20191 19579 20200 20202
+ 1 20194
= 20195 20204
spec 56 19571 3666
refl 20192
law 20207
subst 20205 20190 19571 20206 20208
subst 20196 20197 19958 20203 20209
* 51 19639
+ 20193 55
= 20211 20212
* 51 8
+ 393 55
= 20214 20215
all 20216
spec 74 51 3666
spec 20217 19571 20218
spec 20213 19579 20219
subst 20189 20192 19958 20210 20220
refl 20019
law 20222
subst 20188 20017 19958 20221 20223
subst 20023 20024 19964 20186 20224
spec 9678 19958 9679
subst 19962 20019 19964 20225 20226
subst 19962 19964 19599 20016 20227
* 3858 18860
* 9077 18866
= 20230 9676
= 18866 1
* 1 567
+ 64 20233
* 20234 112
* 11110 127
= 20236 1
* 64 112
* 20233 112
+ 20238 20239
* 6683 127
* 10882 127
+ 20241 20242
= 20243 1
+ 19571 20239
+ 19610 20242
= 20246 19639
= 20242 1
* 567 112
* 1 20249
* 9003 127
* 5 20251
= 20252 59
= 20251 1
* 5 9659
* 414 127
* 17 20256
= 20257 70
spec 9135 112 9136
refl 20255
law 20260
subst 20258 9659 9602 20259 20261
spec 9144 112 9145
subst 20254 20255 19578 20262 20263
refl 20250
law 20265
subst 20253 20249 19578 20264 20266
* 10882 1
* 5 9142
= 20268 20269
spec 85 567 9569
spec 20270 112 20271
subst 20248 20250 19579 20267 20272
refl 20245
law 20274
subst 20247 20239 19579 20273 20275
+ 1 20242
= 20243 20277
* 6683 1
* 5 70
= 20279 20280
spec 85 5 9569
spec 20281 112 20282
refl 20240
law 20284
subst 20278 20238 19571 20283 20285
subst 20244 20245 19958 20276 20286
* 11110 1
+ 20279 20268
= 20288 20289
+ 9013 5
* 20291 1
+ 9019 59
= 20292 20293
all 20294
spec 80 64 3666
spec 20295 20233 20296
spec 20290 112 20297
subst 20237 20240 19958 20287 20298
= 18866 10646
= 10850 1
* 9001 1
= 11182 1
+ 59 20102
= 11187 1
+ 64 20102
+ 6683 1
= 11191 20307
= 11186 1
* 5 5762
= 11195 1
* 64 408
spec 20281 408 20282
= 11200 9031
= 70 6660
spec 66 5 3666
spec 20315 1 20316
refl 2424
law 20318
subst 20314 59 64 20317 20319
= 1 11200
spec 9025 1 9026
spec 84 408 20322
subst 20321 2424 20310 20323 20319
subst 20311 2424 20312 20320 20324
subst 20311 20312 20233 20313 20325
= 11211 70
spec 9135 1 9136
refl 20103
law 20329
subst 20327 5761 5762 20328 20330
spec 9144 1 9145
subst 20309 20103 20310 20331 20332
subst 20309 20310 20233 20326 20333
refl 20306
law 20335
subst 20308 20102 20233 20334 20336
+ 1 11186
= 11187 20338
refl 20304
law 20340
subst 20339 59 64 20317 20341
subst 20305 20306 20234 20337 20342
* 9004 1
+ 70 9142
= 20344 20345
* 135 1
+ 756 59
= 20347 20348
all 20349
spec 80 5 3666
spec 20350 567 20351
spec 20346 1 20352
subst 20303 20304 20234 20343 20353
= 10850 64
= 10849 1
= 10849 6660
refl 1268
law 20358
subst 20357 409 9077 18768 20359
subst 20356 9216 9001 9235 20360
refl 18859
law 20362
subst 20355 1268 9001 20361 20363
subst 20301 20302 20234 20354 20364
subst 20300 18859 20234 20365 19566
subst 20232 20235 19958 20299 20366
refl 20229
law 20368
subst 20231 18860 19958 20367 20369
* 1 18866
= 18867 20371
refl 18861
law 20373
subst 20372 307 3858 3881 20374
subst 19957 20229 19959 20370 20375
subst 19957 19959 19599 20228 20376
refl 19954
law 20378
subst 19956 18861 19599 20377 20379
+ 1 18867
= 18868 20381
= 18865 1
+ 19580 19583
* 9077 20384
+ 10855 19602
* 9079 20386
= 20387 1
+ 20384 19589
+ 20386 1
+ 10855 19729
= 20390 20391
spec 19948 19583 19949
spec 20392 19589 20393
* 51 20384
* 408 20384
+ 20395 20396
* 51 20386
* 414 20386
+ 20398 20399
= 20400 1
+ 20384 20396
+ 20386 20399
= 20403 20390
= 20399 1
+ 19588 19586
spec 19871 19586 19872
* 408 19580
* 408 19583
+ 20408 20409
* 414 10855
* 414 19602
+ 20411 20412
= 20413 1
+ 19588 20409
+ 10858 20412
= 20416 19869
= 20412 1
* 408 19582
* 1 20419
* 414 19601
* 5 20421
= 20422 59
= 20421 1
* 408 19581
* 5 20425
* 414 19574
* 17 20427
= 20428 70
= 20427 1
* 408 306
* 127 20431
* 414 408
* 306 20433
= 20434 9615
spec 9135 306 9136
refl 20432
law 20437
subst 20435 20431 19574 20436 20438
* 13204 306
* 10856 1
* 306 9134
= 20441 20442
all 20117
spec 86 127 3666
spec 20444 408 20445
spec 20443 306 20446
* 20064 306
* 11132 408
= 20449 5762
spec 9135 127 9136
refl 20448
law 20452
subst 20450 20064 13204 20451 20453
= 1 20449
* 11132 1
* 414 9615
= 20456 20457
spec 9164 127 9165
spec 20458 306 20459
subst 20455 20448 20425 20460 20453
subst 20430 20448 20440 20454 20461
subst 20430 20440 20432 20447 20462
subst 20430 20432 19584 20439 20463
refl 20426
law 20465
subst 20429 20425 19584 20464 20466
* 567 19581
spec 9144 19581 9145
* 9147 19581
* 9149 19574
* 1 19574
= 20471 20472
refl 20470
law 20474
subst 20473 9147 567 9152 20475
= 1 20471
spec 9159 19581 9166
subst 20477 20470 20419 20478 20475
subst 20424 20470 20468 20476 20479
subst 20424 20468 20426 20469 20480
subst 20424 20426 19585 20467 20481
refl 20420
law 20483
subst 20423 20419 19585 20482 20484
* 5762 19582
* 415 1
* 5 9134
= 20487 20488
spec 85 408 9569
spec 20489 19582 20490
* 5761 19582
* 10907 19601
* 1 19601
= 20493 20494
refl 20492
law 20496
subst 20495 5761 5762 20328 20497
= 1 20493
spec 9164 1 9165
spec 10910 19582 20500
subst 20499 20492 20409 20501 20497
subst 20418 20492 20486 20498 20502
subst 20418 20486 20420 20491 20503
subst 20418 20420 19586 20485 20504
refl 20415
law 20506
subst 20417 20409 19586 20505 20507
+ 1 20412
= 20413 20509
= 20411 1
* 408 14763
* 1 20512
* 414 9548
* 5 20514
= 20515 59
= 20514 1
* 5 20064
= 11133 70
refl 20518
law 20520
subst 20519 20064 13204 20451 20521
* 567 127
spec 9144 127 9145
* 9147 127
* 9149 306
= 20526 9512
refl 20525
law 20528
subst 20527 9147 567 9152 20529
= 1 20526
spec 9159 127 9166
subst 20531 20525 20512 20532 20529
subst 20517 20525 20523 20530 20533
subst 20517 20523 20518 20524 20534
subst 20517 20518 19587 20522 20535
refl 20513
law 20537
subst 20516 20512 19587 20536 20538
* 5762 14763
spec 20489 14763 20490
* 5761 14763
* 10907 9548
= 20543 9549
refl 20542
law 20545
subst 20544 5761 5762 20328 20546
= 1 20543
spec 10910 14763 20500
subst 20548 20542 20408 20549 20546
subst 20511 20542 20540 20547 20550
subst 20511 20540 20513 20541 20551
subst 20511 20513 19588 20539 20552
refl 20410
law 20554
subst 20510 20408 19588 20553 20555
subst 20414 20415 20406 20508 20556
* 414 19657
+ 20411 9134
= 20558 20559
* 471 8
+ 9160 10954
= 20561 20562
all 20563
spec 74 408 3666
spec 20564 19580 20565
spec 20560 19583 20566
subst 20405 20410 20406 20557 20567
subst 20405 20406 19589 20407 20568
refl 20402
law 20570
subst 20404 20396 19589 20569 20571
+ 1 20399
= 20400 20573
= 20398 1
* 51 19580
* 51 19583
+ 20576 20577
* 51 10855
* 51 19602
+ 20579 20580
= 20581 1
+ 19580 20577
+ 10855 20580
= 20584 19657
spec 56 19583 3666
refl 20583
law 20587
subst 20585 20577 19583 20586 20588
+ 1 20580
= 20581 20590
spec 56 19580 3666
refl 20578
law 20593
subst 20591 20576 19580 20592 20594
subst 20582 20583 20384 20589 20595
* 51 19657
+ 20579 55
= 20597 20598
spec 20217 19580 20218
spec 20599 19583 20600
subst 20575 20578 20384 20596 20601
refl 20397
law 20603
subst 20574 20395 20384 20602 20604
subst 20401 20402 20389 20572 20605
spec 9184 20384 9185
subst 20388 20397 20389 20606 20607
subst 20388 20389 19591 20394 20608
* 9077 18857
* 9079 18864
= 20611 9182
= 18864 1
* 1 2862
+ 64 20614
* 20615 127
* 8998 306
= 20617 1
* 64 127
* 20614 127
+ 20619 20620
* 8997 306
+ 11115 20622
= 20623 1
+ 19580 20620
+ 10855 20622
= 20626 19657
= 20622 1
* 2862 127
* 1 20629
* 5875 306
* 5 20631
= 20632 59
= 20631 1
* 306 127
* 5 20635
* 17 20431
= 20637 70
spec 5763 127 5764
refl 20636
law 20640
subst 20638 20635 19581 20639 20641
spec 10924 127 10925
subst 20634 20636 19582 20642 20643
refl 20630
law 20645
subst 20633 20629 19582 20644 20646
* 8997 1
* 5 10922
= 20648 20649
spec 85 2862 9569
spec 20650 127 20651
subst 20628 20630 19583 20647 20652
refl 20625
law 20654
subst 20627 20620 19583 20653 20655
+ 1 20622
= 20623 20657
spec 20281 127 20282
refl 20621
law 20660
subst 20658 20619 19580 20659 20661
subst 20624 20625 20384 20656 20662
* 8998 1
+ 20279 20648
= 20664 20665
spec 20295 20614 20296
spec 20666 127 20667
subst 20618 20621 20384 20663 20668
= 18864 9512
= 18863 1
* 5 9513
= 9002 1
* 5 9512
+ 59 20674
= 9008 1
+ 64 20674
= 9012 20307
= 9007 1
* 64 306
spec 20281 306 20282
= 9029 5762
refl 1521
law 20683
subst 20682 59 64 20317 20684
= 1 9029
spec 84 306 20322
subst 20686 1521 20674 20687 20684
subst 20679 1521 20680 20685 20688
subst 20679 20680 20614 20681 20689
refl 20677
law 20691
subst 20678 20674 20614 20690 20692
+ 1 9007
= 9008 20694
refl 20675
law 20696
subst 20695 59 64 20317 20697
subst 20676 20677 20615 20693 20698
spec 9098 1 9099
spec 72 9512 20700
subst 20673 20675 20615 20699 20701
= 18863 70
= 1268 1
* 3858 1
= 9216 1
+ 55 9615
= 9219 1
+ 1 9615
= 9222 8
refl 20709
law 20711
subst 20710 9615 9512 9619 20712
+ 1 9147
= 9219 20714
spec 56 1 3666
refl 20707
law 20717
subst 20715 55 1 20716 20718
subst 20708 20709 9513 20713 20719
spec 9678 1 9679
subst 20706 20707 9513 20720 20721
= 1268 64
refl 18296
law 20724
subst 20723 307 3858 3881 20725
subst 20704 20705 9513 20722 20726
refl 18856
law 20728
subst 20703 18296 9513 20727 20729
subst 20671 20672 20615 20702 20730
subst 20670 18856 20615 20731 19313
subst 20613 20616 20384 20669 20732
refl 20610
law 20734
subst 20612 18857 20384 20733 20735
* 1 18864
= 18865 20737
refl 18858
law 20739
subst 20738 409 9077 18768 20740
subst 20383 20610 20385 20736 20741
subst 20383 20385 19591 20609 20742
refl 18862
law 20744
subst 20382 18858 19591 20743 20745
subst 18869 19954 19600 20380 20746
subst 18869 19600 19595 19953 20747
subst 19596 18862 19595 20748 20745
* 5 19574
* 1 20750
+ 20751 20233
+ 20614 20752
+ 64 20753
* 20754 4767
* 17 19603
* 5 20756
+ 20757 10882
+ 8997 20758
+ 6683 20759
* 20760 3630
= 20761 1
+ 19571 19580
+ 20763 19626
+ 19610 10855
+ 20765 19631
= 20766 1
+ 20765 1
= 20768 19689
spec 20012 19580 20013
spec 20769 19626 20770
subst 20767 19636 19595 19687 20771
* 64 4767
* 20753 4767
+ 20773 20774
* 6683 3630
* 20759 3630
+ 20776 20777
= 20778 1
+ 20763 20774
+ 20765 20777
= 20781 20768
= 20777 1
+ 19573 19583
+ 20784 19701
+ 19612 19602
+ 20786 19706
= 20787 1
+ 20786 1
= 20789 19755
* 112 10856
* 17 20791
+ 20792 5
+ 20793 1
+ 20792 8
= 20794 20795
all 20796
spec 23 19573 3666
spec 20797 19583 20798
spec 20790 19701 20799
subst 20788 19718 19626 19753 20800
* 20614 4767
* 20752 4767
+ 20802 20803
* 8997 3630
* 20758 3630
+ 20805 20806
= 20807 1
+ 20784 20803
+ 20786 20806
= 20810 20789
= 20806 1
+ 19577 19586
+ 20813 19775
+ 19615 19606
+ 20815 19780
= 20816 1
+ 20815 1
= 20818 19823
* 306 19807
* 112 20820
* 17 20821
+ 20822 5
+ 20823 1
+ 20822 8
= 20824 20825
all 20826
spec 23 19577 3666
spec 20827 19586 20828
spec 20819 19775 20829
subst 20817 19799 19701 19821 20830
* 20751 4767
* 20233 4767
+ 20832 20833
* 20757 3630
* 10882 3630
+ 20835 20836
= 20837 1
+ 20813 20833
+ 20815 20836
= 20840 20818
= 20836 1
* 20233 127
+ 20239 20843
+ 20242 11116
= 20845 1
+ 19579 20843
+ 19618 11116
= 20848 19655
= 11116 1
* 1 20523
= 11127 59
= 11126 1
subst 20853 20518 19587 20522 20524
refl 20851
law 20855
subst 20852 20523 19587 20854 20856
spec 20270 127 20271
subst 20850 20851 19588 20857 20858
refl 20847
law 20860
subst 20849 20843 19588 20859 20861
+ 1 11116
= 20845 20863
refl 20844
law 20865
subst 20864 20239 19579 20273 20866
subst 20846 20847 19775 20862 20867
* 10882 128
+ 20242 20268
= 20869 20870
* 10885 8
* 10885 5
+ 20873 11150
= 20872 20874
all 20875
spec 74 20233 3666
spec 20876 112 20877
spec 20871 127 20878
subst 20842 20844 19775 20868 20879
refl 20839
law 20881
subst 20841 20833 19775 20880 20882
+ 1 20836
= 20837 20884
= 20835 1
* 20751 112
* 20751 127
+ 20887 20888
* 20757 127
* 20757 306
+ 20890 20891
= 20892 1
+ 19577 20888
+ 19615 20891
= 20895 19653
= 20891 1
* 20750 127
* 1 20898
* 20756 306
* 5 20900
= 20901 59
= 20900 1
* 19574 127
* 5 20904
* 19603 306
* 17 20906
= 20907 70
= 20906 1
* 306 13204
* 408 10856
= 20911 1
* 19581 408
* 19574 1
* 306 5761
= 20914 20915
spec 20444 306 20445
spec 20916 408 20917
* 20635 408
* 20431 414
= 20920 9031
refl 20919
law 20922
subst 20921 20635 19581 20639 20923
= 1 20920
* 20431 1
* 408 9615
= 20926 20927
spec 10911 127 10912
spec 20928 408 20929
subst 20925 20919 20910 20930 20923
subst 20912 20919 20913 20924 20931
subst 20912 20913 19584 20918 20932
* 306 20064
* 408 11132
= 20935 5761
refl 20934
law 20937
subst 20936 20064 13204 20451 20938
* 19603 1
* 408 9134
= 20940 20941
spec 10911 408 10912
spec 20942 127 20943
subst 20909 20934 20910 20939 20944
subst 20909 20910 19584 20933 20945
refl 20905
law 20947
subst 20908 20904 19584 20946 20948
* 20756 1
* 17 20940
= 20950 20951
spec 9025 19574 9026
spec 20952 127 20953
subst 20903 20905 19585 20949 20954
refl 20899
law 20956
subst 20902 20898 19585 20955 20957
* 20757 1
* 5 20950
= 20959 20960
spec 85 20750 9569
spec 20961 127 20962
subst 20897 20899 19586 20958 20963
refl 20894
law 20965
subst 20896 20888 19586 20964 20966
+ 1 20891
= 20892 20968
= 20890 1
* 20750 112
* 1 20971
* 20756 127
* 5 20973
= 20974 59
= 20973 1
* 19574 112
* 5 20977
* 19603 127
* 17 20979
= 20980 70
= 20979 1
* 306 9659
* 408 20256
= 20984 5761
refl 20983
law 20986
subst 20985 9659 9602 20259 20987
spec 20942 112 20943
subst 20982 20983 20045 20988 20989
subst 20982 20045 19575 20079 20990
refl 20978
law 20992
subst 20981 20977 19575 20991 20993
spec 20952 112 20953
subst 20976 20978 19576 20994 20995
refl 20972
law 20997
subst 20975 20971 19576 20996 20998
spec 20961 112 20962
subst 20970 20972 19577 20999 21000
refl 20889
law 21002
subst 20969 20887 19577 21001 21003
subst 20893 20894 20813 20967 21004
* 20757 128
+ 20890 20959
= 21006 21007
* 112 19807
* 17 21009
* 21010 8
* 21010 5
* 21010 1
+ 21012 21013
= 21011 21014
all 21015
spec 74 20751 3666
spec 21016 112 21017
spec 21008 127 21018
subst 20886 20889 20813 21005 21019
refl 20834
law 21021
subst 20885 20832 20813 21020 21022
subst 20838 20839 20814 20883 21023
* 20758 1
+ 20959 20268
= 21025 21026
+ 21010 5
* 21028 1
+ 21013 59
= 21029 21030
all 21031
spec 80 20751 3666
spec 21032 20233 21033
spec 21027 4767 21034
subst 20812 20834 20814 21024 21035
subst 20812 20814 19701 20831 21036
refl 20809
law 21038
subst 20811 20803 19701 21037 21039
+ 1 20806
= 20807 21041
= 20805 1
* 20614 112
+ 21044 20620
* 8997 127
+ 21046 20622
= 21047 1
+ 19573 20620
+ 19612 20622
= 21050 19646
refl 21049
law 21052
subst 21051 20620 19583 20653 21053
= 21047 20657
= 21046 1
* 1 20142
* 5875 127
* 5 21058
= 21059 59
= 21058 1
subst 21061 20136 19572 20141 20143
refl 21057
law 21063
subst 21060 20142 19572 21062 21064
spec 20650 112 20651
subst 21056 21057 19573 21065 21066
refl 21045
law 21068
subst 21055 21044 19573 21067 21069
subst 21048 21049 20784 21054 21070
* 8997 128
+ 21046 20648
= 21072 21073
* 12728 8
* 12728 5
* 12728 1
+ 21076 21077
= 21075 21078
all 21079
spec 74 20614 3666
spec 21080 112 21081
spec 21074 127 21082
subst 21043 21045 20784 21071 21083
refl 20804
law 21085
subst 21042 20802 20784 21084 21086
subst 20808 20809 20785 21040 21087
* 20759 1
+ 20648 21025
= 21089 21090
+ 12728 5
* 21092 1
+ 21077 59
= 21093 21094
all 21095
spec 80 20614 3666
spec 21096 20752 21097
spec 21091 4767 21098
subst 20783 20804 20785 21088 21099
subst 20783 20785 19626 20801 21100
refl 20780
law 21102
subst 20782 20774 19626 21101 21103
+ 1 20777
= 20778 21105
= 20776 1
+ 20238 20619
+ 20241 11115
= 21109 1
+ 19571 20619
+ 19610 11115
= 21112 19639
refl 21111
law 21114
subst 21113 20619 19580 20659 21115
+ 1 11115
= 21109 21117
refl 21108
law 21119
subst 21118 20238 19571 20283 21120
subst 21110 21111 20763 21116 21121
* 6683 128
+ 20241 20279
= 21123 21124
* 9013 8
* 9013 5
+ 21127 9019
= 21126 21128
all 21129
spec 74 64 3666
spec 21130 112 21131
spec 21125 127 21132
subst 21107 21108 20763 21122 21133
refl 20775
law 21135
subst 21106 20773 20763 21134 21136
subst 20779 20780 20764 21104 21137
* 20760 1
+ 20279 21089
= 21139 21140
spec 20295 20753 20296
spec 21141 4767 21142
subst 20762 20775 20764 21138 21143
subst 20762 20764 19595 20772 21144
* 20754 1907
* 20760 2130
= 21147 21139
refl 21146
law 21149
subst 21148 1907 4767 7729 21150
* 1 2130
= 18854 21152
= 18853 1
* 9001 9513
* 9004 9001
= 21156 1
+ 20615 20752
+ 8998 1
+ 8997 1
+ 6683 21160
= 21159 21161
+ 20291 1
+ 9013 8
= 21163 21164
all 21165
spec 23 64 3666
spec 21166 20614 21167
spec 21162 20752 21168
* 567 9513
+ 20672 21170
* 9003 9001
+ 9002 21172
= 21173 1
+ 20615 21170
+ 8998 21172
= 21176 21159
= 21172 1
+ 20233 20751
+ 10882 1
+ 1 10882
= 21180 21181
spec 15 20233 3666
spec 21182 20751 21183
* 567 9512
+ 20102 21185
* 9003 567
+ 11186 21187
= 21188 1
+ 20233 21185
+ 10882 21187
= 21191 21180
= 21187 1
* 5 20472
* 5 19603
* 17 21195
= 21196 1
* 64 19574
spec 20281 19574 20282
* 59 19574
* 69 19603
* 1 19603
= 21201 21202
refl 21200
law 21204
subst 21203 59 64 20317 21205
= 1 21201
spec 84 19574 20322
subst 21207 21200 21194 21208 21205
subst 21197 21200 21198 21206 21209
subst 21197 21198 20751 21199 21210
* 408 9512
* 5 21212
* 414 567
* 17 21214
= 21215 70
= 21214 1
* 1 20431
* 5 20433
= 21219 59
refl 21218
law 21221
subst 21220 20431 19574 20436 21222
* 5762 306
spec 20489 306 20490
* 5761 306
* 10907 408
= 21227 5762
refl 21226
law 21229
subst 21228 5761 5762 20328 21230
= 1 21227
spec 10910 306 20500
subst 21232 21226 21212 21233 21230
subst 21217 21226 21224 21231 21234
subst 21217 21224 21218 21225 21235
subst 21217 21218 20472 21223 21236
refl 21213
law 21238
subst 21216 21212 20472 21237 21239
spec 9144 9512 9145
subst 21193 21213 21194 21240 21241
subst 21193 21194 20751 21211 21242
refl 21190
law 21244
subst 21192 21185 20751 21243 21245
+ 1 21187
= 21188 21247
refl 21186
law 21249
subst 21248 20102 20233 20334 21250
subst 21189 21190 21179 21246 21251
* 9003 8
+ 11186 9142
= 21253 21254
* 10884 8
* 10884 5
+ 21257 11141
= 21256 21258
all 21259
spec 74 567 3666
spec 21260 1 21261
spec 21255 9512 21262
subst 21178 21186 21179 21252 21263
subst 21178 21179 20752 21184 21264
refl 21175
law 21266
subst 21177 21170 20752 21265 21267
+ 1 21172
= 21173 21269
refl 21171
law 21271
subst 21270 20672 20615 20702 21272
subst 21174 21175 21158 21268 21273
spec 20346 9513 20352
subst 21157 21171 21158 21274 21275
subst 21157 21158 20754 21169 21276
* 9001 18296
* 9004 1268
= 21279 20344
refl 21278
law 21281
subst 21280 18296 9513 20727 21282
* 1 1268
= 18853 21284
refl 18297
law 21286
subst 21285 1268 9001 20361 21287
subst 21154 21278 21155 21283 21288
subst 21154 21155 20754 21277 21289
refl 18298
law 21291
subst 21153 18297 20754 21290 21292
subst 18855 21146 20755 21151 21293
subst 18855 20755 19595 21145 21294
subst 18855 19595 18862 20749 21295
subst 18855 18862 10849 19570 21296
mp 18299 18852 21297
mp 18295 3666 21298
intro 21299
gen 21300
mp 10718 10719 21301
intro 21302
dne 21303
mp 18264 3666 21304
intro 21305
gen 21306
mp 10718 10719 21307
intro 21308
dne 21309
mp 18233 3666 21310
intro 21311
gen 21312
mp 10718 10719 21313
intro 21314
dne 21315
intro 21316
intro 21317
intro 21318
gen 21319
gen 21320
gen 21321
gen 21322
gen 21323
mp 2168 18208 21324
intro 21325
intro 16423
mp 1906 3666 21327
imp 108 14184
imp 1415 21329
spec 14944 1 14945
spec 21330 5 21331
mp 186 21332 3666
mp 204 21333 3666
mp 14922 14923 21334
intro 21335
dne 21336
intro 21337
mp 1983 21328 21338
intro 21339
intro 21340
gen 21341
gen 21342
mp 1989 21326 21343
intro 21344
imp 566 1763
= 1765 306
imp 1932 1833
imp 21348 89
imp 21349 89
imp 21347 21350
imp 21351 89
imp 21352 89
all 21353
imp 21354 89
imp 21355 89
all 21356
imp 21357 89
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
all 21362
imp 21363 89
imp 14927 21364
imp 21365 89
imp 21346 21366
imp 21367 89
= 1194 0
imp 21369 89
all 21370
imp 21371 89
imp 21372 191
= 1765 471
imp 1689 1868
imp 21375 89
imp 21376 89
imp 21374 21377
imp 21378 89
imp 21379 89
all 21380
imp 21381 89
imp 21382 89
all 21383
imp 21384 89
imp 21385 89
all 21386
imp 21387 89
imp 21388 89
all 21389
imp 21390 89
imp 3691 21391
imp 21392 89
imp 21373 21393
imp 21394 89
imp 21395 2737
imp 21396 89
imp 21397 89
imp 1824 21398
imp 21399 89
imp 21400 89
all 21401
imp 21402 89
imp 21403 89
all 21404
imp 21405 89
= 5 55
imp 15026 21407
imp 743 21408
imp 21406 21409
= 3333 0
imp 21411 89
all 21412
imp 21413 89
imp 21414 191
= 2 408
imp 21416 89
all 21417
imp 21418 89
= 1765 1083
imp 3367 1868
imp 21421 89
imp 21422 89
imp 21420 21423
imp 21424 89
imp 21425 89
all 21426
imp 21427 89
imp 21428 89
all 21429
imp 21430 89
imp 21431 89
all 21432
imp 21433 89
imp 21434 89
all 21435
imp 21436 89
imp 21419 21437
imp 21438 89
imp 21415 21439
imp 21440 89
imp 21441 1608
imp 21442 89
imp 21443 89
imp 1824 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
imp 21449 89
all 21450
imp 21451 89
imp 1889 1738
imp 1824 21453
imp 21452 21454
all 21455
= 1171 0
imp 21457 89
all 21458
imp 21459 89
imp 21460 191
= 2 414
imp 21462 89
all 21463
imp 21464 89
= 1765 1184
imp 1223 1868
imp 21467 89
imp 21468 89
imp 21466 21469
imp 21470 89
imp 21471 89
all 21472
imp 21473 89
imp 21474 89
all 21475
imp 21476 89
imp 21477 89
all 21478
imp 21479 89
imp 21480 89
all 21481
imp 21482 89
imp 21465 21483
imp 21484 89
imp 21461 21485
imp 21486 89
imp 21487 1608
imp 21488 89
imp 21489 89
imp 1824 21490
imp 21491 89
imp 21492 89
all 21493
imp 21494 89
imp 21495 89
all 21496
imp 21497 89
imp 21395 1738
imp 1824 21499
imp 21498 21500
all 21501
all 21502
imp 18141 191
imp 4375 1585
imp 21505 89
imp 21506 89
imp 18147 21507
imp 21508 89
imp 21509 89
all 21510
imp 21511 89
imp 21512 89
all 21513
imp 21514 89
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
all 21519
imp 21520 89
imp 18146 21521
imp 21522 89
imp 21504 21523
imp 21524 89
imp 21525 1608
imp 21526 89
imp 21527 89
imp 1397 21528
imp 21529 89
imp 21530 89
all 21531
imp 21532 89
imp 21533 89
all 21534
imp 21535 89
imp 16763 191
imp 3367 1716
imp 21538 89
imp 21539 89
imp 16769 21540
imp 21541 89
imp 21542 89
all 21543
imp 21544 89
imp 21545 89
all 21546
imp 21547 89
imp 21548 89
all 21549
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
imp 16768 21554
imp 21555 89
imp 21537 21556
imp 21557 89
imp 21558 1738
imp 1643 21559
imp 21536 21560
all 21561
all 21562
all 21563
spec 1745 5 3666
spec 21564 0 21565
spec 21503 1 21566
spec 21456 51 21567
spec 21410 51 21568
mp 1901 21569 3666
mp 743 21570 3666
spec 1854 5 3666
mp 21368 21571 21572
subst 104 14792 51 14874 21573
intro 21574
gen 21575
gen 21576
mp 1904 21345 21577
intro 21578
* 55 51
= 21580 1
+ 0 5
= 21582 5
+ 0 17
= 21584 17
= 21580 5
imp 14931 1763
imp 1362 1833
imp 21588 89
imp 21589 89
imp 15005 21590
imp 21591 89
imp 21592 89
all 21593
imp 21594 89
imp 21595 89
all 21596
imp 21597 89
imp 21598 89
all 21599
imp 21600 89
imp 21601 89
all 21602
imp 21603 89
imp 15004 21604
imp 21605 89
imp 21587 21606
imp 21607 89
imp 21586 21608
imp 687 21609
imp 743 21610
imp 722 21611
imp 21585 21612
= 1765 112
imp 1859 1763
imp 1496 1833
imp 21616 89
imp 21617 89
imp 1865 21618
imp 21619 89
imp 21620 89
all 21621
imp 21622 89
imp 21623 89
all 21624
imp 21625 89
imp 21626 89
all 21627
imp 21628 89
imp 21629 89
all 21630
imp 21631 89
imp 1864 21632
imp 21633 89
imp 21615 21634
imp 21635 89
imp 1826 21636
imp 1294 21637
imp 1824 21638
imp 13722 21639
imp 21614 21640
all 21641
+ 0 127
= 21643 127
imp 21372 1763
imp 1689 1833
imp 21646 89
imp 21647 89
imp 21374 21648
imp 21649 89
imp 21650 89
all 21651
imp 21652 89
imp 21653 89
all 21654
imp 21655 89
imp 21656 89
all 21657
imp 21658 89
imp 21659 89
all 21660
imp 21661 89
imp 3691 21662
imp 21663 89
imp 21645 21664
imp 21665 89
imp 1826 21666
imp 10801 21667
imp 1824 21668
imp 1800 21669
imp 21644 21670
all 21671
all 21672
imp 21414 1763
imp 3367 1833
imp 21675 89
imp 21676 89
imp 21420 21677
imp 21678 89
imp 21679 89
all 21680
imp 21681 89
imp 21682 89
all 21683
imp 21684 89
imp 21685 89
all 21686
imp 21687 89
imp 21688 89
all 21689
imp 21690 89
imp 21419 21691
imp 21692 89
imp 21674 21693
imp 21694 89
imp 1826 21695
imp 1294 21696
imp 1824 21697
imp 1932 21698
imp 21347 21699
all 21700
all 21701
all 21702
imp 21460 1176
imp 1824 1300
imp 21705 89
imp 21706 89
imp 1223 21707
imp 21708 89
imp 21709 89
imp 21466 21710
imp 21711 89
imp 21712 89
all 21713
imp 21714 89
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
imp 21465 21724
imp 21725 89
imp 21704 21726
imp 21727 89
imp 1399 21728
imp 1294 21729
imp 1824 21730
imp 1362 21731
imp 15005 21732
all 21733
all 21734
all 21735
all 21736
spec 18178 0 18179
spec 21737 51 21738
spec 21703 5 21739
spec 21673 1 21740
spec 21642 51 21741
spec 21613 1 21742
spec 3 5 3666
mp 21583 21743 21744
mp 1132 21745 3666
mp 743 21746 3666
mp 1132 21747 3666
* 393 51
= 21749 1
= 21749 52
refl 21580
law 21752
subst 21751 55 1 20716 21753
subst 21750 52 1 9520 21754
mp 21581 21748 21755
mp 21368 3666 21756
intro 21757
gen 21758
mp 1164 13655 21759
intro 21760
dne 21761
gen 21762
mp 1855 21579 21763
intro 21764
spec 181 408 3666
imp 2526 3902
imp 4345 21767
= 4428 17
imp 21769 89
all 21770
imp 21771 89
imp 108 6327
imp 21772 21773
all 21774
spec 125 409 3666
spec 21775 306 21776
spec 21768 408 21777
mp 1175 21778 3666
spec 1180 112 3666
mp 1326 21780 3666
intro 21781
mp 1182 21779 21782
mp 18098 21766 21783
intro 21784
dne 21785
intro 21786
mp 1177 3666 21787
+ 471 408
= 21789 1083
imp 10235 15621
imp 21791 89
imp 21792 89
imp 2644 21793
imp 21794 89
imp 21795 89
imp 3367 21796
imp 21797 89
imp 21798 89
imp 21790 21799
imp 21800 89
imp 21801 89
all 21802
imp 21803 89
imp 21804 89
all 21805
imp 21806 89
imp 21807 89
all 21808
imp 21809 89
spec 1318 112 3666
= 4661 471
= 1171 1664
imp 21813 89
all 21814
imp 21815 89
+ 1669 414
= 17 21817
imp 21818 89
all 21819
imp 21820 89
imp 21821 89
imp 21816 21822
imp 21823 89
imp 21824 89
imp 1661 21825
imp 21826 89
imp 21827 89
imp 407 21828
imp 21829 89
imp 21830 89
all 21831
imp 21832 89
imp 21833 89
all 21834
imp 21835 89
imp 19145 89
imp 10716 21837
imp 21838 89
imp 21839 89
imp 1713 21840
imp 21841 89
imp 21842 89
imp 21836 21843
imp 21844 89
imp 21845 89
imp 21812 21846
imp 21847 89
imp 21848 89
all 21849
imp 21850 89
imp 21851 89
all 21852
imp 21853 89
spec 21808 17 3666
= 4666 414
= 3333 1471
imp 21857 89
all 21858
imp 21859 89
+ 1476 408
= 17 21861
imp 21862 89
all 21863
imp 21864 89
imp 21865 89
imp 21860 21866
imp 21867 89
imp 21868 89
imp 1468 21869
imp 21870 89
imp 21871 89
imp 407 21872
imp 21873 89
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
all 21878
imp 21879 89
imp 19113 89
imp 10801 21881
imp 21882 89
imp 21883 89
imp 1362 21884
imp 21885 89
imp 21886 89
imp 21880 21887
imp 21888 89
imp 21889 89
imp 21856 21890
imp 21891 89
imp 21892 89
all 21893
imp 21894 89
spec 21852 5 3666
spec 21893 1 3666
mp 1326 3666 3666
mp 1362 3666 3666
mp 1294 3666 3666
mp 1399 21900 3666
intro 21901
mp 1419 15758 21902
intro 21903
mp 1422 21899 21904
intro 21905
mp 1425 21898 21906
intro 21907
mp 1428 21897 21908
intro 21909
mp 21895 21896 21910
intro 21911
mp 21854 21855 21912
intro 21913
mp 21810 21811 21914
intro 21915
intro 21916
mp 1321 21788 21917
intro 21918
intro 21919
intro 21920
intro 21921
intro 21922
intro 21923
gen 21924
gen 21925
gen 21926
gen 21927
gen 21928
gen 21929
gen 21930
mp 1758 21765 21931
intro 21932
imp 1175 2421
imp 1260 2429
imp 21935 89
imp 21936 89
imp 1223 21937
imp 21938 89
imp 21939 89
imp 1185 21940
imp 21941 89
imp 21942 89
all 21943
imp 21944 89
imp 21945 89
all 21946
imp 21947 89
imp 21948 89
all 21949
imp 21950 89
imp 21951 89
all 21952
imp 21953 89
imp 1182 21954
imp 21955 89
imp 21934 21956
imp 21957 89
imp 4399 104
imp 17415 21959
imp 4486 104
imp 9324 21961
all 21962
imp 9402 191
imp 4599 1554
imp 21965 89
imp 21966 89
imp 9408 21967
imp 21968 89
imp 21969 89
all 21970
imp 21971 89
imp 21972 89
all 21973
imp 21974 89
imp 21975 89
all 21976
imp 21977 89
imp 21978 89
all 21979
imp 21980 89
imp 9407 21981
imp 21982 89
imp 21964 21983
imp 21984 89
imp 21985 104
imp 9429 21986
all 21987
all 21988
spec 1580 408 3666
spec 21989 306 21990
spec 21963 1 21991
spec 21960 17 21992
mp 1606 21993 3666
mp 21958 21994 3666
subst 5561 1 17 21995 5598
subst 15618 17 1 21996 15729
subst 15595 112 5 15617 21997
subst 3917 59 810 21998 3666
intro 21999
mp 1609 3666 15736
intro 22001
dne 22002
mp 1607 22000 22003
intro 22004
mp 1606 3666 3666
intro 22006
intro 22007
mp 1609 3666 22008
intro 22009
dne 22010
mp 1606 22005 22011
intro 22012
mp 1610 3666 3666
intro 22014
intro 22015
mp 1612 3666 22016
intro 22017
dne 22018
mp 1610 22013 22019
intro 22020
mp 1612 3666 15760
intro 22022
dne 22023
mp 1397 22021 22024
intro 22025
mp 1613 22026 3666
mp 15593 3666 22027
intro 22028
gen 22029
mp 1615 3666 22030
intro 22031
dne 22032
mp 15592 3666 22033
intro 22034
gen 22035
mp 1618 3666 22036
intro 22037
dne 22038
intro 22039
intro 22040
intro 22041
gen 22042
gen 22043
gen 22044
gen 22045
gen 22046
mp 1746 21933 22047
intro 22048
= 127 112
= 306 127
= 408 306
* 408 193
* 306 193
= 22053 22054
* 414 193
= 22056 22053
= 414 408
imp 22057 22058
* 471 193
= 22060 221
= 471 5
imp 22061 22062
all 22063
spec 229 408 3666
spec 22064 306 22065
spec 22059 1 22066
= 9134 5761
* 414 810
= 22069 1
* 306 69
* 69 306
* 810 408
= 22073 1
* 408 810
= 1 22075
= 22075 1
= 22075 5761
refl 22071
law 22079
subst 22078 69 6683 9035 22080
subst 22077 10869 10855 11026 22081
subst 22076 22071 10855 22082 22080
= 22073 5762
refl 22072
law 22085
subst 22084 69 6683 9035 22086
subst 22074 11115 10855 11161 22087
subst 22074 10855 22071 22083 22088
= 1 22073
* 756 408
= 22091 127
imp 10716 22092
imp 12160 22093
imp 12353 22094
imp 12329 22095
imp 19143 22096
= 11604 306
imp 10235 22098
imp 1260 22099
imp 12410 22100
imp 12386 22101
imp 19176 22102
all 22103
imp 2552 11741
imp 4375 22105
imp 12444 22106
imp 19209 22107
all 22108
all 22109
imp 12455 11753
imp 12488 11826
imp 22112 89
imp 22113 89
imp 8914 22114
imp 22115 89
imp 22116 89
imp 12464 22117
imp 22118 89
imp 22119 89
all 22120
imp 22121 89
imp 22122 89
all 22123
imp 22124 89
imp 22125 89
all 22126
imp 22127 89
imp 22128 89
all 22129
imp 22130 89
imp 12462 22131
imp 22132 89
imp 22111 22133
imp 22134 89
imp 4063 11851
imp 4462 22136
imp 4438 22137
imp 22135 22138
all 22139
all 22140
all 22141
spec 12629 306 12706
spec 22142 127 22143
spec 22110 112 22144
spec 22104 17 22145
spec 22097 5 22146
mp 19111 22147 3666
mp 12278 22148 3666
mp 12160 22149 3666
mp 1496 22150 3666
mp 1956 22151 3666
subst 22090 22072 112 22152 22086
subst 5076 22072 22071 22089 22153
subst 12839 112 22071 22154 12716
subst 9039 9029 8997 12840 9037
= 22069 9134
* 408 69
refl 22158
law 22159
subst 22157 69 6683 9035 22160
subst 22070 9121 8997 9171 22161
subst 22070 8997 9029 22156 22162
subst 22070 9029 22071 22155 22163
subst 22068 69 193 3666 22164
mp 22055 22067 22165
mp 22052 3666 22166
intro 22167
gen 22168
mp 10731 10814 22169
intro 22170
dne 22171
mp 22051 3666 22172
intro 22173
gen 22174
mp 5035 5036 22175
intro 22176
dne 22177
mp 22050 3666 22178
intro 22179
gen 22180
mp 10718 10719 22181
intro 22182
dne 22183
mp 5075 3666 22184
intro 22185
gen 22186
mp 10718 10719 22187
intro 22188
dne 22189
mp 37 3666 22190
intro 22191
gen 22192
mp 1458 10691 22193
intro 22194
dne 22195
mp 104 3666 22196
intro 22197
spec 13073 1 13109
mp 1453 22199 3666
mp 1575 22200 3666
subst 5561 1 0 22201 5598
subst 5557 0 1 22202 13112
mp 104 3666 22203
intro 22204
mp 10686 22198 22205
intro 22206
dne 22207
intro 22208
intro 22209
gen 22210
gen 22211
gen 22212
gen 22213
mp 1581 22049 22214
intro 22215
mp 1416 3666 3666
intro 22217
intro 22218
mp 1443 3666 22219
intro 22220
dne 22221
mp 1415 22222 3666
intro 22223
intro 22224
gen 22225
gen 22226
gen 22227
mp 1449 22216 22228
intro 22229
mp 1321 3666 3666
intro 22231
intro 22232
mp 1323 3666 22233
intro 22234
dne 22235
mp 1182 22236 21782
= 22072 112
= 22073 127
* 15594 414
= 22240 306
* 20635 471
= 22242 408
* 20431 1083
= 22244 1
= 1 414
= 4428 1198
imp 22247 89
all 22248
imp 22249 89
+ 1203 1083
= 17 22251
imp 22252 89
all 22253
imp 22254 89
imp 22255 89
imp 22250 22256
imp 22257 89
imp 22258 89
imp 1193 22259
imp 22260 89
imp 22261 89
imp 407 22262
imp 22263 89
imp 22264 89
all 22265
imp 22266 89
imp 22267 89
all 22268
imp 22269 89
= 4553 4038
imp 22271 89
all 22272
imp 22273 89
+ 4043 1184
= 17 22275
imp 22276 89
all 22277
imp 22278 89
imp 22279 89
imp 22274 22280
imp 22281 89
imp 22282 89
imp 4036 22283
imp 22284 89
imp 22285 89
imp 407 22286
imp 22287 89
imp 22288 89
all 22289
imp 22290 89
imp 22291 89
all 22292
imp 22293 89
= 438 4038
imp 22295 89
all 22296
imp 22297 89
+ 4043 112
= 17 22299
imp 22300 89
all 22301
imp 22302 89
imp 22303 89
imp 22298 22304
imp 22305 89
imp 22306 89
imp 4036 22307
imp 22308 89
imp 22309 89
imp 407 22310
imp 22311 89
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
imp 22318 14519
imp 22294 22319
= 438 4174
imp 22321 89
all 22322
imp 22323 89
+ 4179 112
= 17 22325
imp 22326 89
all 22327
imp 22328 89
imp 22329 89
imp 22324 22330
imp 22331 89
imp 22332 89
imp 4171 22333
imp 22334 89
imp 22335 89
imp 407 22336
imp 22337 89
imp 22338 89
all 22339
imp 22340 89
imp 22341 89
all 22342
imp 22343 89
imp 22344 104
imp 4199 22345
all 22346
spec 726 1184 3666
spec 22347 408 22348
spec 22320 17 22349
mp 22270 22350 3666
mp 1223 22351 3666
refl 408
law 22353
subst 22246 408 17 22352 22354
* 9512 1083
= 22356 112
= 1 408
= 3894 1235
imp 22359 89
all 22360
imp 22361 89
+ 1240 471
= 17 22363
imp 22364 89
all 22365
imp 22366 89
imp 22367 89
imp 22362 22368
imp 22369 89
imp 22370 89
imp 1231 22371
imp 22372 89
imp 22373 89
imp 407 22374
imp 22375 89
imp 22376 89
all 22377
imp 22378 89
imp 22379 89
all 22380
imp 22381 89
= 438 1198
imp 22383 89
all 22384
imp 22385 89
+ 1203 112
= 17 22387
imp 22388 89
all 22389
imp 22390 89
imp 22391 89
imp 22386 22392
imp 22393 89
imp 22394 89
imp 1193 22395
imp 22396 89
imp 22397 89
imp 407 22398
imp 22399 89
imp 22400 89
all 22401
imp 22402 89
imp 22403 89
all 22404
imp 22405 89
= 408 1
imp 22406 22407
imp 22270 22408
imp 22318 104
imp 4063 22410
all 22411
spec 726 1083 3666
spec 22412 306 22413
spec 22409 5 22414
mp 22382 22415 3666
mp 1260 22416 3666
refl 306
law 22418
subst 22358 306 5 22417 22419
* 70 1083
= 22421 112
= 1 306
= 1171 1471
imp 22424 89
all 22425
imp 22426 89
+ 1476 414
= 17 22428
imp 22429 89
all 22430
imp 22431 89
imp 22432 89
imp 22427 22433
imp 22434 89
imp 22435 89
imp 1468 22436
imp 22437 89
imp 22438 89
imp 407 22439
imp 22440 89
imp 22441 89
all 22442
imp 22443 89
imp 22444 89
all 22445
imp 22446 89
= 3894 1664
imp 22448 89
all 22449
imp 22450 89
+ 1669 471
= 17 22452
imp 22453 89
all 22454
imp 22455 89
imp 22456 89
imp 22451 22457
imp 22458 89
imp 22459 89
imp 1661 22460
imp 22461 89
imp 22462 89
imp 407 22463
imp 22464 89
imp 22465 89
all 22466
imp 22467 89
imp 22468 89
all 22469
imp 22470 89
imp 12240 3917
imp 22471 22472
imp 12184 104
imp 1260 22474
all 22475
spec 726 414 3666
spec 22476 127 22477
spec 22473 1 22478
mp 22447 22479 3666
= 305 3745
imp 22481 89
all 22482
imp 22483 89
+ 3750 127
= 17 22485
imp 22486 89
all 22487
imp 22488 89
imp 22489 89
imp 22484 22490
imp 22491 89
imp 22492 89
imp 10185 22493
imp 22494 89
imp 22495 89
imp 407 22496
imp 22497 89
imp 22498 89
all 22499
imp 22500 89
imp 22501 89
all 22502
imp 22503 89
+ 1083 414
= 1183 22505
= 4967 11078
= 127 471
imp 22507 22508
= 5008 13
= 306 5
imp 22510 22511
all 22512
spec 46 112 3666
spec 22513 414 22514
spec 22509 1083 22515
= 15345 1
+ 1184 471
= 1 22518
refl 22505
law 22520
subst 22519 22505 1184 3666 22521
subst 22517 1184 22505 22522 3666
mp 22506 22516 22523
subst 22504 112 414 22524 3666
mp 10772 22480 22525
subst 22423 127 1 22526 3922
subst 22422 1 127 22527 3666
subst 22357 5 306 22420 22528
subst 22245 17 408 22355 22529
intro 22530
mp 1296 3666 3666
intro 22532
intro 22533
mp 1298 3666 22534
intro 22535
dne 22536
mp 1296 22531 22537
intro 22538
intro 21900
intro 22540
mp 1298 3666 22541
intro 22542
dne 22543
mp 1294 22539 22544
intro 22545
mp 1299 3666 3666
intro 22547
intro 22548
mp 1301 3666 22549
intro 22550
dne 22551
mp 1299 22546 22552
intro 22553
mp 1260 3666 3666
intro 22555
intro 22556
mp 1301 3666 22557
intro 22558
dne 22559
mp 1260 22554 22560
intro 22561
mp 1302 3666 3666
intro 22563
intro 22564
mp 1304 3666 22565
intro 22566
dne 22567
mp 1302 22562 22568
intro 22569
mp 1223 3666 3666
intro 22571
intro 22572
mp 1304 3666 22573
intro 22574
dne 22575
mp 1223 22570 22576
intro 22577
mp 1305 3666 3666
intro 22579
intro 22580
mp 1307 3666 22581
intro 22582
dne 22583
mp 1305 22578 22584
intro 22585
mp 1185 3666 3666
intro 22587
intro 22588
mp 1307 3666 22589
intro 22590
dne 22591
mp 1185 22586 22592
intro 22593
mp 1308 22594 3666
mp 22243 3666 22595
intro 22596
gen 22597
mp 1310 3666 22598
intro 22599
dne 22600
mp 22241 3666 22601
intro 22602
gen 22603
mp 1313 3666 22604
intro 22605
dne 22606
mp 22239 3666 22607
intro 22608
gen 22609
mp 1316 3666 22610
intro 22611
dne 22612
mp 22238 3666 22613
intro 22614
gen 22615
mp 1319 22237 22616
intro 22617
dne 22618
intro 22619
intro 22620
intro 22621
intro 22622
intro 22623
gen 22624
gen 22625
gen 22626
gen 22627
gen 22628
gen 22629
gen 22630
mp 1411 22230 22631
intro 22632
imp 673 235
all 22634
imp 1168 22635
all 22636
imp 657 235
all 22638
ind 1168
spec 658 1 3666
mp 657 22641 3666
subst 5561 1 51 22642 5598
spec 248 0 3666
subst 235 51 1 22643 22644
intro 22645
gen 22646
mp 22639 22640 22647
imp 2979 643
all 22649
all 22650
imp 22651 2998
imp 22652 89
imp 22653 89
imp 407 22654
imp 22655 89
imp 22656 89
all 22657
imp 22658 89
imp 22659 89
all 22660
imp 22661 89
= 5 255
imp 22663 89
imp 1294 22664
imp 22665 89
imp 22666 89
all 22667
imp 22668 89
imp 22662 22669
spec 697 5 3666
spec 22670 1 22671
mp 673 22672 3666
subst 3667 5 688 3666 3937
= 231 250
imp 22675 89
all 22676
imp 22677 89
= 231 304
imp 22679 89
all 22680
imp 22681 89
= 231 312
imp 22683 89
all 22684
imp 22685 89
imp 235 22686
imp 22682 22687
spec 754 168 3666
spec 22688 1 22689
mp 22678 22690 8090
imp 1294 235
spec 22692 1 3666
mp 687 22693 3666
mp 235 22691 22694
subst 235 688 5 22674 22695
intro 22696
mp 689 3666 3666
intro 22698
intro 22699
mp 691 3666 22700
intro 22701
dne 22702
mp 689 22697 22703
intro 22704
mp 687 3666 3666
intro 22706
intro 22707
mp 691 3666 22708
intro 22709
dne 22710
mp 687 22705 22711
intro 22712
mp 692 22713 3666
mp 747 3666 22714
intro 22715
gen 22716
mp 694 22673 22717
intro 22718
dne 22719
intro 22720
gen 22721
intro 22722
gen 22723
mp 22637 22648 22724
mp 1169 22633 22725
intro 22726
imp 673 89
all 22728
imp 22729 89
imp 1165 22730
all 22731
imp 657 89
all 22733
imp 22734 89
ind 1165
spec 22733 51 3666
mp 743 22737 3666
intro 22738
mp 22735 22736 22739
imp 22662 89
all 22741
imp 22742 89
spec 22741 58 3666
s 10720
+ 22745 1
= 22746 2984
imp 22747 89
all 22748
imp 22749 89
+ 2989 10720
= 17 22751
imp 22752 89
all 22753
imp 22754 89
imp 22755 89
imp 22750 22756
imp 22757 89
imp 22758 89
imp 22651 22759
imp 22760 89
imp 22761 89
imp 407 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
imp 22767 89
all 22768
imp 22769 89
imp 687 22770
spec 1161 5 3666
spec 22771 1 22772
mp 1132 22773 3666
mp 1159 22744 22774
intro 22775
mp 22743 3666 22776
intro 22777
gen 22778
mp 1164 3666 22779
intro 22780
dne 22781
intro 22782
gen 22783
mp 22732 22740 22784
mp 1166 22727 22785
intro 22786
* 307 127
s 22788
+ 22789 1
= 22790 2984
imp 22791 89
all 22792
imp 22793 89
+ 2989 22788
= 17 22795
imp 22796 89
all 22797
imp 22798 89
imp 22799 89
imp 22794 22800
imp 22801 89
imp 22802 89
imp 22651 22803
imp 22804 89
imp 22805 89
imp 407 22806
imp 22807 89
imp 22808 89
all 22809
imp 22810 89
imp 22811 89
all 22812
imp 22813 89
imp 13234 643
all 22815
all 22816
* 409 306
s 22818
+ 22819 1
= 22820 13239
imp 22821 89
all 22822
imp 22823 89
+ 13244 22818
= 17 22825
imp 22826 89
all 22827
imp 22828 89
imp 22829 89
imp 22824 22830
imp 22831 89
imp 22832 89
imp 22817 22833
imp 22834 89
imp 22835 89
imp 407 22836
imp 22837 89
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
all 22842
imp 22843 89
imp 22832 13919
imp 22845 89
imp 22846 89
all 22847
imp 22848 89
imp 22849 89
all 22850
* 250 17
spec 13939 22852 13965
* 1170 408
s 22854
+ 22855 1
= 22856 3437
imp 22857 89
all 22858
imp 22859 89
+ 3442 22854
= 17 22861
imp 22862 89
all 22863
imp 22864 89
imp 22865 89
imp 22860 22866
imp 22867 89
imp 22868 89
imp 3434 22869
imp 22870 89
imp 22871 89
imp 407 22872
imp 22873 89
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
all 22878
imp 22879 89
* 1370 414
s 22881
+ 22882 1
= 22883 5849
imp 22884 89
all 22885
imp 22886 89
+ 5854 22881
= 17 22888
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
imp 22887 22893
imp 22894 89
imp 22895 89
imp 7393 22896
imp 22897 89
imp 22898 89
imp 407 22899
imp 22900 89
imp 22901 89
all 22902
imp 22903 89
imp 22904 89
all 22905
imp 22906 89
= 306 635
imp 22908 89
all 22909
imp 22910 89
imp 22911 89
imp 634 22912
imp 22913 89
imp 14032 22914
imp 3431 22915
all 22916
all 22917
= 112 22861
imp 22919 89
all 22920
imp 22921 89
imp 22922 89
imp 22860 22923
imp 22924 89
imp 22925 89
imp 22918 22926
imp 22927 89
imp 22928 89
imp 14025 22929
imp 22930 89
imp 22931 89
all 22932
imp 22933 89
spec 22905 5 3666
spec 22932 1 3666
= 630 14120
imp 22937 89
all 22938
imp 22939 89
+ 14125 628
= 408 22941
imp 22942 89
all 22943
imp 22944 89
imp 22945 89
imp 22940 22946
imp 22947 89
spec 14175 58 14179
mp 14138 22949 14192
+ 3745 1
= 22951 14145
imp 22952 89
all 22953
imp 22954 89
+ 14150 3040
= 414 22956
imp 22957 89
all 22958
imp 22959 89
imp 22960 89
imp 22955 22961
imp 22962 89
imp 14212 22963
imp 14197 22964
= 630 14228
imp 22966 89
all 22967
imp 22968 89
+ 14233 628
= 471 22970
imp 22971 89
all 22972
imp 22973 89
imp 22974 89
imp 22969 22975
imp 22976 89
imp 1059 22977
imp 1366 22978
all 22979
spec 22980 5 3666
spec 22965 1 22981
mp 1264 22982 3666
mp 13914 22983 14406
mp 22948 22950 22984
intro 22985
mp 1264 22986 14428
mp 642 3666 22987
intro 22988
s 6668
+ 22990 1
= 22991 14437
imp 22992 89
all 22993
imp 22994 89
+ 14442 6668
= 306 22996
imp 22997 89
all 22998
imp 22999 89
imp 23000 89
imp 22995 23001
imp 23002 89
+ 1337 1
= 23004 14453
imp 23005 89
all 23006
imp 23007 89
+ 14458 1336
= 306 23009
imp 23010 89
all 23011
imp 23012 89
imp 23013 89
imp 23008 23014
imp 23015 89
subst 23016 408 1 14646 3666
subst 23003 414 5 14451 23017
mp 642 3666 23018
intro 23019
mp 14118 22989 23020
intro 23021
dne 23022
intro 23023
intro 23024
gen 23025
gen 23026
mp 22817 3666 23027
mp 22832 23028 3666
intro 23029
mp 22835 14116 23030
intro 23031
mp 22838 22936 23032
intro 23033
mp 22934 22935 23034
intro 23035
intro 23036
mp 22845 3666 14670
intro 23038
dne 23039
mp 13918 23037 23040
intro 23041
mp 22832 3666 3666
intro 23043
intro 23044
mp 22845 3666 23045
intro 23046
dne 23047
mp 22832 23042 23048
intro 23049
mp 22846 23050 3666
mp 22907 3666 23051
intro 23052
gen 23053
mp 22848 3666 23054
intro 23055
dne 23056
mp 22880 3666 23057
intro 23058
gen 23059
mp 22851 22853 23060
intro 23061
dne 23062
intro 23063
mp 1122 3666 14700
intro 23065
dne 23066
mp 1040 23064 23067
intro 23068
mp 1120 3666 3666
intro 23070
intro 23071
mp 1122 3666 23072
intro 23073
dne 23074
mp 1120 23069 23075
intro 23076
mp 1123 3666 3666
intro 23078
intro 23079
mp 1125 3666 23080
intro 23081
dne 23082
mp 1123 23077 23083
intro 23084
mp 1125 3666 14724
intro 23086
dne 23087
mp 407 23085 23088
intro 23089
mp 1126 23090 3666
mp 22844 3666 23091
intro 23092
gen 23093
mp 1128 3666 23094
intro 23095
dne 23096
mp 22814 3666 23097
intro 23098
gen 23099
mp 1131 3666 23100
intro 23101
dne 23102
intro 23103
gen 23104
gen 23105
mp 1162 22787 23106
intro 23107
* 250 414
s 23109
= 7 23110
imp 23111 89
all 23112
imp 23113 89
* 1 23110
+ 23115 5
= 471 23116
imp 23117 89
all 23118
imp 23119 89
imp 23120 89
imp 23114 23121
imp 23122 89
imp 23123 89
all 23124
imp 1092 89
all 23126
imp 23127 89
= 1184 285
imp 23129 89
all 23130
imp 23131 89
imp 23132 89
imp 274 23133
imp 23134 89
imp 23135 89
all 23136
imp 23137 89
all 23138
spec 302 408 3666
spec 23139 306 23140
spec 23128 5 23141
= 169 23110
imp 23143 89
all 23144
imp 23145 89
+ 23115 17
= 471 23147
imp 23148 89
all 23149
imp 23150 89
imp 23151 89
imp 23146 23152
imp 23153 89
* 304 471
s 23155
= 7 23156
imp 23157 89
all 23158
imp 23159 89
* 1 23156
+ 23161 5
= 1083 23162
imp 23163 89
all 23164
imp 23165 89
imp 23166 89
imp 23160 23167
imp 23168 89
= 169 837
imp 23170 89
all 23171
imp 23172 89
* 1 837
+ 23174 17
= 408 23175
imp 23176 89
all 23177
imp 23178 89
imp 23179 89
imp 23173 23180
imp 23181 89
= 7 837
imp 23183 89
all 23184
imp 23185 89
+ 23174 5
= 408 23187
imp 23188 89
all 23189
imp 23190 89
imp 23191 89
imp 23186 23192
imp 23193 89
* 304 408
s 23195
= 169 23196
imp 23197 89
all 23198
imp 23199 89
* 1 23196
+ 23201 17
= 414 23202
imp 23203 89
all 23204
imp 23205 89
imp 23206 89
imp 23200 23207
imp 23208 89
= 7 23196
imp 23210 89
all 23211
imp 23212 89
+ 23201 5
= 414 23214
imp 23215 89
all 23216
imp 23217 89
imp 23218 89
imp 23213 23219
imp 23220 89
imp 23221 104
imp 23209 23222
* 307 414
s 23224
= 169 23225
imp 23226 89
all 23227
imp 23228 89
* 1 23225
+ 23230 17
= 471 23231
imp 23232 89
all 23233
imp 23234 89
imp 23235 89
imp 23229 23236
imp 23237 89
= 7 23225
imp 23239 89
all 23240
imp 23241 89
+ 23230 5
= 471 23243
imp 23244 89
all 23245
imp 23246 89
imp 23247 89
imp 23242 23248
imp 23249 89
imp 23250 104
imp 23238 23251
all 23252
* 250 471
s 23254
= 169 23255
imp 23256 89
all 23257
imp 23258 89
* 1 23255
+ 23260 17
= 1083 23261
imp 23262 89
all 23263
imp 23264 89
imp 23265 89
imp 23259 23266
imp 23267 89
= 7 23255
imp 23269 89
all 23270
imp 23271 89
+ 23260 5
= 1083 23273
imp 23274 89
all 23275
imp 23276 89
imp 23277 89
imp 23272 23278
imp 23279 89
imp 23280 104
imp 23268 23281
all 23282
all 23283
= 1184 364
imp 23285 89
all 23286
imp 23287 89
imp 23288 89
imp 362 23289
imp 23290 89
= 1184 376
imp 23292 89
all 23293
imp 23294 89
imp 23295 89
imp 375 23296
imp 23297 89
imp 23298 104
imp 23291 23299
all 23300
all 23301
all 23302
spec 389 306 3666
spec 23303 127 23304
spec 23284 17 23305
spec 23253 1 23306
spec 23223 5 23307
imp 23169 23221
imp 2025 23309
imp 1044 14274
all 23311
spec 23312 17 3666
spec 23310 1 23313
mp 2204 23314 3666
mp 23123 23315 3666
mp 23194 23308 23316
mp 23182 23317 3666
subst 23169 1 5 23318 3666
mp 23154 3666 23319
intro 23320
gen 23321
mp 23125 23142 23322
intro 23323
dne 23324
intro 23325
intro 23326
intro 23327
gen 23328
gen 23329
gen 23330
gen 23331
gen 23332
gen 23333
gen 23334
mp 1117 23108 23335
intro 23336
imp 825 786
imp 235 23338
all 23339
+ 4924 1
= 23341 5
imp 23342 89
all 23343
imp 23344 89
imp 23345 89
imp 23340 23346
imp 23347 89
imp 23348 89
imp 235 23349
imp 23350 89
imp 23351 89
all 23352
= 4927 5
imp 23354 89
all 23355
imp 23356 89
imp 23357 89
imp 789 23358
imp 23359 89
imp 23360 89
imp 235 23361
imp 23362 89
imp 23363 89
all 23364
imp 23365 89
spec 799 113 3666
spec 23366 5 23367
imp 1092 292
imp 470 23369
all 23370
all 23371
imp 23372 89
imp 710 23373
imp 23374 89
imp 23375 89
all 23376
imp 23377 89
imp 23378 89
all 23379
imp 23380 89
imp 1059 1012
imp 1044 23382
all 23383
all 23384
imp 23385 89
all 23386
imp 8475 786
imp 235 23388
all 23389
imp 1092 1012
imp 470 23391
all 23392
all 23393
imp 23394 89
all 23395
imp 23396 89
imp 2704 23397
imp 23390 23398
imp 235 23399
imp 14273 1012
imp 949 23401
all 23402
all 23403
imp 23404 89
all 23405
imp 23406 89
imp 2526 23407
imp 789 23408
imp 235 23409
all 23410
= 1327 957
imp 23412 89
all 23413
imp 23414 89
imp 23415 89
imp 955 23416
imp 23417 89
imp 23418 1012
imp 949 23419
all 23420
all 23421
imp 23422 89
all 23423
imp 23424 89
imp 4026 23425
imp 789 23426
imp 235 23427
all 23428
all 23429
spec 1025 127 3666
spec 23430 112 23431
spec 23411 17 23432
spec 23400 1 23433
mp 235 23434 3666
mp 23340 23435 3666
= 2614 4924
imp 23437 89
all 23438
imp 23439 89
= 1178 1460
imp 23441 89
all 23442
imp 23443 89
imp 23357 2704
imp 23444 23445
= 2522 17
imp 23447 89
all 23448
imp 23449 89
imp 108 2526
imp 23450 23451
all 23452
spec 125 127 3666
spec 23453 9642 23454
spec 23446 1 23455
= 9642 9642
spec 23438 5 3666
refl 9642
law 23459
mp 23457 23458 23460
intro 23461
mp 23440 23456 23462
mp 23345 23463 3666
mp 2618 23436 23464
imp 14273 292
imp 1264 23466
all 23467
all 23468
imp 23469 89
imp 13710 23470
imp 23471 89
imp 23472 89
all 23473
imp 23474 89
imp 23475 89
all 23476
imp 23477 89
= 305 22745
imp 23479 89
all 23480
imp 23481 89
* 1 22745
+ 23483 127
= 5 23484
imp 23485 89
all 23486
imp 23487 89
imp 23488 89
imp 23482 23489
imp 23490 89
= 127 13907
imp 23492 89
all 23493
imp 23494 89
imp 23495 89
imp 13905 23496
imp 23497 89
= 112 13907
imp 23499 89
all 23500
imp 23501 89
imp 23502 89
imp 13905 23503
imp 23504 89
imp 23498 23505
imp 470 23506
all 23507
all 23508
imp 23509 89
imp 23491 23510
imp 23511 89
imp 23512 89
all 23513
imp 8475 869
imp 235 23515
all 23516
= 8 408
imp 23518 89
all 23519
imp 23520 89
imp 23521 935
imp 235 23522
all 23523
s 10723
= 169 23525
imp 23526 89
all 23527
imp 23528 89
* 1 23525
+ 23530 17
= 5 23531
imp 23532 89
all 23533
imp 23534 89
imp 23535 89
imp 23529 23536
imp 23537 89
= 306 957
imp 23539 89
all 23540
imp 23541 89
imp 23542 89
imp 955 23543
imp 23544 89
imp 23545 971
imp 1264 23546
all 23547
all 23548
imp 23549 89
imp 23538 23550
imp 23551 89
imp 23552 89
all 23553
imp 23554 89
imp 782 23555
imp 23524 23556
imp 931 23557
imp 782 829
imp 235 23559
all 23560
= 5 23175
imp 23562 89
all 23563
imp 23564 89
imp 23565 89
imp 23173 23566
imp 23567 89
= 408 1052
imp 23569 89
all 23570
imp 23571 89
imp 23572 89
imp 1050 23573
imp 23574 89
= 112 1052
imp 23576 89
all 23577
imp 23578 89
imp 23579 89
imp 1050 23580
imp 23581 89
imp 23575 23582
imp 949 23583
all 23584
all 23585
imp 23586 89
imp 23568 23587
imp 23588 89
imp 23589 89
all 23590
imp 23591 89
imp 825 23592
imp 23561 23593
imp 821 23594
all 23595
spec 987 1 3666
spec 986 5 23597
spec 23596 112 23598
spec 23558 17 23599
mp 747 23600 3666
mp 23517 23601 3666
= 4927 17
imp 23603 89
all 23604
imp 23605 89
= 113 1460
imp 23607 89
all 23608
imp 23609 89
= 128 12051
imp 23611 89
all 23612
imp 23613 89
+ 12051 1
= 23615 5
imp 23616 89
all 23617
imp 23618 89
imp 23619 997
imp 23614 23620
imp 108 2618
imp 8527 23622
all 23623
spec 125 17 3666
spec 23624 4924 23625
spec 23621 5 23626
+ 17 306
= 23628 4924
spec 23608 306 3666
spec 8287 306 8288
mp 23629 23630 23631
intro 23632
mp 23610 23627 23633
mp 23606 23634 3666
mp 117 23602 23635
= 3333 1775
imp 23637 89
all 23638
imp 23639 89
+ 1780 408
= 17 23641
imp 23642 89
all 23643
imp 23644 89
imp 23645 89
imp 23640 23646
imp 23647 89
imp 14296 292
imp 1770 23649
all 23650
all 23651
imp 23652 89
imp 23648 23653
imp 23654 89
imp 23655 89
all 23656
imp 23657 89
imp 23658 89
all 23659
imp 23660 89
spec 23659 1 3666
imp 1092 23505
imp 470 23663
all 23664
all 23665
imp 23666 89
imp 23491 23667
imp 23668 89
spec 23473 17 3666
mp 23491 3666 3666
= 306 14205
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
imp 14203 23676
imp 23677 89
= 127 14205
imp 23679 89
all 23680
imp 23681 89
imp 23682 89
imp 14203 23683
imp 23684 89
imp 23678 23685
imp 4867 23686
= 306 1052
imp 23688 89
all 23689
imp 23690 89
imp 23691 89
imp 1050 23692
imp 23693 89
imp 23575 23694
imp 1770 23695
all 23696
spec 23697 5 3666
spec 23687 1 23698
mp 470 23699 3666
* 250 1083
s 23701
= 7 23702
imp 23703 89
all 23704
imp 23705 89
* 1 23702
+ 23707 5
= 1184 23708
imp 23709 89
all 23710
imp 23711 89
imp 23712 89
imp 23706 23713
imp 23714 89
imp 23715 23678
imp 4867 23716
imp 14296 23575
imp 1770 23718
all 23719
spec 23720 5 3666
spec 23717 1 23721
mp 470 23722 3666
mp 1092 23723 3666
mp 23498 23700 23724
intro 23725
intro 23726
gen 23727
gen 23728
mp 23666 23671 23729
intro 23730
mp 23669 23670 23731
intro 23732
mp 23475 23662 23733
intro 23734
intro 23735
mp 23509 3666 3666
intro 23737
intro 23738
mp 23511 3666 23739
intro 23740
dne 23741
mp 23509 23736 23742
intro 23743
intro 23671
intro 23745
mp 23511 3666 23746
intro 23747
dne 23748
mp 23491 23744 23749
intro 23750
mp 23512 23751 3666
mp 23661 3666 23752
intro 23753
gen 23754
mp 23514 23636 23755
intro 23756
dne 23757
mp 23478 3666 23758
intro 23759
gen 23760
mp 23387 23465 23761
intro 23762
dne 23763
intro 23764
mp 23345 3666 3666
intro 23766
intro 23767
mp 23347 3666 23768
intro 23769
dne 23770
mp 23345 23765 23771
intro 23772
mp 23340 3666 3666
intro 23774
intro 23775
mp 23347 3666 23776
intro 23777
dne 23778
mp 23340 23773 23779
intro 23780
mp 23348 3666 3666
intro 23782
intro 23783
mp 23350 3666 23784
intro 23785
dne 23786
mp 23348 23781 23787
intro 23788
mp 235 3666 3666
intro 23790
intro 23791
mp 23350 3666 23792
intro 23793
dne 23794
mp 235 23789 23795
intro 23796
mp 23351 23797 3666
mp 23381 3666 23798
intro 23799
gen 23800
mp 23353 23368 23801
intro 23802
dne 23803
gen 23804
gen 23805
gen 23806
gen 23807
mp 1076 23337 23808
intro 23809
imp 1059 23505
imp 15998 23811
all 23812
all 23813
imp 23814 89
all 23815
imp 23816 89
imp 782 23817
all 23818
spec 23818 5 3666
spec 92 5 3666
mp 17952 23820 23821
intro 23822
= 169 304
imp 23824 89
all 23825
imp 23826 89
imp 23827 23811
all 23828
all 23829
imp 23830 89
all 23831
imp 23832 89
imp 876 23833
imp 23818 23834
all 23835
imp 566 1013
all 23837
all 23838
imp 23839 89
all 23840
imp 23841 89
imp 14927 23842
ind 23818
= 0 285
imp 23845 89
all 23846
imp 23847 89
imp 23848 89
imp 274 23849
imp 23850 89
imp 13914 23851
imp 566 23852
all 23853
all 23854
spec 23840 0 3666
mp 23855 23856 14957
intro 23857
intro 23858
mp 23843 23844 23859
mp 782 3666 3666
imp 1092 971
imp 3708 23862
all 23863
all 23864
imp 23865 89
all 23866
imp 23867 89
imp 14212 89
all 23869
imp 1059 89
all 23871
imp 23872 89
= 1083 285
imp 23874 89
all 23875
imp 23876 89
imp 23877 89
imp 274 23878
imp 23879 89
imp 23880 89
all 23881
imp 23882 89
all 23883
spec 302 306 3666
spec 23884 127 23885
spec 23873 5 23886
imp 14273 23582
imp 413 23888
all 23889
all 23890
imp 23891 89
all 23892
imp 23893 89
* 304 306
s 23895
= 169 23896
imp 23897 89
all 23898
imp 23899 89
* 1 23896
+ 23901 17
= 5 23902
imp 23903 89
all 23904
imp 23905 89
imp 23906 89
imp 23900 23907
imp 23908 89
imp 23694 23582
imp 1044 23910
all 23911
all 23912
imp 23913 89
imp 23909 23914
imp 23915 89
imp 23916 89
all 23917
= 231 306
imp 23919 89
all 23920
imp 23921 89
= 59 408
imp 23923 89
all 23924
imp 23925 89
imp 8475 23926
imp 235 23927
all 23928
* 307 408
s 23930
= 169 23931
imp 23932 89
all 23933
imp 23934 89
* 1 23931
+ 23936 17
= 5 23937
imp 23938 89
all 23939
imp 23940 89
imp 23941 89
imp 23935 23942
imp 23943 89
= 408 1085
imp 23945 89
all 23946
imp 23947 89
imp 23948 89
imp 1082 23949
imp 23950 89
= 112 1085
imp 23952 89
all 23953
imp 23954 89
imp 23955 89
imp 1082 23956
imp 23957 89
imp 23951 23958
imp 470 23959
all 23960
all 23961
imp 23962 89
imp 23944 23963
imp 23964 89
imp 23965 89
all 23966
imp 23967 89
imp 8475 23968
imp 23929 23969
imp 23922 23970
= 231 408
imp 23972 89
all 23973
imp 23974 89
= 59 414
imp 23976 89
all 23977
imp 23978 89
imp 782 23979
imp 235 23980
all 23981
= 5 23147
imp 23983 89
all 23984
imp 23985 89
imp 23986 89
imp 23146 23987
imp 23988 89
= 414 14266
imp 23990 89
all 23991
imp 23992 89
imp 23993 89
imp 14264 23994
imp 23995 89
= 112 14266
imp 23997 89
all 23998
imp 23999 89
imp 24000 89
imp 14264 24001
imp 24002 89
imp 23996 24003
imp 949 24004
all 24005
all 24006
imp 24007 89
imp 23989 24008
imp 24009 89
imp 24010 89
all 24011
imp 24012 89
imp 23521 24013
imp 23982 24014
imp 23975 24015
all 24016
= 471 957
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
imp 955 24022
imp 24023 89
imp 24024 971
imp 949 24025
all 24026
all 24027
imp 24028 89
imp 945 24029
imp 24030 89
imp 24031 89
all 24032
imp 24033 89
imp 782 24034
imp 938 24035
imp 931 24036
all 24037
all 24038
spec 987 5 3666
spec 24039 112 24040
spec 24017 17 24041
spec 23971 1 24042
mp 821 24043 3666
= 8 414
imp 24045 89
all 24046
imp 24047 89
imp 24048 23926
imp 235 24049
spec 24050 1 3666
mp 235 24051 3666
imp 2618 108
imp 8522 24053
spec 125 1 3666
spec 124 112 24055
spec 24054 306 24056
mp 825 24057 3666
mp 16768 24058 3666
mp 23521 24052 24059
intro 24060
intro 24061
gen 24062
mp 832 24044 24063
imp 4026 108
imp 14413 24065
spec 124 408 24055
spec 24066 112 24067
* 304 414
s 24069
= 7 24070
imp 24071 89
all 24072
imp 24073 89
* 1 24070
+ 24075 5
= 471 24076
imp 24077 89
all 24078
imp 24079 89
imp 24080 89
imp 24074 24081
imp 24082 89
= 8 471
imp 24084 89
all 24085
imp 24086 89
imp 24083 24087
= 8 1083
imp 24089 89
all 24090
imp 24091 89
imp 1092 24092
all 24093
= 8 1184
imp 24095 89
all 24096
imp 24097 89
imp 23135 24098
all 24099
all 24100
spec 992 408 3666
spec 24101 306 24102
spec 24094 17 24103
spec 24088 1 24104
mp 14212 24105 3666
mp 24048 24068 24106
mp 7002 24107 3666
mp 825 24064 24108
imp 14296 23958
imp 2979 24110
all 24111
all 24112
imp 24113 89
all 24114
imp 24115 89
spec 24114 1 3666
= 5 306
imp 24118 89
= 408 23273
imp 24120 89
all 24121
imp 24122 89
imp 24123 89
imp 23272 24124
imp 24125 89
= 127 23273
imp 24127 89
all 24128
imp 24129 89
imp 24130 89
imp 23272 24131
imp 24132 89
imp 24126 24133
imp 4812 24134
= 306 14266
imp 24136 89
all 24137
imp 24138 89
imp 24139 89
imp 14264 24140
imp 24141 89
imp 23996 24142
imp 1264 24143
all 24144
spec 24145 5 3666
spec 24135 1 24146
mp 1044 24147 3666
* 250 1184
s 24149
= 7 24150
imp 24151 89
all 24152
imp 24153 89
* 1 24150
+ 24155 5
= 1327 24156
imp 24157 89
all 24158
imp 24159 89
imp 24160 89
imp 24154 24161
imp 24162 89
imp 24163 24126
imp 4812 24164
imp 14320 23996
imp 1264 24166
all 24167
spec 24168 5 3666
spec 24165 1 24169
mp 1044 24170 3666
mp 14273 24171 3666
mp 23694 24148 24172
intro 24173
spec 14416 306 14417
spec 14423 306 14424
mp 413 24176 3666
mp 13082 24175 24177
mp 24119 24178 3666
mp 1044 24174 24179
mp 23582 3666 24180
intro 24181
* 6 471
s 24183
= 169 24184
imp 24185 89
all 24186
imp 24187 89
* 1 24184
+ 24189 17
= 127 24190
imp 24191 89
all 24192
imp 24193 89
imp 24194 89
imp 24188 24195
imp 24196 89
subst 3667 5 306 3666 3937
* 409 1083
s 24199
= 7 24200
imp 24201 89
all 24202
imp 24203 89
* 1 24200
+ 24205 5
= 1184 24206
imp 24207 89
all 24208
imp 24209 89
imp 24210 89
imp 24204 24211
imp 24212 89
* 1170 471
s 24214
= 7 24215
imp 24216 89
all 24217
imp 24218 89
* 1 24215
+ 24220 5
= 127 24221
imp 24222 89
all 24223
imp 24224 89
imp 24225 89
imp 24219 24226
imp 24227 89
= 305 24200
imp 24229 89
all 24230
imp 24231 89
+ 24205 127
= 1184 24233
imp 24234 89
all 24235
imp 24236 89
imp 24237 89
imp 24232 24238
imp 24239 89
* 1170 1184
s 24241
= 1194 24242
imp 24243 89
all 24244
imp 24245 89
* 1 24242
+ 24247 306
= 1327 24248
imp 24249 89
all 24250
imp 24251 89
imp 24252 89
imp 24246 24253
imp 24254 89
= 7 24242
imp 24256 89
all 24257
imp 24258 89
+ 24247 5
= 1327 24260
imp 24261 89
all 24262
imp 24263 89
imp 24264 89
imp 24259 24265
imp 24266 89
imp 24267 5076
imp 24255 24268
* 1370 1327
s 24270
= 169 24271
imp 24272 89
all 24273
imp 24274 89
* 1 24271
+ 24276 17
= 1232 24277
imp 24278 89
all 24279
imp 24280 89
imp 24281 89
imp 24275 24282
imp 24283 89
= 7 24271
imp 24285 89
all 24286
imp 24287 89
+ 24276 5
= 1232 24289
imp 24290 89
all 24291
imp 24292 89
imp 24293 89
imp 24288 24294
imp 24295 89
imp 24296 104
imp 24284 24297
all 24298
* 250 1232
s 24300
= 169 24301
imp 24302 89
all 24303
imp 24304 89
* 1 24301
+ 24306 17
= 1195 24307
imp 24308 89
all 24309
imp 24310 89
imp 24311 89
imp 24305 24312
imp 24313 89
= 7 24301
imp 24315 89
all 24316
imp 24317 89
+ 24306 5
= 1195 24319
imp 24320 89
all 24321
imp 24322 89
imp 24323 89
imp 24318 24324
imp 24325 89
imp 24326 104
imp 24314 24327
all 24328
all 24329
= 1224 364
imp 24331 89
all 24332
imp 24333 89
imp 24334 89
imp 362 24335
imp 24336 89
= 1224 376
imp 24338 89
all 24339
imp 24340 89
imp 24341 89
imp 375 24342
imp 24343 89
imp 24344 104
imp 24337 24345
all 24346
all 24347
all 24348
spec 389 1083 3666
spec 24349 471 24350
spec 24330 306 24351
spec 24299 112 24352
spec 24269 1 24353
mp 24240 24354 3666
mp 24213 24355 3666
subst 24228 112 1 24356 3666
intro 24357
* 6 1184
s 24359
= 169 24360
imp 24361 89
all 24362
imp 24363 89
* 1 24360
+ 24365 17
= 1327 24366
imp 24367 89
all 24368
imp 24369 89
imp 24370 89
imp 24364 24371
imp 24372 89
subst 22358 306 5 24198 22419
subst 24373 5 306 24374 3666
mp 24213 24358 24375
subst 24197 306 5 24198 24376
mp 23582 3666 24377
intro 24378
mp 24119 24182 24379
intro 24380
dne 24381
intro 24382
intro 24383
gen 24384
gen 24385
mp 23891 24117 24386
intro 24387
intro 24388
mp 23913 3666 3666
intro 24390
intro 24391
mp 23915 3666 24392
intro 24393
dne 24394
mp 23913 24389 24395
intro 24396
mp 23909 3666 3666
intro 24398
intro 24399
mp 23915 3666 24400
intro 24401
dne 24402
mp 23909 24397 24403
intro 24404
mp 23916 24405 3666
mp 24116 3666 24406
intro 24407
gen 24408
mp 23918 24109 24409
intro 24410
dne 24411
mp 23894 3666 24412
intro 24413
gen 24414
mp 23870 23887 24415
intro 24416
dne 24417
mp 23868 3666 24418
intro 24419
gen 24420
mp 23816 23861 24421
intro 24422
dne 24423
intro 24424
= 25 168
imp 24426 89
all 24427
imp 24428 89
imp 186 108
imp 24429 24430
spec 124 193 24055
spec 24431 17 24432
spec 102 1 3666
mp 102 24433 24434
mp 876 24435 3666
mp 782 24425 24436
intro 24437
intro 24438
gen 24439
mp 23836 23860 24440
mp 23819 23823 24441
intro 24442
intro 24443
intro 24444
gen 24445
gen 24446
gen 24447
gen 24448
mp 1026 23810 24449
intro 24450
mp 289 3666 3666
intro 24452
intro 24453
mp 291 3666 24454
intro 24455
dne 24456
+ 5 284
= 24458 127
spec 8520 284 3666
* 5 358
+ 17 24461
= 24462 1
subst 22423 127 285 3666 3922
spec 6678 284 6679
subst 24463 285 127 24464 24465
mp 24459 24460 24466
intro 24467
mp 8522 3666 24468
intro 24469
gen 24470
mp 288 24457 24471
intro 24472
dne 24473
intro 24474
gen 24475
gen 24476
gen 24477
gen 24478
mp 993 24451 24479
intro 24480
* 6 306
s 24482
* 24483 1
* 23896 17
s 24485
= 24484 24486
imp 24487 89
all 24488
imp 24489 89
imp 2420 24490
all 24491
imp 24492 89
all 24493
imp 204 829
imp 235 24495
all 24496
* 6 408
s 24498
* 24499 1
* 14199 17
s 24501
= 24500 24502
imp 24503 89
all 24504
imp 24505 89
imp 876 24506
all 24507
imp 24508 89
all 24509
imp 24510 89
imp 24497 24511
imp 821 24512
spec 893 17 3666
spec 24513 5 24514
mp 931 24515 3666
mp 938 24516 3666
= 438 23896
imp 24518 89
all 24519
imp 24520 89
+ 23901 112
= 5 24522
imp 24523 89
all 24524
imp 24525 89
imp 24526 89
imp 24521 24527
imp 24528 89
imp 1059 23582
imp 1044 24530
all 24531
all 24532
imp 24533 89
imp 24529 24534
imp 24535 89
imp 24536 89
all 24537
imp 24538 89
* 358 5
s 24540
* 357 306
+ 24542 17
* 24541 24543
+ 306 24544
= 24545 364
imp 24546 89
all 24547
imp 24548 89
imp 24549 89
imp 362 24550
imp 24551 89
* 23931 112
s 24553
* 23930 414
+ 24555 127
* 24554 24556
+ 414 24557
= 24558 957
imp 24559 89
all 24560
imp 24561 89
imp 24562 89
imp 955 24563
imp 24564 89
imp 964 24565
imp 949 24566
all 24567
all 24568
imp 24569 89
imp 24552 24570
imp 24571 89
s 275
* 269 127
+ 24574 5
* 24573 24575
+ 127 24576
spec 24537 24577 3666
= 25 357
imp 24579 89
all 24580
imp 24581 89
imp 121 14422
spec 175 5 3666
spec 24583 269 24584
= 128 357
imp 24586 89
all 24587
imp 24588 89
imp 2618 121
imp 16737 24590
imp 108 997
imp 14989 24592
all 24593
spec 125 5 3666
spec 24594 112 24595
spec 24591 269 24596
mp 14984 24597 3666
+ 14080 1
= 24599 357
imp 24600 89
all 24601
imp 24602 89
= 128 14080
imp 24604 89
all 24605
imp 24606 89
* 51 306
= 2614 24608
imp 24609 89
all 24610
imp 24611 89
+ 24608 1
= 24613 5
imp 24614 89
all 24615
imp 24616 89
imp 24617 2618
imp 24612 24618
spec 4990 9658 4991
spec 24619 269 24620
= 112 9658
spec 5757 9658 5758
= 1 14080
spec 56 112 3666
refl 9658
law 24626
subst 24624 9658 112 24625 24627
mp 24622 24623 24628
mp 24607 24621 24629
= 24613 312
imp 24631 89
all 24632
imp 24633 89
imp 2618 24634
imp 22682 24635
+ 6682 1
= 24637 491
imp 24638 89
all 24639
imp 24640 89
imp 108 24641
imp 3675 24642
all 24643
= 24637 148
imp 24645 89
all 24646
imp 24647 89
imp 108 24648
imp 931 24649
all 24650
all 24651
spec 157 51 3666
spec 24652 168 24653
spec 24644 112 24654
spec 24636 112 24655
mp 22678 24656 8090
spec 92 112 3666
mp 17668 24657 24658
mp 24603 24630 24659
mp 24589 24598 24660
mp 24582 24585 24661
mp 362 3666 24662
* 1 24575
+ 24664 127
* 24665 270
+ 24666 5
= 24577 24667
spec 24547 24665 3666
s 908
* 24670 24543
+ 306 24671
* 1 24543
+ 24673 306
* 24674 358
+ 24675 17
= 24672 24676
* 23896 1
s 24678
* 23895 408
+ 24680 5
* 24679 24681
+ 408 24682
* 1 24681
+ 24684 408
* 24685 23896
+ 24686 5
= 24683 24687
all 24688
* 23931 1
s 24690
* 23930 17
+ 24692 5
* 24691 24693
+ 17 24694
* 1 24693
+ 24696 17
* 24697 23931
+ 24698 5
= 24695 24699
all 24700
all 24701
spec 906 269 3666
spec 24702 127 24703
spec 24689 5 24704
spec 24677 1 24705
mp 24668 24669 24706
intro 24707
mp 24549 24663 24708
intro 24709
mp 24552 3666 24710
* 951 1
= 24712 24557
imp 24713 89
all 24714
imp 24715 89
* 23110 1
= 24717 5
imp 24718 89
all 24719
imp 24720 89
= 12984 23147
imp 24722 89
all 24723
imp 24724 89
imp 24725 89
imp 23146 24726
imp 24727 89
imp 24721 24728
imp 23154 24729
+ 24680 112
* 24486 24731
= 169 23156
imp 24733 89
all 24734
imp 24735 89
+ 23161 17
= 1083 24737
imp 24738 89
all 24739
imp 24740 89
imp 24741 89
imp 24736 24742
imp 24743 89
* 23156 1
= 24745 5
imp 24746 89
all 24747
imp 24748 89
+ 1083 5
= 24750 24737
imp 24751 89
all 24752
imp 24753 89
imp 24754 89
imp 24736 24755
imp 24756 89
imp 24749 24757
imp 24744 24758
all 24759
= 169 23702
imp 24761 89
all 24762
imp 24763 89
+ 23707 17
= 1184 24765
imp 24766 89
all 24767
imp 24768 89
imp 24769 89
imp 24764 24770
imp 24771 89
* 23702 1
= 24773 5
imp 24774 89
all 24775
imp 24776 89
+ 1184 5
= 24778 24765
imp 24779 89
all 24780
imp 24781 89
imp 24782 89
imp 24764 24783
imp 24784 89
imp 24777 24785
imp 24772 24786
all 24787
all 24788
= 1327 364
imp 24790 89
all 24791
imp 24792 89
imp 24793 89
imp 362 24794
imp 24795 89
+ 1327 5
= 24797 364
imp 24798 89
all 24799
imp 24800 89
imp 24801 89
imp 362 24802
imp 24803 89
imp 912 24804
imp 24796 24805
all 24806
all 24807
all 24808
spec 926 408 3666
spec 24809 306 24810
spec 24789 5 24811
spec 24760 1 24812
spec 24730 24732 24813
mp 964 24814 3666
= 24712 24554
imp 24816 89
all 24817
imp 24818 89
* 409 414
s 24820
* 24821 127
s 24822
= 24717 24823
imp 24824 89
all 24825
imp 24826 89
* 24823 5
= 24717 24828
imp 24829 89
all 24830
imp 24831 89
imp 24827 24832
= 24745 17
imp 24834 89
all 24835
imp 24836 89
= 24745 69
imp 24838 89
all 24839
imp 24840 89
imp 24837 24841
all 24842
spec 767 24483 3666
spec 24843 24486 24844
spec 24833 24731 24845
* 6 414
s 24847
* 24848 1
= 24849 24823
imp 24850 89
all 24851
imp 24852 89
imp 2699 24853
spec 24854 5 3666
mp 949 24855 3666
mp 24819 24846 24856
mp 24716 24815 24857
intro 24858
intro 24859
gen 24860
gen 24861
mp 24569 24711 24862
intro 24863
mp 24572 24578 24864
intro 24865
mp 24539 3666 24866
intro 24867
gen 24868
mp 24494 24517 24869
intro 24870
dne 24871
intro 24872
intro 24873
intro 24874
gen 24875
gen 24876
gen 24877
gen 24878
mp 988 24481 24879
intro 24880
mp 362 3666 3666
intro 24882
intro 24883
mp 370 3666 24884
intro 24885
dne 24886
mp 362 3666 24887
mp 368 3666 3666
intro 24889
intro 24890
mp 370 3666 24891
intro 24892
dne 24893
= 8221 24522
imp 24895 89
all 24896
imp 24897 89
= 24678 17
imp 24899 89
all 24900
+ 23936 127
= 1653 24902
imp 24903 89
all 24904
imp 24905 89
* 8 23896
+ 24907 112
= 8221 24908
spec 24904 8 3666
* 18 23931
+ 24911 127
= 8286 24912
* 5 23896
+ 24914 112
subst 22246 408 24915 3666 22354
* 17 23931
+ 24917 127
+ 24918 1
= 24919 24912
* 23931 5
= 1 24921
refl 24678
law 24923
subst 24922 24678 17 3666 24924
subst 5077 17 24678 24925 5395
+ 24918 24921
= 24927 1
* 1 19581
+ 2862 112
+ 19582 24930
+ 5 24931
+ 9512 24932
+ 24929 24933
+ 1 24934
= 1 24912
= 24912 1
+ 19582 2862
+ 5 24938
+ 9512 24939
+ 24929 24940
+ 1 24941
+ 24942 112
+ 19601 5875
+ 17 24944
+ 567 24945
+ 20750 24946
+ 5 24947
+ 24948 127
= 24949 1
+ 24941 112
+ 1 24951
+ 24947 127
+ 5 24953
= 24954 8
= 24953 1
+ 24940 112
+ 24929 24957
+ 24946 127
+ 20750 24959
+ 20750 1
= 24960 24961
= 24959 1
+ 24939 112
+ 9512 24964
+ 24945 127
+ 567 24966
+ 567 1
= 24967 24968
= 24966 1
+ 24938 112
+ 5 24971
+ 24944 127
+ 17 24973
= 24974 25
+ 24944 1
+ 5875 1
+ 19601 24977
= 24976 24978
+ 19732 5
+ 24980 1
+ 19732 8
= 24981 24982
all 24983
spec 23 19582 3666
spec 24984 2862 24985
spec 24979 112 24986
refl 24972
law 24988
subst 24975 24971 24931 24987 24989
+ 24945 1
+ 17 24976
= 24991 24992
+ 112 8
= 159 24994
all 24995
spec 23 5 3666
spec 24996 24938 24997
spec 24993 112 24998
subst 24970 24972 24932 24990 24999
refl 24965
law 25001
subst 24969 24964 24932 25000 25002
+ 24946 1
+ 567 24991
= 25004 25005
+ 9003 5
+ 25007 1
+ 9003 8
= 25008 25009
all 25010
spec 23 9512 3666
spec 25011 24939 25012
spec 25006 112 25013
subst 24963 24965 24933 25003 25014
refl 24958
law 25016
subst 24962 24957 24933 25015 25017
+ 24947 1
+ 20750 25004
= 25019 25020
+ 20756 5
+ 25022 1
+ 20756 8
= 25023 25024
all 25025
spec 23 24929 3666
spec 25026 24940 25027
spec 25021 112 25028
subst 24956 24958 24934 25018 25029
refl 24952
law 25031
subst 24955 24951 24934 25030 25032
+ 24948 1
+ 5 25019
= 25034 25035
spec 23 1 3666
spec 22 24941 25037
spec 25036 112 25038
subst 24950 24952 24935 25033 25039
= 24912 4967
= 24911 1
+ 19581 306
+ 51 25043
* 13 25044
+ 5 17
+ 19574 408
+ 51 25047
* 25046 25048
= 25049 1
+ 24929 9512
+ 1 25051
+ 25052 24939
+ 20750 567
+ 5 25054
+ 25055 24945
= 25056 1
+ 25051 24939
+ 1 25058
+ 25054 24945
+ 5 25060
= 25061 8
+ 25054 1
+ 20750 24968
= 25063 25064
spec 25026 9512 25027
spec 25065 24939 25066
refl 25059
law 25068
subst 25062 25058 24941 25067 25069
+ 25055 1
+ 5 25063
= 25071 25072
spec 22 25051 25037
spec 25073 24939 25074
subst 25057 25059 24942 25070 25075
* 1 25044
* 5 25044
+ 25077 25078
* 5 25048
* 17 25048
+ 25080 25081
= 25082 1
+ 25052 25078
+ 25055 25081
= 25085 25071
= 25081 1
* 5 25043
+ 9082 25088
* 17 25047
+ 9084 25090
= 25091 1
+ 5 25088
+ 17 25090
= 25094 25
+ 19574 1
* 17 25096
+ 19601 70
= 25097 25098
spec 9098 19581 9099
spec 25099 306 25100
refl 25093
law 25102
subst 25095 25088 24938 25101 25103
+ 1 25090
= 25091 25105
refl 25089
law 25107
subst 25106 9082 5 9088 25108
subst 25092 25093 24939 25104 25109
spec 9094 25043 9100
subst 25087 25089 24939 25110 25111
refl 25084
law 25113
subst 25086 25078 24939 25112 25114
+ 1 25081
= 25082 25116
= 25080 1
* 1 25043
+ 52 25119
* 5 25047
+ 9082 25121
= 25122 1
+ 1 25119
+ 5 25121
= 25125 8
* 5 25096
+ 20750 59
= 25127 25128
spec 73 19581 9527
spec 25129 306 25130
refl 25124
law 25132
subst 25126 25119 25051 25131 25133
+ 1 25121
= 25122 25135
refl 25120
law 25137
subst 25136 52 1 9520 25138
subst 25123 25124 25052 25134 25139
spec 9526 25043 9528
subst 25118 25120 25052 25140 25141
refl 25079
law 25143
subst 25117 25077 25052 25142 25144
subst 25083 25084 25053 25115 25145
* 25046 1
+ 59 70
= 25147 25148
spec 80 1 3666
spec 79 5 25150
spec 25149 25044 25151
subst 25050 25079 25053 25146 25152
subst 25050 25053 24942 25076 25153
* 13 23896
* 25046 23931
= 25156 25147
= 23931 1
+ 25043 51
+ 25047 51
= 25160 1
+ 19581 3858
+ 19574 231
+ 51 25096
= 25163 25164
+ 19603 8
+ 19603 1
+ 5 25167
= 25166 25168
all 25169
spec 34 19581 3666
spec 25170 51 25171
spec 25165 306 25172
+ 19581 3212
+ 19574 3063
= 25175 25096
refl 25174
law 25177
subst 25176 3212 3858 3864 25178
+ 25047 1
+ 19574 1178
= 25180 25181
+ 19603 5
+ 25183 1
= 25184 25166
all 25185
spec 23 19581 3666
spec 25186 306 25187
spec 25182 51 25188
subst 25161 25174 25162 25179 25189
subst 25161 25162 25044 25173 25190
s 25043
= 1 25160
+ 25043 0
s 25194
+ 25047 0
s 25196
= 25197 193
add0 25043
law 25199
refl 25195
law 25201
subst 25198 25194 25043 25200 25202
addS 25043 0
law 25204
subst 25161 25195 25192 25203 25205
refl 25159
law 25207
subst 25193 25159 25192 25206 25208
= 23931 193
= 23930 1
* 4772 306
* 3858 408
= 25213 1
+ 306 19581
spec 3862 19581 3863
+ 24608 19581
+ 13004 19574
+ 1 19574
= 25218 25219
spec 56 306 3666
refl 25217
law 25222
subst 25220 24608 306 25221 25223
= 20705 20707
spec 6694 127 6695
spec 25225 306 25226
subst 25214 25217 25215 25224 25227
subst 25214 25215 25043 25216 25228
= 23930 5762
= 307 1
= 3866 193
add0 127
law 25233
refl 7359
law 25235
subst 25232 2805 127 25234 25236
addS 127 0
law 25238
subst 4966 7359 304 25237 25239
subst 5007 3049 304 25240 4998
subst 25231 3049 4772 5011 25241
refl 23895
law 25243
subst 25230 304 4772 25242 25244
subst 25211 25212 25043 25229 25245
refl 23896
law 25247
subst 25210 23895 25043 25246 25248
subst 25158 25192 25159 25209 25249
subst 25158 25159 25044 25191 25250
refl 25155
law 25252
subst 25157 23896 25044 25251 25253
= 24911 23936
spec 6678 1 6679
refl 24907
law 25257
subst 25255 8 13 25256 25258
subst 25042 25155 25045 25254 25259
subst 25042 25045 24942 25154 25260
refl 24908
law 25262
subst 25041 24907 24942 25261 25263
subst 24937 24943 24935 25040 25264
subst 24936 24908 24935 25265 25263
+ 24932 25052
+ 5875 127
+ 19601 25268
+ 17 25269
+ 25270 25055
= 25271 1
+ 9512 24931
+ 24929 25273
+ 1 25274
+ 5 25275
+ 567 25269
+ 20750 25277
+ 5 25278
+ 17 25279
= 25280 1
+ 5 25274
+ 1 25282
+ 17 25278
+ 5 25284
= 25285 8
= 25284 1
+ 5 25273
+ 24929 25288
+ 17 25277
+ 20750 25290
= 25291 24961
+ 17 24968
+ 567 25
= 25293 25294
+ 5 113
= 24994 25296
all 25297
spec 34 5 3666
spec 25298 9512 25299
spec 25295 24931 25300
refl 25289
law 25302
subst 25292 25288 24933 25301 25303
+ 17 24961
+ 20750 25
= 25305 25306
spec 25298 24929 25299
spec 25307 25273 25308
subst 25287 25289 24934 25304 25309
refl 25283
law 25311
subst 25286 25282 24934 25310 25312
spec 25298 1 25299
spec 32 25274 25314
subst 25281 25283 24935 25313 25315
+ 24931 25052
+ 5 25317
+ 25269 25055
+ 17 25319
= 25320 25
= 25319 1
+ 9512 24930
+ 24929 25323
+ 1 25324
+ 19582 25325
+ 567 25268
+ 20750 25327
+ 5 25328
+ 19601 25329
= 25330 1
+ 19582 25324
+ 1 25332
+ 19601 25328
+ 5 25334
= 25335 8
= 25334 1
+ 19582 25323
+ 24929 25338
+ 19601 25327
+ 20750 25340
= 25341 24961
+ 19601 24968
+ 19601 1
+ 567 25344
= 25343 25345
+ 19732 1
+ 5 25347
= 24982 25348
all 25349
spec 34 19582 3666
spec 25350 9512 25351
spec 25346 24930 25352
refl 25339
law 25354
subst 25342 25338 25273 25353 25355
+ 19601 24961
+ 20750 25344
= 25357 25358
spec 25350 24929 25351
spec 25359 25323 25360
subst 25337 25339 25274 25356 25361
refl 25333
law 25363
subst 25336 25332 25274 25362 25364
+ 19601 8
+ 5 25344
= 25366 25367
spec 25350 1 25351
spec 25368 25324 25369
subst 25331 25333 25275 25365 25370
+ 24930 25052
+ 19582 25372
+ 25268 25055
+ 19601 25374
= 25375 25344
= 25374 1
+ 9512 112
+ 24929 25378
+ 1 25379
+ 2862 25380
+ 567 127
+ 20750 25382
+ 5 25383
+ 5875 25384
= 25385 1
+ 2862 25379
+ 1 25387
+ 5875 25383
+ 5 25389
= 25390 8
= 25389 1
+ 2862 25378
+ 24929 25393
+ 5875 25382
+ 20750 25395
= 25396 24961
+ 5875 24968
+ 567 24977
= 25398 25399
+ 12727 8
+ 5 18986
= 25401 25402
all 25403
spec 34 2862 3666
spec 25404 9512 25405
spec 25400 112 25406
refl 25394
law 25408
subst 25397 25393 25323 25407 25409
+ 5875 24961
+ 20750 24977
= 25411 25412
spec 25404 24929 25405
spec 25413 25378 25414
subst 25392 25394 25324 25410 25415
refl 25388
law 25417
subst 25391 25387 25324 25416 25418
+ 5875 8
+ 5 24977
= 25420 25421
spec 25404 1 25405
spec 25422 25379 25423
subst 25386 25388 25325 25419 25424
+ 112 25052
+ 2862 25426
+ 127 25055
+ 5875 25428
= 25429 24977
= 25428 1
+ 112 25051
+ 1 25432
+ 127 25054
+ 5 25434
= 25435 8
= 25434 1
+ 112 9512
+ 24929 25438
+ 127 567
+ 20750 25440
= 25441 24961
spec 4968 9512 4969
refl 25439
law 25444
subst 25442 25438 25378 25443 25445
+ 127 24961
+ 20750 128
= 25447 25448
spec 8279 24929 8280
spec 25449 9512 25450
subst 25437 25439 25379 25446 25451
refl 25433
law 25453
subst 25436 25432 25379 25452 25454
+ 5 128
= 19013 25456
spec 8279 1 8280
spec 25457 25051 25458
subst 25431 25433 25380 25455 25459
refl 25427
law 25461
subst 25430 25426 25380 25460 25462
+ 25268 1
+ 5875 128
= 25464 25465
+ 12727 5
+ 25467 1
= 25468 25401
all 25469
spec 23 2862 3666
spec 25470 112 25471
spec 25466 25052 25472
subst 25377 25427 25381 25463 25473
subst 25377 25381 25325 25425 25474
refl 25373
law 25476
subst 25376 25372 25325 25475 25477
+ 25269 1
+ 19601 25464
= 25479 25480
spec 24984 24930 24985
spec 25481 25052 25482
subst 25322 25373 25326 25478 25483
subst 25322 25326 25275 25371 25484
refl 25318
law 25486
subst 25321 25317 25275 25485 25487
+ 25270 1
+ 17 25479
= 25489 25490
spec 24996 24931 24997
spec 25491 25052 25492
subst 25272 25318 25276 25488 25493
subst 25272 25276 24935 25316 25494
+ 24932 24678
+ 25270 24921
= 25497 25489
= 24921 1
* 25044 1
* 25048 5
= 25501 1
* 25043 1
+ 55 25503
* 25047 5
+ 393 25505
= 25506 1
+ 1 25503
+ 5 25505
= 25509 8
= 25505 1
* 19581 1
+ 25512 9615
* 19574 5
+ 25514 9147
= 25515 1
+ 24929 9615
+ 20750 9147
= 25518 24961
refl 25517
law 25520
subst 25519 9615 9512 9619 25521
= 25515 20714
= 25514 1
* 127 9512
* 306 567
= 25526 1
* 10646 306
* 2862 1
* 5 9615
= 25529 25530
spec 85 127 9569
spec 25531 306 25532
* 9067 306
* 5753 408
= 25535 5762
= 9615 9512
spec 66 127 3666
spec 25537 1 25538
refl 25534
law 25540
subst 25536 9067 10646 25539 25541
= 1 25535
spec 20444 1 20445
spec 20057 306 25544
subst 25543 25534 25525 25545 25541
subst 25527 25534 25528 25542 25546
subst 25527 25528 24929 25533 25547
* 127 9615
* 306 9147
= 25550 9615
refl 25549
law 25552
subst 25551 9615 9512 9619 25553
spec 20916 1 20917
subst 25524 25549 25525 25554 25555
subst 25524 25525 24929 25548 25556
refl 25513
law 25558
subst 25523 25512 24929 25557 25559
subst 25516 25517 25051 25522 25560
* 25047 1
+ 20914 5761
= 25562 25563
* 25183 1
+ 20940 59
= 25565 25566
all 25567
spec 80 19581 3666
spec 25568 306 25569
spec 25564 1 25570
subst 25511 25513 25051 25561 25571
refl 25508
law 25573
subst 25510 25503 25051 25572 25574
+ 1 25505
= 25506 25576
refl 25504
law 25578
subst 25577 55 1 20716 25579
subst 25507 25508 25052 25575 25580
* 25048 1
+ 55 25562
= 25582 25583
spec 6694 25043 6695
spec 25584 1 25585
subst 25502 25504 25052 25581 25586
= 24921 64
subst 25588 23896 25044 25251 24924
subst 25499 25500 25052 25587 25589
refl 25496
law 25591
subst 25498 24678 25052 25590 25592
+ 1 24921
= 24927 25594
= 24918 1
= 24918 4967
= 24917 1
= 24917 70
refl 24914
law 25600
subst 25599 23896 25044 25251 25601
subst 25598 25078 24939 25112 25602
refl 24915
law 25604
subst 25597 24914 24939 25603 25605
subst 25596 24964 24932 25000 25606
+ 24915 24678
refl 25608
law 25609
subst 25595 24915 24932 25607 25610
subst 24928 25496 25267 25593 25611
subst 24928 25267 24935 25495 25612
subst 24928 24935 24908 25266 25613
subst 24920 24678 17 24926 25614
subst 24913 24915 408 24916 25615
mp 24909 24910 25616
intro 25617
mp 24906 3666 25618
intro 25619
gen 25620
mp 24901 3666 25621
intro 25622
dne 25623
mp 24898 3666 25624
intro 25625
gen 25626
mp 367 24894 25627
intro 25628
dne 25629
mp 917 24888 25630
intro 25631
intro 25632
intro 25633
gen 25634
gen 25635
gen 25636
gen 25637
gen 25638
mp 927 24881 25639
intro 25640
+ 15594 17
* 1027 25642
+ 112 25643
= 25644 1
* 1 9013
* 112 112
* 17 25647
* 1 25648
+ 17 9013
+ 5 25650
+ 25649 25651
+ 25646 25652
+ 19571 25653
+ 64 25654
* 5 25642
+ 25656 112
* 25657 304
+ 25658 17
= 1 25659
= 25659 1
+ 25649 25650
+ 25646 25662
+ 19571 25663
+ 64 25664
+ 25665 5
* 5 11169
* 127 127
* 112 25668
* 5 25669
+ 112 11169
+ 25670 25671
+ 25667 25672
+ 19610 25673
+ 6683 25674
+ 25675 17
= 25676 1
+ 25664 5
+ 64 25678
+ 25674 17
+ 6683 25680
= 25681 20307
= 25680 1
+ 25663 5
+ 19571 25684
+ 25673 17
+ 19610 25686
= 25687 19639
= 25686 1
+ 25662 5
+ 25646 25690
+ 25672 17
+ 25667 25692
+ 25667 1
= 25693 25694
= 25692 1
+ 25650 5
+ 25649 25697
+ 25671 17
+ 25670 25699
+ 25670 1
= 25700 25701
= 25699 1
+ 5 9013
+ 17 25704
+ 112 25
+ 17 113
= 25706 25707
all 25457
spec 34 17 3666
spec 25709 5 25710
spec 25708 9013 25711
+ 17 20291
+ 11169 17
+ 112 25714
= 25715 113
+ 11169 1
+ 1 11169
= 25717 25718
spec 15 9013 3666
spec 25719 5 25720
refl 25713
law 25722
subst 25716 20291 25704 25721 25723
+ 25671 1
+ 112 25717
= 25725 25726
spec 19015 9013 19016
spec 25727 5 25728
subst 25703 25713 25705 25724 25729
subst 25703 25705 25651 25712 25730
refl 25698
law 25732
subst 25702 25697 25651 25731 25733
+ 25672 1
+ 25670 25725
= 25735 25736
* 306 306
* 127 25738
* 17 25739
+ 25740 5
+ 25741 1
+ 25740 8
= 25742 25743
all 25744
spec 23 25649 3666
spec 25745 25650 25746
spec 25737 5 25747
subst 25696 25698 25652 25734 25748
refl 25691
law 25750
subst 25695 25690 25652 25749 25751
+ 25673 1
+ 25667 25735
= 25753 25754
* 17 19581
+ 25756 5
+ 25757 1
+ 25756 8
= 25758 25759
all 25760
spec 23 25646 3666
spec 25761 25662 25762
spec 25755 5 25763
subst 25689 25691 25653 25752 25764
refl 25685
law 25766
subst 25688 25684 25653 25765 25767
+ 25674 1
+ 19610 25753
= 25769 25770
spec 20012 25663 20013
spec 25771 5 25772
subst 25683 25685 25654 25768 25773
refl 25679
law 25775
subst 25682 25678 25654 25774 25776
+ 25675 1
+ 6683 25769
= 25778 25779
spec 21166 25664 21167
spec 25780 5 25781
subst 25677 25679 25655 25777 25782
= 25659 42
= 25658 1
+ 25646 17
+ 64 25786
* 25787 7350
+ 25667 112
+ 6683 25789
* 25790 4772
= 25791 1
+ 64 19571
+ 25793 25663
+ 6683 19610
+ 25795 1
+ 6683 19639
= 25796 25797
spec 21166 19571 21167
spec 25798 25663 25799
* 64 7350
* 25786 7350
+ 25801 25802
* 6683 4772
* 25789 4772
+ 25804 25805
= 25806 1
+ 25793 25802
+ 25795 25805
= 25809 25796
= 25805 1
+ 25646 25649
+ 25812 25650
+ 25667 25670
+ 25814 1
+ 25667 25701
= 25815 25816
spec 25761 25649 25762
spec 25817 25650 25818
* 25646 7350
* 17 7350
+ 25820 25821
* 25667 4772
* 112 4772
+ 25823 25824
= 25825 1
+ 25812 25821
+ 25814 25824
= 25828 25815
= 25824 1
+ 9084 9013
* 112 51
+ 25832 11169
= 25833 25718
spec 53 17 3666
refl 25831
law 25836
subst 25834 9084 17 25835 25837
* 112 231
+ 25832 756
= 25839 25840
spec 9070 51 9071
spec 25841 112 25842
subst 25830 25831 25650 25838 25843
refl 25827
law 25845
subst 25829 25821 25650 25844 25846
+ 1 25824
= 25825 25848
= 25823 1
* 25646 51
* 25646 112
+ 25851 25852
* 25667 51
* 25667 127
+ 25854 25855
= 25856 1
+ 25646 25852
+ 25667 25855
= 25859 25694
= 25855 1
* 9013 112
* 1 25862
* 11169 127
* 5 25864
= 25865 59
* 112 9067
= 11172 25867
spec 9047 112 9048
spec 25868 112 25869
refl 25863
law 25871
subst 25866 25862 25648 25870 25872
* 25667 1
* 5 11172
= 25874 25875
spec 85 9013 9569
spec 25876 112 25877
subst 25861 25863 25649 25873 25878
refl 25858
law 25880
subst 25860 25852 25649 25879 25881
+ 1 25855
= 25856 25883
spec 53 25646 3666
refl 25853
law 25886
subst 25884 25851 25646 25885 25887
subst 25857 25858 25812 25882 25888
* 25667 231
+ 25854 25874
= 25890 25891
* 25756 8
* 25756 5
* 25756 1
+ 25894 25895
= 25893 25896
all 25897
spec 74 25646 3666
spec 25898 51 25899
spec 25892 112 25900
subst 25850 25853 25812 25889 25901
refl 25822
law 25903
subst 25849 25820 25812 25902 25904
subst 25826 25827 25813 25847 25905
* 25789 1
+ 25874 756
= 25907 25908
* 25757 1
+ 25895 59
= 25910 25911
all 25912
spec 80 25646 3666
spec 25913 17 25914
spec 25909 7350 25915
subst 25811 25822 25813 25906 25916
subst 25811 25813 25663 25819 25917
refl 25808
law 25919
subst 25810 25802 25663 25918 25920
+ 1 25805
= 25806 25922
= 25804 1
* 64 51
+ 25925 20238
* 6683 51
+ 25927 20241
= 25928 1
+ 64 20238
+ 6683 20241
= 25931 20307
refl 25930
law 25933
subst 25932 20238 19571 20283 25934
+ 1 20241
= 25928 25936
spec 53 64 3666
refl 25926
law 25939
subst 25937 25925 64 25938 25940
subst 25929 25930 25793 25935 25941
* 6683 231
+ 25927 20279
= 25943 25944
spec 21130 51 21131
spec 25945 112 25946
subst 25924 25926 25793 25942 25947
refl 25803
law 25949
subst 25923 25801 25793 25948 25950
subst 25807 25808 25794 25921 25951
* 25790 1
+ 20279 25907
= 25953 25954
spec 20295 25786 20296
spec 25955 7350 25956
subst 25792 25803 25794 25952 25957
subst 25792 25794 25665 25800 25958
* 25787 250
* 25790 304
= 25961 25953
refl 25960
law 25963
subst 25962 250 7350 7370 25964
= 25658 10458
= 25657 1
+ 64 25646
+ 25968 17
+ 6683 25667
+ 25970 1
+ 6683 25694
= 25971 25972
spec 21166 25646 21167
spec 25973 17 25974
= 25657 8286
= 25656 1
* 1 25704
* 5 25
+ 6683 59
= 25979 25980
spec 73 5 9527
spec 25981 9013 25982
= 25656 59
= 25642 1
= 25642 42
spec 10647 17 10648
refl 896
law 25988
subst 25986 810 9013 25987 25989
subst 25985 20291 25704 25721 25990
refl 899
law 25992
subst 25984 896 25704 25991 25993
subst 25977 25978 25968 25983 25994
refl 900
law 25996
subst 25976 899 25968 25995 25997
subst 25967 25969 25787 25975 25998
refl 901
law 26000
subst 25966 900 25787 25999 26001
subst 25785 25960 25788 25965 26002
subst 25785 25788 25665 25959 26003
refl 902
law 26005
subst 25784 901 25665 26004 26006
subst 25661 25666 25655 25783 26007
subst 25660 902 25655 26008 26006
+ 25649 25704
+ 25646 26010
+ 19571 26011
+ 64 26012
+ 17 26013
+ 17 11169
+ 25670 26015
+ 25667 26016
+ 19610 26017
+ 6683 26018
+ 112 26019
= 26020 1
+ 17 26012
+ 64 26022
+ 112 26018
+ 6683 26024
= 26025 20307
= 26024 1
+ 17 26011
+ 19571 26028
+ 112 26017
+ 19610 26030
= 26031 19639
= 26030 1
+ 17 26010
+ 25646 26034
+ 112 26016
+ 25667 26036
= 26037 25694
= 26036 1
+ 25649 25705
+ 112 26015
+ 25670 26041
= 26042 25701
refl 26040
law 26044
subst 26043 25705 25651 25712 26045
+ 112 25701
+ 25670 113
= 26047 26048
spec 25709 25649 25710
spec 26049 25704 26050
subst 26039 26040 25652 26046 26051
refl 26035
law 26053
subst 26038 26034 25652 26052 26054
+ 112 25694
+ 25667 113
= 26056 26057
spec 25709 25646 25710
spec 26058 26010 26059
subst 26033 26035 25653 26055 26060
refl 26029
law 26062
subst 26032 26028 25653 26061 26063
+ 112 19639
+ 19610 113
= 26065 26066
spec 25709 19571 25710
spec 26067 26011 26068
subst 26027 26029 25654 26064 26069
refl 26023
law 26071
subst 26026 26022 25654 26070 26072
+ 112 20307
+ 6683 113
= 26074 26075
spec 25709 64 25710
spec 26076 26012 26077
subst 26021 26023 25655 26073 26078
= 25644 113
= 25643 1
+ 1 518
+ 51 26082
* 26083 25704
+ 5 14763
+ 51 26085
* 26086 26015
= 26087 1
+ 19571 25812
+ 64 26089
+ 25704 26090
+ 19610 25814
+ 6683 26092
+ 26015 26093
= 26094 1
+ 25649 9013
+ 25646 26096
+ 19571 26097
+ 64 26098
+ 5 26099
+ 25670 11169
+ 25667 26101
+ 19610 26102
+ 6683 26103
+ 17 26104
= 26105 1
+ 5 26098
+ 64 26107
+ 17 26103
+ 6683 26109
= 26110 20307
= 26109 1
+ 5 26097
+ 19571 26113
+ 17 26102
+ 19610 26115
= 26116 19639
= 26115 1
+ 5 26096
+ 25646 26119
+ 17 26101
+ 25667 26121
= 26122 25694
+ 17 25701
+ 25670 25
= 26124 26125
spec 25298 25649 25299
spec 26126 9013 26127
refl 26120
law 26129
subst 26123 26119 26010 26128 26130
+ 17 25694
+ 25667 25
= 26132 26133
spec 25298 25646 25299
spec 26134 26096 26135
subst 26118 26120 26011 26131 26136
refl 26114
law 26138
subst 26117 26113 26011 26137 26139
+ 17 19639
+ 19610 25
= 26141 26142
spec 25298 19571 25299
spec 26143 26097 26144
subst 26112 26114 26012 26140 26145
refl 26108
law 26147
subst 26111 26107 26012 26146 26148
+ 17 20307
+ 6683 25
= 26150 26151
spec 25298 64 25299
spec 26152 26098 26153
subst 26106 26108 26013 26149 26154
+ 9013 26090
+ 5 26156
+ 11169 26093
+ 17 26158
= 26159 25
= 26158 1
+ 9013 26089
+ 64 26162
+ 11169 26092
+ 6683 26164
= 26165 20307
= 26164 1
+ 9013 25812
+ 19571 26168
+ 11169 25814
+ 19610 26170
= 26171 19639
= 26170 1
+ 9013 25649
+ 25646 26174
+ 11169 25670
+ 25667 26176
= 26177 25694
spec 25719 25649 25720
refl 26175
law 26180
subst 26178 26174 26096 26179 26181
+ 11169 25694
+ 25667 25717
= 26183 26184
+ 19581 8
+ 19581 1
+ 5 26187
= 26186 26188
all 26189
spec 34 9013 3666
spec 26190 25646 26191
spec 26185 25649 26192
subst 26173 26175 26097 26182 26193
refl 26169
law 26195
subst 26172 26168 26097 26194 26196
+ 11169 19639
+ 19610 25717
= 26198 26199
spec 26190 19571 26191
spec 26200 25812 26201
subst 26167 26169 26098 26197 26202
refl 26163
law 26204
subst 26166 26162 26098 26203 26205
+ 11169 20307
+ 6683 25717
= 26207 26208
spec 26190 64 26191
spec 26209 26089 26210
subst 26161 26163 26099 26206 26211
refl 26157
law 26213
subst 26160 26156 26099 26212 26214
+ 26015 1
+ 17 25717
= 26216 26217
spec 24996 9013 24997
spec 26218 26090 26219
subst 26095 26157 26100 26215 26220
subst 26095 26100 26013 26155 26221
* 51 25704
* 26082 25704
+ 26223 26224
* 51 26015
* 26085 26015
+ 26226 26227
= 26228 1
+ 25704 26224
+ 26015 26227
= 26231 26216
= 26227 1
+ 19571 25649
+ 25968 26234
+ 19610 25670
+ 25970 26236
= 26237 1
+ 25646 26234
+ 64 26239
+ 25667 26236
+ 6683 26241
= 26242 20307
+ 25667 19639
+ 19610 25694
= 26244 26245
+ 25756 1
+ 5 26247
= 25759 26248
all 26249
spec 34 25646 3666
spec 26250 19571 26251
spec 26246 25649 26252
refl 26240
law 26254
subst 26243 26239 26089 26253 26255
spec 25973 26234 25974
subst 26238 26240 26090 26256 26257
* 518 25704
+ 25978 26259
* 5 26015
* 14763 26015
+ 26261 26262
= 26263 1
+ 25968 26259
+ 25970 26262
= 26266 25971
= 26262 1
* 518 5
* 518 9013
+ 26269 26270
* 14763 17
* 14763 11169
+ 26272 26273
= 26274 1
+ 19571 26270
+ 19610 26273
= 26277 19639
= 26273 1
* 112 9013
* 1 26280
* 127 11169
* 5 26282
= 26283 59
= 26282 1
* 810 112
* 15594 127
= 26287 10646
refl 26286
law 26289
subst 26288 810 9013 25987 26290
= 1 26287
* 15594 1
* 127 756
= 26293 26294
spec 20058 17 20059
spec 26295 112 26296
subst 26292 26286 26280 26297 26290
subst 26285 26286 25862 26291 26298
subst 26285 25862 25648 25870 26299
refl 26281
law 26301
subst 26284 26280 25648 26300 26302
* 14763 1
* 5 9067
= 26304 26305
spec 85 112 9569
spec 26306 9013 26307
subst 26279 26281 25649 26303 26308
refl 26276
law 26310
subst 26278 26270 25649 26309 26311
+ 1 26273
= 26274 26313
= 26272 1
* 1 148
* 5 146
= 26317 59
refl 26316
law 26319
subst 26318 148 3010 10649 26320
spec 26306 5 26307
subst 26315 26316 19571 26321 26322
refl 26271
law 26324
subst 26314 26269 19571 26323 26325
subst 26275 26276 26234 26312 26326
* 14763 25
+ 26272 26304
= 26328 26329
* 9548 8
* 9548 5
+ 26332 9606
= 26331 26333
all 26334
spec 74 518 3666
spec 26335 5 26336
spec 26330 9013 26337
subst 26268 26271 26234 26327 26338
refl 26265
law 26340
subst 26267 26259 26234 26339 26341
+ 1 26262
= 26263 26343
refl 26260
law 26345
subst 26344 25978 25968 25983 26346
subst 26264 26265 26235 26342 26347
* 26085 1
+ 59 26304
= 26349 26350
spec 79 518 25150
spec 26351 25704 26352
subst 26233 26260 26235 26348 26353
subst 26233 26235 26090 26258 26354
refl 26230
law 26356
subst 26232 26224 26090 26355 26357
+ 1 26227
= 26228 26359
= 26226 1
+ 393 9123
* 51 11169
+ 6682 26363
= 26364 1
+ 5 9123
+ 17 26363
= 26367 25
spec 56 9013 3666
refl 26366
law 26370
subst 26368 9123 9013 26369 26371
+ 1 26363
= 26364 26373
refl 26362
law 26375
subst 26374 393 5 6687 26376
subst 26365 26366 25704 26372 26377
* 51 25
+ 6682 55
= 26379 26380
spec 20217 5 20218
spec 26381 9013 26382
subst 26361 26362 25704 26378 26383
refl 26225
law 26385
subst 26360 26223 25704 26384 26386
subst 26229 26230 26091 26358 26387
* 26086 1
+ 55 26349
= 26389 26390
spec 6694 26082 6695
spec 26391 25704 26392
subst 26088 26225 26091 26388 26393
subst 26088 26091 26013 26222 26394
* 26083 896
* 26086 25642
= 26397 26389
refl 26396
law 26399
subst 26398 896 25704 25991 26400
* 1 25642
= 25643 26402
= 1027 1
+ 26082 51
+ 26085 51
= 26406 1
+ 51 518
+ 1 26408
+ 5 231
= 26410 12122
spec 34 1 3666
spec 33 51 26412
spec 26411 518 26413
+ 518 51
+ 1 26415
+ 14763 51
+ 5 26417
= 26418 8
+ 14763 1
+ 1 14763
= 26420 26421
spec 15 518 3666
spec 26422 51 26423
refl 26416
law 26425
subst 26419 26415 26408 26424 26426
+ 26085 1
+ 5 26420
= 26428 26429
spec 22 518 25037
spec 26430 51 26431
subst 26407 26416 26409 26427 26432
subst 26407 26409 26083 26414 26433
s 26082
= 1 26406
+ 26082 0
s 26437
+ 26085 0
s 26439
= 26440 193
add0 26082
law 26442
refl 26438
law 26444
subst 26441 26437 26082 26443 26445
addS 26082 0
law 26447
subst 26407 26438 26435 26446 26448
refl 26405
law 26450
subst 26436 26405 26435 26449 26451
= 1027 193
= 312 1
* 7350 1
* 4772 5
= 26456 1
+ 55 756
+ 393 9043
= 26459 1
+ 1 756
+ 5 9043
= 26462 8
spec 10647 1 10648
refl 26461
law 26465
subst 26463 756 518 26464 26466
+ 1 9043
= 26459 26468
refl 26458
law 26470
subst 26469 55 1 20716 26471
subst 26460 26461 26082 26467 26472
spec 10661 1 10662
subst 26457 26458 26082 26473 26474
= 312 64
refl 255
law 26477
subst 26476 250 7350 7370 26478
subst 26454 26455 26082 26475 26479
refl 895
law 26481
subst 26453 255 26082 26480 26482
subst 26404 26435 26405 26452 26483
subst 26404 26405 26083 26434 26484
refl 897
law 26486
subst 26403 895 26083 26485 26487
subst 26081 26396 26084 26401 26488
subst 26081 26084 26013 26395 26489
refl 898
law 26491
subst 26080 897 26013 26490 26492
subst 25645 26014 25655 26079 26493
subst 25645 25655 902 26009 26494
gen 26495
gen 26496
gen 26497
gen 26498
mp 907 25641 26499
intro 26500
imp 876 24490
all 26502
imp 26503 89
all 26504
imp 26505 89
imp 204 26506
all 26507
spec 26507 1 3666
spec 92 1 3666
mp 92 26509 26510
intro 26511
imp 254 24490
all 26513
imp 26514 89
all 26515
imp 26516 89
imp 241 26517
imp 26507 26518
all 26519
imp 1762 885
all 26521
imp 26522 89
all 26523
imp 26524 89
imp 97 26525
ind 26507
* 6 112
s 26528
* 26529 1
* 270 0
s 26531
= 26530 26532
imp 26533 89
all 26534
imp 26535 89
imp 1762 26536
all 26537
spec 26523 0 3666
spec 181 1 3666
imp 97 186
imp 566 26541
all 21330
spec 125 193 3666
spec 26543 0 26544
spec 26542 1 26545
mp 1762 26546 3666
mp 97 26547 3939
mp 180 26540 26548
intro 26549
dne 26550
intro 26551
gen 26552
mp 26538 26539 26553
intro 26554
intro 26555
mp 26526 26527 26556
spec 24431 5 24432
mp 102 26558 24434
mp 241 26559 3666
mp 204 3666 26560
* 23931 17
s 26562
= 24500 26563
imp 26564 89
all 26565
imp 26566 89
imp 8089 26567
all 26568
imp 26569 89
all 26570
imp 26571 89
* 837 5
= 26573 24679
imp 26574 89
all 26575
imp 26576 89
imp 26577 89
all 26578
* 951 5
= 26580 24691
imp 26581 89
all 26582
imp 26583 89
imp 26584 89
all 26585
imp 26586 89
imp 2420 26587
imp 17668 26588
imp 23929 26589
imp 23922 26590
imp 23521 23979
imp 235 26592
all 26593
* 1046 5
s 24717
= 26595 26596
imp 26597 89
all 26598
imp 26599 89
imp 26600 89
all 26601
imp 26602 89
imp 241 26603
imp 8522 26604
imp 26594 26605
imp 23975 26606
all 26607
= 231 414
imp 26609 89
all 26610
imp 26611 89
= 59 471
imp 26613 89
all 26614
imp 26615 89
imp 825 26616
imp 235 26617
all 26618
* 1078 5
* 23255 1
s 26621
= 26620 26622
imp 26623 89
all 26624
imp 26625 89
imp 26626 89
all 26627
imp 26628 89
imp 241 26629
imp 617 26630
imp 26619 26631
imp 26612 26632
all 26633
all 26634
spec 853 112 3666
spec 26635 17 26636
spec 26608 17 26637
spec 26591 5 26638
mp 821 26639 3666
mp 832 26640 3666
spec 92 17 3666
mp 17612 26641 26642
mp 1100 26643 3666
= 7 307
imp 26645 89
all 26646
imp 26647 89
* 24821 17
s 26649
= 24849 26650
imp 26651 89
all 26652
imp 26653 89
imp 26648 26654
all 26655
imp 26656 89
all 26657
imp 26658 89
* 24184 1
* 24215 17
s 26661
= 26660 26662
imp 26663 89
all 26664
imp 26665 89
imp 3483 26666
all 26667
imp 26668 89
all 26669
imp 26670 89
* 127 26650
+ 26672 17
* 24821 26673
s 26674
= 24849 26675
imp 26676 89
all 26677
imp 26678 89
imp 26648 26679
all 26680
* 17 24679
+ 26682 1
spec 26669 26683 3666
* 1078 1
= 26685 5
imp 26686 89
all 26687
imp 26688 89
s 24921
* 24554 26690
* 112 26690
+ 26692 5
* 23931 26693
s 26694
= 1 26675
* 24821 1
s 26697
* 127 26698
+ 26699 1
* 24821 26700
s 26701
* 24823 26698
= 26702 26703
* 24215 1
s 26705
* 5 26706
+ 26707 1
* 24215 26708
s 26709
* 24215 5
s 26711
* 26712 26706
= 26710 26713
all 26714
spec 864 23931 3666
spec 26715 112 26716
spec 26704 5 26717
refl 26695
law 26719
subst 26696 26695 26691 26718 26720
imp 8726 89
* 24823 26650
= 24849 26723
imp 26724 89
all 26725
imp 26726 89
* 24215 306
s 26728
= 26685 26729
imp 26730 89
all 26731
imp 26732 89
* 26729 5
= 26685 26734
imp 26735 89
all 26736
imp 26737 89
imp 26733 26738
= 24773 17
imp 26740 89
all 26741
imp 26742 89
= 24773 69
imp 26744 89
all 26745
imp 26746 89
imp 26743 26747
all 26748
* 193 408
s 26750
spec 767 26751 3666
spec 26749 24554 26752
spec 26739 26690 26753
= 26660 26729
imp 26755 89
all 26756
imp 26757 89
imp 2699 26758
spec 26759 1 3666
spec 210 1 3666
spec 209 127 26761
spec 770 1 3666
spec 769 127 26763
mp 26648 26764 3666
mp 8475 26762 26765
mp 26722 26766 3666
mp 2612 26760 26767
mp 24853 26754 26768
mp 26727 3666 26769
intro 26770
* 24215 112
s 26772
* 26729 26773
= 26660 26774
imp 26775 89
all 26776
imp 26777 89
subst 5561 1 127 3666 5598
* 409 471
s 26780
* 26781 1
= 26782 5
imp 26783 89
all 26784
imp 26785 89
* 26690 24554
= 1 26723
* 24823 1
* 1 24823
= 26789 26790
spec 66 24554 3666
spec 26791 26690 26792
refl 26691
law 26794
subst 26788 26691 26787 26793 26795
* 23225 1
= 26797 26650
imp 26798 89
all 26799
imp 26800 89
= 26782 26773
imp 26802 89
all 26803
imp 26804 89
* 26773 5
= 26782 26806
imp 26807 89
all 26808
imp 26809 89
imp 26805 26810
* 1170 1083
s 26812
* 26813 1
= 26814 17
imp 26815 89
all 26816
imp 26817 89
= 26814 69
imp 26819 89
all 26820
imp 26821 89
imp 26818 26822
all 26823
spec 767 23196 3666
spec 26824 26690 26825
spec 26811 24554 26826
* 23196 17
= 26828 26690
spec 26799 17 3666
mp 26829 26830 3666
intro 26831
mp 26801 26827 26832
subst 26786 26787 26691 26796 26833
subst 26778 127 1 26779 26834
mp 26727 3666 26835
intro 26836
mp 26722 26771 26837
intro 26838
dne 26839
subst 26689 26691 26695 26721 26840
intro 26841
gen 26842
mp 26681 26684 26843
intro 26844
mp 26671 3666 26845
intro 26846
gen 26847
mp 26576 3666 26848
intro 26849
dne 26850
mp 26659 3666 26851
intro 26852
gen 26853
mp 26579 26644 26854
intro 26855
dne 26856
mp 26572 3666 26857
intro 26858
gen 26859
mp 26505 26561 26860
intro 26861
dne 26862
intro 26863
intro 26864
gen 26865
mp 26520 26557 26866
mp 26508 26512 26867
intro 26868
intro 26869
gen 26870
gen 26871
mp 894 26501 26872
intro 26873
s 148
* 17 26875
+ 26876 5
* 112 26877
s 26878
= 26879 1
* 17 17
* 5 26881
* 1 26882
+ 6660 6683
+ 26883 26884
+ 51 26885
s 810
* 26887 26875
= 1 26888
= 26888 1
+ 51 6683
+ 51 6660
* 26891 26892
+ 51 9013
+ 51 3010
* 26894 26895
= 26896 1
+ 26883 6683
+ 26892 26898
* 5 25648
+ 26900 9013
+ 26895 26901
= 26902 1
+ 6660 26898
+ 51 26904
+ 3010 26901
+ 51 26906
= 26907 231
+ 26900 1
+ 3010 26909
+ 26900 9562
= 26910 26911
+ 13940 8
+ 13940 1
+ 5 26914
= 26913 26915
all 26916
spec 34 6660 3666
spec 26917 26883 26918
spec 26912 6683 26919
refl 26905
law 26921
subst 26908 26904 26885 26920 26922
+ 26895 1
+ 51 9562
= 26924 26925
spec 12124 6660 12125
spec 26926 26898 26927
subst 26903 26905 26886 26923 26928
* 51 26892
* 6683 26892
+ 26930 26931
* 51 26895
* 9013 26895
+ 26933 26934
= 26935 1
+ 26892 26931
+ 26895 26934
= 26938 26924
= 26934 1
+ 6683 26883
+ 1 9013
= 9015 26942
spec 15 6683 3666
spec 26943 26883 26944
* 6683 6660
+ 25927 26946
* 9013 51
* 9013 3010
+ 26948 26949
= 26950 1
+ 6683 26946
+ 9013 26949
= 26953 9015
= 26949 1
* 1 26881
* 5 26956
* 5 25647
* 17 26958
= 26959 1
* 64 26881
spec 20281 26881 20282
* 59 26881
* 69 25647
* 1 25647
= 26964 26965
refl 26963
law 26967
subst 26966 59 64 20317 26968
= 1 26964
spec 84 26881 20322
subst 26970 26963 26957 26971 26968
subst 26960 26963 26961 26969 26972
subst 26960 26961 26883 26962 26973
* 17 6660
* 5 26975
* 112 3010
* 17 26977
= 26978 70
= 26977 1
* 6660 17
spec 9568 17 9570
* 70 17
* 148 112
= 26984 518
refl 26983
law 26986
subst 26985 70 6660 9575 26987
= 1 26984
spec 9024 17 9580
subst 26989 26983 26975 26990 26987
subst 26980 26983 26981 26988 26991
subst 26980 26981 26956 26982 26992
refl 26976
law 26994
subst 26979 26975 26956 26993 26995
spec 9021 6660 9027
subst 26955 26976 26957 26996 26997
subst 26955 26957 26883 26974 26998
refl 26952
law 27000
subst 26954 26946 26883 26999 27001
+ 1 26949
= 26950 27003
spec 53 6683 3666
refl 26947
law 27006
subst 27004 25927 6683 27005 27007
subst 26951 26952 26941 27002 27008
* 9013 231
+ 26948 9019
= 27010 27011
* 11169 8
* 11169 5
+ 27014 11172
= 27013 27015
all 27016
spec 74 6683 3666
spec 27017 51 27018
spec 27012 6660 27019
subst 26940 26947 26941 27009 27020
subst 26940 26941 26898 26945 27021
refl 26937
law 27023
subst 26939 26931 26898 27022 27024
+ 1 26934
= 26935 27026
= 26933 1
* 51 6660
+ 14792 27029
* 51 3010
+ 14792 27031
= 27032 1
+ 51 27029
+ 51 27031
= 27035 231
spec 56 6660 3666
refl 27034
law 27038
subst 27036 27029 6660 27037 27039
+ 1 27031
= 27032 27041
refl 27030
law 27043
subst 27042 14792 51 14874 27044
subst 27033 27034 26892 27040 27045
* 51 231
+ 14792 55
= 27047 27048
spec 20217 51 20218
spec 27049 6660 27050
subst 27028 27030 26892 27046 27051
refl 26932
law 27053
subst 27027 26930 26892 27052 27054
subst 26936 26937 26899 27025 27055
* 26894 1
+ 55 9019
= 27057 27058
spec 6694 6683 6695
spec 27059 26892 27060
subst 26897 26932 26899 27056 27061
subst 26897 26899 26886 26929 27062
* 26891 855
* 26894 26875
= 27065 27057
= 26875 1
+ 6660 51
= 9562 10312
spec 15 6660 3666
spec 27069 51 27070
s 6660
+ 3010 51
= 1 27073
= 27073 1
+ 6660 0
s 27076
+ 3010 0
s 27078
= 27079 193
add0 6660
law 27081
refl 27077
law 27083
subst 27080 27076 6660 27082 27084
addS 6660 0
law 27086
subst 27075 27077 27072 27085 27087
refl 27068
law 27089
subst 27074 27068 27072 27088 27090
= 26875 193
refl 855
law 27093
subst 27092 70 6660 9575 27094
subst 27067 27072 27068 27091 27095
subst 27067 27068 26892 27071 27096
refl 27064
law 27098
subst 27066 855 26892 27097 27099
* 1 26875
= 26888 27101
= 26887 1
+ 6683 51
spec 26943 51 26944
s 6683
+ 9013 51
= 1 27107
= 27107 1
+ 6683 0
s 27110
+ 9013 0
s 27112
= 27113 193
add0 6683
law 27115
refl 27111
law 27117
subst 27114 27110 6683 27116 27118
addS 6683 0
law 27120
subst 27109 27111 27106 27119 27121
refl 27104
law 27123
subst 27108 27104 27106 27122 27124
= 26887 193
refl 860
law 27127
subst 27126 69 6683 9035 27128
subst 27103 27106 27104 27125 27129
subst 27103 27104 26891 27105 27130
refl 861
law 27132
subst 27102 860 26891 27131 27133
subst 26890 27064 26893 27100 27134
subst 26890 26893 26886 27063 27135
subst 26889 861 26886 27136 27133
+ 26885 51
+ 3010 9013
+ 26900 27139
+ 27140 51
= 27141 1
+ 51 26884
+ 26883 27143
+ 26900 231
+ 51 26909
= 27145 27146
* 17 25669
+ 27148 8
+ 27148 1
+ 5 27150
= 27149 27151
all 27152
spec 34 26883 3666
spec 27153 51 27154
spec 27147 26884 27155
+ 26884 51
+ 26883 27157
+ 27139 51
+ 26900 27159
= 27160 26909
= 27159 1
+ 6660 26891
+ 3010 231
= 27164 26925
spec 26917 51 26918
spec 27165 6683 27166
+ 6660 27104
+ 3010 27107
= 27169 9562
refl 27168
law 27171
subst 27170 27104 26891 27105 27172
+ 27139 1
+ 3010 9015
= 27174 27175
+ 13940 5
+ 27177 1
= 27178 26913
all 27179
spec 23 6660 3666
spec 27180 6683 27181
spec 27176 51 27182
subst 27162 27168 27163 27173 27183
subst 27162 27163 27143 27167 27184
refl 27158
law 27186
subst 27161 27157 27143 27185 27187
+ 27140 1
+ 26900 27174
= 27189 27190
+ 27148 5
+ 27192 1
= 27193 27149
all 27194
spec 23 26883 3666
spec 27195 26884 27196
spec 27191 51 27197
subst 27142 27158 27144 27188 27198
subst 27142 27144 26886 27156 27199
s 26885
= 1 27141
+ 26885 0
s 27203
+ 27140 0
s 27205
= 27206 193
add0 26885
law 27208
refl 27204
law 27210
subst 27207 27203 26885 27209 27211
addS 26885 0
law 27213
subst 27142 27204 27201 27212 27214
refl 27138
law 27216
subst 27202 27138 27201 27215 27217
= 26879 193
= 26878 1
* 1 6683
+ 27221 5
+ 1 27222
* 17 27223
* 5 9013
+ 27225 17
+ 5 27226
* 112 27227
= 27228 1
* 17 27222
+ 70 27230
* 112 27226
+ 148 27232
= 27233 1
+ 6660 27230
+ 3010 27232
= 27236 9562
= 27232 1
* 17 27221
+ 27239 69
* 112 27225
+ 27241 810
= 27242 1
+ 26883 69
+ 26900 810
= 27245 26909
refl 27244
law 27247
subst 27246 69 6683 9035 27248
+ 1 810
= 27242 27250
= 27241 1
* 17 6683
* 1 27253
* 5 26280
= 27255 59
= 26280 1
* 6683 17
spec 9021 17 9027
* 69 17
= 26286 518
refl 27260
law 27262
subst 27261 69 6683 9035 27263
= 1 26286
spec 9042 17 9049
subst 27265 27260 27253 27266 27263
subst 27257 27260 27258 27264 27267
subst 27257 27258 26882 27259 27268
refl 27254
law 27270
subst 27256 27253 26882 27269 27271
* 6660 6683
spec 9568 6683 9570
* 70 6683
* 148 9013
= 27276 25646
refl 27275
law 27278
subst 27277 70 6660 9575 27279
= 1 27276
spec 9024 6683 9580
subst 27281 27275 27239 27282 27279
subst 27252 27275 27273 27280 27283
subst 27252 27273 27254 27274 27284
subst 27252 27254 26883 27272 27285
refl 27240
law 27287
subst 27251 27239 26883 27286 27288
subst 27243 27244 26898 27249 27289
+ 27225 1
* 112 27291
+ 27241 756
= 27292 27293
spec 9070 27221 9071
spec 27294 5 27295
subst 27238 27240 26898 27290 27296
refl 27235
law 27298
subst 27237 27230 26898 27297 27299
+ 1 27232
= 27233 27301
refl 27231
law 27303
subst 27302 70 6660 9575 27304
subst 27234 27235 26904 27300 27305
spec 9097 27222 9594
subst 27229 27231 26904 27306 27307
subst 27229 26904 26885 26920 27308
= 26878 756
= 26877 1
+ 27222 1
+ 27226 5
= 27313 1
+ 27221 13
+ 27225 8
+ 5 27291
= 27316 27317
* 17 11169
+ 27319 8
+ 27319 1
+ 5 27321
= 27320 27322
all 27323
spec 34 27221 3666
spec 27324 1 27325
spec 27318 5 27326
+ 27221 8
+ 27225 18
= 27329 27291
refl 27328
law 27331
subst 27330 8 13 25256 27332
+ 27226 1
+ 27225 25
= 27334 27335
+ 27319 5
+ 27337 1
= 27338 27320
all 27339
spec 23 27221 3666
spec 27340 5 27341
spec 27336 1 27342
subst 27314 27328 27315 27333 27343
subst 27314 27315 27223 27327 27344
= 26877 13
= 26876 1
* 5 26892
* 17 26895
= 27349 1
+ 5 27221
spec 6678 27221 6679
* 5 6660
+ 9082 27353
* 17 3010
+ 9084 27355
= 27356 1
+ 5 27353
+ 17 27355
= 27359 25
= 27355 1
* 64 17
spec 20281 17 20282
* 59 17
* 69 112
= 27365 518
refl 27364
law 27367
subst 27366 59 64 20317 27368
= 1 27365
spec 84 17 20322
subst 27370 27364 27353 27371 27368
subst 27361 27364 27362 27369 27372
subst 27361 27362 27221 27363 27373
refl 27358
law 27375
subst 27360 27353 27221 27374 27376
+ 1 27355
= 27356 27378
refl 27354
law 27380
subst 27379 9082 5 9088 27381
subst 27357 27358 27351 27377 27382
spec 9094 6660 9100
subst 27350 27354 27351 27383 27384
subst 27350 27351 27222 27352 27385
= 26876 70
refl 856
law 27388
subst 27387 855 26892 27097 27389
subst 27347 27348 27222 27386 27390
refl 857
law 27392
subst 27346 856 27222 27391 27393
subst 27311 27312 27223 27345 27394
refl 858
law 27396
subst 27310 857 27223 27395 27397
subst 27220 27224 26885 27309 27398
refl 859
law 27400
subst 27219 858 26885 27399 27401
subst 26880 27201 27138 27218 27402
subst 26880 27138 26886 27200 27403
subst 26880 26886 861 27137 27404
gen 27405
gen 27406
gen 27407
mp 865 26874 27408
intro 27409
* 14199 5
* 23196 1
s 27412
= 27411 27413
imp 27414 89
all 27415
imp 27416 89
imp 27417 89
all 27418
imp 27419 89
= 58 306
imp 27421 89
all 27422
spec 23928 193 3666
spec 248 1 3666
mp 248 27424 27425
imp 997 186
imp 15998 27427
spec 26543 17 26544
spec 27428 112 27429
+ 193 5
= 27431 17
spec 874 5 3666
+ 6 17
= 27434 1
+ 51 13
+ 168 5
= 1 27437
= 27437 1
+ 8266 5
= 27440 1
+ 51 18
= 27442 231
refl 12122
law 27444
subst 27443 8 13 25256 27445
+ 8266 1
+ 51 25
= 27447 27448
spec 12124 5 12125
spec 27449 1 27450
subst 27441 12122 27436 27446 27451
= 27437 13
= 168 1
spec 6678 51 6679
= 1 3166
= 3166 1
= 8293 193
refl 6715
law 27459
subst 27458 6714 5 18187 27460
addS 5 0
law 27462
subst 27457 6715 6 27461 27463
refl 6661
law 27465
subst 27456 6661 6 27464 27466
subst 27454 6661 6674 27455 27467
refl 7
law 27469
subst 27453 6 6674 27468 27470
subst 27439 12121 27436 27452 27471
subst 27438 7 27436 27472 27470
+ 231 5
spec 12124 1 12125
spec 12123 5 27475
= 27434 42
refl 27431
law 27478
subst 27477 193 231 6728 27479
subst 27435 27474 27436 27476 27480
subst 27435 27436 7 27473 27481
subst 27435 7 17 3666 27482
mp 27432 27433 27483
intro 27484
mp 876 27430 27485
mp 1459 27486 3666
mp 2420 27426 27487
* 24070 5
s 26797
= 27489 27490
imp 27491 89
all 27492
imp 27493 89
imp 27494 89
all 27495
imp 27496 89
* 14199 1
* 14198 14198
* 14198 27499
s 27500
= 27498 27501
imp 27502 89
all 27503
= 231 14198
imp 27505 89
all 27506
imp 27507 89
spec 808 833 3666
spec 22688 306 22689
mp 22678 27510 8090
mp 23975 27511 3666
mp 27508 27509 27512
* 307 471
s 27514
* 27515 5
s 26782
= 27516 27517
imp 27518 89
all 27519
imp 27520 89
imp 27521 89
all 27522
imp 27523 89
* 304 24069
* 10299 27525
+ 27526 5
* 24070 27527
= 27528 27490
imp 27529 89
all 27530
imp 27531 89
* 250 14198
* 3040 27533
+ 27534 1
spec 27522 27535 3666
* 14199 27535
* 23196 27534
s 27538
= 27537 27539
spec 27530 27534 3666
= 27528 1
* 14199 27534
+ 27543 27498
* 24070 27526
+ 27545 27489
= 27546 1
+ 27543 27501
* 24069 24069
* 24069 27549
s 27550
+ 27545 27551
= 27552 1
* 950 27534
s 27554
+ 27543 27555
* 23109 27526
s 27557
+ 27545 27558
= 27559 1
+ 14199 950
* 27561 27534
s 27562
+ 24070 23109
* 27564 27526
s 27565
* 1 27526
s 27567
= 27566 27568
= 1 23225
= 23225 1
+ 250 168
* 27572 408
s 27573
+ 304 250
* 27575 414
s 27576
= 27577 1
+ 14198 950
s 27579
= 1 27564
+ 24070 1
+ 24069 1
s 27583
= 27582 27584
spec 11 14198 3666
spec 27585 950 27586
refl 27561
law 27588
subst 27581 27561 27580 27587 27589
= 27577 193
* 27575 1
+ 315 255
= 27592 27593
+ 307 5
* 27595 1
+ 18296 59
= 27596 27597
all 27598
spec 80 250 3666
spec 27599 168 27600
spec 27594 408 27601
refl 27574
law 27603
subst 27591 27573 27579 27602 27604
subst 27578 27580 27561 27590 27605
s 9031
= 23225 27607
s 1990
= 1 27575
addS 250 17
law 27611
refl 27572
law 27613
subst 27610 27572 27609 27612 27614
= 307 193
+ 304 112
= 1 27617
refl 1990
law 27619
subst 27618 1990 127 3666 27620
refl 304
law 27622
subst 27616 127 1990 27621 27623
subst 25231 27609 27572 27615 27624
refl 23196
law 27626
subst 27608 304 27572 27625 27627
subst 27571 27574 27561 27606 27628
subst 27570 23196 27561 27629 27627
refl 27563
law 27631
subst 27569 27561 23196 27630 27632
+ 27543 27554
s 27634
+ 27545 27557
s 27636
= 27637 193
= 1 27565
* 27564 1
* 24070 1
* 23109 1
+ 27641 27642
= 27640 27643
+ 27515 5
* 27645 1
* 27515 1
+ 27647 59
= 27646 27648
all 27649
spec 80 14199 3666
spec 27650 950 27651
spec 27644 27534 27652
refl 27562
law 27654
subst 27639 27562 27634 27653 27655
refl 27635
law 27657
subst 27638 27634 27562 27656 27658
addS 27543 27554
law 27660
subst 27560 27635 27563 27659 27661
subst 27560 27563 27539 27633 27662
+ 27545 193
= 27552 27664
= 1 27557
= 27557 1
* 168 3040
* 408 27533
* 27668 27669
* 414 27525
* 1 27671
= 27672 27550
* 250 10299
= 1 27674
= 27674 1
* 250 628
* 304 22852
= 27678 315
refl 27677
law 27680
subst 27679 628 408 3666 27681
+ 27225 3010
+ 6683 27683
+ 5 27684
= 1 27678
= 27678 1
+ 5 6683
* 7350 27688
* 4772 25650
= 27690 1
+ 27688 27683
+ 25650 1
+ 17 9015
= 27693 27694
spec 24996 6683 24997
spec 27695 27683 27696
* 51 27688
* 112 27688
+ 27698 27699
* 51 25650
* 127 25650
+ 27701 27702
= 27703 1
+ 27688 27699
+ 25650 27702
= 27706 27693
= 27702 1
+ 3010 27225
+ 1 13940
= 26914 27710
spec 15 3010 3666
spec 27711 27225 27712
* 112 6683
+ 148 27714
* 127 9013
+ 146 27716
= 27717 1
+ 3010 27714
+ 13940 27716
= 27720 26914
= 27716 1
* 5 810
* 17 15594
= 27724 70
refl 27723
law 27726
subst 27725 810 9013 25987 27727
* 3010 17
* 13940 1
* 17 9067
= 27730 27731
spec 9025 112 9026
spec 27732 17 27733
* 148 17
* 146 112
= 27736 518
refl 27735
law 27738
subst 27737 148 3010 10649 27739
= 1 27736
* 146 1
* 127 70
= 27742 27743
spec 20058 5 20059
spec 27744 17 27745
subst 27741 27735 27714 27746 27739
subst 27722 27735 27729 27740 27747
subst 27722 27729 27723 27734 27748
subst 27722 27723 27225 27728 27749
refl 27719
law 27751
subst 27721 27714 27225 27750 27752
+ 1 27716
= 27717 27754
refl 27715
law 27756
subst 27755 148 3010 10649 27757
subst 27718 27719 27709 27753 27758
* 127 25
+ 146 9067
= 27760 27761
* 306 8
+ 5753 9615
= 27763 27764
all 27765
spec 74 112 3666
spec 27766 5 27767
spec 27762 6683 27768
subst 27708 27715 27709 27759 27769
subst 27708 27709 27683 27713 27770
refl 27705
law 27772
subst 27707 27699 27683 27771 27773
+ 1 27702
= 27703 27775
= 27701 1
+ 393 9120
+ 6682 9123
= 27779 1
+ 5 9120
+ 17 9123
= 27782 25
refl 27781
law 27784
subst 27783 9120 6683 9177 27785
+ 1 9123
= 27779 27787
refl 27778
law 27789
subst 27788 393 5 6687 27790
subst 27780 27781 27688 27786 27791
spec 26381 6683 26382
subst 27777 27778 27688 27792 27793
refl 27700
law 27795
subst 27776 27698 27688 27794 27796
subst 27704 27705 27692 27774 27797
spec 10661 27688 10662
subst 27691 27700 27692 27798 27799
subst 27691 27692 27685 27697 27800
* 7350 628
* 4772 22852
= 27803 10659
= 22852 1
* 8266 5
* 7350 17
= 27807 1
+ 393 69
+ 6682 810
= 27810 1
+ 5 69
+ 17 810
= 27813 25
refl 27812
law 27815
subst 27814 69 6683 9035 27816
= 27810 27250
refl 27809
law 27819
subst 27818 393 5 6687 27820
subst 27811 27812 27688 27817 27821
= 26455 26458
spec 6694 17 6695
spec 27823 5 27824
subst 27808 27809 27688 27822 27825
= 22852 6660
refl 628
law 27828
subst 27827 168 8266 8306 27829
subst 27805 27806 27688 27826 27830
refl 27802
law 27832
subst 27804 628 27688 27831 27833
* 1 22852
= 27678 27835
subst 27836 250 7350 7370 27681
subst 27687 27802 27689 27834 27837
subst 27687 27689 27685 27801 27838
subst 27686 27677 27685 27839 27681
* 8266 10635
+ 17 13940
* 7350 27842
= 27843 1
+ 6683 27225
+ 10635 27845
+ 9013 27319
+ 27842 27847
= 27848 1
+ 3010 27845
+ 5 27850
+ 13940 27847
+ 17 27852
= 27853 25
= 27852 1
+ 6683 27709
+ 13940 27319
+ 9013 27857
= 27858 9015
refl 27856
law 27860
subst 27859 27709 27683 27713 27861
+ 13940 9015
+ 9013 26914
= 27863 27864
+ 2907 8
+ 2907 1
+ 5 27867
= 27866 27868
all 27869
spec 34 3010 3666
spec 27870 6683 27871
spec 27865 27225 27872
subst 27855 27856 27684 27862 27873
refl 27851
law 27875
subst 27854 27850 27684 27874 27876
+ 27842 1
+ 17 26914
= 27878 27879
spec 24996 3010 24997
spec 27880 27845 27881
subst 27849 27851 27685 27877 27882
* 51 10635
* 17 10635
+ 27884 27885
* 51 27842
* 112 27842
+ 27887 27888
= 27889 1
+ 10635 27885
+ 27842 27888
= 27892 27878
= 27888 1
+ 69 27355
* 112 13940
+ 810 27896
= 27897 1
+ 6683 27355
+ 9013 27896
= 27900 9015
= 27896 1
* 6683 112
spec 9021 112 9027
* 810 127
= 27905 10646
refl 27365
law 27907
subst 27906 69 6683 9035 27908
= 1 27905
spec 9042 112 9049
subst 27910 27365 27355 27911 27908
subst 27902 27365 27903 27909 27912
subst 27902 27903 27225 27904 27913
refl 27899
law 27915
subst 27901 27355 27225 27914 27916
+ 1 27896
= 27897 27918
refl 27895
law 27920
subst 27919 69 6683 9035 27921
subst 27898 27899 27845 27917 27922
spec 9065 3010 9072
subst 27894 27895 27845 27923 27924
refl 27891
law 27926
subst 27893 27885 27845 27925 27927
+ 1 27888
= 27889 27929
= 27887 1
+ 393 27031
* 51 13940
+ 6682 27933
= 27934 1
+ 5 27031
+ 17 27933
= 27937 25
spec 56 3010 3666
refl 27936
law 27940
subst 27938 27031 3010 27939 27941
+ 1 27933
= 27934 27943
refl 27932
law 27945
subst 27944 393 5 6687 27946
subst 27935 27936 10635 27942 27947
spec 26381 3010 26382
subst 27931 27932 10635 27948 27949
refl 27886
law 27951
subst 27930 27884 10635 27950 27952
subst 27890 27891 27846 27928 27953
spec 27823 10635 27824
subst 27844 27886 27846 27954 27955
subst 27844 27846 27685 27883 27956
* 8266 3040
* 7350 10299
= 27959 26455
refl 27958
law 27961
subst 27960 3040 10635 10669 27962
* 1 10299
= 27674 27964
refl 27668
law 27966
subst 27965 168 8266 8306 27967
subst 27676 27958 27841 27963 27968
subst 27676 27841 27685 27957 27969
subst 27676 27685 27677 27840 27970
subst 27676 27677 14198 27682 27971
subst 27675 27668 14198 27972 27967
* 24069 1
= 27974 27550
= 1 27671
= 27671 1
* 408 250
* 27978 14198
* 414 304
* 27980 24069
* 1 24069
= 27981 27982
spec 9135 250 9136
refl 27979
law 27985
subst 27983 27978 14198 27984 27986
= 1 27981
* 27980 1
* 414 315
= 27989 27990
spec 9164 250 9165
spec 27991 14198 27992
subst 27988 27979 27669 27993 27986
subst 27977 27979 27499 27987 27994
refl 27669
law 27996
subst 27976 27669 27499 27995 27997
refl 27500
law 27999
subst 27975 27499 27669 27998 28000
subst 27673 14198 27668 27973 28001
* 10299 1
* 23109 28003
* 27674 9134
= 28004 28005
* 23155 59
* 312 10954
= 28007 28008
all 28009
* 8708 59
* 491 70
= 28011 28012
all 28013
all 28014
spec 816 168 3666
spec 28015 408 28016
spec 28010 3040 28017
spec 28006 27533 28018
subst 27667 27670 27500 28002 28019
refl 27554
law 28021
subst 27666 27554 27500 28020 28022
refl 27548
law 28024
subst 27665 27500 27554 28023 28025
subst 27553 27556 27539 27663 28026
+ 27545 1
= 27546 28028
refl 27544
law 28030
subst 28029 27498 27501 3666 28031
subst 27547 27548 27539 28027 28032
+ 27526 1
* 24070 28034
+ 27545 27641
= 28035 28036
* 27515 8
+ 27516 27647
= 28038 28039
all 28040
spec 74 14199 3666
spec 28041 27534 28042
spec 28037 1 28043
subst 27542 27544 27539 28033 28044
mp 27540 27541 28045
intro 28046
mp 27532 27536 28047
intro 28048
mp 27524 3666 28049
intro 28050
gen 28051
mp 27504 27513 28052
intro 28053
dne 28054
mp 27497 3666 28055
intro 28056
gen 28057
mp 27423 27488 28058
intro 28059
dne 28060
mp 27420 3666 28061
intro 28062
gen 28063
mp 240 3666 28064
intro 28065
dne 28066
intro 28067
intro 28068
intro 28069
intro 28070
gen 28071
gen 28072
gen 28073
gen 28074
mp 854 27410 28075
intro 28076
* 15594 69
= 28078 1
* 112 83
* 112 69
* 127 28081
= 28082 1
* 112 20280
* 146 148
= 1 28085
spec 27744 70 27745
refl 812
law 28088
subst 28086 812 28084 28087 28089
= 28082 9067
= 28081 1
* 17 148
= 1 28093
= 28093 1
= 28093 70
refl 20280
law 28097
subst 28096 70 6660 9575 28098
subst 28095 27353 27221 27374 28099
subst 28094 20280 27221 28100 28098
* 17 64
= 27714 1
* 1 69
= 27723 59
refl 28104
law 28106
subst 28105 69 6683 9035 28107
* 6660 5
spec 9568 5 9570
* 70 5
= 27735 6660
refl 28111
law 28113
subst 28112 70 6660 9575 28114
= 1 27735
spec 9024 5 9580
subst 28116 28111 28102 28117 28114
subst 28103 28111 28109 28115 28118
subst 28103 28109 28104 28110 28119
subst 28103 28104 27221 28108 28120
= 28081 756
refl 83
law 28123
subst 28122 59 64 20317 28124
subst 28092 28102 27221 28121 28125
subst 28092 27221 20280 28101 28126
refl 28080
law 28128
subst 28091 83 20280 28127 28129
subst 28083 28084 812 28090 28130
spec 26295 59 26296
subst 28079 28080 812 28131 28132
gen 28133
gen 28134
gen 28135
gen 28136
mp 817 28077 28137
intro 28138
spec 236 1 3666
mp 235 28140 3666
* 17 26881
s 28142
= 688 28143
imp 28144 89
all 28145
imp 28146 89
s 59
* 6 28148
= 28149 803
spec 28145 28148 3666
s 64
* 193 28152
* 1 1
* 1 28154
s 28155
= 28153 28156
subst 3667 5 193 3666 3937
* 6 5
s 28159
* 14435 28160
= 28161 1
+ 28154 28155
+ 28154 28163
+ 28154 28164
+ 1 28165
+ 1 28166
+ 1 28167
+ 51 28168
+ 51 28169
* 193 193
* 193 28171
s 28172
* 6 6
* 6 28174
s 28175
= 1 28176
= 28176 1
+ 28169 51
+ 801 802
+ 801 28180
+ 801 28181
+ 5 28182
+ 5 28183
+ 5 28184
+ 51 28185
+ 28186 51
= 28187 1
+ 28168 51
+ 51 28189
+ 28185 51
+ 51 28191
= 28192 231
= 28191 1
+ 51 28167
+ 1 28195
spec 26411 28167 26413
+ 28167 51
+ 1 28198
+ 28184 51
+ 5 28200
= 28201 8
= 28200 1
+ 51 28166
+ 1 28204
spec 26411 28166 26413
+ 28166 51
+ 1 28207
+ 28183 51
+ 5 28209
= 28210 8
= 28209 1
+ 51 28165
+ 1 28213
spec 26411 28165 26413
+ 28165 51
+ 1 28216
+ 28182 51
+ 5 28218
= 28219 8
= 28218 1
+ 51 28164
+ 28154 28222
+ 801 231
+ 801 1
+ 51 28225
= 28224 28226
+ 26881 8
+ 26881 1
+ 5 28229
= 28228 28230
all 28231
spec 34 28154 3666
spec 28232 51 28233
spec 28227 28164 28234
+ 28164 51
+ 28154 28236
+ 28181 51
+ 801 28238
= 28239 28225
= 28238 1
+ 51 28163
+ 28154 28242
spec 28227 28163 28234
+ 28163 51
+ 28154 28245
+ 28180 51
+ 801 28247
= 28248 28225
= 28247 1
+ 51 28155
+ 28154 28251
spec 28227 28155 28234
+ 28155 51
+ 28154 28254
+ 802 51
+ 801 28256
= 28257 28225
+ 802 1
+ 1 802
= 28259 28260
spec 15 28155 3666
spec 28261 51 28262
refl 28255
law 28264
subst 28258 28254 28251 28263 28265
+ 28180 1
+ 801 28259
= 28267 28268
+ 26881 5
+ 28270 1
= 28271 28228
all 28272
spec 23 28154 3666
spec 28273 28155 28274
spec 28269 51 28275
subst 28250 28255 28252 28266 28276
subst 28250 28252 28242 28253 28277
refl 28246
law 28279
subst 28249 28245 28242 28278 28280
+ 28181 1
+ 801 28267
= 28282 28283
spec 28273 28163 28274
spec 28284 51 28285
subst 28241 28246 28243 28281 28286
subst 28241 28243 28222 28244 28287
refl 28237
law 28289
subst 28240 28236 28222 28288 28290
+ 28182 1
+ 801 28282
= 28292 28293
spec 28273 28164 28274
spec 28294 51 28295
subst 28221 28237 28223 28291 28296
subst 28221 28223 28213 28235 28297
refl 28217
law 28299
subst 28220 28216 28213 28298 28300
+ 28183 1
+ 5 28292
= 28302 28303
spec 22 28165 25037
spec 28304 51 28305
subst 28212 28217 28214 28301 28306
subst 28212 28214 28204 28215 28307
refl 28208
law 28309
subst 28211 28207 28204 28308 28310
+ 28184 1
+ 5 28302
= 28312 28313
spec 22 28166 25037
spec 28314 51 28315
subst 28203 28208 28205 28311 28316
subst 28203 28205 28195 28206 28317
refl 28199
law 28319
subst 28202 28198 28195 28318 28320
+ 28185 1
+ 5 28312
= 28322 28323
spec 22 28167 25037
spec 28324 51 28325
subst 28194 28199 28196 28321 28326
subst 28194 28196 28169 28197 28327
refl 28190
law 28329
subst 28193 28189 28169 28328 28330
+ 28186 1
+ 51 28322
= 28332 28333
spec 12124 28168 12125
spec 28334 51 28335
subst 28188 28190 28170 28331 28336
s 28169
= 1 28187
+ 28169 0
s 28340
+ 28186 0
s 28342
= 28343 193
add0 28169
law 28345
refl 28341
law 28347
subst 28344 28340 28169 28346 28348
addS 28169 0
law 28350
subst 28188 28341 28338 28349 28351
refl 28179
law 28353
subst 28339 28179 28338 28352 28354
= 28176 193
= 28175 1
+ 1 28154
+ 1 28358
+ 51 28359
* 231 28360
+ 5 801
+ 5 28362
+ 51 28363
* 6674 28364
= 28365 1
+ 1 28164
+ 28360 28367
+ 5 28181
+ 28364 28369
= 28370 1
+ 28359 28367
+ 51 28372
+ 28363 28369
+ 51 28374
= 28375 231
= 28374 1
+ 28358 28367
+ 1 28378
+ 28362 28369
+ 5 28380
= 28381 8
= 28380 1
+ 28154 28367
+ 1 28384
+ 801 28369
+ 5 28386
= 28387 8
+ 801 8
+ 5 28225
= 28389 28390
spec 28232 1 28233
spec 28391 28164 28392
refl 28385
law 28394
subst 28388 28384 28166 28393 28395
+ 28362 1
= 28397 28390
spec 22 28154 25037
spec 28398 28367 28399
subst 28383 28385 28167 28396 28400
refl 28379
law 28402
subst 28382 28378 28167 28401 28403
+ 28363 1
+ 5 28397
= 28405 28406
spec 22 28358 25037
spec 28407 28367 28408
subst 28377 28379 28168 28404 28409
refl 28373
law 28411
subst 28376 28372 28168 28410 28412
+ 28364 1
+ 51 28405
= 28414 28415
spec 12124 28359 12125
spec 28416 28367 28417
subst 28371 28373 28169 28413 28418
* 51 28360
* 1 28360
+ 28420 28421
* 51 28364
* 5 28364
+ 28423 28424
= 28425 1
+ 28360 28421
+ 28364 28424
= 28428 28414
= 28424 1
* 1 28359
+ 52 28431
* 5 28363
+ 9082 28433
= 28434 1
+ 1 28431
+ 5 28433
= 28437 8
= 28433 1
* 1 28358
+ 28154 28440
* 5 28362
+ 801 28442
= 28443 28225
* 5 8
+ 801 59
= 28445 28446
spec 73 1 9527
spec 28447 28154 28448
refl 28441
law 28450
subst 28444 28440 28163 28449 28451
spec 28447 28358 28448
subst 28439 28441 28164 28452 28453
refl 28436
law 28455
subst 28438 28431 28164 28454 28456
+ 1 28433
= 28434 28458
refl 28432
law 28460
subst 28459 52 1 9520 28461
subst 28435 28436 28367 28457 28462
spec 9526 28359 9528
subst 28430 28432 28367 28463 28464
refl 28427
law 28466
subst 28429 28421 28367 28465 28467
+ 1 28424
= 28425 28469
= 28423 1
* 51 28359
+ 14792 28472
* 51 28363
+ 14792 28474
= 28475 1
+ 51 28472
+ 51 28474
= 28478 231
= 28474 1
* 51 28358
+ 55 28481
* 51 28362
+ 393 28483
= 28484 1
+ 1 28481
+ 5 28483
= 28487 8
= 28483 1
* 51 28154
+ 55 28490
* 51 801
+ 393 28492
= 28493 1
+ 1 28490
+ 5 28492
= 28496 8
spec 56 28154 3666
refl 28495
law 28499
subst 28497 28490 28154 28498 28500
+ 1 28492
= 28493 28502
refl 28491
law 28504
subst 28503 55 1 20716 28505
subst 28494 28495 28358 28501 28506
spec 20217 1 20218
spec 20216 28154 28508
subst 28489 28491 28358 28507 28509
refl 28486
law 28511
subst 28488 28481 28358 28510 28512
+ 1 28483
= 28484 28514
refl 28482
law 28516
subst 28515 55 1 20716 28517
subst 28485 28486 28359 28513 28518
spec 20216 28358 28508
subst 28480 28482 28359 28519 28520
refl 28477
law 28522
subst 28479 28472 28359 28521 28523
+ 1 28474
= 28475 28525
refl 28473
law 28527
subst 28526 14792 51 14874 28528
subst 28476 28477 28360 28524 28529
spec 27049 28359 27050
subst 28471 28473 28360 28530 28531
refl 28422
law 28533
subst 28470 28420 28360 28532 28534
subst 28426 28427 28368 28468 28535
spec 6693 28360 6696
subst 28366 28422 28368 28536 28537
subst 28366 28368 28169 28419 28538
* 231 28171
* 6674 28174
= 28541 6691
= 28174 1
* 231 231
* 6674 6674
= 28545 1
+ 231 28358
spec 12123 28358 27475
* 1 231
+ 27047 28549
* 51 6674
* 5 6674
+ 28551 28552
= 28553 1
+ 231 28549
+ 6674 28552
= 28556 12121
= 28552 1
+ 52 28154
+ 9082 801
+ 1 801
= 28560 28561
refl 28559
law 28563
subst 28562 52 1 9520 28564
spec 9526 1 9528
subst 28558 28559 28358 28565 28566
refl 28555
law 28568
subst 28557 28549 28358 28567 28569
+ 1 28552
= 28553 28571
= 28551 1
+ 14792 393
= 28574 1
+ 51 55
+ 51 393
= 28577 231
refl 28576
law 28579
subst 28578 55 1 20716 28580
+ 1 393
= 28574 28582
refl 27048
law 28584
subst 28583 14792 51 14874 28585
subst 28575 28576 231 28581 28586
spec 27049 1 27050
subst 28573 27048 231 28587 28588
refl 28550
law 28590
subst 28572 27047 231 28589 28591
subst 28554 28555 28547 28570 28592
spec 6693 231 6696
subst 28546 28550 28547 28593 28594
subst 28546 28547 28360 28548 28595
* 231 193
* 6674 6
= 28598 6691
refl 28597
law 28600
subst 28599 193 231 6728 28601
* 1 6
= 28174 28603
refl 28171
law 28605
subst 28604 193 231 6728 28606
subst 28543 28597 28544 28602 28607
subst 28543 28544 28360 28596 28608
refl 28540
law 28610
subst 28542 28171 28360 28609 28611
* 1 28174
= 28175 28613
refl 28172
law 28615
subst 28614 193 231 6728 28616
subst 28357 28540 28361 28612 28617
subst 28357 28361 28169 28539 28618
refl 28173
law 28620
subst 28356 28172 28169 28619 28621
subst 28178 28338 28179 28355 28622
subst 28178 28179 28170 28337 28623
subst 28177 28173 28170 28624 28621
+ 51 231
+ 51 28358
* 28626 28627
+ 51 6674
+ 51 28362
* 28629 28630
= 28631 1
+ 1 28367
+ 51 28633
+ 28627 28634
+ 5 28369
+ 51 28636
+ 28630 28637
= 28638 1
+ 28358 28634
+ 51 28640
+ 28362 28637
+ 51 28642
= 28643 231
= 28642 1
+ 28154 28634
+ 1 28646
+ 801 28637
+ 5 28648
= 28649 8
= 28648 1
+ 28154 28633
+ 51 28652
+ 801 28636
+ 51 28654
= 28655 231
= 28654 1
spec 28391 28367 28392
subst 28657 28385 28167 28396 28658
refl 28653
law 28660
subst 28656 28652 28167 28659 28661
spec 28227 28633 28234
subst 28651 28653 28195 28662 28663
refl 28647
law 28665
subst 28650 28646 28195 28664 28666
spec 28398 28634 28399
subst 28645 28647 28196 28667 28668
subst 28645 28196 28169 28197 28669
refl 28641
law 28671
subst 28644 28640 28169 28670 28672
+ 28630 1
+ 51 28397
= 28674 28675
spec 12124 28358 12125
spec 28676 28634 28677
subst 28639 28641 28170 28673 28678
* 51 28627
* 231 28627
+ 28680 28681
* 51 28630
* 6674 28630
+ 28683 28684
= 28685 1
+ 28627 28681
+ 28630 28684
= 28688 28674
= 28684 1
+ 1 28163
+ 28627 28691
+ 5 28180
+ 28630 28693
= 28694 1
+ 28358 28691
+ 51 28696
+ 28362 28693
+ 51 28698
= 28699 231
= 28698 1
+ 28154 28691
+ 1 28702
+ 801 28693
+ 5 28704
= 28705 8
spec 28391 28163 28392
refl 28703
law 28708
subst 28706 28702 28367 28707 28709
spec 28398 28691 28399
subst 28701 28703 28633 28710 28711
refl 28697
law 28713
subst 28700 28696 28633 28712 28714
spec 28676 28691 28677
subst 28695 28697 28634 28715 28716
* 1 28627
+ 28680 28718
* 5 28630
+ 28683 28720
= 28721 1
+ 28627 28718
+ 28630 28720
= 28724 28674
= 28720 1
+ 52 28440
+ 9082 28442
= 28728 1
+ 1 28440
+ 5 28442
= 28731 8
refl 28730
law 28733
subst 28732 28440 28163 28449 28734
+ 1 28442
= 28728 28736
refl 28727
law 28738
subst 28737 52 1 9520 28739
subst 28729 28730 28691 28735 28740
spec 9526 28358 9528
subst 28726 28727 28691 28741 28742
refl 28723
law 28744
subst 28725 28718 28691 28743 28745
+ 1 28720
= 28721 28747
= 28683 1
+ 14792 28481
+ 14792 28483
= 28751 1
+ 51 28481
+ 51 28483
= 28754 231
refl 28753
law 28756
subst 28755 28481 28358 28510 28757
= 28751 28514
refl 28750
law 28760
subst 28759 14792 51 14874 28761
subst 28752 28753 28627 28758 28762
spec 27049 28358 27050
subst 28749 28750 28627 28763 28764
refl 28719
law 28766
subst 28748 28680 28627 28765 28767
subst 28722 28723 28692 28746 28768
spec 6693 28627 6696
subst 28690 28719 28692 28769 28770
subst 28690 28692 28634 28717 28771
refl 28687
law 28773
subst 28689 28681 28634 28772 28774
+ 1 28684
= 28685 28776
refl 28682
law 28778
subst 28777 28680 28627 28765 28779
subst 28686 28687 28635 28775 28780
* 28629 1
+ 55 6691
= 28782 28783
spec 6694 231 6695
spec 28784 28627 28785
subst 28632 28682 28635 28781 28786
subst 28632 28635 28170 28679 28787
* 193 1
s 28789
* 28626 28790
* 28629 28160
= 28792 28782
= 28160 1
+ 28358 51
+ 28362 51
= 28796 1
+ 51 28154
+ 1 28798
spec 26411 28154 26413
+ 28154 51
+ 1 28801
+ 801 51
+ 5 28803
= 28804 8
= 28225 28561
spec 15 28154 3666
spec 28806 51 28807
refl 28802
law 28809
subst 28805 28801 28798 28808 28810
spec 28398 51 28399
subst 28797 28802 28799 28811 28812
subst 28797 28799 28627 28800 28813
s 28358
= 1 28796
+ 28358 0
s 28817
+ 28362 0
s 28819
= 28820 193
add0 28358
law 28822
refl 28818
law 28824
subst 28821 28817 28358 28823 28825
addS 28358 0
law 28827
subst 28797 28818 28815 28826 28828
refl 28795
law 28830
subst 28816 28795 28815 28829 28831
= 28160 193
= 28159 1
* 231 1
* 6674 5
= 28836 1
+ 55 28154
+ 393 801
= 28839 28561
refl 28838
law 28841
subst 28840 55 1 20716 28842
spec 6693 1 6696
subst 28837 28838 28358 28843 28844
= 28159 64
refl 28789
law 28847
subst 28846 193 231 6728 28848
subst 28834 28835 28358 28845 28849
refl 28790
law 28851
subst 28833 28789 28358 28850 28852
subst 28794 28815 28795 28832 28853
subst 28794 28795 28627 28814 28854
refl 28791
law 28856
subst 28793 28790 28627 28855 28857
* 1 28160
= 28161 28859
s 193
= 14435 1
+ 231 51
+ 6674 51
= 28864 1
+ 51 6656
+ 51 6661
= 28867 231
refl 28866
law 28869
subst 28868 6656 231 6702 28870
spec 12123 51 27475
subst 28865 28866 28626 28871 28872
s 231
= 1 28864
+ 231 0
s 28876
+ 6674 0
s 28878
= 28879 193
add0 231
law 28881
refl 28877
law 28883
subst 28880 28876 231 28882 28884
addS 231 0
law 28886
subst 28865 28877 28874 28885 28887
refl 28863
law 28889
subst 28875 28863 28874 28888 28890
= 14435 193
refl 28861
law 28893
subst 28892 193 231 6728 28894
subst 28862 28874 28863 28891 28895
subst 28862 28863 28626 28873 28896
* 28861 28790
refl 28898
law 28899
subst 28860 28861 28626 28897 28900
subst 28162 28791 28628 28858 28901
subst 28162 28628 28170 28788 28902
subst 28162 28170 28173 28625 28903
subst 28157 193 5 28158 28904
mp 28150 28151 28905
intro 28906
mp 28147 3666 28907
intro 28908
gen 28909
mp 196 28141 28910
intro 28911
dne 28912
intro 28913
gen 28914
mp 809 28139 28915
intro 28916
imp 17130 786
imp 235 28918
all 28919
imp 28920 790
imp 28921 89
imp 28922 89
imp 235 28923
imp 28924 89
imp 28925 89
all 28926
imp 28927 89
imp 798 28928
all 28929
imp 16391 786
imp 235 28931
all 28932
imp 28933 200
imp 28934 89
imp 28935 89
imp 235 28936
imp 28937 89
imp 28938 89
all 28939
imp 28940 89
ind 798
= 59 168
imp 28943 89
all 28944
imp 28945 89
imp 16391 28946
imp 235 28947
all 28948
imp 102 89
imp 28949 28950
imp 28951 89
imp 28952 89
imp 248 28953
imp 28954 89
spec 28939 193 3666
mp 248 3666 27425
= 231 0
imp 28958 89
all 28959
imp 28960 89
spec 181 0 3666
spec 3684 1 3685
spec 3683 0 28963
mp 235 28964 3666
mp 16391 28965 3666
mp 28961 28962 28966
intro 28967
dne 28968
intro 28969
intro 28970
gen 28971
mp 28949 3666 28972
mp 102 28973 24434
intro 28974
mp 28952 28957 28975
intro 28976
mp 28955 28956 28977
intro 28978
mp 28941 28942 28979
= 8 304
imp 28981 89
all 28982
imp 28983 89
imp 28984 786
imp 235 28985
all 28986
imp 997 89
imp 28987 28988
imp 28989 89
imp 28990 89
imp 235 28991
imp 28992 89
imp 28993 89
all 28994
imp 28995 89
* 5 168
= 231 28997
imp 28998 89
all 28999
imp 29000 89
* 17 250
= 59 29002
imp 29003 89
all 29004
imp 29005 89
imp 17130 29006
imp 235 29007
all 29008
= 113 28997
imp 29010 89
all 29011
imp 29012 89
imp 29013 89
imp 29009 29014
imp 29015 89
imp 29016 89
imp 29001 29017
imp 29018 89
spec 28994 28603 3666
= 231 168
imp 29021 89
all 29022
imp 29023 89
spec 754 1 3666
spec 753 6 29025
mp 235 29026 3666
spec 248 5 3666
mp 29024 29027 29028
mp 29001 3666 29029
= 1 168
imp 29031 89
= 70 112
imp 29033 89
all 29034
imp 29035 89
= 70 148
imp 29037 89
all 29038
imp 29039 89
imp 29036 29040
spec 767 1 3666
spec 766 5 29042
spec 29041 168 29043
imp 825 869
imp 235 29045
spec 29046 1 3666
mp 235 29047 3666
spec 769 17 26763
spec 209 168 26761
mp 17130 29050 3666
mp 29032 29051 3666
mp 254 29049 29052
mp 782 29048 29053
mp 786 29044 29054
mp 29006 3666 29055
intro 29056
= 64 28997
spec 29004 5 3666
= 6660 29002
subst 5561 1 168 3666 5598
= 255 10375
spec 66 168 3666
spec 29062 5 29063
subst 29060 168 1 29061 29064
mp 29058 29059 29065
intro 29066
mp 29006 3666 29067
intro 29068
mp 29032 29057 29069
intro 29070
dne 29071
intro 29072
intro 29073
gen 29074
mp 29009 3666 29075
= 8 28997
imp 29077 89
all 29078
imp 29079 89
spec 23624 1 23625
spec 24593 28603 29081
mp 121 29082 3666
spec 777 1 3666
spec 776 6 29084
mp 29024 29085 29028
mp 29080 29083 29086
mp 29013 29076 29087
intro 29088
mp 29016 29030 29089
intro 29090
mp 29019 29020 29091
intro 29092
intro 29093
mp 121 3666 3666
intro 29095
intro 29096
mp 791 3666 29097
intro 29098
dne 29099
mp 121 29094 29100
intro 29101
mp 789 3666 3666
intro 29103
intro 29104
mp 791 3666 29105
intro 29106
dne 29107
mp 789 29102 29108
intro 29109
mp 792 3666 3666
intro 29111
intro 29112
mp 794 3666 29113
intro 29114
dne 29115
mp 792 29110 29116
intro 29117
mp 794 3666 23792
intro 29119
dne 29120
mp 235 29118 29121
intro 29122
mp 795 29123 3666
mp 28996 3666 29124
intro 29125
gen 29126
mp 797 3666 29127
intro 29128
dne 29129
intro 29130
gen 29131
mp 28930 28980 29132
gen 29133
mp 800 28917 29134
intro 29135
+ 9084 1
= 29137 69
imp 29138 89
all 29139
imp 29140 89
= 25 9084
imp 29142 89
all 29143
imp 29144 89
= 113 25832
imp 29146 89
all 29147
imp 29148 89
+ 25832 1
= 29150 5
imp 29151 89
all 29152
imp 29153 89
imp 29154 121
imp 29149 29155
spec 24594 9082 24595
spec 29156 59 29157
= 5 9082
spec 5558 9082 5559
= 1 9084
refl 9082
law 29162
subst 29161 9082 5 9088 29163
mp 29159 29160 29164
mp 29145 29158 29165
= 29150 148
imp 29167 89
all 29168
imp 29169 89
imp 235 29170
imp 17612 29171
= 147 9043
imp 29173 89
all 29174
imp 29175 89
imp 108 29176
imp 17668 29177
all 29178
+ 9656 1
= 29180 148
imp 29181 89
all 29182
imp 29183 89
imp 108 29184
imp 2757 29185
all 29186
all 29187
spec 157 5 3666
spec 29188 5 29189
spec 29179 51 29190
spec 29172 1 29191
mp 17952 29192 23821
mp 235 29193 3666
mp 29141 29166 29194
intro 29195
gen 29196
gen 29197
mp 778 29136 29198
intro 29199
+ 3166 1
= 29201 6661
imp 29202 89
all 29203
imp 29204 89
= 19012 18
imp 29206 89
all 29207
imp 29208 89
imp 29209 14989
all 29210
spec 166 5 3666
spec 29211 1 29212
spec 164 51 29213
= 169 6661
imp 29215 89
all 29216
imp 29217 89
= 29201 168
imp 29219 89
all 29220
imp 29221 89
= 3058 250
imp 29223 89
all 29224
imp 29225 89
= 3058 5
imp 29227 89
all 29228
imp 29229 89
imp 14184 29230
imp 29226 29231
= 3616 17
imp 29233 89
all 29234
imp 29235 89
imp 108 10599
imp 29236 29237
all 29238
spec 125 6661 3666
spec 29239 6 29240
spec 29232 6656 29241
= 6661 6
imp 27457 29230
spec 110 6661 3666
spec 29244 6 29245
refl 6
law 29247
subst 29031 6 6674 27468 29248
subst 27457 6674 6 29249 27455
mp 29243 29246 29250
mp 29222 29242 29251
= 7 6661
imp 29253 89
all 29254
imp 29255 89
= 438 168
imp 29257 89
all 29258
imp 29259 89
imp 186 14184
imp 29260 29261
spec 14944 193 14945
spec 29262 6656 29263
mp 173 29264 3666
= 193 6656
imp 6709 186
spec 110 193 3666
spec 29267 6656 29268
mp 29266 29269 7266
mp 29256 29265 29270
mp 29218 29252 29271
mp 29205 29214 29272
intro 29273
gen 29274
gen 29275
mp 771 29200 29276
intro 29277
= 9067 810
imp 29279 89
all 29280
imp 29281 89
* 112 64
= 29283 69
spec 29280 64 3666
* 127 6683
= 29286 1
* 756 5
* 9043 17
= 29289 6660
refl 29288
law 29291
subst 29290 756 17 3666 29292
= 1 29289
spec 20058 1 20059
spec 9046 5 29295
subst 29294 29288 29283 29296 29292
subst 29287 29288 69 29293 29297
mp 29284 29285 29298
intro 29299
mp 29282 3666 29300
intro 29301
gen 29302
mp 759 3666 29303
intro 29304
dne 29305
intro 29306
gen 29307
gen 29308
gen 29309
mp 768 29278 29310
intro 29311
+ 14792 1
= 29313 69
imp 29314 89
all 29315
imp 29316 89
= 231 14792
imp 29318 89
all 29319
imp 29320 89
= 29313 5
imp 29322 89
all 29323
imp 29324 89
imp 29325 235
imp 29321 29326
spec 3684 14792 3685
spec 29327 59 29328
= 51 14792
= 51 1
imp 29331 235
spec 110 51 3666
spec 29332 14792 29333
= 1 14792
refl 14792
law 29336
subst 29335 14792 51 14874 29337
mp 29330 29334 29338
mp 29321 29329 29339
= 29313 148
imp 29341 89
all 29342
imp 29343 89
imp 235 29344
imp 931 29345
= 24637 9043
imp 29347 89
all 29348
imp 29349 89
imp 108 29350
imp 821 29351
all 29352
spec 24652 5 24653
spec 29353 51 29354
spec 29346 1 29355
mp 747 29356 3666
mp 235 29357 3666
mp 29317 29340 29358
intro 29359
intro 29360
gen 29361
gen 29362
mp 755 29312 29363
intro 29364
= 51 635
imp 29366 89
all 29367
imp 29368 89
imp 29369 89
imp 634 29370
imp 29371 89
imp 14762 29372
imp 566 29373
all 29374
all 29375
imp 29376 14782
imp 29377 89
imp 29378 89
imp 14755 29379
imp 29380 89
imp 29381 89
all 29382
imp 29383 89
spec 741 51 3666
= 630 14825
imp 29386 89
all 29387
imp 29388 89
+ 14830 628
= 51 29390
imp 29391 89
all 29392
imp 29393 89
imp 29394 89
imp 29389 29395
imp 29396 89
imp 14821 29397
imp 566 29398
all 29399
all 29400
imp 29401 14843
imp 29402 89
imp 29403 89
imp 14806 29404
imp 29405 89
spec 29382 51 3666
mp 29401 3666 14957
mp 14806 29408 14917
intro 29409
mp 29403 14918 29410
intro 29411
mp 29406 29407 29412
intro 29413
mp 29384 29385 29414
intro 29415
mp 743 29365 29416
intro 29417
imp 204 89
spec 243 1 3666
spec 242 5 29420
mp 29419 29421 3666
mp 186 3666 29422
intro 29423
dne 29424
intro 29425
gen 29426
gen 29427
mp 731 29418 29428
intro 29429
imp 22651 5479
imp 29431 89
imp 29432 89
imp 407 29433
imp 29434 89
imp 29435 89
all 29436
imp 29437 89
imp 29438 89
all 29439
imp 29440 89
imp 22662 104
imp 29441 29442
all 29443
all 29444
imp 726 29445
all 29446
imp 657 104
imp 1824 29448
all 29449
all 29450
ind 726
spec 658 5 3666
mp 1824 29453 3666
subst 5557 51 1 22643 29454
intro 29455
intro 29456
gen 29457
gen 29458
mp 29451 29452 29459
= 17 255
imp 29461 89
imp 1294 29462
imp 29463 89
imp 29464 89
all 29465
imp 22817 13277
imp 29467 89
imp 29468 89
imp 407 29469
imp 29470 89
imp 29471 89
all 29472
imp 29473 89
imp 29474 89
all 29475
imp 29476 89
= 5 315
imp 29478 89
imp 10801 29479
imp 29480 89
imp 29481 89
all 29482
imp 29483 89
imp 29477 29484
spec 697 17 3666
spec 29485 5 29486
mp 29441 29487 3666
= 17 315
imp 29489 89
imp 10801 29490
imp 29491 89
imp 29492 89
all 29493
imp 22817 13253
imp 29495 89
imp 29496 89
imp 407 29497
imp 29498 89
imp 29499 89
all 29500
imp 29501 89
imp 29502 89
all 29503
imp 29504 89
imp 3434 13314
imp 29506 89
imp 29507 89
imp 407 29508
imp 29509 89
imp 29510 89
all 29511
imp 29512 89
imp 29513 89
all 29514
imp 29515 89
= 5 18296
imp 29517 89
imp 10716 29518
imp 29519 89
imp 29520 89
all 29521
imp 29522 89
imp 29516 29523
spec 697 112 3666
spec 29524 5 29525
mp 29505 29526 3666
= 8708 1
mp 29489 3666 3666
intro 29529
intro 29530
mp 29491 3666 29531
intro 29532
dne 29533
subst 5077 17 315 29534 5395
= 8708 18296
imp 10716 5557
imp 1932 29537
imp 10235 104
imp 1520 29539
all 29540
spec 29541 5 3666
spec 29538 1 29542
= 112 312
imp 29544 89
imp 1956 29545
intro 15274
intro 29547
mp 29546 3666 29548
intro 29549
dne 29550
mp 1956 29543 29551
mp 10801 3666 3666
intro 29553
intro 29554
mp 29491 3666 29555
intro 29556
dne 29557
mp 10801 29552 29558
refl 312
law 29560
subst 29536 5 1 29559 29561
subst 29528 315 17 29535 29562
mp 29544 3666 3666
intro 29564
intro 29565
mp 29546 3666 29566
intro 29567
dne 29568
subst 5076 312 17 29563 29569
mp 5075 3666 29570
intro 29571
gen 29572
mp 29494 29527 29573
intro 29574
dne 29575
mp 37 3666 29576
intro 29577
gen 29578
mp 29466 29488 29579
intro 29580
dne 29581
intro 29582
intro 29583
gen 29584
gen 29585
intro 29586
gen 29587
mp 29447 29460 29588
mp 727 29430 29589
intro 29590
imp 29466 89
= 112 315
imp 29593 89
imp 10801 29594
imp 29595 89
imp 29596 89
all 29597
imp 29598 89
s 8708
= 7 29600
imp 29601 89
all 29602
imp 29603 89
* 1 29600
+ 29605 5
= 112 29606
imp 29607 89
all 29608
imp 29609 89
imp 29610 89
imp 29604 29611
imp 29612 89
imp 29613 89
all 29614
imp 14032 89
all 29616
imp 29617 89
all 29618
spec 302 5 3666
spec 29619 1 29620
spec 300 112 29621
= 127 18296
imp 29623 89
imp 10716 29624
imp 29625 89
imp 29626 89
all 29627
imp 29628 89
spec 29627 1 3666
= 127 400
imp 29631 89
all 29632
imp 29633 89
imp 29634 89
imp 398 29635
imp 29636 89
= 408 285
imp 29638 89
all 29639
imp 29640 89
imp 29641 89
imp 274 29642
imp 29643 89
= 408 635
imp 29645 89
all 29646
imp 29647 89
imp 29648 89
imp 634 29649
imp 29650 89
imp 29644 29651
imp 1264 29652
all 29653
all 29654
= 169 1269
imp 29656 89
all 29657
imp 29658 89
+ 1274 17
= 127 29660
imp 29661 89
all 29662
imp 29663 89
imp 29664 89
imp 29659 29665
imp 29666 89
imp 29667 89
imp 29655 29668
imp 29669 89
imp 29670 89
imp 29637 29671
imp 29672 89
imp 29673 89
all 29674
imp 29675 89
spec 10799 17 3666
= 392 14095
imp 29678 89
all 29679
imp 29680 89
+ 14100 51
= 112 29682
imp 29683 89
all 29684
imp 29685 89
imp 29686 89
imp 29681 29687
imp 29688 89
* 418 127
s 29690
= 630 29691
imp 29692 89
all 29693
imp 29694 89
* 1 29691
+ 29696 628
= 306 29697
imp 29698 89
all 29699
imp 29700 89
imp 29701 89
imp 29695 29702
imp 29703 89
imp 1107 29704
imp 470 29705
all 29706
all 29707
imp 29708 29614
imp 29709 89
imp 29710 89
imp 29689 29711
imp 29712 89
spec 29674 5 3666
mp 29689 3666 3666
* 3712 306
s 29716
= 22951 29717
imp 29718 89
all 29719
imp 29720 89
* 1 29717
+ 29722 3040
= 408 29723
imp 29724 89
all 29725
imp 29726 89
imp 29727 89
imp 29721 29728
imp 29729 89
imp 23194 29730
imp 7599 29731
* 418 408
s 29733
= 630 29734
imp 29735 89
all 29736
imp 29737 89
* 1 29734
+ 29739 628
= 414 29740
imp 29741 89
all 29742
imp 29743 89
imp 29744 89
imp 29738 29745
imp 29746 89
imp 964 29747
imp 3431 29748
all 29749
spec 29750 5 3666
spec 29732 1 29751
= 2522 1170
imp 29753 89
all 29754
imp 29755 89
imp 4026 14184
imp 4867 29757
spec 14944 408 14945
spec 29758 409 29759
mp 470 29760 3666
spec 102 408 3666
mp 29756 29761 29762
mp 2979 29752 29763
mp 1107 29764 3666
intro 29765
intro 29766
gen 29767
gen 29768
mp 29708 3666 29769
mp 29613 29770 3666
intro 29771
mp 29710 29715 29772
intro 29773
mp 29713 29714 29774
intro 29775
mp 29676 29677 29776
intro 29777
mp 10801 3666 29778
+ 492 1
* 2087 17
s 29781
= 29780 29782
imp 29783 89
all 29784
imp 29785 89
* 1 29782
+ 29787 491
= 112 29788
imp 29789 89
all 29790
imp 29791 89
imp 29792 89
imp 29786 29793
imp 29794 89
= 305 29782
imp 29796 89
all 29797
imp 29798 89
+ 29787 127
= 112 29800
imp 29801 89
all 29802
imp 29803 89
imp 29804 89
imp 29799 29805
imp 29806 89
* 10401 112
s 29808
= 1194 29809
imp 29810 89
all 29811
imp 29812 89
* 1 29809
+ 29814 306
= 127 29815
imp 29816 89
all 29817
imp 29818 89
imp 29819 89
imp 29813 29820
imp 29821 89
= 7 29809
imp 29823 89
all 29824
imp 29825 89
+ 29814 5
= 127 29827
imp 29828 89
all 29829
imp 29830 89
imp 29831 89
imp 29826 29832
imp 29833 89
imp 29834 5076
imp 29822 29835
* 3435 127
s 29837
= 169 29838
imp 29839 89
all 29840
imp 29841 89
* 1 29838
+ 29843 17
= 306 29844
imp 29845 89
all 29846
imp 29847 89
imp 29848 89
imp 29842 29849
imp 29850 89
= 7 29838
imp 29852 89
all 29853
imp 29854 89
+ 29843 5
= 306 29856
imp 29857 89
all 29858
imp 29859 89
imp 29860 89
imp 29855 29861
imp 29862 89
imp 29863 104
imp 29851 29864
all 29865
imp 23194 104
imp 23182 29867
all 29868
all 29869
= 414 364
imp 29871 89
all 29872
imp 29873 89
imp 29874 89
imp 362 29875
imp 29876 89
= 414 376
imp 29878 89
all 29879
imp 29880 89
imp 29881 89
imp 375 29882
imp 29883 89
imp 29884 104
imp 29877 29885
all 29886
all 29887
all 29888
spec 389 17 3666
spec 29889 5 29890
spec 29870 304 29891
spec 29866 112 29892
spec 29836 315 29893
mp 29807 29894 3666
= 1194 307
imp 29896 89
all 29897
imp 29898 89
= 3333 409
imp 29900 89
all 29901
imp 29902 89
s 8710
= 7 29904
imp 29905 89
all 29906
imp 29907 89
* 1 29904
+ 29909 5
= 127 29910
imp 29911 89
all 29912
imp 29913 89
imp 29914 89
imp 29908 29915
imp 29916 89
+ 1269 1
= 29918 29809
imp 29919 89
all 29920
imp 29921 89
+ 29814 1268
= 127 29923
imp 29924 89
all 29925
imp 29926 89
imp 29927 89
imp 29922 29928
imp 29929 89
imp 29917 29930
imp 29903 29931
imp 2979 29705
all 29933
spec 29934 127 3666
spec 29932 1 29935
spec 92 304 3666
mp 29899 29936 29937
mp 29613 29938 3666
mp 29795 29895 29939
mp 29593 29779 29940
intro 29941
mp 29596 29630 29942
intro 29943
mp 29629 3666 29944
intro 29945
gen 29946
mp 29615 29622 29947
intro 29948
dne 29949
intro 29950
mp 454 3666 3666
intro 29952
intro 29953
mp 663 3666 29954
intro 29955
dne 29956
mp 454 29951 29957
intro 29958
mp 662 3666 3666
intro 29960
intro 29961
mp 663 3666 29962
intro 29963
dne 29964
mp 662 29959 29965
intro 29966
mp 664 3666 3666
intro 29968
intro 29969
mp 666 3666 29970
intro 29971
dne 29972
mp 664 29967 29973
intro 29974
mp 666 3666 14724
intro 29976
dne 29977
mp 407 29975 29978
intro 29979
mp 667 29980 3666
mp 29599 3666 29981
intro 29982
gen 29983
mp 669 3666 29984
intro 29985
dne 29986
mp 29592 3666 29987
intro 29988
gen 29989
mp 672 3666 29990
intro 29991
dne 29992
intro 29993
gen 29994
gen 29995
mp 698 29591 29996
intro 29997
= 17 51
= 305 14095
imp 30000 89
all 30001
imp 30002 89
+ 14100 127
= 112 30004
imp 30005 89
all 30006
imp 30007 89
imp 30008 89
imp 30003 30009
imp 30010 89
imp 14108 6655
imp 30011 30012
= 169 14062
imp 30014 89
all 30015
imp 30016 89
+ 14067 17
= 127 30018
imp 30019 89
all 30020
imp 30021 89
imp 30022 89
imp 30017 30023
imp 30024 89
= 7 14062
imp 30026 89
all 30027
imp 30028 89
+ 14067 5
= 127 30030
imp 30031 89
all 30032
imp 30033 89
imp 30034 89
imp 30029 30035
imp 30036 89
imp 30037 104
imp 30025 30038
all 30039
= 408 364
imp 30041 89
all 30042
imp 30043 89
imp 30044 89
imp 362 30045
imp 30046 89
= 408 376
imp 30048 89
all 30049
imp 30050 89
imp 30051 89
imp 375 30052
imp 30053 89
imp 30054 104
imp 30047 30055
all 30056
all 30057
all 30058
spec 389 5 3666
spec 30059 1 30060
spec 387 0 30061
spec 30040 17 30062
spec 30013 51 30063
mp 597 30064 3666
mp 407 30065 3666
intro 30066
mp 597 3666 3666
intro 30068
intro 30069
mp 647 3666 30070
intro 30071
dne 30072
mp 597 30067 30073
intro 30074
mp 646 3666 3666
intro 30076
intro 30077
mp 647 3666 30078
intro 30079
dne 30080
mp 646 30075 30081
intro 30082
mp 648 3666 3666
intro 30084
intro 30085
mp 650 3666 30086
intro 30087
dne 30088
mp 648 30083 30089
intro 30090
mp 650 3666 14724
intro 30092
dne 30093
mp 407 30091 30094
intro 30095
mp 651 30096 3666
mp 29999 3666 30097
intro 30098
gen 30099
mp 653 3666 30100
intro 30101
dne 30102
mp 14999 3666 30103
intro 30104
gen 30105
mp 656 3666 30106
intro 30107
dne 30108
intro 30109
gen 30110
mp 659 29998 30111
intro 30112
imp 790 782
spec 206 5 3666
spec 30114 1 30115
mp 200 30116 3666
imp 8518 89
spec 8517 1 3666
intro 3666
mp 618 3666 30120
mp 117 3666 3666
intro 30122
dne 30123
intro 30124
mp 619 30121 30125
intro 30126
mp 622 30119 30127
intro 30128
mp 30118 3666 30129
intro 30130
gen 30131
mp 203 30117 30132
intro 30133
dne 30134
mp 625 3666 30135
intro 30136
= 6712 5
imp 204 30138
imp 108 1905
imp 30140 89
imp 30139 30141
imp 30142 89
spec 623 0 3666
= 6714 1
spec 214 1 3666
spec 213 5 30146
mp 204 30147 3666
mp 108 30148 3666
subst 30145 1 5 30149 6718
intro 30150
mp 30139 3666 30151
mp 30140 30152 21327
intro 30153
mp 30143 30144 30154
intro 30155
mp 625 3666 30156
intro 30157
mp 200 30137 30158
intro 30159
dne 30160
gen 30161
gen 30162
mp 627 30113 30163
intro 30164
mp 599 3666 30070
intro 30166
dne 30167
mp 597 30067 30168
intro 30169
mp 585 3666 3666
intro 30171
intro 30172
mp 599 3666 30173
intro 30174
dne 30175
mp 585 30170 30176
intro 30177
mp 600 3666 3666
intro 30179
intro 30180
mp 602 3666 30181
intro 30182
dne 30183
mp 600 30178 30184
intro 30185
mp 602 3666 14724
intro 30187
dne 30188
mp 407 30186 30189
intro 30190
mp 603 30191 3666
mp 29999 3666 30192
intro 30193
gen 30194
mp 605 3666 30195
intro 30196
dne 30197
mp 14999 3666 30198
intro 30199
gen 30200
mp 608 3666 30201
intro 30202
dne 30203
intro 30204
gen 30205
gen 30206
mp 613 30165 30207
intro 30208
imp 470 545
all 30210
all 30211
imp 30212 506
imp 30213 89
imp 30214 89
imp 407 30215
imp 30216 89
imp 30217 89
all 30218
imp 30219 89
imp 30220 89
all 30221
imp 30222 89
= 5 8333
imp 30224 89
imp 30223 30225
imp 30226 89
imp 30227 89
all 30228
imp 2979 545
all 30230
all 30231
imp 30232 2998
imp 30233 89
imp 30234 89
imp 407 30235
imp 30236 89
imp 30237 89
all 30238
imp 30239 89
imp 30240 89
all 30241
imp 30242 89
imp 1264 545
all 30244
all 30245
imp 30246 1283
imp 30247 89
imp 30248 89
imp 407 30249
imp 30250 89
imp 30251 89
all 30252
imp 30253 89
imp 30254 89
all 30255
imp 30256 89
imp 30257 30225
imp 30258 89
imp 30259 89
all 30260
imp 30261 89
imp 30243 30262
imp 30229 89
imp 559 30264
all 30265
spec 528 0 3666
spec 30266 5 30267
spec 30263 1 30268
mp 559 30269 3666
subst 5557 8333 0 8335 3666
intro 30271
mp 30224 3666 3666
intro 30273
intro 30274
mp 30226 3666 30275
intro 30276
dne 30277
mp 30224 30272 30278
intro 30279
mp 30223 3666 3666
intro 30281
intro 30282
mp 30226 3666 30283
intro 30284
dne 30285
mp 30223 30280 30286
intro 30287
mp 30227 30288 3666
mp 1454 3666 30289
intro 30290
gen 30291
mp 30229 30270 30292
intro 30293
dne 30294
intro 30295
gen 30296
gen 30297
mp 562 30209 30298
intro 30299
imp 13470 89
= 112 9512
imp 30302 89
imp 13481 30303
imp 30304 89
imp 30305 89
all 30306
imp 30307 89
= 127 5762
imp 30309 89
imp 13530 30310
imp 30311 89
imp 30312 89
all 30313
imp 30314 89
spec 30313 1 3666
= 408 4114
imp 30317 89
all 30318
imp 30319 89
imp 30320 89
imp 4113 30321
imp 30322 89
imp 29644 30323
imp 1264 30324
all 30325
all 30326
imp 30327 29668
imp 30328 89
imp 30329 89
imp 29637 30330
imp 30331 89
imp 30332 89
all 30333
imp 30334 89
spec 13479 17 3666
= 474 29691
imp 30337 89
all 30338
imp 30339 89
+ 29696 472
= 306 30341
imp 30342 89
all 30343
imp 30344 89
imp 30345 89
imp 30340 30346
imp 30347 89
imp 1107 30348
imp 470 30349
all 30350
all 30351
imp 30352 29614
imp 30353 89
imp 30354 89
imp 29689 30355
imp 30356 89
spec 30333 5 3666
= 4109 29717
imp 30359 89
all 30360
imp 30361 89
+ 29722 4107
= 408 30363
imp 30364 89
all 30365
imp 30366 89
imp 30367 89
imp 30362 30368
imp 30369 89
imp 23194 30370
imp 7599 30371
= 4246 29734
imp 30373 89
all 30374
imp 30375 89
+ 29739 4244
= 414 30377
imp 30378 89
all 30379
imp 30380 89
imp 30381 89
imp 30376 30382
imp 30383 89
imp 964 30384
imp 3431 30385
all 30386
spec 30387 5 3666
spec 30372 1 30388
mp 2979 30389 29763
mp 1107 30390 3666
intro 30391
intro 30392
gen 30393
gen 30394
mp 30352 3666 30395
mp 29613 30396 3666
intro 30397
mp 30354 29715 30398
intro 30399
mp 30357 30358 30400
intro 30401
mp 30335 30336 30402
intro 30403
mp 13481 3666 30404
= 569 29782
imp 30406 89
all 30407
imp 30408 89
+ 29787 567
= 112 30410
imp 30411 89
all 30412
imp 30413 89
imp 30414 89
imp 30409 30415
imp 30416 89
spec 29836 9512 29893
mp 29807 30418 3666
= 417 29809
imp 30420 89
all 30421
imp 30422 89
+ 29814 415
= 127 30424
imp 30425 89
all 30426
imp 30427 89
imp 30428 89
imp 30423 30429
imp 30430 89
imp 29917 30431
imp 29903 30432
imp 2979 30349
all 30434
spec 30435 127 3666
spec 30433 1 30436
mp 29899 30437 29937
mp 29613 30438 3666
mp 30417 30419 30439
mp 30302 30405 30440
intro 30441
mp 30305 30316 30442
intro 30443
mp 30315 3666 30444
intro 30445
gen 30446
mp 29615 29622 30447
intro 30448
dne 30449
intro 30450
mp 456 3666 29954
intro 30452
dne 30453
mp 454 30451 30454
intro 30455
mp 437 3666 3666
intro 30457
intro 30458
mp 456 3666 30459
intro 30460
dne 30461
mp 437 30456 30462
intro 30463
mp 457 3666 3666
intro 30465
intro 30466
mp 459 3666 30467
intro 30468
dne 30469
mp 457 30464 30470
intro 30471
mp 459 3666 14724
intro 30473
dne 30474
mp 407 30472 30475
intro 30476
mp 460 30477 3666
mp 30308 3666 30478
intro 30479
gen 30480
mp 462 3666 30481
intro 30482
dne 30483
mp 30301 3666 30484
intro 30485
gen 30486
mp 465 3666 30487
intro 30488
dne 30489
intro 30490
gen 30491
gen 30492
gen 30493
mp 529 30300 30494
intro 30495
+ 908 5
= 30497 306
imp 30498 89
all 30499
imp 30500 89
imp 30501 89
imp 375 30502
imp 30503 89
+ 908 17
= 30505 306
imp 30506 89
all 30507
imp 30508 89
imp 30509 89
imp 362 30510
imp 30511 89
+ 24678 112
= 30513 408
imp 30514 89
all 30515
imp 30516 89
imp 30517 89
imp 24521 30518
imp 30519 89
= 7 23896
imp 30521 89
all 30522
imp 30523 89
+ 24678 5
= 30525 408
imp 30526 89
all 30527
imp 30528 89
imp 30529 89
imp 30524 30530
imp 30531 89
imp 30532 5557
imp 30520 30533
+ 24690 17
= 30535 414
imp 30536 89
all 30537
imp 30538 89
imp 30539 89
imp 23935 30540
imp 30541 89
= 7 23931
imp 30543 89
all 30544
imp 30545 89
+ 24690 5
= 30547 414
imp 30548 89
all 30549
imp 30550 89
imp 30551 89
imp 30546 30552
imp 30553 89
imp 30554 104
imp 30542 30555
all 30556
= 331 471
imp 30558 89
all 30559
imp 30560 89
imp 30561 89
imp 330 30562
imp 30563 89
= 256 471
imp 30565 89
all 30566
imp 30567 89
imp 30568 89
imp 254 30569
imp 30570 89
imp 30571 104
imp 30564 30572
all 30573
all 30574
spec 350 127 3666
spec 30575 269 30576
spec 30557 5 30577
spec 30534 1 30578
+ 23901 5
= 408 30580
imp 30581 89
all 30582
imp 30583 89
imp 30584 89
imp 30524 30585
imp 30586 89
imp 30587 30532
+ 24712 5
= 30589 414
imp 30590 89
all 30591
imp 30592 89
imp 30593 89
imp 955 30594
imp 30595 89
imp 964 30596
all 30597
= 471 285
imp 30599 89
all 30600
imp 30601 89
imp 30602 89
imp 274 30603
imp 30604 89
= 276 471
imp 30606 89
all 30607
imp 30608 89
imp 30609 89
imp 274 30610
imp 30611 89
imp 30605 30612
all 30613
all 30614
spec 355 127 3666
spec 30615 112 30616
spec 30598 17 30617
spec 30588 5 30618
mp 371 30619 3666
mp 30512 30579 30620
spec 30588 1 30618
mp 383 30622 3666
mp 30504 30621 30623
intro 30624
intro 30625
gen 30626
gen 30627
gen 30628
gen 30629
gen 30630
mp 390 30496 30631
intro 30632
mp 274 3666 3666
intro 30634
intro 30635
mp 291 3666 30636
intro 30637
dne 30638
mp 274 3666 30639
spec 30507 1 3666
+ 24540 17
= 30642 1
= 30642 42
= 908 363
spec 66 270 3666
spec 30645 1 30646
refl 276
law 30648
subst 30644 275 284 30647 30649
subst 30643 285 127 24464 30650
mp 277 30641 30651
intro 30652
mp 30509 3666 30653
intro 30654
gen 30655
mp 288 24457 30656
intro 30657
dne 30658
mp 280 30640 30659
intro 30660
intro 30661
gen 30662
gen 30663
gen 30664
gen 30665
mp 356 30633 30666
intro 30667
imp 317 89
all 30669
+ 312 17
= 313 30671
= 4967 8286
imp 30673 22050
spec 22513 17 22514
spec 30674 312 30675
+ 8708 127
= 30677 1
+ 18296 112
+ 8708 112
= 30679 30680
imp 782 5557
imp 121 30682
spec 214 5 3666
spec 30683 1 30684
= 438 307
imp 30686 89
all 30687
imp 30688 89
+ 491 112
= 30690 408
+ 18296 127
= 30692 408
imp 30693 204
imp 30691 30694
imp 16826 30695
+ 1268 127
= 30697 414
+ 19315 306
= 30699 414
imp 30700 204
imp 30698 30701
imp 16926 30702
all 30703
= 3333 1370
imp 30705 89
all 30706
imp 30707 89
+ 1774 306
= 30709 471
+ 19060 17
= 30711 471
imp 30712 204
imp 30710 30713
imp 30708 30714
all 30715
all 30716
+ 1371 112
= 30718 1083
* 1370 1
+ 30720 17
= 30721 1083
imp 30722 204
imp 30719 30723
imp 17557 30724
all 30725
all 30726
all 30727
= 313 1184
= 316 1184
imp 30730 204
imp 30729 30731
imp 311 30732
all 30733
all 30734
all 30735
all 30736
spec 325 306 3666
spec 30737 127 30738
spec 30728 17 30739
spec 30717 112 30740
spec 30704 1 30741
spec 30696 5 30742
mp 30689 30743 3666
mp 317 30744 3666
mp 314 30745 3666
mp 108 30685 30746
= 30677 408
= 30679 408
imp 30749 782
imp 30748 30750
imp 10411 30751
+ 1268 306
= 30753 414
+ 19315 127
= 30755 414
imp 30756 204
imp 30754 30757
imp 17362 30758
all 30759
+ 1774 408
= 30761 471
imp 30762 30713
imp 17455 30763
all 30764
all 30765
spec 30728 112 30739
spec 30766 17 30767
spec 30760 5 30768
spec 30752 1 30769
mp 311 30770 3666
mp 314 30771 3666
mp 317 30772 3666
mp 204 30747 30773
subst 3667 5 1 30774 3937
subst 5561 1 5 30775 5598
refl 30671
law 30777
subst 30681 5 1 30776 30778
= 1 30690
refl 316
law 30781
subst 30780 316 306 3666 30782
subst 22407 316 30671 30779 30783
subst 30678 306 30671 30784 3666
mp 30672 30676 30785
mp 5075 3666 30786
intro 30787
gen 30788
mp 30670 3666 30789
intro 30790
dne 30791
mp 37 3666 30792
intro 30793
gen 30794
mp 334 3666 30795
intro 30796
dne 30797
intro 30798
mp 342 3666 3666
intro 30800
intro 30801
mp 344 3666 30802
intro 30803
dne 30804
mp 342 30799 30805
intro 30806
mp 254 3666 3666
intro 30808
intro 30809
mp 344 3666 30810
intro 30811
dne 30812
mp 254 30807 30813
intro 30814
mp 345 30815 3666
intro 30816
mp 335 3666 3666
intro 30818
intro 30819
mp 337 3666 30820
intro 30821
dne 30822
mp 335 30817 30823
intro 30824
mp 330 3666 3666
intro 30826
intro 30827
mp 337 3666 30828
intro 30829
dne 30830
mp 330 30825 30831
intro 30832
mp 338 30833 3666
intro 30834
intro 30835
gen 30836
gen 30837
gen 30838
gen 30839
mp 351 30668 30840
intro 30841
s 30677
+ 30843 1
= 30844 30677
imp 30845 89
all 30846
imp 30847 89
spec 181 313 3666
+ 30690 1
= 30850 30677
imp 30851 89
all 30852
imp 30853 89
= 30844 30690
imp 30855 89
all 30856
imp 30857 89
+ 8710 306
s 30859
+ 30860 1
+ 18870 127
= 30861 30862
imp 30863 89
all 30864
imp 30865 89
+ 30862 1
= 30867 5
imp 30868 89
all 30869
imp 30870 89
= 30861 5
imp 30872 89
all 30873
imp 30874 89
imp 30871 30875
imp 30866 30876
* 1170 127
+ 30878 408
s 30879
+ 30880 1
= 30881 17
imp 30882 89
all 30883
imp 30884 89
= 30881 5
imp 30886 89
all 30887
imp 30888 89
imp 108 30889
imp 30885 30890
all 30891
s 313
spec 125 30893 3666
spec 30892 316 30894
spec 30877 313 30895
+ 8708 307
+ 30897 1
= 30898 30690
imp 30899 89
all 30900
imp 30901 89
= 30844 30897
imp 30903 89
all 30904
imp 30905 89
+ 8710 409
= 30861 30907
imp 30908 89
all 30909
imp 30910 89
+ 30907 1
= 30912 5
imp 30913 89
all 30914
imp 30915 89
imp 30916 30875
imp 30911 30917
+ 312 304
spec 30892 30919 30894
spec 30918 316 30920
+ 8708 304
+ 30922 1
= 30923 30897
imp 30924 89
all 30925
imp 30926 89
= 30844 30922
imp 30928 89
all 30929
imp 30930 89
+ 8710 307
= 30861 30932
imp 30933 89
all 30934
imp 30935 89
+ 30932 1
= 30937 5
imp 30938 89
all 30939
imp 30940 89
imp 30941 30875
imp 30936 30942
+ 312 250
spec 30892 30944 30894
spec 30943 30919 30945
= 30893 30944
= 30843 1
imp 30948 30875
spec 110 30893 3666
spec 30949 30944 30950
= 1 30922
addS 312 112
law 30953
refl 30944
law 30955
subst 30952 30944 30893 30954 30956
mp 30947 30951 30957
mp 30931 30946 30958
+ 8708 1
= 30960 8708
imp 30961 89
all 30962
imp 30963 89
+ 8710 1
= 30965 8710
imp 30966 89
all 30967
imp 30968 89
+ 8710 5
= 30937 30970
imp 30971 89
all 30972
imp 30973 89
imp 8470 30974
imp 30969 30975
+ 30878 1
= 30977 30878
imp 30978 89
all 30979
imp 30980 89
+ 30878 17
+ 30982 1
+ 30878 5
= 30983 30984
imp 30985 89
all 30986
imp 30987 89
imp 108 30988
imp 30981 30989
all 30990
+ 9693 1
= 30992 112
imp 30993 89
all 30994
imp 30995 89
+ 9693 17
+ 30997 1
= 30998 135
imp 30999 89
all 31000
imp 31001 89
imp 108 31002
imp 30996 31003
all 31004
all 31005
spec 144 312 3666
spec 31006 312 31007
spec 30991 250 31008
spec 30976 304 31009
spec 92 312 3666
mp 30964 31010 31011
mp 311 31012 3666
mp 30927 30959 31013
mp 30906 30921 31014
+ 491 1
= 31016 30690
imp 31017 89
all 31018
imp 31019 89
= 30898 491
imp 31021 89
all 31022
imp 31023 89
= 30912 18870
imp 31025 89
all 31026
imp 31027 89
+ 18870 1
= 31029 5
imp 31030 89
all 31031
imp 31032 89
imp 31033 30916
imp 31028 31034
+ 30878 1170
+ 31036 1
= 31037 17
imp 31038 89
all 31039
imp 31040 89
= 31037 5
imp 31042 89
all 31043
imp 31044 89
imp 108 31045
imp 31041 31046
all 31047
spec 125 30919 3666
spec 31048 315 31049
spec 31035 316 31050
* 307 168
+ 31052 1
= 31053 491
imp 31054 89
all 31055
imp 31056 89
= 30898 31052
imp 31058 89
all 31059
imp 31060 89
* 409 250
= 30912 31062
imp 31063 89
all 31064
imp 31065 89
+ 31062 1
= 31067 5
imp 31068 89
all 31069
imp 31070 89
imp 31071 30916
imp 31066 31072
* 304 6
spec 31048 31074 31049
spec 31073 315 31075
= 30919 31074
= 30897 1
imp 31078 30916
spec 110 30919 3666
spec 31079 31074 31080
= 1 31052
mulS 304 5
law 31083
refl 31074
law 31085
subst 31082 31074 30919 31084 31086
mp 31077 31081 31087
mp 31061 31076 31088
= 31067 1268
imp 31090 89
all 31091
imp 31092 89
imp 14184 31093
imp 29903 31094
= 1171 1170
imp 31096 89
all 31097
imp 31098 89
+ 10849 1
= 31100 1774
imp 31101 89
all 31102
imp 31103 89
imp 108 31104
imp 31099 31105
all 31106
* 1370 17
+ 31108 1
= 31109 148
imp 31110 89
all 31111
imp 31112 89
imp 108 31113
imp 7604 31114
all 31115
all 31116
spec 157 304 3666
spec 31117 304 31118
spec 31107 6 31119
spec 31095 1 31120
mp 29899 31121 29937
mp 186 31122 3666
mp 31057 31089 31123
mp 31024 31051 31124
= 316 316
spec 31018 17 3666
mp 31126 31127 30782
intro 31128
mp 31020 31125 31129
mp 30902 31015 31130
mp 30858 30896 31131
= 316 313
= 30690 1
imp 31134 30871
spec 110 316 3666
spec 31135 313 31136
= 1 30677
refl 313
law 31139
subst 31138 313 306 3666 31140
subst 31134 306 313 31141 3666
mp 31133 31137 31142
mp 30854 31132 31143
mp 30848 30849 31144
intro 31145
mp 186 31146 29422
intro 31147
dne 31148
intro 31149
intro 31150
intro 31151
gen 31152
gen 31153
gen 31154
gen 31155
gen 31156
gen 31157
mp 326 30842 31158
intro 31159
imp 283 89
all 31161
= 30497 17
imp 31163 89
all 31164
imp 31165 89
imp 31166 89
imp 375 31167
imp 31168 89
imp 31169 89
all 31170
imp 31171 89
spec 267 6729 3666
spec 31172 17 31173
imp 383 89
all 31175
imp 31176 89
spec 31175 1 3666
imp 30504 383
* 834 1
+ 31180 5
= 31181 408
imp 31182 89
all 31183
imp 31184 89
imp 31185 89
imp 13905 31186
imp 31187 89
imp 31188 13914
all 31189
= 276 414
imp 31191 89
all 31192
imp 31193 89
imp 31194 89
imp 274 31195
imp 31196 89
= 414 285
imp 31198 89
all 31199
imp 31200 89
imp 31201 89
imp 274 31202
imp 31203 89
imp 31197 31204
all 31205
all 31206
spec 296 112 3666
spec 31207 17 31208
spec 31190 5 31209
spec 31179 1 31210
mp 283 31211 3666
mp 292 31178 31212
intro 31213
mp 31177 3666 31214
intro 31215
gen 31216
mp 31162 31174 31217
intro 31218
dne 31219
gen 31220
gen 31221
gen 31222
mp 303 31160 31223
intro 31224
mp 282 3666 30636
intro 31226
dne 31227
mp 274 3666 31228
mp 280 3666 3666
intro 31230
intro 31231
mp 282 3666 31232
intro 31233
dne 31234
spec 366 1 3666
= 1 30642
subst 31237 276 127 3666 30649
subst 3917 276 285 30650 31238
mp 286 31236 31239
intro 31240
mp 368 3666 31241
intro 31242
gen 31243
mp 279 31235 31244
intro 31245
dne 31246
mp 289 31229 31247
intro 31248
intro 31249
gen 31250
gen 31251
gen 31252
gen 31253
mp 297 31225 31254
intro 31255
= 256 168
imp 31257 89
all 31258
imp 31259 89
imp 31260 89
imp 254 31261
imp 31262 89
imp 31263 89
all 31264
imp 31265 89
imp 266 31266
all 31267
= 7 168
imp 31269 89
all 31270
imp 31271 89
+ 688 5
= 31273 0
imp 31274 89
all 31275
imp 31276 89
imp 31277 89
imp 31272 31278
imp 31279 89
imp 31280 89
all 31281
imp 31282 89
ind 266
+ 58 0
= 31285 0
imp 31286 89
all 31287
imp 31288 89
imp 31289 89
imp 248 31290
imp 31291 89
spec 31281 0 3666
* 193 0
+ 31294 0
= 31295 0
spec 31287 0 3666
* 6 0
+ 31298 0
= 31299 1
mul0 193
law 31301
add0 31294
law 31303
subst 31300 31294 0 31302 31304
mp 31296 31297 31305
intro 31306
mp 31289 28957 31307
intro 31308
mp 31292 31293 31309
intro 31310
mp 31283 31284 31311
+ 315 5
= 31313 250
imp 31314 89
all 31315
imp 31316 89
imp 31317 89
imp 8089 31318
imp 31319 89
imp 31320 89
all 31321
imp 31322 89
mp 260 3666 3666
intro 31324
intro 31325
mp 262 3666 31326
intro 31327
dne 31328
+ 18296 5
= 31330 304
imp 31331 89
all 31332
imp 31333 89
imp 31334 89
imp 26648 31335
imp 31336 89
imp 31337 89
all 31338
imp 31339 89
= 6 250
imp 31341 89
= 14134 304
imp 31343 89
all 31344
imp 31345 89
+ 315 168
= 31347 250
imp 31348 89
all 31349
imp 31350 89
imp 31351 89
imp 31346 31352
imp 31353 89
spec 31338 6 3666
imp 27454 89
imp 31356 17125
imp 14184 31357
spec 210 6 3666
spec 31358 250 31359
mp 23827 31360 3666
mp 31342 31361 3666
mp 31346 3666 31362
+ 255 6
= 31364 168
spec 31349 1 3666
+ 312 168
= 31367 1
s 256
s 30671
= 31370 193
refl 31369
law 31372
subst 31371 256 17 3666 31373
addS 255 5
law 31375
subst 31368 31369 168 31374 31376
mp 31365 31366 31377
intro 31378
mp 31351 31363 31379
intro 31380
mp 31354 31355 31381
intro 31382
mp 31340 3666 31383
intro 31384
+ 315 0
= 31386 250
imp 31387 89
all 31388
imp 31389 89
imp 31390 89
imp 22682 31391
imp 31392 89
spec 31338 0 3666
spec 248 112 3666
mp 22682 3666 31395
* 250 193
+ 31397 0
= 31398 168
spec 31388 193 3666
+ 31074 0
= 31401 1
+ 255 250
= 30919 1
+ 64 1
+ 64 168
= 31405 31406
subst 29031 6 250 3666 29248
subst 10626 250 6 31408 10628
+ 58 6
refl 31410
law 31411
subst 31407 6 250 31409 31412
subst 31404 31364 168 31377 31413
mulS 250 1
law 31415
add0 31397
law 31417
subst 31402 31397 31403 31416 31418
subst 31402 31403 168 31414 31419
mp 31399 31400 31420
intro 31421
mp 31390 31396 31422
intro 31423
mp 31393 31394 31424
intro 31425
mp 31340 3666 31426
intro 31427
mp 31342 31385 31428
intro 31429
dne 31430
mp 31340 3666 31431
intro 31432
gen 31433
mp 259 31329 31434
intro 31435
dne 31436
intro 31437
mp 262 3666 30810
intro 31439
dne 31440
mp 254 31438 31441
mp 31323 3666 31442
intro 31443
gen 31444
mp 265 3666 31445
intro 31446
dne 31447
intro 31448
gen 31449
mp 31268 31312 31450
gen 31451
mp 268 31256 31452
intro 31453
spec 3692 1 3693
mp 97 31455 3939
gen 31456
mp 249 31454 31457
intro 31458
imp 5561 89
spec 209 5 26761
mp 204 31461 30117
subst 5561 1 5 3666 5598
mp 104 5560 31463
mp 108 3666 31464
intro 31465
mp 31460 31462 31466
intro 31467
gen 31468
gen 31469
mp 244 31459 31470
intro 31471
spec 10738 1 10739
mp 235 31473 3666
mp 10736 31474 16456
intro 31475
mp 192 16468 31476
intro 31477
gen 31478
mp 237 31472 31479
intro 31480
imp 117 89
= 221 220
* 112 193
= 220 31484
imp 31485 17169
imp 1459 31486
= 31484 221
imp 31488 16116
imp 14989 31489
all 31490
spec 226 5 3666
spec 31491 17 31492
spec 31487 1 31493
imp 28988 825
spec 206 17 3666
spec 31495 5 31496
mp 31482 31497 3666
mp 617 31494 31498
* 112 6
= 1 31500
refl 220
law 31502
subst 31501 220 221 3666 31503
mp 31483 31499 31504
subst 3667 5 17 31505 3937
mp 37 3666 31506
intro 31507
= 31484 220
imp 31509 5075
imp 132 31510
* 127 193
= 31512 221
= 127 5
imp 31513 31514
imp 8527 31515
all 31516
spec 226 17 3666
spec 31517 5 31518
spec 31511 1 31519
mp 117 31520 3666
mp 222 31521 3666
mp 37 3666 31522
intro 31523
mp 31482 31508 31524
intro 31525
dne 31526
intro 31527
gen 31528
gen 31529
gen 31530
mp 230 31481 31531
intro 31532
= 28603 0
= 127 128
= 1 2805
refl 7357
law 31537
subst 31536 7357 112 7362 31538
subst 31535 0 1 16456 31539
subst 5076 113 17 3666 31540
intro 31541
= 31405 0
= 20307 0
imp 31544 191
spec 218 64 3666
spec 31545 1 31546
+ 6683 5
= 31548 1
= 1 28997
mulS 1 5
law 31551
refl 28603
law 31553
subst 31550 28603 31405 31552 31554
subst 31549 28603 0 3666 31555
mp 31543 31547 31556
mp 191 31542 31557
intro 31558
+ 31500 28603
+ 31500 0
= 31560 31561
+ 1 28997
= 31563 6712
= 28997 0
imp 31564 31565
+ 1 29002
= 31567 13
= 29002 5
imp 31568 31569
all 31570
spec 46 28603 3666
spec 31571 0 31572
spec 31566 31500 31573
* 127 168
+ 31575 28997
= 31576 1
* 113 6
* 9642 168
= 31579 1
* 17 6
* 112 168
= 31582 1
+ 31575 0
= 1 31584
add0 31500
law 31586
refl 31561
law 31588
subst 31585 31561 31500 31587 31589
= 1 31575
refl 31500
law 31592
subst 31591 31500 31581 3666 31593
subst 31583 31500 31561 31590 31594
= 31579 3041
refl 31578
law 31597
subst 31596 113 17 3666 31598
subst 31580 31581 31561 31595 31599
+ 3010 112
+ 64 31601
+ 1 31602
= 1 31579
* 8286 6674
+ 5 127
* 31606 8266
= 31607 1
+ 1 64
+ 31609 31601
+ 27688 1
+ 5 20307
= 31611 31612
spec 22 64 25037
spec 31613 31601 31614
* 1 6674
* 112 6674
+ 31616 31617
* 5 8266
* 127 8266
+ 31619 31620
= 31621 1
+ 31609 31617
+ 27688 31620
= 31624 31611
= 31620 1
+ 112 3010
spec 4968 3010 4969
+ 25832 148
* 127 51
+ 31630 146
= 31631 1
+ 112 148
+ 127 146
= 31634 128
refl 31633
law 31636
subst 31635 148 3010 10649 31637
= 31631 10653
spec 53 112 3666
refl 31629
law 31641
subst 31639 25832 112 31640 31642
subst 31632 31633 31627 31638 31643
* 127 231
+ 31630 9067
= 31645 31646
spec 27766 51 27767
spec 31647 5 31648
subst 31626 31629 31627 31644 31649
subst 31626 31627 31601 31628 31650
refl 31623
law 31652
subst 31625 31617 31601 31651 31653
+ 1 31620
= 31621 31655
= 31619 1
+ 52 64
+ 9082 6683
= 31659 6685
refl 31658
law 31661
subst 31660 52 1 9520 31662
spec 9526 5 9528
subst 31657 31658 31609 31663 31664
refl 31618
law 31666
subst 31656 31616 31609 31665 31667
subst 31622 31623 31610 31654 31668
* 31606 1
+ 59 9067
= 31670 31671
spec 79 112 25150
spec 31672 6674 31673
subst 31608 31618 31610 31669 31674
subst 31608 31610 31603 31615 31675
* 8286 6
* 31606 168
= 31678 31670
refl 31677
law 31680
subst 31679 6 6674 27468 31681
spec 4968 1 4969
subst 31596 113 8286 31683 31598
subst 31580 31677 31605 31682 31684
subst 31580 31605 31603 31676 31685
subst 31604 31578 31603 31686 31598
+ 31601 31609
+ 13940 127
+ 31689 27688
= 31690 1
+ 64 112
+ 1 31692
+ 3010 31693
+ 6683 127
+ 5 31695
+ 13940 31696
= 31697 1
+ 3010 31692
+ 1 31699
+ 13940 31695
+ 5 31701
= 31702 8
+ 13940 20307
+ 6683 26914
= 31704 31705
spec 27870 64 27871
spec 31706 112 31707
refl 31700
law 31709
subst 31703 31699 31602 31708 31710
spec 27870 1 27871
spec 26916 31692 31712
subst 31698 31700 31603 31711 31713
+ 112 31609
+ 3010 31715
+ 127 27688
+ 13940 31717
= 31718 26914
= 31717 1
+ 112 64
+ 1 31721
+ 127 6683
+ 5 31723
= 31724 8
spec 4968 64 4969
refl 31722
law 31727
subst 31725 31721 31692 31726 31728
spec 25457 64 25458
subst 31720 31722 31693 31729 31730
refl 31716
law 31732
subst 31719 31715 31693 31731 31733
+ 31689 1
+ 13940 128
= 31735 31736
+ 2907 5
+ 31738 1
= 31739 27866
all 31740
spec 23 3010 3666
spec 31741 112 31742
spec 31737 31609 31743
subst 31691 31716 31694 31734 31744
subst 31691 31694 31603 31714 31745
+ 31601 28603
+ 31689 28997
= 31748 31735
= 28997 1
= 28997 59
subst 31751 6 6674 27468 31554
subst 31750 31616 31609 31665 31752
refl 31747
law 31754
subst 31749 28603 31609 31753 31755
= 31576 31563
= 31575 1
= 31575 9067
subst 31759 6 6674 27468 31593
subst 31758 31617 31601 31651 31760
refl 31560
law 31762
subst 31757 31500 31601 31761 31763
subst 31577 31747 31688 31756 31764
subst 31577 31688 31603 31746 31765
subst 31577 31603 31578 31687 31766
subst 31577 31578 31561 31600 31767
mp 31562 31574 31768
mp 31534 31559 31769
mp 5075 3666 31770
intro 31771
gen 31772
mp 116 3666 31773
intro 31774
dne 31775
intro 31776
intro 31777
gen 31778
gen 31779
gen 31780
mp 227 31533 31781
intro 31782
+ 5 193
= 31784 0
= 193 0
imp 31785 31786
imp 217 31787
all 31788
= 6712 0
imp 31790 1905
ind 217
mp 31791 31792 21327
= 9 0
nz 8
law 31795
s 18
= 31797 1
+ 17 6
= 1 31799
addS 5 1
law 31801
refl 31784
law 31803
subst 31800 31784 9 31802 31804
subst 31798 31784 0 3666 31805
mp 31794 31796 31806
intro 31807
dne 31808
intro 31809
intro 31810
gen 31811
mp 31789 31793 31812
gen 31813
mp 219 31783 31814
intro 31815
spec 14416 1 14417
mp 108 31817 3666
mp 187 31818 3666
mp 186 21332 31819
mp 204 31820 3666
mp 14922 14923 31821
intro 31822
dne 31823
intro 31824
intro 31825
gen 31826
gen 31827
mp 215 31816 31828
intro 31829
spec 1451 1 3666
= 17231 1
= 1 133
refl 135
law 31834
subst 31833 135 17 3666 31835
subst 5077 17 135 31836 5395
= 17231 128
+ 51 8286
+ 112 193
+ 127 6
= 1 31841
= 31841 1
+ 112 231
+ 127 6674
= 31845 1
+ 51 113
+ 51 9642
= 31848 231
refl 31847
law 31850
subst 31849 113 8286 31683 31851
spec 8275 1 8281
subst 31846 31847 31839 31852 31853
= 31841 128
refl 31840
law 31856
subst 31855 193 231 6728 31857
subst 31843 31844 31839 31854 31858
subst 31842 31840 31839 31859 31857
+ 7350 1
+ 4772 5
= 31862 1
+ 4772 1
= 31864 8274
spec 12124 112 12125
spec 31865 1 31866
subst 31863 31847 31839 31852 31867
= 17231 13
refl 438
law 31870
subst 31869 250 7350 7370 31871
subst 31832 31861 31839 31868 31872
subst 31832 31839 31840 31860 31873
subst 31838 193 5 28158 31874
subst 31832 135 17 31837 31875
mp 1412 31831 31876
intro 31877
mp 1453 3666 31878
intro 31879
gen 31880
mp 196 16469 31881
intro 31882
dne 31883
mp 1415 3666 31884
intro 31885
= 112 113
subst 31887 0 1 16456 15152
subst 6655 25 5 3666 31888
mp 37 3666 31889
intro 31890
dne 31891
mp 1415 3666 31892
intro 31893
mp 192 31886 31894
intro 31895
dne 31896
mp 1415 3666 31897
intro 31898
gen 31899
mp 107 3666 31900
intro 31901
dne 31902
intro 31903
intro 31904
gen 31905
gen 31906
mp 211 31830 31907
intro 31908
imp 728 17074
all 31910
imp 206 31911
all 31912
imp 97 89
imp 31914 16391
all 31915
ind 206
mp 97 3666 3939
intro 31918
dne 31919
intro 31920
gen 31921
mp 31916 31917 31922
spec 175 1 3666
spec 174 17 31924
spec 31495 1 3666
= 305 6
imp 31927 89
all 31928
imp 31929 89
imp 997 31930
spec 175 17 3666
spec 31931 1 31932
mp 121 31933 3666
subst 14941 193 5 28158 31934
mp 1415 3666 31935
intro 31936
mp 790 31926 31937
mp 782 31925 31938
subst 28984 193 5 28158 31939
mp 16279 3666 31940
intro 31941
gen 31942
mp 196 16469 31943
intro 31944
dne 31945
mp 17074 3666 31946
intro 31947
spec 97 6 3666
subst 17130 0 1 16456 31949
mp 17074 3666 31950
intro 31951
mp 192 31948 31952
intro 31953
dne 31954
intro 31955
gen 31956
intro 31957
gen 31958
mp 31913 31923 31959
mp 207 31909 31960
intro 31961
imp 31786 89
= 6 193
imp 31964 89
all 31965
imp 31966 89
imp 31963 31967
imp 198 31968
all 31969
imp 1905 89
= 0 193
imp 31972 89
all 31973
imp 31974 89
imp 31971 31975
ind 198
mp 1905 3666 16423
intro 31978
dne 31979
intro 31980
mp 31976 31977 31981
= 193 193
spec 31965 1 3666
refl 193
law 31985
mp 31983 31984 31986
intro 31987
intro 31988
intro 31989
gen 31990
mp 31970 31982 31991
mp 199 31962 31992
intro 31993
spec 110 1 3666
spec 109 5 31995
subst 3667 5 1 3666 3937
mp 5561 31996 31997
mp 204 21333 31998
mp 14922 14923 31999
intro 32000
intro 32001
gen 32002
gen 32003
mp 190 31994 32004
intro 32005
nz 1
law 32007
= 31784 6714
+ 1 6
= 32010 6712
= 6 0
imp 32011 32012
+ 1 168
= 32014 13
= 168 5
imp 32015 32016
all 32017
spec 46 193 3666
spec 32018 0 32019
spec 32013 5 32020
= 31799 1
= 1 8292
refl 6714
law 32024
subst 32023 6714 5 18187 32025
subst 27439 5 6714 32026 3666
+ 17 6674
= 32028 1
+ 17 231
= 32030 27448
spec 25298 51 25299
spec 32031 1 32032
subst 32029 12122 27436 27446 32033
= 31799 25
subst 32035 193 231 6728 31804
subst 32022 26410 27436 32034 32036
subst 32022 27436 7 27473 32037
subst 32022 7 6714 32027 32038
mp 32009 32021 32039
mp 31786 32008 32040
mp 89 3666 32041
intro 32042
gen 32043
mp 179 3666 32044
intro 32045
dne 32046
intro 32047
gen 32048
mp 182 32006 32049
intro 32050
spec 29258 1 3666
+ 250 5
= 32053 193
subst 16123 25 5 3666 16130
subst 3667 5 25 32055 3937
= 32053 1
+ 51 42
s 25
s 135
= 1 32060
= 32060 1
+ 42 51
+ 5 112
+ 32064 51
= 32065 1
+ 1 8266
spec 26411 17 26413
+ 1 3166
+ 5 3052
= 32070 8
refl 32069
law 32072
subst 32071 3166 8266 8289 32073
+ 32064 1
= 32075 25296
spec 22 17 25037
spec 32076 51 32077
subst 32066 32069 32067 32074 32078
subst 32066 32067 32058 32068 32079
s 42
= 1 32065
+ 42 0
s 32083
+ 32064 0
s 32085
= 32086 193
add0 42
law 32088
refl 32084
law 32090
subst 32087 32083 42 32089 32091
addS 42 0
law 32093
subst 32066 32084 32081 32092 32094
refl 32063
law 32096
subst 32082 32063 32081 32095 32097
= 32060 193
spec 8287 1 8288
refl 32059
law 32101
subst 32099 25 42 32100 32102
subst 32062 32081 32063 32098 32103
subst 32062 32063 32058 32080 32104
subst 32061 32059 32058 32105 32102
+ 7350 5
= 32107 1
+ 51 135
= 32109 231
refl 27448
law 32111
subst 32110 25 42 32100 32112
= 31861 31847
spec 12124 17 12125
spec 32114 1 32115
subst 32108 27448 32058 32113 32116
= 32053 13
refl 169
law 32119
subst 32118 168 8266 8306 32120
subst 32057 27447 32058 32117 32121
subst 32057 32058 32059 32106 32122
subst 32054 25 5 32056 32123
mp 170 32052 32124
intro 32125
mp 29260 3666 32126
intro 32127
gen 32128
mp 107 3666 32129
intro 32130
dne 32131
intro 32132
gen 32133
gen 32134
mp 176 32051 32135
intro 32136
spec 130 1 3666
+ 113 5
= 32139 18
= 19012 113
= 9642 112
imp 32141 32142
= 23341 8
= 4924 5
imp 32144 32145
all 32146
spec 40 113 3666
spec 32147 17 32148
spec 32143 5 32149
+ 9642 17
= 32151 1
+ 1 32064
+ 133 5
= 1 32154
= 32154 1
+ 17 127
+ 32157 5
= 32158 1
+ 5 8286
spec 32 112 25314
+ 17 9642
= 32162 25
refl 25296
law 32164
subst 32163 113 8286 31683 32165
+ 32157 1
+ 17 128
= 32167 32168
spec 24996 112 24997
spec 32169 1 32170
subst 32159 25296 32160 32166 32171
subst 32159 32160 32153 32161 32172
= 32154 13
spec 4968 5 4969
refl 159
law 32176
subst 32174 135 32064 32175 32177
subst 32156 32075 32153 32173 32178
subst 32155 159 32153 32179 32177
+ 8286 5
+ 31606 17
= 32182 1
+ 1 135
+ 5 133
= 32185 8
refl 32184
law 32187
subst 32186 135 32064 32175 32188
+ 31606 1
= 32190 25456
spec 22 112 25037
spec 32191 5 32192
subst 32183 32184 32153 32189 32193
= 32151 42
refl 32139
law 32196
subst 32195 113 8286 31683 32197
subst 32152 32181 32153 32194 32198
subst 32152 32153 159 32180 32199
subst 32152 159 18 3666 32200
mp 32140 32150 32201
mp 114 32138 32202
intro 32203
mp 132 3666 32204
intro 32205
gen 32206
mp 162 3666 32207
intro 32208
dne 32209
intro 32210
gen 32211
gen 32212
gen 32213
mp 167 32137 32214
intro 32215
+ 20062 1
= 32217 146
imp 32218 89
all 32219
imp 32220 89
+ 20064 1
= 32222 20062
imp 32223 89
all 32224
imp 32225 89
+ 3010 9067
+ 20062 32227
= 32228 146
spec 32224 32227 3666
+ 13940 64
+ 20064 32231
= 32232 518
= 1 8221
refl 913
law 32235
subst 32234 913 127 3666 32236
subst 22423 127 913 32237 3922
* 8221 5
+ 13940 32239
+ 20064 32240
* 8221 1
= 32241 32242
= 1 9642
refl 113
law 32245
subst 32244 113 17 3666 32246
subst 5077 17 113 32247 5395
= 32241 1
+ 3010 2907
+ 9512 32250
+ 64 32251
* 913 113
* 8221 9642
= 1 32254
= 32254 1
+ 5 306
* 32257 8286
+ 17 408
* 32259 31606
= 32260 1
+ 64 3010
+ 9512 2907
+ 32262 32263
+ 6683 13940
+ 567 13204
+ 32265 32266
= 32267 1
+ 3010 32263
+ 64 32269
+ 13940 32266
+ 6683 32271
= 32272 20307
+ 13940 24968
+ 567 26914
= 32274 32275
spec 27870 9512 27871
spec 32276 2907 32277
refl 32270
law 32279
subst 32273 32269 32251 32278 32280
+ 32265 1
= 32282 31705
spec 21166 3010 21167
spec 32283 32263 32284
subst 32268 32270 32252 32281 32285
* 5 8286
* 306 8286
+ 32287 32288
* 17 31606
* 408 31606
+ 32290 32291
= 32292 1
+ 32262 32288
+ 32265 32291
= 32295 32282
= 32291 1
+ 9615 20062
+ 9147 20064
= 32299 1
+ 9512 20062
+ 567 20064
= 32302 24968
refl 32301
law 32304
subst 32303 20062 2907 20067 32305
+ 1 20064
= 32299 32307
refl 32298
law 32309
subst 32308 9615 9512 9619 32310
subst 32300 32301 32263 32306 32311
* 408 8
+ 9147 5761
= 32313 32314
spec 11071 1 11072
spec 32315 112 32316
subst 32297 32298 32263 32312 32317
refl 32294
law 32319
subst 32296 32288 32263 32318 32320
+ 1 32291
= 32292 32322
= 32290 1
+ 59 3010
+ 69 13940
= 32326 27710
refl 32325
law 32328
subst 32327 59 64 20317 32329
spec 72 112 20700
subst 32324 32325 32262 32330 32331
refl 32289
law 32333
subst 32323 32287 32262 32332 32334
subst 32293 32294 32264 32321 32335
* 32259 1
+ 70 5761
= 32337 32338
spec 20350 306 20351
spec 32339 8286 32340
subst 32261 32289 32264 32336 32341
subst 32261 32264 32252 32286 32342
* 32257 113
* 32259 9642
= 32345 32337
refl 32344
law 32347
subst 32346 113 8286 31683 32348
* 1 9642
= 32254 32350
spec 3862 5 3863
refl 32253
law 32353
subst 32351 913 32257 32352 32354
subst 32256 32344 32258 32349 32355
subst 32256 32258 32252 32343 32356
subst 32255 32253 32252 32357 32354
+ 9512 3010
+ 64 32359
+ 2907 32360
+ 567 13940
+ 6683 32362
+ 13204 32363
= 32364 1
+ 2907 32359
+ 64 32366
+ 13204 32362
+ 6683 32368
= 32369 20307
= 32368 1
+ 2907 3010
+ 9512 32372
+ 13204 13940
+ 567 32374
= 32375 24968
+ 13204 1
+ 1 13204
= 32377 32378
spec 15 2907 3666
spec 32379 3010 32380
refl 32373
law 32382
subst 32376 32372 32250 32381 32383
+ 13204 24968
+ 567 32377
= 32385 32386
+ 10856 8
+ 10856 1
+ 5 32389
= 32388 32390
all 32391
spec 34 2907 3666
spec 32392 9512 32393
spec 32387 3010 32394
subst 32371 32373 32251 32384 32395
refl 32367
law 32397
subst 32370 32366 32251 32396 32398
+ 13204 20307
+ 6683 32377
= 32400 32401
spec 32392 64 32393
spec 32402 32359 32403
subst 32365 32367 32252 32399 32404
* 913 1
+ 3010 32406
+ 2907 32407
+ 13204 32240
= 32409 32377
= 32240 1
+ 64 9512
+ 3010 32412
+ 6683 567
+ 13940 32414
= 32415 1
+ 3010 9512
+ 64 32417
+ 13940 567
+ 6683 32419
= 32420 20307
spec 27711 9512 27712
refl 32418
law 32423
subst 32421 32417 32359 32422 32424
spec 31706 9512 31707
subst 32416 32418 32360 32425 32426
= 32240 26914
= 32239 1
* 32257 1
* 32259 5
= 32431 1
+ 59 9615
+ 69 9147
= 32434 1
+ 64 9615
+ 6683 9147
= 32437 20307
refl 32436
law 32439
subst 32438 9615 9512 9619 32440
= 32434 20714
refl 32433
law 32443
subst 32442 59 64 20317 32444
subst 32435 32436 32412 32441 32445
spec 32339 1 32340
subst 32432 32433 32412 32446 32447
= 32239 64
refl 32406
law 32450
subst 32449 913 32257 32352 32451
subst 32429 32430 32412 32448 32452
refl 32407
law 32454
subst 32428 32406 32412 32453 32455
subst 32411 32413 32360 32427 32456
refl 32408
law 32458
subst 32410 32407 32360 32457 32459
+ 1 32240
= 32241 32461
+ 20062 32407
refl 32463
law 32464
subst 32462 20062 2907 20067 32465
subst 32249 32408 32361 32460 32466
subst 32249 32361 32252 32405 32467
subst 32249 32252 32253 32358 32468
subst 32243 113 17 32248 32469
subst 32233 913 127 32238 32470
mp 32229 32230 32471
intro 32472
mp 32226 3666 32473
intro 32474
gen 32475
mp 116 3666 32476
intro 32477
dne 32478
mp 32221 3666 32479
intro 32480
gen 32481
mp 131 3666 32482
intro 32483
dne 32484
intro 32485
intro 32486
gen 32487
gen 32488
gen 32489
gen 32490
mp 158 32216 32491
intro 32492
+ 1325 1
= 32494 133
imp 32495 89
all 32496
imp 32497 89
+ 4666 1
= 32499 1325
imp 32500 89
all 32501
imp 32502 89
+ 1325 8
= 32504 133
spec 32501 8 3666
+ 4666 18
= 32507 8286
+ 8221 1
= 32507 32509
= 32507 1
+ 112 306
+ 5 32512
+ 1 32513
+ 913 113
+ 8221 9642
= 1 32516
= 32516 1
+ 32257 8286
+ 32259 31606
= 32520 1
+ 1 32512
+ 5 32522
spec 32 32512 25314
+ 306 8286
+ 5 32525
+ 408 31606
+ 17 32527
= 32528 25
= 32527 1
+ 1 1325
+ 5 4666
= 32532 8
spec 3862 112 3863
refl 32531
law 32535
subst 32533 1325 32512 32534 32536
spec 18688 1 18689
spec 7738 112 32538
subst 32530 32531 32522 32537 32539
refl 32526
law 32541
subst 32529 32525 32522 32540 32542
+ 32259 1
+ 17 1178
= 32544 32545
spec 24996 306 24997
spec 32546 8286 32547
subst 32521 32526 32523 32543 32548
subst 32521 32523 32514 32524 32549
+ 32257 113
+ 32259 9642
= 32552 32544
refl 32551
law 32554
subst 32553 113 8286 31683 32555
+ 1 9642
= 32516 32557
refl 32515
law 32559
subst 32558 913 32257 32352 32560
subst 32518 32551 32519 32556 32561
subst 32518 32519 32514 32550 32562
subst 32517 32515 32514 32563 32560
+ 32512 13
+ 127 408
+ 32566 25046
= 32567 1
+ 1 32257
+ 112 32569
+ 5 32259
+ 127 32571
= 32572 1
+ 112 32257
+ 1 32574
+ 127 32259
+ 5 32576
= 32577 8
+ 127 25
= 32579 32168
spec 8279 5 8280
spec 32580 306 32581
refl 32575
law 32583
subst 32578 32574 32513 32582 32584
spec 25457 32257 25458
subst 32573 32575 32514 32585 32586
+ 306 13
+ 112 32588
+ 408 25046
+ 127 32590
= 32591 128
= 32590 1
+ 1 913
+ 5 8221
= 32595 8
refl 32594
law 32597
subst 32596 913 32257 32352 32598
spec 7738 5 32538
subst 32593 32594 32569 32599 32600
refl 32589
law 32602
subst 32592 32588 32569 32601 32603
+ 32566 1
+ 127 1178
= 32605 32606
+ 913 1
= 32608 8276
all 32609
spec 23 112 3666
spec 32610 306 32611
spec 32607 13 32612
subst 32568 32589 32570 32604 32613
subst 32568 32570 32514 32587 32614
+ 32512 8
+ 32566 18
= 32617 32605
refl 32616
law 32619
subst 32618 8 13 25256 32620
+ 1 18
= 32507 32622
refl 32504
law 32624
subst 32623 1325 32512 32534 32625
subst 32511 32616 32565 32621 32626
subst 32511 32565 32514 32615 32627
subst 32511 32514 32515 32564 32628
subst 32510 113 17 32248 32629
subst 32508 913 127 32238 32630
mp 32505 32506 32631
intro 32632
mp 32503 3666 32633
intro 32634
gen 32635
mp 116 3666 32636
intro 32637
dne 32638
mp 32498 3666 32639
intro 32640
gen 32641
mp 131 3666 32642
intro 32643
dne 32644
intro 32645
intro 32646
gen 32647
gen 32648
gen 32649
gen 32650
mp 145 32493 32651
intro 32652
= 19013 17
spec 2755 8 3666
+ 306 18
= 32656 1
= 32656 13
= 1 4924
subst 32659 9642 112 3666 23460
subst 8726 112 9642 32660 8993
+ 1 31606
+ 4924 5
= 1 32663
= 32663 1
+ 23628 5
= 32666 1
+ 5 4967
spec 32 127 25314
+ 17 913
= 32670 25
spec 5009 1 5010
refl 25456
law 32673
subst 32671 128 4967 32672 32674
+ 23628 1
+ 17 2614
= 32676 32677
spec 24996 127 24997
spec 32678 1 32679
subst 32667 25456 32668 32675 32680
subst 32667 32668 32662 32669 32681
= 32663 13
spec 5009 5 5010
refl 19012
law 32685
subst 32683 9642 31606 32684 32686
subst 32665 32190 32662 32682 32687
subst 32664 19012 32662 32688 32686
+ 127 13
+ 306 25046
= 32691 1
+ 5 4924
= 32693 8
refl 32557
law 32695
subst 32694 9642 31606 32684 32696
spec 7739 1 7740
spec 8278 5 32698
subst 32692 32557 32662 32697 32699
= 32656 2614
refl 19013
law 32702
subst 32701 8 13 25256 32703
subst 32657 32690 32662 32700 32704
subst 32657 32662 19012 32689 32705
subst 32658 9642 112 32661 32706
subst 32657 113 17 32248 32707
mp 32654 32655 32708
intro 32709
mp 2757 3666 32710
intro 32711
gen 32712
mp 116 3666 32713
intro 32714
dne 32715
mp 14989 3666 32716
intro 32717
gen 32718
mp 116 3666 32719
intro 32720
dne 32721
intro 32722
intro 32723
gen 32724
gen 32725
gen 32726
mp 126 32653 32727
intro 32728
spec 106 0 3666
= 8292 1
subst 32731 5 1 3666 18187
mp 30145 32730 32732
intro 32733
intro 32734
gen 32735
gen 32736
mp 111 32729 32737
intro 32738
= 6656 193
spec 100 51 3666
= 1 6
subst 32742 193 231 6728 31986
subst 6711 231 193 32743 6702
mp 32740 32741 32744
intro 32745
gen 32746
mp 103 32739 32747
intro 32748
spec 95 1 3666
spec 3 1 3666
mp 3 32750 32751
intro 32752
gen 32753
mp 98 32749 32754
intro 32755
= 6712 1
spec 90 0 3666
mp 32757 32758 6718
intro 32759
gen 32760
mp 93 32756 32761
intro 32762
* 69 193
* 17 221
= 32764 32765
imp 84 32766
all 32767
* 5 8333
= 1957 32769
ind 84
* 69 0
= 32772 1
* 17 0
= 32774 70
= 1 530
refl 8333
law 32777
subst 32776 8333 0 8335 32778
refl 530
law 32780
subst 32775 0 8333 32779 32781
= 1 32774
mul0 5
law 32784
subst 32783 530 0 32785 32781
subst 10736 530 32769 32782 32786
mul0 59
law 32788
subst 32773 0 32769 32787 32789
mp 32770 32771 32790
* 810 6
= 32792 1
+ 82 69
* 810 5
+ 32795 810
= 32796 1
+ 83 69
+ 28081 810
= 32799 1
+ 59 5
* 17 32801
+ 69 17
* 112 32803
= 32804 756
= 1 31581
mulS 5 1
law 32807
refl 221
law 32809
subst 32806 221 32801 32808 32810
refl 32802
law 32812
subst 32805 32801 221 32811 32813
= 1 32804
+ 69 1
* 112 32816
+ 28081 756
= 32817 32818
spec 9070 59 9071
spec 32819 5 32820
subst 32815 32802 32798 32821 32813
subst 32800 32802 32765 32814 32822
= 32796 27250
refl 32794
law 32825
subst 32824 82 83 3666 32826
subst 32797 32798 32765 32823 32827
mulS 69 1
law 32829
subst 32793 32794 32765 32828 32830
intro 32831
gen 32832
mp 32768 32791 32833
gen 32834
gen 32835
mp 87 32763 32836
intro 32837
* 2340 5
= 32839 1
* 1 18
* 5 2340
= 32842 1
+ 6660 64
+ 3010 6683
= 32845 1
+ 70 64
+ 148 6683
+ 148 1
= 32848 32849
spec 66 1 3666
spec 65 5 32851
refl 32847
law 32853
subst 32850 64 59 32852 32854
= 32845 6685
spec 65 17 32851
refl 32844
law 32858
subst 32856 6660 70 32857 32859
subst 32846 32847 77 32855 32860
* 5 113
+ 3010 59
= 32862 32863
spec 73 17 9527
spec 32864 5 32865
subst 32843 32844 77 32861 32866
* 1 2340
= 3579 32868
spec 66 18 3666
spec 32869 1 32870
subst 32840 32841 77 32867 32871
gen 32872
gen 32873
gen 32874
mp 81 32838 32875
intro 32876
* 17 31784
+ 69 220
= 32878 32879
imp 72 32880
all 32881
* 5 6712
+ 59 530
= 32883 32884
ind 72
* 17 6714
= 32887 1
= 69 1
+ 59 0
+ 69 0
= 32891 32816
refl 32890
law 32893
subst 32892 0 530 32786 32894
= 1 32891
add0 59
law 32897
subst 32896 32890 59 32898 32894
subst 32889 32890 32884 32895 32899
= 32887 70
refl 32883
law 32902
subst 32901 6712 1 6718 32903
subst 32888 59 32884 32900 32904
mp 32885 32886 32905
* 112 31799
= 32907 1
* 17 9
* 112 31797
= 32910 1
+ 68 17
* 112 18
+ 32913 112
= 32914 1
+ 71 17
+ 810 148
+ 32917 112
= 32918 1
+ 70 17
+ 69 32920
+ 148 112
+ 810 32922
+ 810 1
= 32923 32924
mulS 17 1
law 32926
subst 31501 220 32920 32927 31503
refl 32921
law 32929
subst 32925 32920 220 32928 32930
+ 32917 1
+ 810 32849
= 32932 32933
+ 15594 5
+ 32935 1
+ 15594 8
= 32936 32937
all 32938
spec 23 69 3666
spec 32939 70 32940
spec 32934 17 32941
subst 32919 32921 32879 32931 32942
= 32914 8286
refl 32912
law 32945
subst 32944 68 71 3666 32946
subst 32915 32916 32879 32943 32947
mulS 17 8
law 32949
subst 32911 32912 32879 32948 32950
= 32907 756
refl 32878
law 32953
subst 32952 31784 9 31802 32954
subst 32908 32909 32879 32951 32955
intro 32956
gen 32957
mp 32882 32906 32958
gen 32959
gen 32960
mp 75 32877 32961
intro 32962
= 221 6729
imp 65 32964
all 32965
= 8333 48
ind 65
= 530 1
* 0 5
= 1 32970
refl 48
law 32972
subst 32971 48 0 7847 32973
subst 32969 0 48 32974 8335
mp 32967 32968 32975
= 31581 1
= 32803 1
= 1 6668
spec 62 1 3666
spec 61 5 32980
subst 32979 6729 6670 32981 6731
= 32803 42
refl 32801
law 32984
subst 32983 59 64 3666 32985
subst 32978 6670 6729 32982 32986
subst 32977 32801 6729 32987 32808
intro 32988
gen 32989
mp 32966 32976 32990
gen 32991
mp 67 32963 32992
intro 32993
* 6 193
+ 221 193
= 32995 32996
imp 61 32997
all 32998
+ 8333 0
= 31294 33000
ind 61
= 31298 1
+ 530 0
= 1 33004
add0 8333
law 33006
refl 33000
law 33008
subst 33005 33000 8333 33007 33009
subst 10736 8333 33000 33010 32779
subst 33003 0 33000 33011 31302
mp 33001 33002 33012
* 168 6
= 33014 1
+ 628 168
= 33016 1
+ 60 6
+ 69 5
+ 33019 168
= 33020 1
+ 60 5
s 33022
+ 33019 17
s 33024
= 33025 1
+ 32801 1
s 33027
+ 32803 5
s 33029
= 33030 1
+ 32801 193
+ 32803 6
= 33033 32010
refl 33032
law 33035
subst 33034 32801 221 32811 33036
= 1 33033
addS 32801 1
law 33039
subst 33038 33032 33028 33040 33036
subst 33031 33032 32996 33037 33041
= 33025 193
+ 33019 1
+ 32816 5
= 33044 33045
+ 896 1
+ 32924 5
= 33047 33048
all 33049
spec 29 59 3666
spec 33050 1 33051
spec 33046 5 33052
refl 33023
law 33054
subst 33043 33022 33027 33053 33055
subst 33026 33028 32996 33042 33056
addS 60 5
law 33058
subst 33021 33023 32996 33057 33059
= 33016 32014
subst 33061 58 60 3666 31412
subst 33017 33018 32996 33060 33062
mulS 6 1
law 33064
subst 33015 31410 32996 33063 33065
intro 33066
gen 33067
mp 32999 33013 33068
gen 33069
mp 63 32994 33070
intro 33071
* 51 193
= 33073 193
imp 56 33074
all 33075
* 51 0
= 33077 0
ind 56
mul0 51
law 33080
mp 33078 33079 33081
* 51 6
= 33083 1
+ 55 51
+ 393 51
= 33086 1
+ 55 0
s 33088
+ 393 0
s 33090
= 33091 1
s 55
= 394 193
refl 33093
law 33095
subst 33094 55 1 3666 33096
= 33091 193
add0 55
law 33099
refl 33089
law 33101
subst 33098 33088 55 33100 33102
subst 33092 33093 193 33097 33103
addS 55 0
law 33105
subst 33087 33089 193 33104 33106
mulS 51 1
law 33108
subst 33084 33085 193 33107 33109
intro 33110
gen 33111
mp 33076 33082 33112
mp 57 33072 33113
intro 33114
= 9082 1
+ 8333 1
+ 530 5
= 33118 1
= 33118 13
refl 33117
law 33121
subst 33120 8333 0 8335 33122
subst 33119 2 1 32751 33123
mulS 1 0
law 33125
subst 33116 33117 1 33124 33126
gen 33127
mp 54 33115 33128
intro 33129
* 0 193
= 33131 0
imp 49 33132
all 33133
* 0 0
= 33135 0
ind 49
mul0 0
law 33138
mp 33136 33137 33139
* 0 6
= 33141 1
+ 48 0
+ 32970 0
= 33144 1
add0 48
law 33146
subst 33145 48 0 3666 33147
mulS 0 1
law 33149
subst 33142 33143 0 33148 33150
intro 33151
gen 33152
mp 33134 33140 33153
mp 50 33130 33154
intro 33155
= 113 25
imp 33157 5075
= 128 8
imp 33159 31514
all 33160
spec 40 17 3666
spec 33161 5 33162
spec 33158 1 33163
= 32064 1
spec 14 5 6701
subst 33165 13 8 33166 3666
subst 8553 42 8 33167 32100
mp 36 33164 33168
intro 33169
gen 33170
gen 33171
gen 33172
mp 47 33156 33173
intro 33174
+ 17 193
= 33176 31784
imp 33177 37
imp 38 33178
all 33179
= 6714 6712
imp 33181 104
ind 38
subst 32731 6712 1 6718 3666
subst 5557 6714 1 33184 32026
intro 33185
mp 33182 33183 33186
= 32059 9
inj 25 8
law 33189
+ 112 6
= 33191 1
subst 33192 31784 9 31802 3666
= 1 33191
addS 17 1
law 33195
refl 33176
law 33197
subst 33194 33176 32059 33196 33198
subst 32062 33176 9 33193 33199
mp 33188 33190 33200
mp 36 3666 33201
intro 33202
intro 33203
gen 33204
mp 33180 33187 33205
gen 33206
gen 33207
mp 41 33175 33208
intro 33209
+ 112 18
= 33211 1
+ 2340 5
= 33213 1
+ 25046 1
+ 4773 1
= 33216 25707
spec 24996 17 24997
spec 33217 1 33218
= 33213 13
spec 8287 5 8288
refl 19
law 33222
subst 33220 18 25046 33221 33223
subst 33214 33215 31 33219 33224
= 1 33213
= 16177 25706
spec 19015 5 19016
spec 33227 1 33228
subst 33226 19 20 33229 33223
subst 33212 19 31 33225 33230
gen 33231
gen 33232
gen 33233
mp 35 33210 33234
intro 33235
+ 17 13
+ 135 17
= 1 33238
spec 19015 1 19016
spec 24995 5 33240
refl 26
law 33242
subst 33239 26 33237 33241 33243
= 33211 113
refl 20
law 33246
subst 33245 8 13 25256 33247
subst 33212 33237 26 33244 33248
subst 33214 20 26 33249 33229
gen 33250
gen 33251
gen 33252
mp 30 33236 33253
intro 33254
+ 18 193
+ 17 31784
= 33256 33257
imp 21 33258
all 33259
+ 8 0
+ 5 6712
= 33261 33262
ind 21
+ 18 0
= 33265 1
= 1 6714
refl 6712
law 33268
subst 33267 6712 1 6718 33269
subst 16114 1 6712 33270 17843
add0 8
law 33272
subst 33266 8 33262 33271 33273
mp 33263 33264 33274
+ 2340 6
= 33276 1
s 19
s 33213
= 33279 1
s 20
s 33211
= 33282 1
+ 17 9
+ 112 31797
= 33285 113
refl 33284
law 33287
subst 33286 9 31784 31805 33288
= 1 33285
addS 17 8
law 33291
subst 33290 33284 33281 33292 33288
subst 33283 33284 33257 33289 33293
= 33279 193
refl 33278
law 33296
subst 33295 19 20 3666 33297
subst 33280 33281 33257 33294 33298
addS 18 1
law 33300
subst 33277 33278 33257 33299 33301
intro 33302
gen 33303
mp 33260 33275 33304
gen 33305
gen 33306
mp 24 33255 33307
intro 33308
= 31784 27431
imp 14 33310
all 33311
= 6712 2
ind 14
= 1 21582
refl 2
law 33316
subst 33315 2 1 32751 33317
subst 30145 1 2 33318 6718
mp 33313 33314 33319
s 13
= 1 27434
spec 11 1 3666
spec 10 5 33323
subst 33322 27431 33321 33324 27479
= 31797 193
refl 9
law 33327
subst 33326 8 13 3666 33328
subst 31798 33321 27431 33325 33329
subst 32022 9 27431 33330 31802
intro 33331
gen 33332
mp 33312 33320 33333
gen 33334
mp 16 33309 33335
intro 33336
+ 6 193
s 31784
= 33338 33339
imp 10 33340
all 33341
+ 193 0
= 33343 6713
ind 10
+ 6 0
= 33346 1
subst 31964 1 6712 33270 31986
add0 193
law 33349
subst 33347 193 6713 33348 33350
mp 33344 33345 33351
+ 168 6
= 33353 1
s 7
s 27437
= 33356 1
s 9
s 31797
= 33359 193
refl 33358
law 33361
subst 33360 9 31784 31805 33362
= 33356 193
refl 33355
law 33365
subst 33364 7 9 3666 33366
subst 33357 33358 33339 33363 33367
addS 6 1
law 33369
subst 33354 33355 33339 33368 33370
intro 33371
gen 33372
mp 33342 33352 33373
gen 33374
mp 12 33337 33375
intro 33376
+ 0 193
= 33378 193
imp 3 33379
all 33380
+ 0 0
= 33382 0
ind 3
mp 33383 33384 17904
+ 0 6
= 33386 1
s 2
s 21582
= 33389 193
refl 33388
law 33391
subst 33390 2 1 3666 33392
addS 0 1
law 33394
subst 33387 33388 193 33393 33395
intro 33396
gen 33397
mp 33381 33385 33398
mp 4 33377 33399"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 4 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((n1 + n2) = (n0 + (Nat.succ 0)))) → ((((∀ n5 : Nat, ((((n0 + (Nat.succ 0)) + n5) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n1 + n5) = (n0 + (Nat.succ 0)))) → ((n1 + n2) = (n0 + (Nat.succ 0)))) ∧ ((∃ n5 : Nat, (((n0 + (Nat.succ 0)) + n5) = n1)) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n4 = (n5 * n6)))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
