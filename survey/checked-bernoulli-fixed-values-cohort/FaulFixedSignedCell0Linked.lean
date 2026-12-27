import Replay

namespace FaulFixedSignedCell0Linked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n8
= 12 13
imp 14 6
all 15
imp 16 6
v n1
s 18
+ 19 2
* 11 4
s 21
= 20 22
imp 23 6
all 24
imp 25 6
v n7
* 2 22
+ 28 18
= 27 29
imp 30 6
all 31
imp 32 6
imp 33 6
imp 26 34
imp 35 6
v n4
s 37
v n13
* 38 39
s 40
= 12 41
imp 42 6
all 43
imp 44 6
v n14
* 2 41
+ 47 10
= 46 48
imp 49 6
all 50
imp 51 6
imp 52 6
imp 45 53
imp 54 6
v n11
* 38 56
s 57
= 20 58
imp 59 6
all 60
imp 61 6
v n12
* 2 58
+ 64 18
= 63 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 62 70
imp 71 6
+ 2 2
= 37 73
imp 74 6
all 75
imp 76 6
= 10 18
imp 77 78
imp 77 6
= 10 2
imp 80 81
imp 82 6
imp 79 83
imp 84 6
imp 85 6
imp 72 86
imp 87 6
imp 88 6
imp 55 89
imp 90 6
imp 91 6
all 92
imp 93 6
imp 94 6
all 95
imp 96 6
imp 36 97
imp 17 98
all 99
all 100
* 1 37
s 102
= 12 103
imp 104 6
all 105
imp 106 6
v n5
* 2 103
+ 109 10
= 108 110
imp 111 6
all 112
imp 113 6
imp 114 6
imp 107 115
imp 116 6
v n9
* 1 118
s 119
= 20 120
imp 121 6
all 122
imp 123 6
v n10
* 2 120
+ 126 18
= 125 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 124 132
imp 133 6
= 0 73
imp 135 6
all 136
imp 137 6
= 18 2
imp 138 139
imp 134 140
imp 117 141
imp 101 142
imp 9 143
all 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151
all 152
all 153
z
s 155
s 156
s 157
s 158
s 159
= 12 160
imp 161 6
all 162
imp 163 6
* 11 118
s 165
= 20 166
imp 167 6
all 168
imp 169 6
* 2 166
+ 171 18
= 125 172
imp 173 6
all 174
imp 175 6
imp 176 6
imp 170 177
imp 178 6
v n15
* 38 180
s 181
= 12 182
imp 183 6
all 184
imp 185 6
v n16
* 2 182
+ 188 10
= 187 189
imp 190 6
all 191
imp 192 6
imp 193 6
imp 186 194
imp 195 6
= 20 41
imp 197 6
all 198
imp 199 6
+ 47 18
= 46 201
imp 202 6
all 203
imp 204 6
imp 205 6
imp 200 206
imp 207 6
imp 208 86
imp 209 6
imp 210 6
imp 196 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
imp 179 219
imp 164 220
all 221
all 222
* 11 27
s 224
= 20 225
imp 226 6
all 227
imp 228 6
* 2 225
+ 230 18
= 13 231
imp 232 6
all 233
imp 234 6
imp 235 6
imp 229 236
imp 237 6
= 20 182
imp 239 6
all 240
imp 241 6
+ 188 18
= 187 243
imp 244 6
all 245
imp 246 6
imp 247 6
imp 242 248
imp 249 6
imp 250 86
imp 251 6
imp 252 6
imp 55 253
imp 254 6
imp 255 6
all 256
imp 257 6
imp 258 6
all 259
imp 260 6
imp 238 261
imp 164 262
all 263
all 264
+ 38 2
* 156 56
s 267
= 266 268
imp 269 6
all 270
imp 271 6
* 2 268
+ 273 37
= 63 274
imp 275 6
all 276
imp 277 6
imp 278 6
imp 272 279
imp 280 6
* 156 118
s 282
= 3 283
imp 284 6
all 285
imp 286 6
* 2 283
+ 288 0
= 125 289
imp 290 6
all 291
imp 292 6
imp 293 6
imp 287 294
imp 295 6
* 156 27
s 297
= 12 298
imp 299 6
all 300
imp 301 6
* 2 298
+ 303 10
= 13 304
imp 305 6
all 306
imp 307 6
imp 308 6
imp 302 309
imp 310 6
* 156 108
s 312
= 20 313
imp 314 6
all 315
imp 316 6
* 2 313
+ 318 18
= 4 319
imp 320 6
all 321
imp 322 6
imp 323 6
imp 317 324
imp 325 6
+ 10 63
= 0 327
+ 2 63
= 18 329
imp 328 330
imp 326 331
imp 311 332
imp 296 333
imp 281 334
imp 265 335
imp 223 336
all 337
all 338
all 339
all 340
all 341
all 342
all 343
all 344
all 345
all 346
all 347
all 348
all 349
imp 154 350"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n2
v n1
+ 0 1
v n0
+ 2 3
+ 1 3
+ 0 5
= 4 6
all 7
all 8
all 9
v n3
s 11
+ 12 3
v n6
= 13 14
bot
imp 15 16
all 17
imp 18 16
s 0
+ 20 3
v n8
= 21 22
imp 23 16
all 24
imp 25 16
s 1
+ 27 3
* 20 14
s 29
= 28 30
imp 31 16
all 32
imp 33 16
v n7
* 3 30
+ 36 1
= 35 37
imp 38 16
all 39
imp 40 16
imp 41 16
imp 34 42
imp 43 16
v n4
s 45
v n13
* 46 47
s 48
= 21 49
imp 50 16
all 51
imp 52 16
v n14
* 3 49
+ 55 0
= 54 56
imp 57 16
all 58
imp 59 16
imp 60 16
imp 53 61
imp 62 16
v n11
* 46 64
s 65
= 28 66
imp 67 16
all 68
imp 69 16
v n12
* 3 66
+ 72 1
= 71 73
imp 74 16
all 75
imp 76 16
imp 77 16
imp 70 78
imp 79 16
+ 3 3
= 45 81
imp 82 16
all 83
imp 84 16
= 0 1
imp 85 86
imp 85 16
= 0 3
imp 88 89
imp 90 16
imp 87 91
imp 92 16
imp 93 16
imp 80 94
imp 95 16
imp 96 16
imp 63 97
imp 98 16
imp 99 16
all 100
imp 101 16
imp 102 16
all 103
imp 104 16
imp 44 105
imp 26 106
all 107
all 108
* 12 45
s 110
= 21 111
imp 112 16
all 113
imp 114 16
v n5
* 3 111
+ 117 0
= 116 118
imp 119 16
all 120
imp 121 16
imp 122 16
imp 115 123
imp 124 16
v n9
* 12 126
s 127
= 28 128
imp 129 16
all 130
imp 131 16
v n10
* 3 128
+ 134 1
= 133 135
imp 136 16
all 137
imp 138 16
imp 139 16
imp 132 140
imp 141 16
= 11 81
imp 143 16
all 144
imp 145 16
= 1 3
imp 146 147
imp 142 148
imp 125 149
imp 109 150
imp 19 151
all 152
all 153
all 154
all 155
all 156
all 157
all 158
all 159
all 160
all 161
imp 162 162
z
= 164 81
imp 165 16
all 166
imp 167 16
+ 1 47
= 3 169
= 3 0
+ 46 3
s 164
* 173 64
s 174
= 172 175
imp 176 16
all 177
imp 178 16
* 3 175
+ 180 45
= 71 181
imp 182 16
all 183
imp 184 16
imp 185 16
imp 179 186
imp 187 16
* 173 35
s 189
= 21 190
imp 191 16
all 192
imp 193 16
* 3 190
+ 195 0
= 22 196
imp 197 16
all 198
imp 199 16
imp 200 16
imp 194 201
imp 202 16
s 173
s 204
s 205
s 206
= 21 207
imp 208 16
all 209
imp 210 16
* 20 126
s 212
= 28 213
imp 214 16
all 215
imp 216 16
* 3 213
+ 218 1
= 133 219
imp 220 16
all 221
imp 222 16
imp 223 16
imp 217 224
imp 225 16
v n15
* 46 227
s 228
= 21 229
imp 230 16
all 231
imp 232 16
v n16
* 3 229
+ 235 0
= 234 236
imp 237 16
all 238
imp 239 16
imp 240 16
imp 233 241
imp 242 16
= 28 49
imp 244 16
all 245
imp 246 16
+ 55 1
= 54 248
imp 249 16
all 250
imp 251 16
imp 252 16
imp 247 253
imp 254 16
imp 255 94
imp 256 16
imp 257 16
imp 243 258
imp 259 16
imp 260 16
all 261
imp 262 16
imp 263 16
all 264
imp 265 16
imp 226 266
imp 211 267
all 268
all 269
+ 173 3
= 271 207
imp 272 16
all 273
imp 274 16
* 20 133
s 276
= 28 277
imp 278 16
all 279
imp 280 16
* 3 277
+ 282 1
= 64 283
imp 284 16
all 285
imp 286 16
imp 287 16
imp 281 288
imp 289 16
* 46 234
s 291
= 21 292
imp 293 16
all 294
imp 295 16
v n17
* 3 292
+ 298 0
= 297 299
imp 300 16
all 301
imp 302 16
imp 303 16
imp 296 304
imp 305 16
* 46 54
s 307
= 28 308
imp 309 16
all 310
imp 311 16
* 3 308
+ 313 1
= 227 314
imp 315 16
all 316
imp 317 16
imp 318 16
imp 312 319
imp 320 16
imp 321 94
imp 322 16
imp 323 16
imp 306 324
imp 325 16
imp 326 16
all 327
imp 328 16
imp 329 16
all 330
imp 331 16
imp 290 332
imp 211 333
all 334
all 335
* 173 22
s 337
= 13 338
imp 339 16
all 340
imp 341 16
* 3 338
+ 343 11
= 126 344
imp 345 16
all 346
imp 347 16
imp 348 16
imp 342 349
imp 350 16
* 173 71
s 352
= 28 353
imp 354 16
all 355
imp 356 16
* 3 353
+ 358 1
= 47 359
imp 360 16
all 361
imp 362 16
imp 363 16
imp 357 364
imp 365 16
imp 168 89
imp 366 367
imp 351 368
imp 336 369
imp 275 370
* 20 64
s 372
= 28 373
imp 374 16
all 375
imp 376 16
* 3 373
+ 378 1
= 71 379
imp 380 16
all 381
imp 382 16
imp 383 16
imp 377 384
imp 385 16
* 46 297
s 387
= 21 388
imp 389 16
all 390
imp 391 16
v n18
* 3 388
+ 394 0
= 393 395
imp 396 16
all 397
imp 398 16
imp 399 16
imp 392 400
imp 401 16
= 28 229
imp 403 16
all 404
imp 405 16
+ 235 1
= 234 407
imp 408 16
all 409
imp 410 16
imp 411 16
imp 406 412
imp 413 16
imp 414 94
imp 415 16
imp 416 16
imp 402 417
imp 418 16
imp 419 16
all 420
imp 421 16
imp 422 16
all 423
imp 424 16
imp 386 425
imp 211 426
all 427
all 428
* 173 126
s 430
= 21 431
imp 432 16
all 433
imp 434 16
* 3 431
+ 436 0
= 133 437
imp 438 16
all 439
imp 440 16
imp 441 16
imp 435 442
imp 443 16
* 173 47
s 445
= 28 446
imp 447 16
all 448
imp 449 16
* 3 446
+ 451 1
= 54 452
imp 453 16
all 454
imp 455 16
imp 456 16
imp 450 457
imp 458 16
imp 168 147
imp 459 460
imp 444 461
imp 429 462
imp 275 463
all 464
= 13 207
imp 466 16
all 467
imp 468 16
* 20 71
s 470
= 28 471
imp 472 16
all 473
imp 474 16
* 3 471
+ 476 1
= 47 477
imp 478 16
all 479
imp 480 16
imp 481 16
imp 475 482
imp 483 16
* 46 393
s 485
= 21 486
imp 487 16
all 488
imp 489 16
v n19
* 3 486
+ 492 0
= 491 493
imp 494 16
all 495
imp 496 16
imp 497 16
imp 490 498
imp 499 16
= 28 292
imp 501 16
all 502
imp 503 16
+ 298 1
= 297 505
imp 506 16
all 507
imp 508 16
imp 509 16
imp 504 510
imp 511 16
imp 512 94
imp 513 16
imp 514 16
imp 500 515
imp 516 16
imp 517 16
all 518
imp 519 16
imp 520 16
all 521
imp 522 16
imp 484 523
imp 211 524
all 525
all 526
* 12 133
s 528
= 21 529
imp 530 16
all 531
imp 532 16
* 3 529
+ 534 0
= 64 535
imp 536 16
all 537
imp 538 16
imp 539 16
imp 533 540
imp 541 16
* 12 54
s 543
= 28 544
imp 545 16
all 546
imp 547 16
* 3 544
+ 549 1
= 227 550
imp 551 16
all 552
imp 553 16
imp 554 16
imp 548 555
imp 556 16
imp 557 148
imp 542 558
imp 527 559
imp 469 560
all 561
all 562
= 54 37
imp 564 16
all 565
imp 566 16
imp 567 16
imp 34 568
imp 569 16
* 46 491
s 571
= 21 572
imp 573 16
all 574
imp 575 16
v n20
* 3 572
+ 578 0
= 577 579
imp 580 16
all 581
imp 582 16
imp 583 16
imp 576 584
imp 585 16
= 28 388
imp 587 16
all 588
imp 589 16
+ 394 1
= 393 591
imp 592 16
all 593
imp 594 16
imp 595 16
imp 590 596
imp 597 16
imp 598 94
imp 599 16
imp 600 16
imp 586 601
imp 602 16
imp 603 16
all 604
imp 605 16
imp 606 16
all 607
imp 608 16
imp 570 609
imp 211 610
all 611
all 612
= 71 118
imp 614 16
all 615
imp 616 16
imp 617 16
imp 115 618
imp 619 16
* 12 227
s 621
= 28 622
imp 623 16
all 624
imp 625 16
* 3 622
+ 627 1
= 234 628
imp 629 16
all 630
imp 631 16
imp 632 16
imp 626 633
imp 634 16
imp 635 148
imp 620 636
imp 613 637
imp 469 638
all 639
all 640
all 641
* 46 577
s 643
= 21 644
imp 645 16
all 646
imp 647 16
v n21
* 3 644
+ 650 0
= 649 651
imp 652 16
all 653
imp 654 16
imp 655 16
imp 648 656
imp 657 16
= 28 486
imp 659 16
all 660
imp 661 16
+ 492 1
= 491 663
imp 664 16
all 665
imp 666 16
imp 667 16
imp 662 668
imp 669 16
imp 670 94
imp 671 16
imp 672 16
imp 658 673
imp 674 16
imp 675 16
all 676
imp 677 16
imp 678 16
all 679
imp 680 16
imp 44 681
imp 211 682
all 683
all 684
* 12 234
s 686
= 28 687
imp 688 16
all 689
imp 690 16
* 3 687
+ 692 1
= 297 693
imp 694 16
all 695
imp 696 16
imp 697 16
imp 691 698
imp 699 16
imp 700 148
imp 125 701
imp 685 702
imp 469 703
all 704
all 705
all 706
all 707
* 46 649
s 709
= 21 710
imp 711 16
all 712
imp 713 16
v n22
* 3 710
+ 716 0
= 715 717
imp 718 16
all 719
imp 720 16
imp 721 16
imp 714 722
imp 723 16
= 28 572
imp 725 16
all 726
imp 727 16
+ 578 1
= 577 729
imp 730 16
all 731
imp 732 16
imp 733 16
imp 728 734
imp 735 16
imp 736 94
imp 737 16
imp 738 16
imp 724 739
imp 740 16
imp 741 16
all 742
imp 743 16
imp 744 16
all 745
imp 746 16
imp 44 747
imp 26 748
all 749
all 750
* 12 297
s 752
= 28 753
imp 754 16
all 755
imp 756 16
* 3 753
+ 758 1
= 393 759
imp 760 16
all 761
imp 762 16
imp 763 16
imp 757 764
imp 765 16
imp 766 148
imp 125 767
imp 751 768
imp 19 769
all 770
all 771
all 772
all 773
all 774
* 46 715
s 776
= 21 777
imp 778 16
all 779
imp 780 16
v n23
* 3 777
+ 783 0
= 782 784
imp 785 16
all 786
imp 787 16
imp 788 16
imp 781 789
imp 790 16
= 649 73
imp 792 16
all 793
imp 794 16
imp 795 16
imp 70 796
imp 797 16
imp 798 94
imp 799 16
imp 800 16
imp 791 801
imp 802 16
imp 803 16
all 804
imp 805 16
imp 806 16
all 807
imp 808 16
imp 44 809
imp 26 810
all 811
all 812
* 12 393
s 814
= 28 815
imp 816 16
all 817
imp 818 16
* 3 815
+ 820 1
= 491 821
imp 822 16
all 823
imp 824 16
imp 825 16
imp 819 826
imp 827 16
imp 828 148
imp 125 829
imp 813 830
imp 19 831
all 832
all 833
all 834
all 835
all 836
all 837
* 46 782
s 839
= 21 840
imp 841 16
all 842
imp 843 16
v n24
* 3 840
+ 846 0
= 845 847
imp 848 16
all 849
imp 850 16
imp 851 16
imp 844 852
imp 853 16
imp 854 97
imp 855 16
imp 856 16
all 857
imp 858 16
imp 859 16
all 860
imp 861 16
imp 44 862
imp 26 863
all 864
all 865
* 12 491
s 867
= 28 868
imp 869 16
all 870
imp 871 16
* 3 868
+ 873 1
= 577 874
imp 875 16
all 876
imp 877 16
imp 878 16
imp 872 879
imp 880 16
imp 881 148
imp 125 882
imp 866 883
imp 19 884
all 885
all 886
all 887
all 888
all 889
all 890
all 891
v n25
= 893 56
imp 894 16
all 895
imp 896 16
imp 897 16
imp 53 898
imp 899 16
imp 900 97
imp 901 16
imp 902 16
all 903
imp 904 16
imp 905 16
all 906
imp 907 16
imp 44 908
imp 26 909
all 910
all 911
= 649 135
imp 913 16
all 914
imp 915 16
imp 916 16
imp 132 917
imp 918 16
imp 919 148
imp 125 920
imp 912 921
imp 19 922
all 923
all 924
all 925
all 926
all 927
all 928
all 929
all 930
hyp
mp 162 932 932
spec 161 64 933
spec 931 133 934
spec 892 126 935
spec 838 22 936
spec 775 207 937
spec 708 35 938
spec 642 14 939
spec 563 164 940
spec 465 1 941
spec 371 11 942
+ 173 206
= 944 207
spec 273 206 932
= 944 3
+ 173 173
+ 173 948
+ 173 949
+ 173 950
= 3 207
= 207 3
+ 950 173
= 954 3
+ 949 173
+ 173 956
= 957 271
= 956 3
+ 948 173
+ 173 960
= 961 271
+ 948 3
+ 173 271
= 963 964
+ 173 1
+ 966 3
+ 173 5
= 967 968
all 969
spec 9 173 932
spec 970 173 971
spec 965 173 972
refl 961
law 974
subst 962 960 949 973 975
+ 949 3
+ 173 963
= 977 978
spec 970 948 971
spec 979 173 980
subst 959 961 950 976 981
refl 957
law 983
subst 958 956 950 982 984
+ 950 3
+ 173 977
= 986 987
spec 970 949 971
spec 988 173 989
subst 955 957 951 985 990
s 950
= 3 954
+ 950 164
s 994
s 3
= 995 996
add0 950
law 998
refl 995
law 1000
subst 997 994 950 999 1001
addS 950 164
law 1003
subst 955 995 992 1002 1004
refl 954
law 1006
subst 993 954 992 1005 1007
= 207 996
= 206 3
s 949
= 3 956
+ 949 164
s 1013
= 1014 996
add0 949
law 1016
refl 1014
law 1018
subst 1015 1013 949 1017 1019
addS 949 164
law 1021
subst 959 1014 1011 1020 1022
refl 956
law 1024
subst 1012 956 1011 1023 1025
= 206 996
= 205 3
s 948
= 3 960
= 960 3
+ 948 164
s 1032
= 1033 996
add0 948
law 1035
refl 1033
law 1037
subst 1034 1032 948 1036 1038
addS 948 164
law 1040
subst 1031 1033 1029 1039 1041
refl 960
law 1043
subst 1030 960 1029 1042 1044
= 205 996
= 3 948
= 948 3
+ 173 164
s 1049
= 1050 996
add0 173
law 1052
refl 1050
law 1054
subst 1051 1049 173 1053 1055
addS 173 164
law 1057
subst 1048 1050 204 1056 1058
refl 948
law 1060
subst 1047 948 204 1059 1061
refl 205
law 1063
subst 1046 204 948 1062 1064
subst 1028 1029 960 1045 1065
subst 1028 960 949 973 1066
refl 206
law 1068
subst 1027 205 949 1067 1069
subst 1010 1011 956 1026 1070
subst 1010 956 950 982 1071
refl 207
law 1073
subst 1009 206 950 1072 1074
subst 953 992 954 1008 1075
subst 953 954 951 991 1076
subst 952 207 951 1077 1074
= 944 271
refl 944
law 1080
subst 1079 206 950 1072 1081
subst 947 951 207 1078 1082
mp 945 946 1083
intro 1084
mp 275 943 1085
mp 270 1086 932
mp 203 1087 932
mp 188 1088 932
mp 168 1089 932
refl 1
law 1091
subst 171 1 11 1090 1092
+ 3 47
= 45 1094
= 3 1
= 13 431
imp 1097 16
all 1098
imp 1099 16
+ 436 11
= 133 1101
imp 1102 16
all 1103
imp 1104 16
imp 1105 16
imp 1100 1106
imp 1107 16
* 173 116
s 1109
= 28 1110
imp 1111 16
all 1112
imp 1113 16
* 3 1110
+ 1115 1
= 14 1116
imp 1117 16
all 1118
imp 1119 16
imp 1120 16
imp 1114 1121
imp 1122 16
* 20 35
s 1124
= 28 1125
imp 1126 16
all 1127
imp 1128 16
* 3 1125
+ 1130 1
= 22 1131
imp 1132 16
all 1133
imp 1134 16
imp 1135 16
imp 1129 1136
imp 1137 16
imp 63 417
imp 1139 16
imp 1140 16
all 1141
imp 1142 16
imp 1143 16
all 1144
imp 1145 16
imp 1138 1146
imp 211 1147
all 1148
all 1149
* 20 22
s 1151
= 28 1152
imp 1153 16
all 1154
imp 1155 16
* 3 1152
+ 1157 1
= 126 1158
imp 1159 16
all 1160
imp 1161 16
imp 1162 16
imp 1156 1163
imp 1164 16
= 21 308
imp 1166 16
all 1167
imp 1168 16
+ 313 0
= 227 1170
imp 1171 16
all 1172
imp 1173 16
imp 1174 16
imp 1169 1175
imp 1176 16
imp 1177 515
imp 1178 16
imp 1179 16
all 1180
imp 1181 16
imp 1182 16
all 1183
imp 1184 16
imp 1165 1185
imp 211 1186
all 1187
all 1188
* 173 14
s 1190
= 21 1191
imp 1192 16
all 1193
imp 1194 16
* 3 1191
+ 1196 0
= 35 1197
imp 1198 16
all 1199
imp 1200 16
imp 1201 16
imp 1195 1202
imp 1203 16
* 173 133
s 1205
= 28 1206
imp 1207 16
all 1208
imp 1209 16
* 3 1206
+ 1211 1
= 64 1212
imp 1213 16
all 1214
imp 1215 16
imp 1216 16
imp 1210 1217
imp 1218 16
imp 1219 460
imp 1204 1220
imp 1189 1221
imp 275 1222
imp 243 601
imp 1224 16
imp 1225 16
all 1226
imp 1227 16
imp 1228 16
all 1229
imp 1230 16
imp 226 1231
imp 211 1232
all 1233
all 1234
= 28 175
imp 1236 16
all 1237
imp 1238 16
+ 180 1
= 71 1240
imp 1241 16
all 1242
imp 1243 16
imp 1244 16
imp 1239 1245
imp 1246 16
imp 1247 460
imp 203 1248
imp 1235 1249
imp 275 1250
all 1251
imp 306 673
imp 1253 16
imp 1254 16
all 1255
imp 1256 16
imp 1257 16
all 1258
imp 1259 16
imp 290 1260
imp 211 1261
all 1262
all 1263
* 12 22
s 1265
= 21 1266
imp 1267 16
all 1268
imp 1269 16
* 3 1266
+ 1271 0
= 126 1272
imp 1273 16
all 1274
imp 1275 16
imp 1276 16
imp 1270 1277
imp 1278 16
* 12 71
s 1280
= 28 1281
imp 1282 16
all 1283
imp 1284 16
* 3 1281
+ 1286 1
= 47 1287
imp 1288 16
all 1289
imp 1290 16
imp 1291 16
imp 1285 1292
imp 1293 16
imp 1294 148
imp 1279 1295
imp 1264 1296
imp 469 1297
all 1298
all 1299
= 71 37
imp 1301 16
all 1302
imp 1303 16
imp 1304 16
imp 34 1305
imp 1306 16
imp 402 739
imp 1308 16
imp 1309 16
all 1310
imp 1311 16
imp 1312 16
all 1313
imp 1314 16
imp 1307 1315
imp 211 1316
all 1317
all 1318
= 133 118
imp 1320 16
all 1321
imp 1322 16
imp 1323 16
imp 115 1324
imp 1325 16
* 12 47
s 1327
= 28 1328
imp 1329 16
all 1330
imp 1331 16
* 3 1328
+ 1333 1
= 54 1334
imp 1335 16
all 1336
imp 1337 16
imp 1338 16
imp 1332 1339
imp 1340 16
imp 1341 148
imp 1326 1342
imp 1319 1343
imp 469 1344
all 1345
all 1346
all 1347
= 28 644
imp 1349 16
all 1350
imp 1351 16
+ 650 1
= 649 1353
imp 1354 16
all 1355
imp 1356 16
imp 1357 16
imp 1352 1358
imp 1359 16
imp 1360 94
imp 1361 16
imp 1362 16
imp 500 1363
imp 1364 16
imp 1365 16
all 1366
imp 1367 16
imp 1368 16
all 1369
imp 1370 16
imp 44 1371
imp 211 1372
all 1373
all 1374
imp 125 558
imp 1375 1376
imp 469 1377
all 1378
all 1379
all 1380
all 1381
= 28 710
imp 1383 16
all 1384
imp 1385 16
+ 716 1
= 715 1387
imp 1388 16
all 1389
imp 1390 16
imp 1391 16
imp 1386 1392
imp 1393 16
imp 1394 94
imp 1395 16
imp 1396 16
imp 586 1397
imp 1398 16
imp 1399 16
all 1400
imp 1401 16
imp 1402 16
all 1403
imp 1404 16
imp 44 1405
imp 26 1406
all 1407
all 1408
imp 125 636
imp 1409 1410
imp 19 1411
all 1412
all 1413
all 1414
all 1415
all 1416
= 782 73
imp 1418 16
all 1419
imp 1420 16
imp 1421 16
imp 70 1422
imp 1423 16
imp 1424 94
imp 1425 16
imp 1426 16
imp 658 1427
imp 1428 16
imp 1429 16
all 1430
imp 1431 16
imp 1432 16
all 1433
imp 1434 16
imp 44 1435
imp 26 1436
all 1437
all 1438
imp 1439 702
imp 19 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1446
imp 724 97
imp 1448 16
imp 1449 16
all 1450
imp 1451 16
imp 1452 16
all 1453
imp 1454 16
imp 44 1455
imp 26 1456
all 1457
all 1458
imp 1459 768
imp 19 1460
all 1461
all 1462
all 1463
all 1464
all 1465
all 1466
all 1467
= 782 56
imp 1469 16
all 1470
imp 1471 16
imp 1472 16
imp 53 1473
imp 1474 16
imp 1475 97
imp 1476 16
imp 1477 16
all 1478
imp 1479 16
imp 1480 16
all 1481
imp 1482 16
imp 44 1483
imp 26 1484
all 1485
all 1486
= 491 135
imp 1488 16
all 1489
imp 1490 16
imp 1491 16
imp 132 1492
imp 1493 16
imp 1494 148
imp 125 1495
imp 1487 1496
imp 19 1497
all 1498
all 1499
all 1500
all 1501
all 1502
all 1503
all 1504
all 1505
spec 161 126 933
spec 1506 22 1507
spec 1468 64 1508
spec 1447 133 1509
spec 1417 207 1510
spec 1382 116 1511
spec 1348 45 1512
spec 1300 164 1513
spec 1252 3 1514
spec 1223 0 1515
mp 275 1516 1085
mp 1150 1517 932
mp 1123 1518 932
mp 1108 1519 932
mp 168 1520 932
refl 3
law 1522
subst 1096 3 0 1521 1523
subst 1095 0 3 1524 932
subst 170 11 1 1093 1525
intro 1526
+ 164 164
= 164 1528
spec 166 164 932
= 3 1528
add0 164
law 1532
refl 1528
law 1534
subst 1531 1528 164 1533 1535
mp 1529 1530 1536
intro 1537
mp 168 1527 1538
intro 1539
intro 1540
intro 1541
intro 1542
intro 1543
intro 1544
intro 1545
gen 1546
gen 1547
gen 1548
gen 1549
gen 1550
gen 1551
gen 1552
gen 1553
gen 1554
gen 1555
gen 1556
gen 1557
gen 1558
intro 1559
intro 1560
intro 932
mp 163 1561 1562
intro 1563
+ 2 996
+ 1 996
+ 0 1566
= 1565 1567
imp 7 1568
all 1569
+ 5 164
+ 3 164
+ 1 1572
= 1571 1573
ind 7
+ 2 164
= 1576 3
+ 0 3
= 2 1578
+ 1 164
= 3 1580
add0 3
law 1582
refl 1572
law 1584
subst 1581 1572 3 1583 1585
refl 5
law 1587
subst 1579 3 1572 1586 1588
add0 5
law 1590
subst 1577 5 1573 1589 1591
mp 1574 1575 1592
+ 11 0
+ 1594 27
= 1595 3
s 4
+ 1594 1
s 1598
= 1599 3
s 6
+ 11 2
s 1602
= 1603 3
s 5
+ 0 1605
s 2
+ 11 1607
+ 11 3
= 1608 1609
+ 0 27
= 3 1611
addS 1 3
law 1613
refl 1566
law 1615
subst 1612 1566 1605 1614 1616
refl 1606
law 1618
subst 1610 1605 1566 1617 1619
= 3 1608
addS 0 5
law 1622
subst 1621 1606 1601 1623 1619
subst 1604 1606 1567 1620 1624
= 1599 996
refl 1597
law 1627
subst 1626 4 6 932 1628
subst 1600 1601 1567 1625 1629
addS 2 3
law 1631
subst 1596 1597 1567 1630 1632
intro 1633
gen 1634
mp 1570 1593 1635
gen 1636
gen 1637
mp 10 1564 1638"
run_cmd PeanisMeta.Checked.install ``target ``certificate `FaulFixedSignedCell0Linked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((n7 = (n10 + n10)) → False)) → False) → (n8 = n9)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n6))) → False)) → False) → (((∀ n15 : Nat, ((n5 = ((n15 * (Nat.succ ((Nat.succ n13) * n6))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n2))) → False)) → False) → (((∀ n17 : Nat, ((n1 = ((n17 * (Nat.succ ((Nat.succ n13) * n2))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n4))) → False)) → False) → (((∀ n17 : Nat, ((n3 = ((n17 * (Nat.succ ((Nat.succ n13) * n4))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → (n14 = n15)) → (((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → False) → (n14 = n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n8))) → False)) → False) → (((∀ n15 : Nat, ((n7 = ((n15 * (Nat.succ ((Nat.succ n13) * n8))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n4))) → False)) → False) → (((∀ n17 : Nat, ((n3 = ((n17 * (Nat.succ ((Nat.succ n13) * n4))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n2))) → False)) → False) → (((∀ n17 : Nat, ((n1 = ((n17 * (Nat.succ ((Nat.succ n13) * n2))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → (n14 = n15)) → (((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → False) → (n14 = n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n13 : Nat, ((n1 = ((n13 * (Nat.succ ((Nat.succ 0) * n2))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ 0) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n13 : Nat, ((n5 = ((n13 * (Nat.succ ((Nat.succ 0) * n6))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n13 : Nat, ((n7 = ((n13 * (Nat.succ ((Nat.succ 0) * n8))) + n12)) → False)) → False) → False)) → False) → ((n9 = (n10 + n0)) → (n11 = (n12 + n0))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → ((∃ n10 : Nat, (n7 = (n10 + n10))) → (n8 = n9)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n6)))) ∧ (∃ n15 : Nat, (n5 = ((n15 * (Nat.succ ((Nat.succ n13) * n6))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n2)))) ∧ (∃ n17 : Nat, (n1 = ((n17 * (Nat.succ ((Nat.succ n13) * n2))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n4)))) ∧ (∃ n17 : Nat, (n3 = ((n17 * (Nat.succ ((Nat.succ n13) * n4))) + n16)))) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → (n14 = n15)) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → False) → (n14 = n16))))))))))) → ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n8)))) ∧ (∃ n15 : Nat, (n7 = ((n15 * (Nat.succ ((Nat.succ n13) * n8))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n4)))) ∧ (∃ n17 : Nat, (n3 = ((n17 * (Nat.succ ((Nat.succ n13) * n4))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n2)))) ∧ (∃ n17 : Nat, (n1 = ((n17 * (Nat.succ ((Nat.succ n13) * n2))) + n16)))) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → (n14 = n15)) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → False) → (n14 = n16))))))))))) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n13 : Nat, (n1 = ((n13 * (Nat.succ ((Nat.succ 0) * n2))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ 0) * n4))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n13 : Nat, (n5 = ((n13 * (Nat.succ ((Nat.succ 0) * n6))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n13 : Nat, (n7 = ((n13 * (Nat.succ ((Nat.succ 0) * n8))) + n12)))) → ((n9 = (n10 + n0)) → (n11 = (n12 + n0))))))))))))))))))))))) :=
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
end FaulFixedSignedCell0Linked
