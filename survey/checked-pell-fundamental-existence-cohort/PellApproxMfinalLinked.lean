import Replay

namespace PellApproxMfinalLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 2 2
= 4 10
imp 11 6
all 12
s 1
+ 14 2
v n1
* 1 16
s 17
= 15 18
imp 19 6
all 20
imp 21 6
* 2 18
+ 23 1
= 4 24
imp 25 6
all 26
imp 27 6
imp 28 6
imp 22 29
imp 30 6
s 4
+ 32 2
s 14
s 34
v n7
* 35 36
+ 37 14
* 38 38
* 38 39
* 38 40
s 41
= 33 42
imp 43 6
all 44
imp 45 6
s 16
+ 47 2
v n3
* 32 49
s 50
= 48 51
imp 52 6
all 53
imp 54 6
v n4
* 2 51
+ 57 16
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
* 16 34
s 66
+ 67 2
s 32
* 69 49
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 56 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 46 85
all 86
all 87
s 49
+ 89 2
v n5
* 35 91
+ 92 14
* 93 93
* 93 94
* 93 95
s 96
s 97
* 98 16
s 99
= 90 100
imp 101 6
all 102
imp 103 6
* 2 100
+ 105 49
= 4 106
imp 107 6
all 108
imp 109 6
imp 110 6
imp 104 111
imp 112 6
imp 113 6
imp 88 114
imp 115 6
imp 116 6
imp 31 117
imp 118 6
imp 119 6
all 120
imp 121 6
imp 122 6
all 123
imp 124 6
= 33 91
imp 126 6
all 127
imp 128 6
s 35
+ 37 130
* 16 131
s 132
+ 133 2
= 134 71
imp 135 6
all 136
imp 137 6
+ 76 132
= 56 139
imp 140 6
all 141
imp 142 6
imp 143 6
imp 138 144
imp 145 6
imp 65 146
imp 129 147
all 148
all 149
s 56
+ 151 2
* 89 16
s 153
= 152 154
imp 155 6
all 156
imp 157 6
* 2 154
+ 159 56
= 4 160
imp 161 6
all 162
imp 163 6
imp 164 6
imp 158 165
imp 166 6
imp 167 6
imp 150 168
imp 169 6
imp 170 6
imp 31 171
imp 172 6
imp 173 6
all 174
imp 175 6
imp 176 6
all 177
imp 178 6
imp 179 6
imp 125 180
imp 181 6
imp 182 6
all 183
imp 184 6
+ 4 2
* 56 56
* 14 56
+ 187 188
+ 189 14
* 49 49
* 190 191
= 186 192
imp 193 6
all 194
imp 195 6
+ 16 2
= 197 192
imp 198 6
all 199
imp 200 6
= 3 16
imp 202 6
all 203
imp 204 6
* 16 16
* 49 10
+ 207 1
= 206 208
imp 209 6
imp 205 210
imp 211 6
imp 212 6
imp 201 213
imp 214 6
imp 215 6
imp 196 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
all 222
imp 223 6
imp 185 224
imp 13 225
imp 9 226
all 227
all 228
= 3 49
imp 230 6
all 231
imp 232 6
* 4 10
+ 234 1
= 206 235
imp 236 6
imp 205 237
imp 238 6
= 15 4
imp 240 6
all 241
imp 242 6
imp 239 243
imp 233 244
all 245
all 246
all 247
= 197 4
imp 249 6
all 250
imp 251 6
imp 239 252
imp 233 253
all 254
all 255
all 256
imp 239 6
all 258
imp 259 6
= 186 49
imp 261 6
all 262
imp 263 6
* 91 10
+ 265 1
= 206 266
imp 267 6
imp 205 268
imp 269 6
imp 270 6
all 271
imp 272 6
+ 49 2
= 274 16
imp 275 6
all 276
imp 277 6
imp 273 278
all 279
imp 280 6
imp 212 281
imp 282 6
imp 283 6
imp 264 284
imp 285 6
imp 286 6
all 287
imp 288 6
imp 289 6
all 290
imp 291 6
imp 260 292
all 293
all 294
imp 243 284
imp 296 6
imp 297 6
imp 201 298
imp 299 6
imp 300 6
imp 196 301
imp 302 6
imp 303 6
all 304
imp 305 6
imp 306 6
all 307
imp 308 6
imp 185 309
imp 13 310
imp 9 311
all 312
all 313
imp 295 314
imp 257 315
imp 248 316
imp 229 317"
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
+ 39 1
= 96 17
imp 97 79
all 98
imp 99 79
* 1 1
= 17 101
imp 102 79
all 103
s 39
+ 105 1
* 39 5
s 107
= 106 108
imp 109 79
all 110
imp 111 79
* 1 108
+ 113 39
= 17 114
imp 115 79
all 116
imp 117 79
imp 118 79
imp 112 119
imp 120 79
s 17
+ 122 1
s 105
s 124
v n7
* 125 126
+ 127 105
* 128 128
* 128 129
* 128 130
s 131
= 123 132
imp 133 79
all 134
imp 135 79
* 122 76
s 137
= 7 138
imp 139 79
all 140
imp 141 79
v n4
* 1 138
+ 144 5
= 143 145
imp 146 79
all 147
imp 148 79
imp 149 79
imp 142 150
imp 151 79
* 5 124
s 153
+ 154 1
s 122
* 156 76
s 157
= 155 158
imp 159 79
all 160
imp 161 79
* 1 158
+ 163 153
= 143 164
imp 165 79
all 166
imp 167 79
imp 168 79
imp 162 169
imp 170 79
imp 152 171
imp 136 172
all 173
all 174
s 76
+ 176 1
v n5
* 125 178
+ 179 105
* 180 180
* 180 181
* 180 182
s 183
s 184
* 185 5
s 186
= 177 187
imp 188 79
all 189
imp 190 79
* 1 187
+ 192 76
= 17 193
imp 194 79
all 195
imp 196 79
imp 197 79
imp 191 198
imp 199 79
imp 200 79
imp 175 201
imp 202 79
imp 203 79
imp 121 204
imp 205 79
imp 206 79
all 207
imp 208 79
imp 209 79
all 210
imp 211 79
= 123 178
imp 213 79
all 214
imp 215 79
s 125
+ 127 217
* 5 218
s 219
+ 220 1
= 221 158
imp 222 79
all 223
imp 224 79
+ 163 219
= 143 226
imp 227 79
all 228
imp 229 79
imp 230 79
imp 225 231
imp 232 79
imp 152 233
imp 216 234
all 235
all 236
s 143
+ 238 1
* 176 5
s 240
= 239 241
imp 242 79
all 243
imp 244 79
* 1 241
+ 246 143
= 17 247
imp 248 79
all 249
imp 250 79
imp 251 79
imp 245 252
imp 253 79
imp 254 79
imp 237 255
imp 256 79
imp 257 79
imp 121 258
imp 259 79
imp 260 79
all 261
imp 262 79
imp 263 79
all 264
imp 265 79
imp 266 79
imp 212 267
imp 268 79
imp 269 79
all 270
imp 271 79
* 143 143
* 105 143
+ 273 274
+ 275 105
* 76 76
* 276 277
= 25 278
imp 279 79
all 280
imp 281 79
= 8 278
imp 283 79
all 284
imp 285 79
= 96 5
imp 287 79
all 288
imp 289 79
* 5 5
* 76 101
+ 292 39
= 291 293
imp 294 79
imp 290 295
imp 296 79
imp 297 79
imp 286 298
imp 299 79
imp 300 79
imp 282 301
imp 302 79
imp 303 79
all 304
imp 305 79
imp 306 79
all 307
imp 308 79
imp 272 309
imp 104 310
imp 100 311
all 312
all 313
imp 314 314
* 17 101
+ 316 39
= 291 317
imp 318 79
imp 290 319
imp 320 79
imp 321 79
all 322
imp 323 79
= 25 76
imp 325 79
all 326
imp 327 79
* 178 101
+ 329 39
= 291 330
imp 331 79
imp 290 332
imp 333 79
imp 334 79
all 335
imp 336 79
imp 337 90
all 338
imp 339 79
imp 297 340
imp 341 79
imp 342 79
imp 328 343
imp 344 79
imp 345 79
all 346
imp 347 79
imp 348 79
all 349
imp 350 79
imp 324 351
all 352
all 353
imp 354 354
= 96 76
imp 356 79
all 357
imp 358 79
= 8 17
imp 360 79
all 361
imp 362 79
imp 321 363
imp 359 364
all 365
all 366
all 367
imp 368 368
= 106 17
imp 370 79
all 371
imp 372 79
imp 321 373
imp 359 374
all 375
all 376
all 377
imp 378 378
= 76 101
imp 380 79
all 381
v n8
* 125 383
+ 384 105
* 385 385
* 385 386
* 385 387
s 388
= 123 389
imp 390 79
all 391
imp 392 79
imp 393 172
all 394
all 395
v n6
* 125 397
+ 398 105
* 399 399
* 399 400
* 399 401
s 402
s 403
* 404 5
s 405
= 177 406
imp 407 79
all 408
imp 409 79
* 1 406
+ 411 76
= 17 412
imp 413 79
all 414
imp 415 79
imp 416 79
imp 410 417
imp 418 79
imp 419 79
imp 396 420
imp 421 79
imp 422 79
imp 121 423
imp 424 79
imp 425 79
all 426
imp 427 79
imp 428 79
all 429
imp 430 79
+ 384 217
* 5 432
s 433
+ 434 1
= 435 158
imp 436 79
all 437
imp 438 79
+ 163 433
= 143 440
imp 441 79
all 442
imp 443 79
imp 444 79
imp 439 445
imp 446 79
imp 152 447
imp 216 448
all 449
all 450
imp 451 255
imp 452 79
imp 453 79
imp 121 454
imp 455 79
imp 456 79
all 457
imp 458 79
imp 459 79
all 460
imp 461 79
imp 462 79
imp 431 463
imp 464 79
imp 465 79
all 466
imp 467 79
* 178 178
* 105 178
+ 469 470
+ 471 105
* 472 277
= 25 473
imp 474 79
all 475
imp 476 79
= 8 473
imp 478 79
all 479
imp 480 79
* 143 101
+ 482 39
= 291 483
imp 484 79
imp 290 485
imp 486 79
imp 487 79
imp 481 488
imp 489 79
imp 490 79
imp 477 491
imp 492 79
imp 493 79
all 494
imp 495 79
imp 496 79
all 497
imp 498 79
imp 468 499
imp 382 500
imp 359 501
hyp
mp 314 503 503
spec 313 5 504
spec 502 1 505
mp 100 506 503
mp 104 507 503
mp 272 508 503
* 472 273
= 25 510
imp 511 79
all 512
imp 513 79
= 8 510
imp 515 79
all 516
imp 517 79
* 397 101
+ 519 39
= 291 520
imp 521 79
imp 290 522
imp 523 79
imp 524 79
all 525
imp 526 79
imp 527 90
all 528
imp 529 79
imp 487 530
imp 531 79
imp 532 79
imp 373 533
imp 534 79
imp 535 79
imp 518 536
imp 537 79
imp 538 79
imp 514 539
imp 540 79
imp 541 79
all 542
imp 543 79
imp 544 79
all 545
imp 546 79
* 397 397
* 105 397
+ 548 549
+ 550 105
* 551 469
= 25 552
imp 553 79
all 554
imp 555 79
= 8 552
imp 557 79
all 558
imp 559 79
* 126 101
+ 561 39
= 291 562
imp 563 79
imp 290 564
imp 565 79
imp 566 79
all 567
imp 568 79
imp 569 90
all 570
imp 571 79
imp 334 572
imp 573 79
imp 574 79
imp 373 575
imp 576 79
imp 577 79
imp 560 578
imp 579 79
imp 580 79
imp 556 581
imp 582 79
imp 583 79
all 584
imp 585 79
imp 586 79
all 587
imp 588 79
= 25 143
imp 590 79
all 591
imp 592 79
imp 593 575
imp 594 79
imp 595 79
all 596
imp 597 79
imp 598 79
all 599
* 17 17
= 601 483
imp 602 79
imp 290 603
imp 604 79
imp 605 79
all 606
imp 607 79
* 383 101
+ 609 39
= 291 610
imp 611 79
imp 290 612
imp 613 79
imp 614 79
all 615
imp 616 79
imp 617 90
all 618
imp 619 79
imp 524 620
imp 621 79
imp 622 79
imp 328 623
imp 624 79
imp 625 79
all 626
imp 627 79
imp 628 79
all 629
imp 630 79
imp 337 631
mp 354 503 503
spec 353 76 633
spec 632 5 634
spec 606 1 503
mp 290 503 503
mp 294 637 503
intro 638
mp 297 636 639
intro 640
mp 608 635 641
* 126 126
* 105 126
+ 643 644
+ 645 105
* 646 548
= 25 647
imp 648 79
all 649
imp 650 79
= 8 647
imp 652 79
all 653
imp 654 79
imp 373 623
imp 656 79
imp 657 79
imp 655 658
imp 659 79
imp 660 79
imp 651 661
imp 662 79
imp 663 79
all 664
imp 665 79
imp 666 79
all 667
imp 668 79
* 383 383
* 105 383
+ 670 671
+ 672 105
* 673 643
= 25 674
imp 675 79
all 676
imp 677 79
= 8 674
imp 679 79
all 680
imp 681 79
v n9
* 683 101
+ 684 39
= 291 685
imp 686 79
imp 290 687
imp 688 79
imp 689 79
all 690
imp 691 79
imp 692 90
all 693
imp 694 79
imp 566 695
imp 696 79
imp 697 79
imp 373 698
imp 699 79
imp 700 79
imp 682 701
imp 702 79
imp 703 79
imp 678 704
imp 705 79
imp 706 79
all 707
imp 708 79
imp 709 79
all 710
imp 711 79
= 77 647
imp 713 79
all 714
imp 715 79
= 106 76
imp 717 79
all 718
imp 719 79
= 601 520
imp 721 79
imp 290 722
imp 723 79
+ 143 1
= 725 5
imp 726 79
all 727
imp 728 79
imp 617 729
all 730
imp 731 79
imp 724 732
imp 733 79
imp 734 79
imp 720 735
imp 736 79
imp 737 79
imp 655 738
imp 739 79
imp 740 79
imp 716 741
imp 742 79
imp 743 79
all 744
imp 745 79
spec 710 5 503
spec 744 1 503
mp 556 503 503
imp 90 86
imp 328 750
spec 94 1 503
spec 93 5 752
spec 751 510 753
= 96 397
imp 755 79
all 756
imp 757 79
= 96 126
imp 759 79
all 760
imp 761 79
= 8 76
imp 763 79
all 764
imp 765 79
imp 724 766
imp 762 767
= 96 383
imp 769 79
all 770
imp 771 79
imp 566 363
imp 772 773
all 774
mp 368 503 503
spec 367 178 776
spec 775 5 777
spec 768 1 778
mp 758 779 503
mp 334 780 503
mp 363 754 781
mp 556 782 503
mp 560 503 783
imp 724 720
imp 762 785
imp 566 373
imp 772 787
all 788
mp 378 503 503
spec 377 178 790
spec 789 5 791
spec 786 1 792
mp 758 793 503
mp 334 794 503
mp 373 503 795
mp 334 503 503
mp 571 797 503
intro 798
mp 574 796 799
intro 800
mp 577 784 801
intro 802
mp 580 749 803
intro 804
mp 583 748 805
intro 806
mp 746 747 807
intro 808
intro 809
= 725 552
imp 811 79
all 812
imp 813 79
= 77 178
imp 815 79
all 816
imp 817 79
+ 178 1
= 819 5
imp 820 79
all 821
imp 822 79
imp 823 90
imp 818 824
= 725 17
imp 826 79
all 827
imp 828 79
imp 86 729
imp 829 830
all 831
spec 94 5 503
spec 832 76 833
spec 825 510 834
mp 593 835 503
mp 814 836 503
mp 556 810 837
intro 838
mp 571 503 503
intro 840
intro 841
mp 573 503 842
intro 843
dne 844
mp 571 839 845
intro 846
intro 797
intro 848
mp 573 503 849
intro 850
dne 851
mp 334 847 852
intro 853
mp 574 503 503
intro 855
intro 856
mp 594 503 857
intro 858
dne 859
mp 574 854 860
intro 861
mp 593 503 503
intro 863
intro 864
mp 594 503 865
intro 866
dne 867
mp 593 862 868
intro 869
mp 595 870 503
mp 712 503 871
intro 872
gen 873
mp 597 503 874
intro 875
dne 876
mp 669 503 877
intro 878
gen 879
mp 600 642 880
intro 881
dne 882
intro 883
mp 294 503 503
intro 885
intro 886
mp 296 503 887
intro 888
dne 889
mp 294 884 890
intro 891
intro 637
intro 893
mp 296 503 894
intro 895
dne 896
mp 290 892 897
intro 898
mp 297 503 503
intro 900
intro 901
mp 299 503 902
intro 903
dne 904
mp 297 899 905
intro 906
mp 286 503 503
intro 908
intro 909
mp 299 503 910
intro 911
dne 912
mp 286 907 913
intro 914
mp 300 503 503
intro 916
intro 917
mp 302 503 918
intro 919
dne 920
mp 300 915 921
intro 922
mp 282 503 503
intro 924
intro 925
mp 302 503 926
intro 927
dne 928
mp 282 923 929
intro 930
mp 303 931 503
mp 589 503 932
intro 933
gen 934
mp 305 503 935
intro 936
dne 937
mp 547 503 938
intro 939
gen 940
mp 308 509 941
intro 942
dne 943
intro 944
intro 945
intro 946
gen 947
gen 948
intro 949
intro 950
intro 951
intro 952
intro 953
intro 503
mp 379 954 955
intro 956
mp 369 957 955
intro 958
mp 355 959 955
intro 960
mp 315 961 955
intro 962
= 819 76
imp 964 79
all 965
imp 966 79
+ 143 8
= 968 17
spec 965 8 503
+ 178 18
= 971 1
= 1 76
+ 143 5
= 1 974
refl 77
law 976
subst 975 77 17 503 977
refl 17
law 979
subst 973 17 77 978 980
= 971 13
= 1 143
+ 178 17
= 1 984
refl 974
law 986
subst 985 974 76 503 987
refl 76
law 989
subst 983 76 974 988 990
+ 5 143
+ 1 992
+ 974 1
+ 984 5
= 1 995
= 995 1
+ 992 1
+ 17 178
+ 999 5
= 1000 1
+ 1 143
+ 5 1002
+ 76 8
+ 5 77
= 1004 1005
all 1006
spec 34 5 503
spec 1007 1 1008
spec 32 143 1009
+ 5 725
+ 178 5
+ 17 1012
= 1013 25
+ 1 178
= 819 1015
spec 15 143 503
spec 1016 1 1017
refl 1011
law 1019
subst 1014 725 1002 1018 1020
+ 999 1
+ 17 819
= 1022 1023
+ 76 5
+ 1025 1
= 1026 1004
all 1027
spec 23 5 503
spec 1028 143 1029
spec 1024 1 1030
subst 1001 1011 1003 1021 1031
subst 1001 1003 993 1010 1032
= 995 13
spec 1016 5 1017
refl 994
law 1036
subst 1034 974 992 1035 1037
subst 997 998 993 1033 1038
subst 996 994 993 1039 1037
+ 143 13
+ 5 17
+ 178 1042
= 1043 1
+ 1 974
+ 5 984
= 1046 8
refl 1045
law 1048
subst 1047 974 992 1035 1049
+ 178 8
+ 5 819
= 1051 1052
+ 397 8
+ 397 1
+ 5 1055
= 1054 1056
all 1057
spec 34 143 503
spec 1058 1 1059
spec 1053 5 1060
subst 1044 1045 993 1050 1061
= 971 819
+ 1 17
= 25 1064
spec 15 5 503
spec 1065 1 1066
refl 968
law 1068
subst 1063 8 13 1067 1069
subst 972 1041 993 1062 1070
subst 972 993 994 1040 1071
subst 982 974 76 991 1072
subst 972 77 17 981 1073
mp 969 970 1074
intro 1075
mp 967 503 1076
intro 1077
gen 1078
mp 81 503 1079
intro 1080
dne 1081
mp 829 503 1082
intro 1083
gen 1084
mp 81 503 1085
intro 1086
dne 1087
intro 1088
intro 1089
gen 1090
gen 1091
gen 1092
mp 95 963 1093
intro 1094
s 1
* 57 1096
* 5 1096
* 17 1098
= 1097 1099
imp 72 1100
all 1101
* 47 0
* 1 0
* 5 1104
= 1103 1105
ind 72
* 57 0
= 1108 1
= 0 1
* 5 0
* 17 0
= 1112 58
= 1 1111
mul0 1
law 1115
refl 1104
law 1117
subst 1114 1104 0 1116 1118
refl 1111
law 1120
subst 1113 0 1104 1119 1121
= 1 1112
mul0 5
law 1124
subst 1123 1111 0 1125 1121
subst 1110 1111 1105 1122 1126
mul0 47
law 1128
subst 1109 0 1105 1127 1129
mp 1106 1107 1130
* 76 17
* 1132 6
= 1133 1
+ 70 57
* 1132 5
+ 1136 1132
= 1137 1
+ 71 57
* 76 57
+ 1140 1132
= 1141 1
+ 47 5
* 17 1143
+ 57 17
* 76 1145
* 76 1
= 1146 1147
* 17 6
= 1 1149
mulS 5 1
law 1151
refl 1098
law 1153
subst 1150 1098 1143 1152 1154
refl 1144
law 1156
subst 1148 1143 1098 1155 1157
= 1 1146
+ 57 1
* 76 1160
+ 1140 1147
= 1161 1162
* 143 8
* 143 5
* 143 1
+ 1165 1166
= 1164 1167
all 1168
spec 62 17 503
spec 1169 47 1170
spec 1163 5 1171
subst 1159 1144 1139 1172 1157
subst 1142 1144 1099 1158 1173
+ 1 1132
= 1137 1175
refl 1135
law 1177
subst 1176 70 71 503 1178
subst 1138 1139 1099 1174 1179
mulS 57 1
law 1181
subst 1134 1135 1099 1180 1182
intro 1183
gen 1184
mp 1102 1131 1185
gen 1186
gen 1187
mp 75 1095 1188
intro 1189
+ 76 17
* 1191 5
= 1192 1
* 1 18
* 5 1191
= 1195 1
* 1 17
+ 1197 52
* 5 76
* 5 17
+ 1199 1200
= 1201 1
+ 58 52
* 76 5
+ 1204 1200
+ 1204 1
= 1205 1206
spec 54 1 503
spec 53 5 1208
refl 1203
law 1210
subst 1207 52 47 1209 1211
+ 1 1200
= 1201 1213
spec 53 17 1208
refl 1198
law 1216
subst 1214 1197 58 1215 1217
subst 1202 1203 65 1212 1218
* 5 77
+ 1199 47
= 1220 1221
spec 62 1 503
spec 61 17 1223
spec 1222 5 1224
subst 1196 1198 65 1219 1225
* 1191 1
* 1 1191
= 1227 1228
spec 54 18 503
spec 1229 1 1230
subst 1193 1194 65 1226 1231
gen 1232
gen 1233
gen 1234
mp 69 1190 1235
intro 1236
+ 5 1096
* 17 1238
* 17 1096
+ 57 1240
= 1239 1241
imp 60 1242
all 1243
+ 1 0
* 5 1245
+ 47 1111
= 1246 1247
ind 60
+ 5 0
* 17 1250
= 1251 1
= 57 1
+ 47 0
+ 57 0
= 1255 1160
refl 1254
law 1257
subst 1256 0 1111 1126 1258
= 1 1255
add0 47
law 1261
subst 1260 1254 47 1262 1258
subst 1253 1254 1247 1259 1263
= 1251 58
add0 1
law 1266
refl 1246
law 1268
subst 1265 1245 1 1267 1269
subst 1252 47 1247 1264 1270
mp 1248 1249 1271
+ 17 6
* 76 1273
= 1274 1
* 17 9
s 18
* 76 1277
= 1278 1
+ 56 17
* 76 18
+ 1281 76
= 1282 1
+ 59 17
+ 1132 1204
+ 1285 76
= 1286 1
+ 58 17
+ 57 1288
+ 1204 76
+ 1132 1290
+ 1132 1
= 1291 1292
* 76 6
= 1 1294
mulS 17 1
law 1296
refl 1240
law 1298
subst 1295 1240 1288 1297 1299
refl 1289
law 1301
subst 1293 1288 1240 1300 1302
+ 1285 1
+ 1132 1206
= 1304 1305
* 143 76
+ 1307 5
+ 1308 1
+ 1307 8
= 1309 1310
all 1311
spec 23 57 503
spec 1312 58 1313
spec 1306 17 1314
subst 1287 1289 1241 1303 1315
+ 1 76
= 1282 1317
refl 1280
law 1319
subst 1318 56 59 503 1320
subst 1283 1284 1241 1316 1321
mulS 17 8
law 1323
subst 1279 1280 1241 1322 1324
= 1274 1147
addS 5 1
law 1327
refl 1239
law 1329
subst 1326 1238 9 1328 1330
subst 1275 1276 1241 1325 1331
intro 1332
gen 1333
mp 1244 1272 1334
gen 1335
gen 1336
mp 63 1237 1337
intro 1338
* 1096 5
= 1098 1340
imp 53 1341
all 1342
= 1104 36
ind 53
= 1111 1
* 0 5
= 1 1347
spec 37 1 503
refl 36
law 1350
subst 1348 36 0 1349 1351
subst 1346 0 36 1352 1116
mp 1344 1345 1353
= 1149 1
= 1145 1
+ 52 5
* 6 17
= 1 1358
spec 50 1 503
spec 49 5 1360
refl 1340
law 1362
subst 1359 1340 1357 1361 1363
= 1145 1064
refl 1143
law 1366
subst 1365 47 52 503 1367
subst 1356 1357 1340 1364 1368
subst 1355 1143 1340 1369 1152
intro 1370
gen 1371
mp 1343 1354 1372
gen 1373
mp 55 1339 1374
intro 1375
* 6 1096
+ 1098 1096
= 1377 1378
imp 49 1379
all 1380
* 1096 0
+ 1104 0
= 1382 1383
ind 49
* 6 0
= 1386 1
+ 1111 0
= 1 1388
add0 1104
law 1390
refl 1383
law 1392
subst 1389 1383 1104 1391 1393
subst 1110 1104 1383 1394 1119
mul0 1096
law 1396
subst 1387 0 1383 1395 1397
mp 1384 1385 1398
* 122 6
= 1400 1
+ 46 6
* 122 5
+ 1403 122
= 1404 1
+ 48 6
+ 57 5
+ 1407 122
= 1408 1
+ 48 5
s 1410
+ 1407 17
s 1412
= 1413 1
+ 1143 1
s 1415
+ 1145 5
s 1417
= 1418 1
+ 1143 1096
+ 1145 6
+ 1 6
= 1421 1422
refl 1420
law 1424
subst 1423 1143 1098 1155 1425
= 1 1421
addS 1143 1
law 1428
subst 1427 1420 1416 1429 1425
subst 1419 1420 1378 1426 1430
= 1413 1096
+ 1407 1
+ 1160 5
= 1433 1434
+ 1132 5
+ 1436 1
+ 1292 5
= 1437 1438
all 1439
spec 29 47 503
spec 1440 1 1441
spec 1435 5 1442
refl 1411
law 1444
subst 1432 1410 1415 1443 1445
subst 1414 1416 1378 1431 1446
addS 48 5
law 1448
subst 1409 1411 1378 1447 1449
+ 1 122
= 1404 1451
refl 1402
law 1453
subst 1452 46 48 503 1454
subst 1405 1406 1378 1450 1455
mulS 6 1
law 1457
subst 1401 1402 1378 1456 1458
intro 1459
gen 1460
mp 1381 1399 1461
gen 1462
mp 51 1376 1463
intro 1464
* 39 1096
= 1466 1096
imp 44 1467
all 1468
* 39 0
= 1470 0
ind 44
mul0 39
law 1473
mp 1471 1472 1474
* 39 6
= 1476 1
+ 43 39
+ 107 39
= 1479 1
+ 43 0
s 1481
+ 107 0
s 1483
= 1484 1
s 43
= 108 1096
refl 1486
law 1488
subst 1487 43 1 503 1489
= 1484 1096
add0 43
law 1492
refl 1482
law 1494
subst 1491 1481 43 1493 1495
subst 1485 1486 1096 1490 1496
addS 43 0
law 1498
subst 1480 1482 1096 1497 1499
mulS 39 1
law 1501
subst 1477 1478 1096 1500 1502
intro 1503
gen 1504
mp 1469 1475 1505
mp 45 1465 1506
intro 1507
* 5 39
= 1509 1
+ 1104 1
+ 1111 5
= 1512 1
spec 3 1 503
= 1512 13
refl 1511
law 1516
subst 1515 1104 0 1116 1517
subst 1513 2 1 1514 1518
mulS 1 0
law 1520
subst 1510 1511 1 1519 1521
gen 1522
mp 42 1508 1523
intro 1524
* 0 1096
= 1526 0
imp 37 1527
all 1528
* 0 0
= 1530 0
ind 37
mul0 0
law 1533
mp 1531 1532 1534
* 0 6
= 1536 1
+ 36 0
+ 1347 0
= 1539 1
add0 36
law 1541
subst 1540 36 0 503 1542
mulS 0 1
law 1544
subst 1537 1538 0 1543 1545
intro 1546
gen 1547
mp 1529 1535 1548
mp 38 1525 1549
intro 1550
+ 76 18
= 1552 1
+ 1191 5
= 1554 1
+ 1042 1
+ 17 76
+ 1557 1
+ 17 77
= 1558 1559
spec 1028 17 1029
spec 1560 1 1561
= 1554 13
= 77 1317
spec 15 17 503
spec 1564 5 1565
refl 19
law 1567
subst 1563 18 1042 1566 1568
subst 1555 1556 31 1562 1569
= 1 1554
+ 1191 1
+ 76 25
= 1572 1573
= 994 968
all 1575
spec 23 17 503
spec 1576 5 1577
spec 1574 1 1578
subst 1571 19 20 1579 1568
subst 1553 19 31 1570 1580
gen 1581
gen 1582
gen 1583
mp 35 1551 1584
intro 1585
+ 17 13
+ 1025 17
= 1 1588
spec 1576 1 1577
spec 1027 5 1590
refl 26
law 1592
subst 1589 26 1587 1591 1593
= 1552 77
refl 20
law 1596
subst 1595 8 13 1067 1597
subst 1553 1587 26 1594 1598
subst 1555 20 26 1599 1579
gen 1600
gen 1601
gen 1602
mp 30 1586 1603
intro 1604
+ 18 1096
+ 17 1238
= 1606 1607
imp 21 1608
all 1609
+ 8 0
+ 5 1245
= 1611 1612
ind 21
+ 18 0
= 1615 1
= 18 25
= 1 1250
refl 1245
law 1619
subst 1618 1245 1 1267 1620
refl 8
law 1622
subst 1617 1 1245 1621 1623
add0 8
law 1625
subst 1616 8 1612 1624 1626
mp 1613 1614 1627
+ 1191 6
= 1629 1
s 19
s 1554
= 1632 1
s 20
s 1552
= 1635 1
+ 17 9
+ 76 1277
= 1638 77
= 1 1273
refl 1238
law 1641
subst 1640 1238 9 1328 1642
refl 1637
law 1644
subst 1639 9 1238 1643 1645
= 1 1638
addS 17 8
law 1648
subst 1647 1637 1634 1649 1645
subst 1636 1637 1607 1646 1650
= 1632 1096
refl 1631
law 1653
subst 1652 19 20 503 1654
subst 1633 1634 1607 1651 1655
addS 18 1
law 1657
subst 1630 1631 1607 1656 1658
intro 1659
gen 1660
mp 1610 1628 1661
gen 1662
gen 1663
mp 24 1605 1664
intro 1665
+ 1096 5
= 1238 1667
imp 14 1668
all 1669
= 1245 2
ind 14
= 1250 1
+ 0 5
= 1 1674
refl 2
law 1676
subst 1675 2 1 1514 1677
subst 1673 1 2 1678 1267
mp 1671 1672 1679
= 1273 1
= 1277 1
s 13
+ 6 17
= 1 1684
spec 11 1 503
spec 10 5 1686
refl 1667
law 1688
subst 1685 1667 1683 1687 1689
= 1277 1096
refl 9
law 1692
subst 1691 8 13 503 1693
subst 1682 1683 1667 1690 1694
subst 1681 9 1667 1695 1328
intro 1696
gen 1697
mp 1670 1680 1698
gen 1699
mp 16 1666 1700
intro 1701
+ 6 1096
s 1238
= 1703 1704
imp 10 1705
all 1706
+ 1096 0
s 1245
= 1708 1709
ind 10
+ 6 0
= 1712 1
= 6 1096
refl 1096
law 1715
subst 1714 1 1245 1621 1716
add0 1096
law 1718
subst 1713 1096 1709 1717 1719
mp 1710 1711 1720
+ 122 6
= 1722 1
s 7
+ 122 5
s 1725
= 1726 1
s 9
s 1277
= 1729 1096
refl 1728
law 1731
subst 1730 9 1238 1643 1732
= 1726 1096
refl 1724
law 1735
subst 1734 7 9 503 1736
subst 1727 1728 1704 1733 1737
addS 6 1
law 1739
subst 1723 1724 1704 1738 1740
intro 1741
gen 1742
mp 1707 1721 1743
gen 1744
mp 12 1702 1745
intro 1746
+ 0 1096
= 1748 1096
imp 3 1749
all 1750
+ 0 0
= 1752 0
ind 3
add0 0
law 1755
mp 1753 1754 1756
+ 0 6
= 1758 1
s 2
s 1674
= 1761 1096
refl 1760
law 1763
subst 1762 2 1 503 1764
addS 0 1
law 1766
subst 1759 1760 1096 1765 1767
intro 1768
gen 1769
mp 1751 1757 1770
mp 4 1747 1771"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellApproxMfinalLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((n4 * n4) = ((n0 * (n5 * n5)) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((n4 * n4) = ((n0 * (n5 * n5)) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → ((∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)))))))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, ((n2 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n4 : Nat, ((n3 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ ((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0)))) → (∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0)))) → (∃ n3 : Nat, ((n2 + n3) = n1))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, ((n2 + n4) = n1)) ∧ (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ ((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0)))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) ∧ ((n4 * n4) = ((n0 * (n5 * n5)) + (Nat.succ 0))))) → (∃ n5 : Nat, ((n2 + n5) = n4))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → ((∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)))))))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, ((n2 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n4 : Nat, ((n3 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ ((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0)))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) ∧ ((n4 * n4) = ((n0 * (n5 * n5)) + (Nat.succ 0))))) → (∃ n5 : Nat, ((n2 + n5) = n4))))))))))))))))))) :=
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
end PellApproxMfinalLinked
