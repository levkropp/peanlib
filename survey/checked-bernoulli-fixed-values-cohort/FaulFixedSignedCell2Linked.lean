import Replay

namespace FaulFixedSignedCell2Linked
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
* 158 56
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
* 158 118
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
* 158 27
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
* 158 108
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
s 160
* 327 0
* 327 10
+ 329 63
= 328 330
* 327 18
* 327 2
+ 333 63
= 332 334
imp 331 335
imp 326 336
imp 311 337
imp 296 338
imp 281 339
imp 265 340
imp 223 341
all 342
all 343
all 344
all 345
all 346
all 347
all 348
all 349
all 350
all 351
all 352
all 353
all 354
imp 154 355"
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
s 164
s 165
= 166 81
imp 167 16
all 168
imp 169 16
s 166
s 171
s 172
s 173
* 174 3
* 174 1
+ 176 47
= 175 177
= 3 0
+ 46 3
* 171 64
s 181
= 180 182
imp 183 16
all 184
imp 185 16
* 3 182
+ 187 45
= 71 188
imp 189 16
all 190
imp 191 16
imp 192 16
imp 186 193
imp 194 16
* 171 35
s 196
= 21 197
imp 198 16
all 199
imp 200 16
* 3 197
+ 202 0
= 22 203
imp 204 16
all 205
imp 206 16
imp 207 16
imp 201 208
imp 209 16
= 21 173
imp 211 16
all 212
imp 213 16
* 20 126
s 215
= 28 216
imp 217 16
all 218
imp 219 16
* 3 216
+ 221 1
= 133 222
imp 223 16
all 224
imp 225 16
imp 226 16
imp 220 227
imp 228 16
v n15
* 46 230
s 231
= 21 232
imp 233 16
all 234
imp 235 16
v n16
* 3 232
+ 238 0
= 237 239
imp 240 16
all 241
imp 242 16
imp 243 16
imp 236 244
imp 245 16
= 28 49
imp 247 16
all 248
imp 249 16
+ 55 1
= 54 251
imp 252 16
all 253
imp 254 16
imp 255 16
imp 250 256
imp 257 16
imp 258 94
imp 259 16
imp 260 16
imp 246 261
imp 262 16
imp 263 16
all 264
imp 265 16
imp 266 16
all 267
imp 268 16
imp 229 269
imp 214 270
all 271
all 272
+ 171 3
= 274 173
imp 275 16
all 276
imp 277 16
* 20 133
s 279
= 28 280
imp 281 16
all 282
imp 283 16
* 3 280
+ 285 1
= 64 286
imp 287 16
all 288
imp 289 16
imp 290 16
imp 284 291
imp 292 16
* 46 237
s 294
= 21 295
imp 296 16
all 297
imp 298 16
v n17
* 3 295
+ 301 0
= 300 302
imp 303 16
all 304
imp 305 16
imp 306 16
imp 299 307
imp 308 16
* 46 54
s 310
= 28 311
imp 312 16
all 313
imp 314 16
* 3 311
+ 316 1
= 230 317
imp 318 16
all 319
imp 320 16
imp 321 16
imp 315 322
imp 323 16
imp 324 94
imp 325 16
imp 326 16
imp 309 327
imp 328 16
imp 329 16
all 330
imp 331 16
imp 332 16
all 333
imp 334 16
imp 293 335
imp 214 336
all 337
all 338
* 171 22
s 340
= 13 341
imp 342 16
all 343
imp 344 16
* 3 341
+ 346 11
= 126 347
imp 348 16
all 349
imp 350 16
imp 351 16
imp 345 352
imp 353 16
* 171 71
s 355
= 28 356
imp 357 16
all 358
imp 359 16
* 3 356
+ 361 1
= 47 362
imp 363 16
all 364
imp 365 16
imp 366 16
imp 360 367
imp 368 16
imp 170 89
imp 369 370
imp 354 371
imp 339 372
imp 278 373
* 20 64
s 375
= 28 376
imp 377 16
all 378
imp 379 16
* 3 376
+ 381 1
= 71 382
imp 383 16
all 384
imp 385 16
imp 386 16
imp 380 387
imp 388 16
* 46 300
s 390
= 21 391
imp 392 16
all 393
imp 394 16
v n18
* 3 391
+ 397 0
= 396 398
imp 399 16
all 400
imp 401 16
imp 402 16
imp 395 403
imp 404 16
= 28 232
imp 406 16
all 407
imp 408 16
+ 238 1
= 237 410
imp 411 16
all 412
imp 413 16
imp 414 16
imp 409 415
imp 416 16
imp 417 94
imp 418 16
imp 419 16
imp 405 420
imp 421 16
imp 422 16
all 423
imp 424 16
imp 425 16
all 426
imp 427 16
imp 389 428
imp 214 429
all 430
all 431
* 171 126
s 433
= 21 434
imp 435 16
all 436
imp 437 16
* 3 434
+ 439 0
= 133 440
imp 441 16
all 442
imp 443 16
imp 444 16
imp 438 445
imp 446 16
* 171 47
s 448
= 28 449
imp 450 16
all 451
imp 452 16
* 3 449
+ 454 1
= 54 455
imp 456 16
all 457
imp 458 16
imp 459 16
imp 453 460
imp 461 16
imp 170 147
imp 462 463
imp 447 464
imp 432 465
imp 278 466
all 467
= 13 173
imp 469 16
all 470
imp 471 16
* 20 71
s 473
= 28 474
imp 475 16
all 476
imp 477 16
* 3 474
+ 479 1
= 47 480
imp 481 16
all 482
imp 483 16
imp 484 16
imp 478 485
imp 486 16
* 46 396
s 488
= 21 489
imp 490 16
all 491
imp 492 16
v n19
* 3 489
+ 495 0
= 494 496
imp 497 16
all 498
imp 499 16
imp 500 16
imp 493 501
imp 502 16
= 28 295
imp 504 16
all 505
imp 506 16
+ 301 1
= 300 508
imp 509 16
all 510
imp 511 16
imp 512 16
imp 507 513
imp 514 16
imp 515 94
imp 516 16
imp 517 16
imp 503 518
imp 519 16
imp 520 16
all 521
imp 522 16
imp 523 16
all 524
imp 525 16
imp 487 526
imp 214 527
all 528
all 529
* 12 133
s 531
= 21 532
imp 533 16
all 534
imp 535 16
* 3 532
+ 537 0
= 64 538
imp 539 16
all 540
imp 541 16
imp 542 16
imp 536 543
imp 544 16
* 12 54
s 546
= 28 547
imp 548 16
all 549
imp 550 16
* 3 547
+ 552 1
= 230 553
imp 554 16
all 555
imp 556 16
imp 557 16
imp 551 558
imp 559 16
imp 560 148
imp 545 561
imp 530 562
imp 472 563
all 564
all 565
= 54 37
imp 567 16
all 568
imp 569 16
imp 570 16
imp 34 571
imp 572 16
* 46 494
s 574
= 21 575
imp 576 16
all 577
imp 578 16
v n20
* 3 575
+ 581 0
= 580 582
imp 583 16
all 584
imp 585 16
imp 586 16
imp 579 587
imp 588 16
= 28 391
imp 590 16
all 591
imp 592 16
+ 397 1
= 396 594
imp 595 16
all 596
imp 597 16
imp 598 16
imp 593 599
imp 600 16
imp 601 94
imp 602 16
imp 603 16
imp 589 604
imp 605 16
imp 606 16
all 607
imp 608 16
imp 609 16
all 610
imp 611 16
imp 573 612
imp 214 613
all 614
all 615
= 71 118
imp 617 16
all 618
imp 619 16
imp 620 16
imp 115 621
imp 622 16
* 12 230
s 624
= 28 625
imp 626 16
all 627
imp 628 16
* 3 625
+ 630 1
= 237 631
imp 632 16
all 633
imp 634 16
imp 635 16
imp 629 636
imp 637 16
imp 638 148
imp 623 639
imp 616 640
imp 472 641
all 642
all 643
all 644
* 46 580
s 646
= 21 647
imp 648 16
all 649
imp 650 16
v n21
* 3 647
+ 653 0
= 652 654
imp 655 16
all 656
imp 657 16
imp 658 16
imp 651 659
imp 660 16
= 28 489
imp 662 16
all 663
imp 664 16
+ 495 1
= 494 666
imp 667 16
all 668
imp 669 16
imp 670 16
imp 665 671
imp 672 16
imp 673 94
imp 674 16
imp 675 16
imp 661 676
imp 677 16
imp 678 16
all 679
imp 680 16
imp 681 16
all 682
imp 683 16
imp 44 684
imp 214 685
all 686
all 687
* 12 237
s 689
= 28 690
imp 691 16
all 692
imp 693 16
* 3 690
+ 695 1
= 300 696
imp 697 16
all 698
imp 699 16
imp 700 16
imp 694 701
imp 702 16
imp 703 148
imp 125 704
imp 688 705
imp 472 706
all 707
all 708
all 709
all 710
* 46 652
s 712
= 21 713
imp 714 16
all 715
imp 716 16
v n22
* 3 713
+ 719 0
= 718 720
imp 721 16
all 722
imp 723 16
imp 724 16
imp 717 725
imp 726 16
= 28 575
imp 728 16
all 729
imp 730 16
+ 581 1
= 580 732
imp 733 16
all 734
imp 735 16
imp 736 16
imp 731 737
imp 738 16
imp 739 94
imp 740 16
imp 741 16
imp 727 742
imp 743 16
imp 744 16
all 745
imp 746 16
imp 747 16
all 748
imp 749 16
imp 44 750
imp 26 751
all 752
all 753
* 12 300
s 755
= 28 756
imp 757 16
all 758
imp 759 16
* 3 756
+ 761 1
= 396 762
imp 763 16
all 764
imp 765 16
imp 766 16
imp 760 767
imp 768 16
imp 769 148
imp 125 770
imp 754 771
imp 19 772
all 773
all 774
all 775
all 776
all 777
* 46 718
s 779
= 21 780
imp 781 16
all 782
imp 783 16
v n23
* 3 780
+ 786 0
= 785 787
imp 788 16
all 789
imp 790 16
imp 791 16
imp 784 792
imp 793 16
= 652 73
imp 795 16
all 796
imp 797 16
imp 798 16
imp 70 799
imp 800 16
imp 801 94
imp 802 16
imp 803 16
imp 794 804
imp 805 16
imp 806 16
all 807
imp 808 16
imp 809 16
all 810
imp 811 16
imp 44 812
imp 26 813
all 814
all 815
* 12 396
s 817
= 28 818
imp 819 16
all 820
imp 821 16
* 3 818
+ 823 1
= 494 824
imp 825 16
all 826
imp 827 16
imp 828 16
imp 822 829
imp 830 16
imp 831 148
imp 125 832
imp 816 833
imp 19 834
all 835
all 836
all 837
all 838
all 839
all 840
* 46 785
s 842
= 21 843
imp 844 16
all 845
imp 846 16
v n24
* 3 843
+ 849 0
= 848 850
imp 851 16
all 852
imp 853 16
imp 854 16
imp 847 855
imp 856 16
imp 857 97
imp 858 16
imp 859 16
all 860
imp 861 16
imp 862 16
all 863
imp 864 16
imp 44 865
imp 26 866
all 867
all 868
* 12 494
s 870
= 28 871
imp 872 16
all 873
imp 874 16
* 3 871
+ 876 1
= 580 877
imp 878 16
all 879
imp 880 16
imp 881 16
imp 875 882
imp 883 16
imp 884 148
imp 125 885
imp 869 886
imp 19 887
all 888
all 889
all 890
all 891
all 892
all 893
all 894
v n25
= 896 56
imp 897 16
all 898
imp 899 16
imp 900 16
imp 53 901
imp 902 16
imp 903 97
imp 904 16
imp 905 16
all 906
imp 907 16
imp 908 16
all 909
imp 910 16
imp 44 911
imp 26 912
all 913
all 914
= 652 135
imp 916 16
all 917
imp 918 16
imp 919 16
imp 132 920
imp 921 16
imp 922 148
imp 125 923
imp 915 924
imp 19 925
all 926
all 927
all 928
all 929
all 930
all 931
all 932
all 933
hyp
mp 162 935 935
spec 161 64 936
spec 934 133 937
spec 895 126 938
spec 841 22 939
spec 778 173 940
spec 711 35 941
spec 645 14 942
spec 566 166 943
spec 468 1 944
spec 374 11 945
+ 171 166
= 947 173
spec 276 166 935
= 947 3
+ 165 165
+ 165 951
+ 165 952
+ 165 953
= 3 173
= 173 3
+ 953 165
= 957 3
+ 952 165
+ 165 959
+ 165 3
= 960 961
= 959 3
+ 951 165
+ 165 964
= 965 961
+ 951 3
+ 165 961
= 967 968
+ 165 1
+ 970 3
+ 165 5
= 971 972
all 973
spec 9 165 935
spec 974 165 975
spec 969 165 976
refl 965
law 978
subst 966 964 952 977 979
+ 952 3
+ 165 967
= 981 982
spec 974 951 975
spec 983 165 984
subst 963 965 953 980 985
refl 960
law 987
subst 962 959 953 986 988
+ 953 3
+ 165 981
= 990 991
spec 974 952 975
spec 992 165 993
subst 958 960 954 989 994
s 953
= 3 957
+ 953 164
s 998
s 3
= 999 1000
add0 953
law 1002
refl 999
law 1004
subst 1001 998 953 1003 1005
addS 953 164
law 1007
subst 958 999 996 1006 1008
refl 957
law 1010
subst 997 957 996 1009 1011
= 173 1000
= 172 3
s 952
= 3 959
+ 952 164
s 1017
= 1018 1000
add0 952
law 1020
refl 1018
law 1022
subst 1019 1017 952 1021 1023
addS 952 164
law 1025
subst 963 1018 1015 1024 1026
refl 959
law 1028
subst 1016 959 1015 1027 1029
= 172 1000
= 171 3
s 951
= 3 964
= 964 3
+ 951 164
s 1036
= 1037 1000
add0 951
law 1039
refl 1037
law 1041
subst 1038 1036 951 1040 1042
addS 951 164
law 1044
subst 1035 1037 1033 1043 1045
refl 964
law 1047
subst 1034 964 1033 1046 1048
= 171 1000
= 3 951
= 951 3
+ 165 164
s 1053
= 1054 1000
add0 165
law 1056
refl 1054
law 1058
subst 1055 1053 165 1057 1059
addS 165 164
law 1061
subst 1052 1054 166 1060 1062
refl 951
law 1064
subst 1051 951 166 1063 1065
refl 171
law 1067
subst 1050 166 951 1066 1068
subst 1032 1033 964 1049 1069
subst 1032 964 952 977 1070
refl 172
law 1072
subst 1031 171 952 1071 1073
subst 1014 1015 959 1030 1074
subst 1014 959 953 986 1075
refl 173
law 1077
subst 1013 172 953 1076 1078
subst 956 996 957 1012 1079
subst 956 957 954 995 1080
subst 955 173 954 1081 1078
+ 952 951
= 1083 3
+ 951 951
+ 165 1085
= 1086 961
spec 969 951 976
refl 1086
law 1089
subst 1087 1085 953 1088 1090
spec 983 951 984
subst 1084 1086 954 1091 1092
+ 952 166
= 1094 981
refl 1094
law 1096
subst 1095 166 951 1066 1097
+ 3 166
= 947 1099
refl 947
law 1101
subst 1100 171 952 1071 1102
subst 950 1094 1083 1098 1103
subst 950 1083 954 1093 1104
subst 950 954 173 1082 1105
mp 948 949 1106
intro 1107
mp 278 946 1108
mp 273 1109 935
mp 210 1110 935
mp 195 1111 935
mp 170 1112 935
refl 1
law 1114
subst 179 1 11 1113 1115
* 174 45
+ 175 47
= 1117 1118
= 3 1
= 13 434
imp 1121 16
all 1122
imp 1123 16
+ 439 11
= 133 1125
imp 1126 16
all 1127
imp 1128 16
imp 1129 16
imp 1124 1130
imp 1131 16
* 171 116
s 1133
= 28 1134
imp 1135 16
all 1136
imp 1137 16
* 3 1134
+ 1139 1
= 14 1140
imp 1141 16
all 1142
imp 1143 16
imp 1144 16
imp 1138 1145
imp 1146 16
* 20 35
s 1148
= 28 1149
imp 1150 16
all 1151
imp 1152 16
* 3 1149
+ 1154 1
= 22 1155
imp 1156 16
all 1157
imp 1158 16
imp 1159 16
imp 1153 1160
imp 1161 16
imp 63 420
imp 1163 16
imp 1164 16
all 1165
imp 1166 16
imp 1167 16
all 1168
imp 1169 16
imp 1162 1170
imp 214 1171
all 1172
all 1173
* 20 22
s 1175
= 28 1176
imp 1177 16
all 1178
imp 1179 16
* 3 1176
+ 1181 1
= 126 1182
imp 1183 16
all 1184
imp 1185 16
imp 1186 16
imp 1180 1187
imp 1188 16
= 21 311
imp 1190 16
all 1191
imp 1192 16
+ 316 0
= 230 1194
imp 1195 16
all 1196
imp 1197 16
imp 1198 16
imp 1193 1199
imp 1200 16
imp 1201 518
imp 1202 16
imp 1203 16
all 1204
imp 1205 16
imp 1206 16
all 1207
imp 1208 16
imp 1189 1209
imp 214 1210
all 1211
all 1212
* 171 14
s 1214
= 21 1215
imp 1216 16
all 1217
imp 1218 16
* 3 1215
+ 1220 0
= 35 1221
imp 1222 16
all 1223
imp 1224 16
imp 1225 16
imp 1219 1226
imp 1227 16
* 171 133
s 1229
= 28 1230
imp 1231 16
all 1232
imp 1233 16
* 3 1230
+ 1235 1
= 64 1236
imp 1237 16
all 1238
imp 1239 16
imp 1240 16
imp 1234 1241
imp 1242 16
imp 1243 463
imp 1228 1244
imp 1213 1245
imp 278 1246
imp 246 604
imp 1248 16
imp 1249 16
all 1250
imp 1251 16
imp 1252 16
all 1253
imp 1254 16
imp 229 1255
imp 214 1256
all 1257
all 1258
= 28 182
imp 1260 16
all 1261
imp 1262 16
+ 187 1
= 71 1264
imp 1265 16
all 1266
imp 1267 16
imp 1268 16
imp 1263 1269
imp 1270 16
imp 1271 463
imp 210 1272
imp 1259 1273
imp 278 1274
all 1275
imp 309 676
imp 1277 16
imp 1278 16
all 1279
imp 1280 16
imp 1281 16
all 1282
imp 1283 16
imp 293 1284
imp 214 1285
all 1286
all 1287
* 12 22
s 1289
= 21 1290
imp 1291 16
all 1292
imp 1293 16
* 3 1290
+ 1295 0
= 126 1296
imp 1297 16
all 1298
imp 1299 16
imp 1300 16
imp 1294 1301
imp 1302 16
* 12 71
s 1304
= 28 1305
imp 1306 16
all 1307
imp 1308 16
* 3 1305
+ 1310 1
= 47 1311
imp 1312 16
all 1313
imp 1314 16
imp 1315 16
imp 1309 1316
imp 1317 16
imp 1318 148
imp 1303 1319
imp 1288 1320
imp 472 1321
all 1322
all 1323
= 71 37
imp 1325 16
all 1326
imp 1327 16
imp 1328 16
imp 34 1329
imp 1330 16
imp 405 742
imp 1332 16
imp 1333 16
all 1334
imp 1335 16
imp 1336 16
all 1337
imp 1338 16
imp 1331 1339
imp 214 1340
all 1341
all 1342
= 133 118
imp 1344 16
all 1345
imp 1346 16
imp 1347 16
imp 115 1348
imp 1349 16
* 12 47
s 1351
= 28 1352
imp 1353 16
all 1354
imp 1355 16
* 3 1352
+ 1357 1
= 54 1358
imp 1359 16
all 1360
imp 1361 16
imp 1362 16
imp 1356 1363
imp 1364 16
imp 1365 148
imp 1350 1366
imp 1343 1367
imp 472 1368
all 1369
all 1370
all 1371
= 28 647
imp 1373 16
all 1374
imp 1375 16
+ 653 1
= 652 1377
imp 1378 16
all 1379
imp 1380 16
imp 1381 16
imp 1376 1382
imp 1383 16
imp 1384 94
imp 1385 16
imp 1386 16
imp 503 1387
imp 1388 16
imp 1389 16
all 1390
imp 1391 16
imp 1392 16
all 1393
imp 1394 16
imp 44 1395
imp 214 1396
all 1397
all 1398
imp 125 561
imp 1399 1400
imp 472 1401
all 1402
all 1403
all 1404
all 1405
= 28 713
imp 1407 16
all 1408
imp 1409 16
+ 719 1
= 718 1411
imp 1412 16
all 1413
imp 1414 16
imp 1415 16
imp 1410 1416
imp 1417 16
imp 1418 94
imp 1419 16
imp 1420 16
imp 589 1421
imp 1422 16
imp 1423 16
all 1424
imp 1425 16
imp 1426 16
all 1427
imp 1428 16
imp 44 1429
imp 26 1430
all 1431
all 1432
imp 125 639
imp 1433 1434
imp 19 1435
all 1436
all 1437
all 1438
all 1439
all 1440
= 785 73
imp 1442 16
all 1443
imp 1444 16
imp 1445 16
imp 70 1446
imp 1447 16
imp 1448 94
imp 1449 16
imp 1450 16
imp 661 1451
imp 1452 16
imp 1453 16
all 1454
imp 1455 16
imp 1456 16
all 1457
imp 1458 16
imp 44 1459
imp 26 1460
all 1461
all 1462
imp 1463 705
imp 19 1464
all 1465
all 1466
all 1467
all 1468
all 1469
all 1470
imp 727 97
imp 1472 16
imp 1473 16
all 1474
imp 1475 16
imp 1476 16
all 1477
imp 1478 16
imp 44 1479
imp 26 1480
all 1481
all 1482
imp 1483 771
imp 19 1484
all 1485
all 1486
all 1487
all 1488
all 1489
all 1490
all 1491
= 785 56
imp 1493 16
all 1494
imp 1495 16
imp 1496 16
imp 53 1497
imp 1498 16
imp 1499 97
imp 1500 16
imp 1501 16
all 1502
imp 1503 16
imp 1504 16
all 1505
imp 1506 16
imp 44 1507
imp 26 1508
all 1509
all 1510
= 494 135
imp 1512 16
all 1513
imp 1514 16
imp 1515 16
imp 132 1516
imp 1517 16
imp 1518 148
imp 125 1519
imp 1511 1520
imp 19 1521
all 1522
all 1523
all 1524
all 1525
all 1526
all 1527
all 1528
all 1529
spec 161 126 936
spec 1530 22 1531
spec 1492 64 1532
spec 1471 133 1533
spec 1441 173 1534
spec 1406 116 1535
spec 1372 45 1536
spec 1324 166 1537
spec 1276 3 1538
spec 1247 0 1539
mp 278 1540 1108
mp 1174 1541 935
mp 1147 1542 935
mp 1132 1543 935
mp 170 1544 935
refl 3
law 1546
subst 1120 3 0 1545 1547
subst 1119 0 3 1548 935
subst 178 11 1 1116 1549
intro 1550
= 166 951
spec 168 165 935
mp 1552 1553 1066
intro 1554
mp 170 1551 1555
intro 1556
intro 1557
intro 1558
intro 1559
intro 1560
intro 1561
intro 1562
gen 1563
gen 1564
gen 1565
gen 1566
gen 1567
gen 1568
gen 1569
gen 1570
gen 1571
gen 1572
gen 1573
gen 1574
gen 1575
intro 1576
intro 1577
intro 935
mp 163 1578 1579
intro 1580
+ 2 1000
+ 1 1000
+ 0 1583
= 1582 1584
imp 7 1585
all 1586
+ 5 164
+ 3 164
+ 1 1589
= 1588 1590
ind 7
+ 2 164
= 1593 3
+ 0 3
= 2 1595
+ 1 164
= 3 1597
add0 3
law 1599
refl 1589
law 1601
subst 1598 1589 3 1600 1602
refl 5
law 1604
subst 1596 3 1589 1603 1605
add0 5
law 1607
subst 1594 5 1590 1606 1608
mp 1591 1592 1609
+ 11 0
+ 1611 27
= 1612 3
s 4
+ 1611 1
s 1615
= 1616 3
s 6
+ 11 2
s 1619
= 1620 3
s 5
+ 0 1622
s 2
+ 11 1624
+ 11 3
= 1625 1626
+ 0 27
= 3 1628
addS 1 3
law 1630
refl 1583
law 1632
subst 1629 1583 1622 1631 1633
refl 1623
law 1635
subst 1627 1622 1583 1634 1636
= 3 1625
addS 0 5
law 1639
subst 1638 1623 1618 1640 1636
subst 1621 1623 1584 1637 1641
= 1616 1000
refl 1614
law 1644
subst 1643 4 6 935 1645
subst 1617 1618 1584 1642 1646
addS 2 3
law 1648
subst 1613 1614 1584 1647 1649
intro 1650
gen 1651
mp 1587 1610 1652
gen 1653
gen 1654
mp 10 1581 1655"
run_cmd PeanisMeta.Checked.install ``target ``certificate `FaulFixedSignedCell2Linked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((n7 = (n10 + n10)) → False)) → False) → (n8 = n9)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n6))) → False)) → False) → (((∀ n15 : Nat, ((n5 = ((n15 * (Nat.succ ((Nat.succ n13) * n6))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n2))) → False)) → False) → (((∀ n17 : Nat, ((n1 = ((n17 * (Nat.succ ((Nat.succ n13) * n2))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n4))) → False)) → False) → (((∀ n17 : Nat, ((n3 = ((n17 * (Nat.succ ((Nat.succ n13) * n4))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → (n14 = n15)) → (((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → False) → (n14 = n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n8))) → False)) → False) → (((∀ n15 : Nat, ((n7 = ((n15 * (Nat.succ ((Nat.succ n13) * n8))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n4))) → False)) → False) → (((∀ n17 : Nat, ((n3 = ((n17 * (Nat.succ ((Nat.succ n13) * n4))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n2))) → False)) → False) → (((∀ n17 : Nat, ((n1 = ((n17 * (Nat.succ ((Nat.succ n13) * n2))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → (n14 = n15)) → (((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → False) → (n14 = n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → False)) → False) → (((∀ n13 : Nat, ((n1 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) → False)) → False) → (((∀ n13 : Nat, ((n5 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n8))) → False)) → False) → (((∀ n13 : Nat, ((n7 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n8))) + n12)) → False)) → False) → False)) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n10) + n0)) → (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n11) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n12) + n0))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → ((∃ n10 : Nat, (n7 = (n10 + n10))) → (n8 = n9)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n6)))) ∧ (∃ n15 : Nat, (n5 = ((n15 * (Nat.succ ((Nat.succ n13) * n6))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n2)))) ∧ (∃ n17 : Nat, (n1 = ((n17 * (Nat.succ ((Nat.succ n13) * n2))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n4)))) ∧ (∃ n17 : Nat, (n3 = ((n17 * (Nat.succ ((Nat.succ n13) * n4))) + n16)))) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → (n14 = n15)) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → False) → (n14 = n16))))))))))) → ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n8)))) ∧ (∃ n15 : Nat, (n7 = ((n15 * (Nat.succ ((Nat.succ n13) * n8))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n4)))) ∧ (∃ n17 : Nat, (n3 = ((n17 * (Nat.succ ((Nat.succ n13) * n4))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n2)))) ∧ (∃ n17 : Nat, (n1 = ((n17 * (Nat.succ ((Nat.succ n13) * n2))) + n16)))) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → (n14 = n15)) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → False) → (n14 = n16))))))))))) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)))) ∧ (∃ n13 : Nat, (n1 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)))) ∧ (∃ n13 : Nat, (n5 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)))) ∧ (∃ n13 : Nat, (n7 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n8))) + n12)))) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n10) + n0)) → (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n11) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n12) + n0))))))))))))))))))))))) :=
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
end FaulFixedSignedCell2Linked
