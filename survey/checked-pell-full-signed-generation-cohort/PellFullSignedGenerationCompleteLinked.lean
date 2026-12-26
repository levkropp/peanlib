import Replay

namespace PellFullSignedGenerationCompleteLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
+ 1 0
* 2 2
+ 3 1
+ 0 0
* 5 5
+ 6 0
+ 4 7
* 8 8
+ 9 4
s 10
v n0
+ 11 12
v n1
* 1 14
s 15
= 13 16
bot
imp 17 18
all 19
imp 20 18
v n2
* 12 16
+ 23 10
= 22 24
imp 25 18
all 26
imp 27 18
imp 28 18
imp 21 29
imp 30 18
v n6
v n5
+ 32 33
* 34 34
+ 35 32
v n4
v n3
+ 37 38
* 39 39
+ 40 37
+ 36 41
* 42 42
+ 43 36
s 44
+ 45 12
= 46 16
imp 47 18
all 48
imp 49 18
+ 23 44
= 22 51
imp 52 18
all 53
imp 54 18
imp 55 18
imp 50 56
imp 57 18
s 38
+ 59 12
= 60 0
imp 61 18
all 62
imp 63 18
s 22
+ 65 12
* 59 37
s 67
= 66 68
imp 69 18
all 70
imp 71 18
* 12 68
+ 73 22
= 33 74
imp 75 18
all 76
imp 77 18
imp 78 18
imp 72 79
imp 80 18
s 14
+ 82 12
s 59
* 84 37
s 85
= 83 86
imp 87 18
all 88
imp 89 18
* 12 86
+ 91 14
= 33 92
imp 93 18
all 94
imp 95 18
imp 96 18
imp 90 97
imp 98 18
v n9
v n7
+ 101 32
* 102 102
+ 103 101
+ 33 37
* 105 105
+ 106 33
+ 104 107
* 108 108
+ 109 104
= 100 110
v n8
+ 38 22
* 113 113
+ 114 38
+ 14 12
* 116 116
+ 117 14
+ 115 118
* 119 119
+ 120 115
= 112 121
* 38 22
= 123 0
v n20
* 101 125
v n19
* 32 127
+ 126 128
v n22
v n18
* 33 131
v n17
* 37 133
+ 132 134
* 130 135
v n21
* 37 131
* 33 133
+ 138 139
* 137 140
+ 136 141
+ 129 142
+ 143 22
* 32 125
* 101 127
+ 145 146
* 137 135
* 130 140
+ 148 149
+ 147 150
+ 151 38
= 144 152
* 14 12
= 154 0
* 101 131
* 32 133
+ 156 157
* 33 125
* 37 127
+ 159 160
+ 158 161
+ 162 12
* 32 131
* 101 133
+ 164 165
* 37 125
* 33 127
+ 167 168
+ 166 169
+ 170 14
= 163 171
imp 172 18
imp 155 173
imp 174 18
imp 175 18
imp 153 176
imp 177 18
imp 178 18
imp 124 179
imp 180 18
imp 181 18
imp 122 182
imp 183 18
imp 184 18
imp 111 185
imp 186 18
imp 187 18
all 188
imp 189 18
imp 190 18
all 191
imp 192 18
imp 193 18
all 194
imp 195 18
imp 196 18
all 197
imp 198 18
imp 199 18
all 200
imp 201 18
imp 202 18
all 203
imp 204 18
imp 205 18
all 206
imp 207 18
imp 208 18
all 209
imp 210 18
imp 99 211
imp 81 212
imp 64 213
all 214
all 215
all 216
imp 217 18
imp 58 218
imp 219 18
imp 220 18
imp 31 221
imp 222 18
imp 223 18
all 224
imp 225 18
imp 226 18
all 227
imp 228 18
= 1 38
= 0 22
= 0 14
= 0 12
imp 233 18
imp 232 234
imp 235 18
imp 236 18
imp 231 237
imp 238 18
imp 239 18
imp 230 240
imp 241 18
imp 229 242
all 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
s 101
* 254 14
s 255
= 46 256
imp 257 18
all 258
imp 259 18
* 12 256
+ 261 44
= 22 262
imp 263 18
all 264
imp 265 18
imp 266 18
imp 260 267
imp 268 18
v n10
= 60 270
imp 271 18
all 272
imp 273 18
* 101 137
+ 275 145
v n23
+ 168 138
* 277 278
+ 160 132
* 130 280
+ 279 281
+ 276 282
+ 283 22
* 32 137
+ 285 126
* 130 278
* 277 280
+ 287 288
+ 286 289
+ 290 38
= 284 291
+ 146 164
* 33 137
+ 294 167
+ 293 295
+ 296 12
+ 128 156
* 37 137
+ 299 159
+ 298 300
+ 301 14
= 297 302
imp 303 18
imp 155 304
imp 305 18
imp 306 18
imp 292 307
imp 308 18
imp 309 18
imp 124 310
imp 311 18
imp 312 18
imp 122 313
imp 314 18
imp 315 18
imp 111 316
imp 317 18
imp 318 18
all 319
imp 320 18
imp 321 18
all 322
imp 323 18
imp 324 18
all 325
imp 326 18
imp 327 18
all 328
imp 329 18
imp 330 18
all 331
imp 332 18
imp 333 18
all 334
imp 335 18
imp 336 18
all 337
imp 338 18
imp 339 18
all 340
imp 341 18
imp 99 342
imp 81 343
imp 274 344
all 345
all 346
all 347
imp 348 18
imp 269 349
imp 350 18
imp 351 18
imp 31 352
imp 353 18
imp 354 18
all 355
imp 356 18
imp 357 18
all 358
imp 359 18
imp 360 18
all 361
imp 362 18
imp 363 18
all 364
imp 365 18
imp 366 18
all 367
imp 368 18
imp 369 18
all 370
imp 371 18
all 372
all 373
all 374
all 375
all 376
all 377
all 378
+ 270 100
* 380 380
+ 381 270
+ 112 101
* 383 383
+ 384 112
+ 382 385
* 386 386
+ 387 382
s 388
+ 389 12
v n11
s 391
* 392 14
s 393
= 390 394
imp 395 18
all 396
imp 397 18
* 12 394
+ 399 388
= 22 400
imp 401 18
all 402
imp 403 18
imp 404 18
imp 398 405
imp 406 18
v n14
= 60 408
imp 409 18
all 410
imp 411 18
v n25
* 101 413
v n24
* 32 415
+ 414 416
v n27
* 33 277
* 37 130
+ 419 420
* 418 421
v n26
* 37 277
* 33 130
+ 424 425
* 423 426
+ 422 427
+ 417 428
+ 429 22
* 32 413
* 101 415
+ 431 432
* 423 421
* 418 426
+ 434 435
+ 433 436
+ 437 38
= 430 438
* 101 277
* 32 130
+ 440 441
* 33 413
* 37 415
+ 443 444
+ 442 445
+ 446 12
* 32 277
* 101 130
+ 448 449
* 37 413
* 33 415
+ 451 452
+ 450 453
+ 454 14
= 447 455
imp 456 18
imp 155 457
imp 458 18
imp 459 18
imp 439 460
imp 461 18
imp 462 18
imp 124 463
imp 464 18
imp 465 18
imp 122 466
imp 467 18
imp 468 18
imp 111 469
imp 470 18
imp 471 18
all 472
imp 473 18
imp 474 18
all 475
imp 476 18
imp 477 18
all 478
imp 479 18
imp 480 18
all 481
imp 482 18
imp 483 18
all 484
imp 485 18
imp 486 18
all 487
imp 488 18
imp 489 18
all 490
imp 491 18
imp 492 18
all 493
imp 494 18
imp 99 495
imp 81 496
imp 412 497
all 498
all 499
all 500
imp 501 18
imp 407 502
imp 503 18
imp 504 18
imp 31 505
imp 506 18
imp 507 18
all 508
imp 509 18
imp 510 18
all 511
imp 512 18
= 46 394
imp 514 18
all 515
imp 516 18
+ 399 44
= 22 518
imp 519 18
all 520
imp 521 18
imp 522 18
imp 517 523
imp 524 18
imp 525 502
imp 526 18
imp 527 18
imp 31 528
imp 529 18
imp 530 18
all 531
imp 532 18
imp 533 18
all 534
imp 535 18
= 101 38
= 32 22
= 33 14
= 37 12
imp 540 18
imp 539 541
imp 542 18
imp 543 18
imp 538 544
imp 545 18
imp 546 18
imp 537 547
imp 548 18
imp 536 549
imp 513 550
all 551
all 552
all 553
all 554
all 555
all 556
all 557
all 558
all 559
all 560
all 561
all 562
all 563
all 564
all 565
s 392
* 567 14
s 568
= 46 569
imp 570 18
all 571
imp 572 18
* 12 569
+ 574 44
= 22 575
imp 576 18
all 577
imp 578 18
imp 579 18
imp 573 580
imp 581 18
s 408
= 60 583
imp 584 18
all 585
imp 586 18
imp 587 497
all 588
all 589
all 590
imp 591 18
imp 582 592
imp 593 18
imp 594 18
imp 31 595
imp 596 18
imp 597 18
all 598
imp 599 18
imp 600 18
all 601
imp 602 18
v n12
* 101 604
* 32 391
+ 605 606
* 33 270
* 37 100
+ 608 609
* 408 610
v n13
* 37 270
* 33 100
+ 613 614
* 612 615
+ 611 616
+ 607 617
+ 618 22
* 32 604
* 101 391
+ 620 621
* 612 610
* 408 615
+ 623 624
+ 622 625
+ 626 38
= 619 627
* 101 270
* 32 100
+ 629 630
* 33 604
* 37 391
+ 632 633
+ 631 634
+ 635 12
* 32 270
* 101 100
+ 637 638
* 37 604
* 33 391
+ 640 641
+ 639 642
+ 643 14
= 636 644
imp 645 18
imp 155 646
imp 647 18
imp 648 18
imp 628 649
imp 650 18
imp 651 18
imp 124 652
imp 653 18
imp 603 654
imp 513 655
all 656
all 657
all 658
all 659
all 660
all 661
all 662
all 663
all 664
all 665
all 666
all 667
all 668
all 669
all 670
* 33 37
= 672 0
* 38 38
* 22 22
+ 674 675
* 14 14
* 12 12
+ 677 678
* 37 679
* 12 14
+ 681 154
* 33 682
+ 680 683
+ 676 684
+ 685 0
* 22 38
+ 687 123
* 33 679
* 37 682
+ 689 690
+ 688 691
+ 692 1
= 686 693
* 100 679
* 270 682
+ 695 696
+ 676 697
+ 698 0
* 270 679
* 100 682
+ 700 701
+ 688 702
+ 703 1
= 699 704
imp 705 18
imp 155 706
imp 707 18
imp 708 18
imp 124 709
imp 710 18
imp 360 711
all 712
all 713
all 714
all 715
all 716
imp 694 717
imp 155 718
imp 124 719
imp 673 720
all 721
all 722
all 723
all 724
all 725
all 726
= 60 37
imp 728 18
all 729
imp 730 18
imp 360 731
all 732
all 733
all 734
all 735
all 736
imp 731 737
imp 694 738
imp 155 739
imp 124 740
imp 673 741
all 742
all 743
all 744
all 745
all 746
all 747
= 83 22
imp 749 18
all 750
imp 751 18
s 254
* 753 14
s 754
= 46 755
imp 756 18
all 757
imp 758 18
* 12 755
+ 760 44
= 22 761
imp 762 18
all 763
imp 764 18
imp 765 18
imp 759 766
imp 767 18
s 270
= 60 769
imp 770 18
all 771
imp 772 18
imp 773 344
all 774
all 775
all 776
imp 777 18
imp 768 778
imp 779 18
imp 780 18
imp 31 781
imp 782 18
imp 783 18
all 784
imp 785 18
imp 786 18
all 787
imp 788 18
imp 789 752
all 790
all 791
all 792
all 793
all 794
imp 752 795
imp 731 796
imp 694 797
imp 155 798
imp 124 799
imp 673 800
all 801
all 802
all 803
all 804
all 805
all 806
imp 807 18
imp 748 808
imp 809 18
imp 810 18
imp 727 811
imp 812 18
imp 813 18
imp 671 814
imp 815 18
imp 816 18
imp 566 817
imp 818 18
imp 819 18
imp 379 820
imp 821 18
imp 822 18
imp 253 823
imp 824 18
* 100 112
= 826 0
* 101 32
= 828 0
* 101 101
* 32 32
+ 830 831
* 33 33
* 37 37
+ 833 834
* 112 835
* 37 33
+ 837 672
* 100 838
+ 836 839
+ 832 840
+ 841 0
* 32 101
+ 843 828
* 100 835
* 112 838
+ 845 846
+ 844 847
+ 848 1
= 842 849
+ 1 101
s 851
+ 852 12
= 853 112
imp 854 18
all 855
imp 856 18
s 33
+ 858 12
= 859 32
imp 860 18
all 861
imp 862 18
* 604 679
* 612 682
+ 864 865
+ 676 866
+ 867 0
* 612 679
* 604 682
+ 869 870
+ 688 871
+ 872 1
= 868 873
+ 1 38
s 875
+ 876 12
= 877 37
imp 878 18
all 879
imp 880 18
+ 604 391
+ 882 12
= 883 39
imp 884 18
all 885
imp 886 18
imp 881 887
imp 874 888
imp 155 889
imp 124 890
all 891
all 892
all 893
all 894
imp 895 18
imp 863 896
imp 897 18
imp 898 18
imp 857 899
imp 900 18
* 112 679
+ 902 701
+ 676 903
+ 904 0
* 112 682
+ 695 906
+ 688 907
+ 908 1
= 905 909
= 116 105
imp 911 18
all 912
imp 913 18
+ 102 0
* 915 915
+ 916 102
+ 105 0
* 918 918
+ 919 105
+ 917 920
* 921 921
+ 922 917
s 923
+ 924 12
* 59 14
s 926
= 925 927
imp 928 18
all 929
imp 930 18
* 12 927
+ 932 923
= 22 933
imp 934 18
all 935
imp 936 18
imp 937 18
imp 931 938
imp 939 18
= 60 32
imp 941 18
all 942
imp 943 18
imp 944 344
all 945
all 946
all 947
imp 948 18
imp 940 949
imp 950 18
imp 951 18
imp 31 952
imp 953 18
imp 954 18
all 955
imp 956 18
imp 957 18
all 958
imp 959 18
= 37 39
= 38 0
+ 22 14
= 22 963
= 14 0
imp 965 18
imp 964 966
imp 967 18
imp 968 18
imp 962 969
imp 970 18
imp 971 18
imp 961 972
imp 973 18
imp 974 18
= 22 0
= 14 963
imp 977 18
imp 976 978
imp 979 18
imp 980 18
imp 962 981
imp 982 18
imp 983 18
imp 961 984
imp 985 18
imp 986 18
= 37 0
= 38 39
imp 989 981
imp 990 18
imp 991 18
imp 988 992
imp 993 18
imp 994 18
imp 989 969
imp 996 18
imp 997 18
imp 988 998
imp 999 18
imp 995 1000
imp 987 1001
imp 975 1002
imp 1003 18
imp 960 1004
imp 1005 18
imp 1006 18
imp 914 1007
imp 1008 18
imp 1009 18
all 1010
imp 1011 18
imp 910 1012
imp 155 1013
imp 124 1014
imp 901 1015
imp 850 1016
imp 673 1017
imp 829 1018
imp 827 1019
all 1020
all 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
all 1029
imp 1030 18
imp 825 1031
imp 1032 18
imp 1030 1033
imp 825 1034"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n9
v n8
* 0 1
z
= 2 3
v n7
v n6
* 5 6
= 7 3
v n5
v n4
* 9 10
= 11 3
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
+ 32 5
s 35
v n0
+ 36 37
= 38 1
bot
imp 39 40
all 41
imp 42 40
s 9
+ 44 37
= 45 6
imp 46 40
all 47
imp 48 40
v n3
v n2
* 50 51
= 52 3
v n1
* 54 37
= 55 3
* 50 50
* 51 51
+ 57 58
v n12
* 54 54
* 37 37
+ 61 62
* 60 63
v n13
* 37 54
+ 66 55
* 65 67
+ 64 68
+ 59 69
+ 70 3
* 51 50
+ 72 52
* 65 63
* 60 67
+ 74 75
+ 73 76
+ 77 32
= 71 78
+ 32 50
s 80
+ 81 37
= 82 10
imp 83 40
all 84
imp 85 40
v n11
+ 60 87
+ 88 37
+ 10 50
= 89 90
imp 91 40
all 92
imp 93 40
imp 86 94
imp 79 95
imp 56 96
imp 53 97
all 98
all 99
all 100
all 101
imp 102 40
imp 49 103
imp 104 40
imp 105 40
imp 43 106
imp 107 40
* 1 63
* 0 67
+ 109 110
+ 59 111
+ 112 3
* 0 63
* 1 67
+ 114 115
+ 73 116
+ 117 32
= 113 118
+ 54 37
+ 9 10
= 120 121
imp 122 40
all 123
imp 124 40
+ 32 3
* 126 126
+ 127 32
+ 3 3
* 129 129
+ 130 3
+ 128 131
* 132 132
+ 133 128
s 134
+ 135 37
* 32 54
s 137
= 136 138
imp 139 40
all 140
imp 141 40
* 37 138
+ 143 134
= 51 144
imp 145 40
all 146
imp 147 40
imp 148 40
imp 142 149
imp 150 40
+ 5 6
+ 152 3
* 153 153
+ 154 152
+ 121 3
* 156 156
+ 157 121
+ 155 158
* 159 159
+ 160 155
s 161
+ 162 37
s 50
* 164 54
s 165
= 163 166
imp 167 40
all 168
imp 169 40
* 37 166
+ 171 161
= 51 172
imp 173 40
all 174
imp 175 40
imp 176 40
imp 170 177
imp 178 40
+ 164 37
= 180 6
imp 181 40
all 182
imp 183 40
s 51
+ 185 37
* 164 10
s 187
= 186 188
imp 189 40
all 190
imp 191 40
* 37 188
+ 193 51
= 9 194
imp 195 40
all 196
imp 197 40
imp 198 40
imp 192 199
imp 200 40
s 54
+ 202 37
s 164
* 204 10
s 205
= 203 206
imp 207 40
all 208
imp 209 40
* 37 206
+ 211 54
= 9 212
imp 213 40
all 214
imp 215 40
imp 216 40
imp 210 217
imp 218 40
* 152 152
+ 220 5
* 121 121
+ 222 9
+ 221 223
* 224 224
+ 225 221
= 0 226
+ 50 51
* 228 228
+ 229 50
* 120 120
+ 231 54
+ 230 232
* 233 233
+ 234 230
= 1 235
v n21
* 5 237
v n20
* 6 239
+ 238 240
v n23
v n19
* 9 243
v n18
* 10 245
+ 244 246
* 242 247
v n22
* 10 243
* 9 245
+ 250 251
* 249 252
+ 248 253
+ 241 254
+ 255 51
* 6 237
* 5 239
+ 257 258
* 249 247
* 242 252
+ 260 261
+ 259 262
+ 263 50
= 256 264
* 5 243
* 6 245
+ 266 267
* 9 237
* 10 239
+ 269 270
+ 268 271
+ 272 37
* 6 243
* 5 245
+ 274 275
* 10 237
* 9 239
+ 277 278
+ 276 279
+ 280 54
= 273 281
imp 282 40
imp 56 283
imp 284 40
imp 285 40
imp 265 286
imp 287 40
imp 288 40
imp 53 289
imp 290 40
imp 291 40
imp 236 292
imp 293 40
imp 294 40
imp 227 295
imp 296 40
imp 297 40
all 298
imp 299 40
imp 300 40
all 301
imp 302 40
imp 303 40
all 304
imp 305 40
imp 306 40
all 307
imp 308 40
imp 309 40
all 310
imp 311 40
imp 312 40
all 313
imp 314 40
imp 315 40
all 316
imp 317 40
imp 318 40
all 319
imp 320 40
imp 219 321
imp 201 322
imp 184 323
all 324
all 325
all 326
imp 327 40
imp 179 328
imp 329 40
imp 330 40
imp 151 331
imp 332 40
imp 333 40
all 334
imp 335 40
imp 336 40
all 337
imp 338 40
= 10 90
= 50 3
+ 51 54
= 51 342
= 54 3
imp 344 40
imp 343 345
imp 346 40
imp 347 40
imp 341 348
imp 349 40
imp 350 40
imp 340 351
imp 352 40
imp 353 40
= 51 3
= 54 342
imp 356 40
imp 355 357
imp 358 40
imp 359 40
imp 341 360
imp 361 40
imp 362 40
imp 340 363
imp 364 40
imp 365 40
= 10 3
= 50 90
imp 368 360
imp 369 40
imp 370 40
imp 367 371
imp 372 40
imp 373 40
imp 368 348
imp 375 40
imp 376 40
imp 367 377
imp 378 40
imp 374 379
imp 366 380
imp 354 381
imp 382 40
imp 339 383
imp 384 40
imp 385 40
imp 125 386
imp 387 40
imp 388 40
all 389
imp 390 40
imp 119 391
imp 56 392
imp 53 393
imp 108 394
imp 34 395
imp 12 396
imp 8 397
imp 4 398
all 399
all 400
all 401
all 402
all 403
all 404
all 405
all 406
all 407
all 408
+ 6 9
* 410 410
+ 411 6
* 90 90
+ 413 10
+ 412 414
* 415 415
+ 416 412
s 417
+ 418 37
= 419 138
imp 420 40
all 421
imp 422 40
+ 143 417
= 51 424
imp 425 40
all 426
imp 427 40
imp 428 40
imp 423 429
imp 430 40
= 180 3
imp 432 40
all 433
imp 434 40
+ 258 274
v n17
* 10 437
+ 251 438
* 249 439
* 9 437
+ 246 441
* 237 442
+ 440 443
+ 436 444
+ 445 51
+ 240 266
* 237 439
* 249 442
+ 448 449
+ 447 450
+ 451 50
= 446 452
* 6 437
+ 275 454
+ 278 250
+ 455 456
+ 457 37
* 5 437
+ 267 459
+ 270 244
+ 460 461
+ 462 54
= 458 463
imp 464 40
imp 56 465
imp 466 40
imp 467 40
imp 453 468
imp 469 40
imp 470 40
imp 53 471
imp 472 40
imp 473 40
imp 236 474
imp 475 40
imp 476 40
imp 227 477
imp 478 40
imp 479 40
all 480
imp 481 40
imp 482 40
all 483
imp 484 40
imp 485 40
all 486
imp 487 40
imp 488 40
all 489
imp 490 40
imp 491 40
all 492
imp 493 40
imp 494 40
all 495
imp 496 40
imp 497 40
all 498
imp 499 40
imp 500 40
all 501
imp 502 40
imp 219 503
imp 201 504
imp 435 505
all 506
all 507
all 508
imp 509 40
imp 431 510
imp 511 40
imp 512 40
imp 151 513
imp 514 40
imp 515 40
all 516
imp 517 40
imp 518 40
all 519
imp 520 40
= 32 50
= 3 51
= 3 54
= 3 37
imp 525 40
imp 524 526
imp 527 40
imp 528 40
imp 523 529
imp 530 40
imp 531 40
imp 522 532
imp 533 40
imp 521 534
all 535
all 536
all 537
all 538
all 539
all 540
all 541
all 542
all 543
all 544
s 5
* 546 54
s 547
= 419 548
imp 549 40
all 550
imp 551 40
* 37 548
+ 553 417
= 51 554
imp 555 40
all 556
imp 557 40
imp 558 40
imp 552 559
imp 560 40
v n10
= 180 562
imp 563 40
all 564
imp 565 40
imp 566 323
all 567
all 568
all 569
imp 570 40
imp 561 571
imp 572 40
imp 573 40
imp 151 574
imp 575 40
imp 576 40
all 577
imp 578 40
imp 579 40
all 580
imp 581 40
imp 582 40
all 583
imp 584 40
imp 585 40
all 586
imp 587 40
imp 588 40
all 589
imp 590 40
imp 591 40
all 592
imp 593 40
all 594
all 595
all 596
all 597
all 598
all 599
all 600
+ 562 0
* 602 602
+ 603 562
+ 1 5
* 605 605
+ 606 1
+ 604 607
* 608 608
+ 609 604
s 610
+ 611 37
s 87
* 613 54
s 614
= 612 615
imp 616 40
all 617
imp 618 40
* 37 615
+ 620 610
= 51 621
imp 622 40
all 623
imp 624 40
imp 625 40
imp 619 626
imp 627 40
v n14
= 180 629
imp 630 40
all 631
imp 632 40
v n25
* 5 634
v n24
* 6 636
+ 635 637
v n27
* 9 242
* 10 249
+ 640 641
* 639 642
v n26
* 10 242
* 9 249
+ 645 646
* 644 647
+ 643 648
+ 638 649
+ 650 51
* 6 634
* 5 636
+ 652 653
* 644 642
* 639 647
+ 655 656
+ 654 657
+ 658 50
= 651 659
* 5 242
* 6 249
+ 661 662
* 9 634
* 10 636
+ 664 665
+ 663 666
+ 667 37
* 6 242
* 5 249
+ 669 670
* 10 634
* 9 636
+ 672 673
+ 671 674
+ 675 54
= 668 676
imp 677 40
imp 56 678
imp 679 40
imp 680 40
imp 660 681
imp 682 40
imp 683 40
imp 53 684
imp 685 40
imp 686 40
imp 236 687
imp 688 40
imp 689 40
imp 227 690
imp 691 40
imp 692 40
all 693
imp 694 40
imp 695 40
all 696
imp 697 40
imp 698 40
all 699
imp 700 40
imp 701 40
all 702
imp 703 40
imp 704 40
all 705
imp 706 40
imp 707 40
all 708
imp 709 40
imp 710 40
all 711
imp 712 40
imp 713 40
all 714
imp 715 40
imp 219 716
imp 201 717
imp 633 718
all 719
all 720
all 721
imp 722 40
imp 628 723
imp 724 40
imp 725 40
imp 151 726
imp 727 40
imp 728 40
all 729
imp 730 40
imp 731 40
all 732
imp 733 40
= 419 615
imp 735 40
all 736
imp 737 40
+ 620 417
= 51 739
imp 740 40
all 741
imp 742 40
imp 743 40
imp 738 744
imp 745 40
imp 746 723
imp 747 40
imp 748 40
imp 151 749
imp 750 40
imp 751 40
all 752
imp 753 40
imp 754 40
all 755
imp 756 40
= 5 50
= 6 51
= 9 54
= 10 37
imp 761 40
imp 760 762
imp 763 40
imp 764 40
imp 759 765
imp 766 40
imp 767 40
imp 758 768
imp 769 40
imp 757 770
imp 734 771
all 772
all 773
all 774
all 775
all 776
all 777
all 778
all 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
s 613
* 788 54
s 789
= 419 790
imp 791 40
all 792
imp 793 40
* 37 790
+ 795 417
= 51 796
imp 797 40
all 798
imp 799 40
imp 800 40
imp 794 801
imp 802 40
s 629
= 180 804
imp 805 40
all 806
imp 807 40
imp 808 718
all 809
all 810
all 811
imp 812 40
imp 803 813
imp 814 40
imp 815 40
imp 151 816
imp 817 40
imp 818 40
all 819
imp 820 40
imp 821 40
all 822
imp 823 40
* 5 60
* 6 87
+ 825 826
* 9 562
* 10 0
+ 828 829
* 629 830
* 10 562
* 9 0
+ 832 833
* 65 834
+ 831 835
+ 827 836
+ 837 51
* 6 60
* 5 87
+ 839 840
* 65 830
* 629 834
+ 842 843
+ 841 844
+ 845 50
= 838 846
* 5 562
* 6 0
+ 848 849
* 9 60
* 10 87
+ 851 852
+ 850 853
+ 854 37
* 6 562
* 5 0
+ 856 857
* 10 60
* 9 87
+ 859 860
+ 858 861
+ 862 54
= 855 863
imp 864 40
imp 56 865
imp 866 40
imp 867 40
imp 847 868
imp 869 40
imp 870 40
imp 53 871
imp 872 40
imp 824 873
imp 734 874
all 875
all 876
all 877
all 878
all 879
all 880
all 881
all 882
all 883
all 884
all 885
all 886
all 887
all 888
all 889
* 10 63
* 9 67
+ 891 892
+ 59 893
+ 894 3
* 9 63
* 10 67
+ 896 897
+ 73 898
+ 899 32
= 895 900
* 562 67
+ 114 902
+ 59 903
+ 904 3
* 562 63
+ 906 110
+ 73 907
+ 908 32
= 905 909
imp 910 40
imp 56 911
imp 912 40
imp 913 40
imp 53 914
imp 915 40
imp 582 916
all 917
all 918
all 919
all 920
all 921
imp 901 922
imp 56 923
imp 53 924
imp 12 925
all 926
all 927
all 928
all 929
all 930
all 931
= 180 10
imp 933 40
all 934
imp 935 40
imp 582 936
all 937
all 938
all 939
all 940
all 941
imp 936 942
imp 901 943
imp 56 944
imp 53 945
imp 12 946
all 947
all 948
all 949
all 950
all 951
all 952
= 203 51
imp 954 40
all 955
imp 956 40
s 546
* 958 54
s 959
= 419 960
imp 961 40
all 962
imp 963 40
* 37 960
+ 965 417
= 51 966
imp 967 40
all 968
imp 969 40
imp 970 40
imp 964 971
imp 972 40
s 562
= 180 974
imp 975 40
all 976
imp 977 40
imp 978 323
all 979
all 980
all 981
imp 982 40
imp 973 983
imp 984 40
imp 985 40
imp 151 986
imp 987 40
imp 988 40
all 989
imp 990 40
imp 991 40
all 992
imp 993 40
imp 994 957
all 995
all 996
all 997
all 998
all 999
imp 957 1000
imp 936 1001
imp 901 1002
imp 56 1003
imp 53 1004
imp 12 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
imp 1012 40
imp 953 1013
imp 1014 40
imp 1015 40
imp 932 1016
imp 1017 40
imp 1018 40
imp 890 1019
imp 1020 40
imp 1021 40
imp 787 1022
imp 1023 40
imp 1024 40
imp 601 1025
imp 1026 40
imp 1027 40
imp 545 1028
imp 1029 40
hyp
mp 1030 1031 1031
mp 409 1032 1031
intro 1033
intro 1034
intro 1035"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellFullSignedGenerationCompleteLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
end PellFullSignedGenerationCompleteLinked
