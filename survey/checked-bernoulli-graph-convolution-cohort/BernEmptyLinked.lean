import Replay

namespace BernEmptyLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 4
+ 22 2
= 23 0
imp 24 8
all 25
imp 26 8
s 12
+ 28 2
v n3
s 30
v n4
* 31 32
s 33
= 29 34
imp 35 8
all 36
imp 37 8
v n5
* 2 34
+ 40 12
= 39 41
imp 42 8
all 43
imp 44 8
imp 45 8
imp 38 46
imp 47 8
s 39
v n9
* 49 50
s 51
= 29 52
imp 53 8
all 54
imp 55 8
v n10
* 2 52
+ 58 12
= 57 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 56 64
imp 65 8
s 1
+ 67 2
= 68 6
imp 69 8
all 70
imp 71 8
+ 13 1
= 12 73
imp 74 8
all 75
imp 76 8
imp 77 8
imp 72 78
imp 79 8
v n16
= 29 81
imp 82 8
all 83
imp 84 8
* 28 30
s 86
= 23 87
imp 88 8
all 89
imp 90 8
* 2 87
+ 92 4
= 32 93
imp 94 8
all 95
imp 96 8
imp 97 8
imp 91 98
imp 99 8
* 28 4
s 101
+ 102 2
s 28
* 104 30
s 105
= 103 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 101
= 32 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
imp 100 119
imp 85 120
all 121
all 122
v n6
s 124
+ 125 2
v n14
s 127
* 128 4
s 129
= 126 130
imp 131 8
all 132
imp 133 8
* 2 130
+ 135 124
= 12 136
imp 137 8
all 138
imp 139 8
imp 140 8
imp 134 141
imp 142 8
imp 143 8
imp 123 144
imp 145 8
imp 146 8
imp 80 147
imp 148 8
imp 149 8
all 150
imp 151 8
imp 152 8
all 153
imp 154 8
v n13
s 156
= 29 157
imp 158 8
all 159
imp 160 8
imp 161 120
all 162
all 163
+ 49 2
v n11
s 166
s 167
* 168 4
s 169
= 165 170
imp 171 8
all 172
imp 173 8
* 2 170
+ 175 39
= 12 176
imp 177 8
all 178
imp 179 8
imp 180 8
imp 174 181
imp 182 8
imp 183 8
imp 164 184
imp 185 8
imp 186 8
imp 80 187
imp 188 8
imp 189 8
all 190
imp 191 8
imp 192 8
all 193
imp 194 8
= 12 0
= 4 0
imp 196 197
= 3 30
imp 199 8
all 200
imp 201 8
= 23 32
imp 203 8
all 204
imp 205 8
* 30 12
+ 207 2
= 208 32
imp 209 8
imp 206 210
imp 211 8
imp 212 8
all 213
imp 214 8
imp 202 215
imp 216 8
imp 198 217
imp 218 8
v n12
s 220
s 221
+ 222 2
= 223 50
imp 224 8
all 225
imp 226 8
= 2 0
imp 227 228
+ 50 2
= 230 221
imp 231 8
all 232
imp 233 8
+ 220 30
v n15
s 236
= 235 237
v n20
s 239
= 29 240
imp 241 8
all 242
imp 243 8
imp 244 120
all 245
all 246
v n18
s 248
s 249
* 250 4
s 251
= 165 252
imp 253 8
all 254
imp 255 8
* 2 252
+ 257 39
= 12 258
imp 259 8
all 260
imp 261 8
imp 262 8
imp 256 263
imp 264 8
imp 265 8
imp 247 266
imp 267 8
imp 268 8
imp 80 269
imp 270 8
imp 271 8
all 272
imp 273 8
imp 274 8
all 275
imp 276 8
v n17
= 29 278
imp 279 8
all 280
imp 281 8
imp 282 120
all 283
all 284
s 32
+ 286 2
* 237 4
s 288
= 287 289
imp 290 8
all 291
imp 292 8
* 2 289
+ 294 32
= 12 295
imp 296 8
all 297
imp 298 8
imp 299 8
imp 293 300
imp 301 8
imp 302 8
imp 285 303
imp 304 8
imp 305 8
imp 80 306
imp 307 8
imp 308 8
all 309
imp 310 8
imp 311 8
all 312
imp 313 8
v n8
= 29 315
imp 316 8
all 317
imp 318 8
imp 319 120
all 320
all 321
+ 31 2
* 125 4
s 324
= 323 325
imp 326 8
all 327
imp 328 8
* 2 325
+ 330 30
= 12 331
imp 332 8
all 333
imp 334 8
imp 335 8
imp 329 336
imp 337 8
imp 338 8
imp 322 339
imp 340 8
imp 341 8
imp 80 342
imp 343 8
imp 344 8
all 345
imp 346 8
imp 347 8
all 348
imp 349 8
* 4 2
* 351 32
= 352 12
imp 353 8
imp 350 354
imp 355 8
imp 356 8
imp 314 357
imp 358 8
imp 359 8
imp 277 360
imp 361 8
imp 362 8
imp 238 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
imp 371 8
all 372
imp 373 8
imp 374 8
all 375
imp 376 8
imp 234 377
imp 378 8
imp 229 379
imp 380 8
= 32 351
imp 382 8
imp 381 383
imp 384 8
imp 385 8
imp 219 386
imp 387 8
imp 388 8
imp 195 389
imp 390 8
imp 391 8
imp 155 392
imp 393 8
imp 394 8
all 395
imp 396 8
imp 397 8
all 398
imp 399 8
imp 400 8
all 401
imp 402 8
imp 403 8
all 404
imp 405 8
* 2 4
= 12 407
imp 408 8
imp 406 409
imp 410 8
imp 411 8
imp 66 412
imp 413 8
imp 414 8
all 415
imp 416 8
imp 417 8
all 418
imp 419 8
+ 12 4
s 421
+ 422 2
s 31
* 424 32
s 425
= 423 426
imp 427 8
all 428
imp 429 8
* 2 426
+ 431 421
= 39 432
imp 433 8
all 434
imp 435 8
imp 436 8
imp 430 437
imp 438 8
imp 439 8
imp 420 440
imp 441 8
imp 442 8
imp 48 443
imp 444 8
imp 445 8
all 446
imp 447 8
imp 448 8
all 449
imp 450 8
imp 27 451
all 452
imp 453 8
imp 21 454
imp 455 8
imp 456 8
imp 21 457
imp 458 8
imp 459 8
all 460
imp 461 8
imp 462 8
all 463
imp 464 8
all 465
all 466
all 467"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
* 0 1
= 43 0
all 44
= 2 5
bot
imp 46 47
all 48
imp 49 47
all 50
v n3
+ 52 1
= 53 17
imp 54 47
all 55
imp 56 47
= 25 5
imp 58 47
all 59
imp 60 47
= 53 5
imp 62 47
all 63
imp 64 47
imp 61 65
imp 57 66
all 67
all 68
all 69
s 17
+ 71 1
= 72 6
imp 73 47
all 74
imp 75 47
imp 61 76
all 77
all 78
= 7 5
imp 80 47
all 81
imp 82 47
imp 83 47
all 84
s 0
+ 86 1
= 87 6
imp 88 47
all 89
imp 90 47
all 91
* 86 5
s 93
= 87 94
imp 95 47
all 96
imp 97 47
* 1 94
+ 99 0
= 0 100
imp 101 47
all 102
imp 103 47
imp 104 47
imp 98 105
imp 106 47
= 7 0
imp 108 47
all 109
imp 110 47
s 52
v n4
* 112 113
s 114
= 72 115
imp 116 47
all 117
imp 118 47
* 1 115
+ 120 17
= 0 121
imp 122 47
all 123
imp 124 47
imp 125 47
imp 119 126
imp 127 47
v n5
s 129
v n8
* 130 131
s 132
= 72 133
imp 134 47
all 135
imp 136 47
v n9
* 1 133
+ 139 17
= 138 140
imp 141 47
all 142
imp 143 47
imp 144 47
imp 137 145
imp 146 47
s 86
+ 148 1
= 149 94
imp 150 47
all 151
imp 152 47
+ 99 86
= 17 154
imp 155 47
all 156
imp 157 47
imp 158 47
imp 153 159
imp 160 47
v n15
= 72 162
imp 163 47
all 164
imp 165 47
* 71 52
s 167
= 7 168
imp 169 47
all 170
imp 171 47
* 1 168
+ 173 5
= 113 174
imp 175 47
all 176
imp 177 47
imp 178 47
imp 172 179
imp 180 47
* 71 5
s 182
+ 183 1
s 71
* 185 52
s 186
= 184 187
imp 188 47
all 189
imp 190 47
* 1 187
+ 192 182
= 113 193
imp 194 47
all 195
imp 196 47
imp 197 47
imp 191 198
imp 199 47
imp 181 200
imp 166 201
all 202
all 203
v n6
s 205
+ 206 1
v n13
s 208
* 209 5
s 210
= 207 211
imp 212 47
all 213
imp 214 47
* 1 211
+ 216 205
= 17 217
imp 218 47
all 219
imp 220 47
imp 221 47
imp 215 222
imp 223 47
imp 224 47
imp 204 225
imp 226 47
imp 227 47
imp 161 228
imp 229 47
imp 230 47
all 231
imp 232 47
imp 233 47
all 234
imp 235 47
= 72 209
imp 237 47
all 238
imp 239 47
imp 240 201
all 241
all 242
+ 130 1
v n11
s 245
s 246
* 247 5
s 248
= 244 249
imp 250 47
all 251
imp 252 47
* 1 249
+ 254 129
= 17 255
imp 256 47
all 257
imp 258 47
imp 259 47
imp 253 260
imp 261 47
imp 262 47
imp 243 263
imp 264 47
imp 265 47
imp 161 266
imp 267 47
imp 268 47
all 269
imp 270 47
imp 271 47
all 272
imp 273 47
= 17 0
= 5 0
imp 275 276
= 87 52
imp 278 47
all 279
imp 280 47
= 7 113
imp 282 47
all 283
imp 284 47
* 52 17
+ 286 1
= 287 113
imp 288 47
imp 285 289
imp 290 47
imp 291 47
all 292
imp 293 47
imp 281 294
imp 295 47
imp 277 296
imp 297 47
+ 247 1
= 299 138
imp 300 47
all 301
imp 302 47
= 1 0
imp 303 304
+ 138 1
= 306 246
imp 307 47
all 308
imp 309 47
v n12
+ 311 52
v n14
s 313
= 312 314
v n19
s 316
= 72 317
imp 318 47
all 319
imp 320 47
imp 321 201
all 322
all 323
v n17
s 325
s 326
* 327 5
s 328
= 244 329
imp 330 47
all 331
imp 332 47
* 1 329
+ 334 129
= 17 335
imp 336 47
all 337
imp 338 47
imp 339 47
imp 333 340
imp 341 47
imp 342 47
imp 324 343
imp 344 47
imp 345 47
imp 161 346
imp 347 47
imp 348 47
all 349
imp 350 47
imp 351 47
all 352
imp 353 47
= 72 325
imp 355 47
all 356
imp 357 47
imp 358 201
all 359
all 360
s 113
+ 362 1
s 162
* 364 5
s 365
= 363 366
imp 367 47
all 368
imp 369 47
* 1 366
+ 371 113
= 17 372
imp 373 47
all 374
imp 375 47
imp 376 47
imp 370 377
imp 378 47
imp 379 47
imp 361 380
imp 381 47
imp 382 47
imp 161 383
imp 384 47
imp 385 47
all 386
imp 387 47
imp 388 47
all 389
imp 390 47
= 72 131
imp 392 47
all 393
imp 394 47
imp 395 201
all 396
all 397
+ 112 1
* 206 5
s 400
= 399 401
imp 402 47
all 403
imp 404 47
* 1 401
+ 406 52
= 17 407
imp 408 47
all 409
imp 410 47
imp 411 47
imp 405 412
imp 413 47
imp 414 47
imp 398 415
imp 416 47
imp 417 47
imp 161 418
imp 419 47
imp 420 47
all 421
imp 422 47
imp 423 47
all 424
imp 425 47
* 5 1
* 427 113
= 428 17
imp 429 47
imp 426 430
imp 431 47
imp 432 47
imp 391 433
imp 434 47
imp 435 47
imp 354 436
imp 437 47
imp 438 47
imp 315 439
imp 440 47
imp 441 47
all 442
imp 443 47
imp 444 47
all 445
imp 446 47
imp 447 47
all 448
imp 449 47
imp 450 47
all 451
imp 452 47
imp 310 453
imp 454 47
imp 305 455
imp 456 47
= 113 427
imp 458 47
imp 457 459
imp 460 47
imp 461 47
imp 298 462
imp 463 47
imp 464 47
imp 274 465
imp 466 47
imp 467 47
imp 236 468
imp 469 47
imp 470 47
all 471
imp 472 47
imp 473 47
all 474
imp 475 47
imp 476 47
all 477
imp 478 47
imp 479 47
all 480
imp 481 47
* 1 5
= 17 483
imp 484 47
imp 482 485
imp 486 47
imp 487 47
imp 147 488
imp 489 47
imp 490 47
all 491
imp 492 47
imp 493 47
all 494
imp 495 47
s 18
+ 497 1
s 112
* 499 113
s 500
= 498 501
imp 502 47
all 503
imp 504 47
* 1 501
+ 506 18
= 0 507
imp 508 47
all 509
imp 510 47
imp 511 47
imp 505 512
imp 513 47
imp 514 47
imp 496 515
imp 516 47
imp 517 47
imp 128 518
imp 519 47
imp 520 47
all 521
imp 522 47
imp 523 47
all 524
imp 525 47
imp 111 526
all 527
imp 528 47
imp 107 529
imp 530 47
imp 531 47
imp 107 532
imp 533 47
imp 534 47
all 535
imp 536 47
= 17 100
imp 538 47
all 539
imp 540 47
imp 541 47
imp 98 542
imp 543 47
= 129 121
imp 545 47
all 546
imp 547 47
imp 548 47
imp 119 549
imp 550 47
* 130 138
s 552
= 72 553
imp 554 47
all 555
imp 556 47
v n10
* 1 553
+ 559 17
= 558 560
imp 561 47
all 562
imp 563 47
imp 564 47
imp 557 565
imp 566 47
v n16
= 72 568
imp 569 47
all 570
imp 571 47
imp 572 201
all 573
all 574
* 314 5
s 576
= 207 577
imp 578 47
all 579
imp 580 47
* 1 577
+ 582 205
= 17 583
imp 584 47
all 585
imp 586 47
imp 587 47
imp 581 588
imp 589 47
imp 590 47
imp 575 591
imp 592 47
imp 593 47
imp 161 594
imp 595 47
imp 596 47
all 597
imp 598 47
imp 599 47
all 600
imp 601 47
s 311
s 603
+ 604 1
= 605 138
imp 606 47
all 607
imp 608 47
imp 609 304
= 306 603
imp 611 47
all 612
imp 613 47
= 312 364
v n20
s 616
= 72 617
imp 618 47
all 619
imp 620 47
imp 621 201
all 622
all 623
v n18
s 625
s 626
* 627 5
s 628
= 244 629
imp 630 47
all 631
imp 632 47
* 1 629
+ 634 129
= 17 635
imp 636 47
all 637
imp 638 47
imp 639 47
imp 633 640
imp 641 47
imp 642 47
imp 624 643
imp 644 47
imp 645 47
imp 161 646
imp 647 47
imp 648 47
all 649
imp 650 47
imp 651 47
all 652
imp 653 47
imp 654 436
imp 655 47
imp 656 47
imp 615 657
imp 658 47
imp 659 47
all 660
imp 661 47
imp 662 47
all 663
imp 664 47
imp 665 47
all 666
imp 667 47
imp 668 47
all 669
imp 670 47
imp 614 671
imp 672 47
imp 610 673
imp 674 47
imp 675 459
imp 676 47
imp 677 47
imp 298 678
imp 679 47
imp 680 47
imp 274 681
imp 682 47
imp 683 47
imp 602 684
imp 685 47
imp 686 47
all 687
imp 688 47
imp 689 47
all 690
imp 691 47
imp 692 47
all 693
imp 694 47
imp 695 47
all 696
imp 697 47
imp 698 485
imp 699 47
imp 700 47
imp 567 701
imp 702 47
imp 703 47
all 704
imp 705 47
imp 706 47
all 707
imp 708 47
= 129 507
imp 710 47
all 711
imp 712 47
imp 713 47
imp 505 714
imp 715 47
imp 716 47
imp 709 717
imp 718 47
imp 719 47
imp 551 720
imp 721 47
imp 722 47
all 723
imp 724 47
imp 725 47
all 726
imp 727 47
imp 111 728
all 729
imp 730 47
imp 544 731
imp 732 47
imp 733 47
imp 544 734
imp 735 47
imp 736 47
all 737
imp 738 47
imp 739 47
hyp
spec 740 0 741
* 86 0
s 743
= 87 744
imp 745 47
all 746
imp 747 47
* 1 744
+ 749 0
= 0 750
imp 751 47
all 752
imp 753 47
imp 754 47
imp 748 755
imp 756 47
* 112 0
s 758
= 72 759
imp 760 47
all 761
imp 762 47
* 1 759
+ 764 17
= 0 765
imp 766 47
all 767
imp 768 47
imp 769 47
imp 763 770
imp 771 47
v n7
* 130 773
s 774
= 72 775
imp 776 47
all 777
imp 778 47
* 1 775
+ 780 17
= 131 781
imp 782 47
all 783
imp 784 47
imp 785 47
imp 779 786
imp 787 47
= 72 313
imp 789 47
all 790
imp 791 47
imp 792 201
all 793
all 794
* 603 5
s 796
= 207 797
imp 798 47
all 799
imp 800 47
* 1 797
+ 802 205
= 17 803
imp 804 47
all 805
imp 806 47
imp 807 47
imp 801 808
imp 809 47
imp 810 47
imp 795 811
imp 812 47
imp 813 47
imp 161 814
imp 815 47
imp 816 47
all 817
imp 818 47
imp 819 47
all 820
imp 821 47
s 558
s 823
+ 824 1
= 825 138
imp 826 47
all 827
imp 828 47
imp 829 304
= 306 823
imp 831 47
all 832
imp 833 47
= 312 209
= 72 626
imp 836 47
all 837
imp 838 47
imp 839 201
all 840
all 841
s 568
s 843
* 844 5
s 845
= 244 846
imp 847 47
all 848
imp 849 47
* 1 846
+ 851 129
= 17 852
imp 853 47
all 854
imp 855 47
imp 856 47
imp 850 857
imp 858 47
imp 859 47
imp 842 860
imp 861 47
imp 862 47
imp 161 863
imp 864 47
imp 865 47
all 866
imp 867 47
imp 868 47
all 869
imp 870 47
imp 871 436
imp 872 47
imp 873 47
imp 835 874
imp 875 47
imp 876 47
all 877
imp 878 47
imp 879 47
all 880
imp 881 47
imp 882 47
all 883
imp 884 47
imp 885 47
all 886
imp 887 47
imp 834 888
imp 889 47
imp 830 890
imp 891 47
imp 892 459
imp 893 47
imp 894 47
imp 298 895
imp 896 47
imp 897 47
imp 274 898
imp 899 47
imp 900 47
imp 822 901
imp 902 47
imp 903 47
all 904
imp 905 47
imp 906 47
all 907
imp 908 47
imp 909 47
all 910
imp 911 47
imp 912 47
all 913
imp 914 47
imp 915 485
imp 916 47
imp 917 47
imp 788 918
imp 919 47
imp 920 47
all 921
imp 922 47
imp 923 47
all 924
imp 925 47
* 499 0
s 927
= 498 928
imp 929 47
all 930
imp 931 47
* 1 928
+ 933 18
= 0 934
imp 935 47
all 936
imp 937 47
imp 938 47
imp 932 939
imp 940 47
imp 941 47
imp 926 942
imp 943 47
imp 944 47
imp 772 945
imp 946 47
imp 947 47
all 948
imp 949 47
imp 950 47
all 951
imp 952 47
imp 111 953
all 954
imp 955 47
imp 757 956
imp 957 47
imp 958 47
imp 757 959
imp 960 47
spec 535 0 741
spec 91 743 741
mp 748 741 963
* 0 744
+ 965 0
= 0 966
spec 752 0 741
= 1 966
= 966 1
+ 0 0
add0 0
law 972
+ 1 0
= 966 974
= 965 1
* 0 86
spec 44 86 741
= 965 43
s 1
= 744 980
mul0 86
law 982
refl 744
law 984
subst 981 743 0 983 985
refl 965
law 987
subst 979 744 86 986 988
subst 976 977 0 978 989
refl 966
law 991
subst 975 965 0 990 992
subst 970 971 0 973 993
subst 969 966 0 994 992
mp 967 968 995
intro 996
mp 754 964 997
intro 998
mp 757 741 999
spec 84 1 741
= 72 0
imp 1002 47
all 1003
imp 1004 47
= 72 5
imp 1006 47
all 1007
imp 1008 47
imp 50 1009
imp 1005 1010
= 399 17
imp 1012 47
all 1013
imp 1014 47
= 399 5
imp 1016 47
all 1017
imp 1018 47
imp 61 1019
imp 1015 1020
all 1021
spec 69 980 741
spec 1022 0 1023
spec 1011 1 1024
mp 111 1025 741
spec 50 1 741
mp 50 1026 1027
mp 83 1001 1028
intro 1029
dne 1030
intro 1031
gen 1032
mp 955 1000 1033
intro 1034
mp 958 1000 1035
intro 1036
mp 961 962 1037
intro 1038
mp 537 742 1039
intro 1040
gen 1041
gen 1042
gen 1043
intro 1044
imp 50 91
spec 78 0 741
spec 1046 1 1047
mp 50 1048 1027
gen 1049
mp 92 1045 1050
intro 1051
= 980 0
nz 1
law 1054
+ 5 980
+ 5 0
= 1056 1057
+ 1 6
= 1059 974
= 6 0
imp 1060 1061
+ 1 71
= 1063 13
= 71 5
imp 1064 1065
all 1066
spec 41 980 741
spec 1067 0 1068
spec 1062 5 1069
+ 17 6
= 1071 1
+ 71 5
= 1073 1
+ 17 0
= 1 1075
add0 5
law 1077
refl 1057
law 1079
subst 1076 1057 5 1078 1080
subst 1074 5 1057 1081 741
+ 86 13
= 1 1073
+ 86 5
+ 1085 1
+ 86 17
+ 1087 5
= 1088 1
+ 86 8
+ 86 18
= 1091 87
= 25 37
spec 15 5 741
spec 1093 1 1094
refl 1090
law 1096
subst 1092 8 13 1095 1097
+ 1087 1
+ 86 25
= 1099 1100
= 1086 1090
all 1102
spec 23 86 741
spec 1103 5 1104
spec 1101 1 1105
subst 1089 1090 1083 1098 1106
= 1073 13
= 71 1
+ 5 86
spec 1093 86 1094
+ 17 86
= 1 1112
= 1112 1
s 1057
s 1075
= 1116 980
refl 1115
law 1118
subst 1117 1057 5 1078 1119
addS 5 0
law 1121
subst 1114 1115 6 1120 1122
refl 1110
law 1124
subst 1113 1110 6 1123 1125
subst 1109 1110 1085 1111 1126
refl 7
law 1128
subst 1108 6 1085 1127 1129
subst 1074 1086 1083 1107 1130
subst 1084 7 1083 1131 1129
+ 5 87
+ 17 1085
= 1134 1
+ 17 87
= 1136 1100
+ 52 8
+ 5 53
= 1138 1139
all 1140
spec 29 5 741
spec 1141 86 1142
spec 1137 1 1143
subst 1135 1090 1083 1098 1144
= 1071 25
= 6 1
+ 1 86
spec 15 1 741
spec 14 86 1149
= 1 1110
= 1110 1
s 974
= 1115 980
add0 1
law 1155
refl 1153
law 1157
subst 1154 974 1 1156 1158
addS 1 0
law 1160
subst 1152 1153 980 1159 1161
refl 1148
law 1163
subst 1151 1148 980 1162 1164
subst 1147 1148 87 1150 1165
refl 1056
law 1167
subst 1146 980 87 1166 1168
subst 1072 1133 1083 1145 1169
subst 1072 1083 7 1132 1170
subst 1072 7 1057 1082 1171
mp 1058 1070 1172
mp 1053 1055 1173
mp 47 741 1174
intro 1175
gen 1176
mp 82 741 1177
intro 1178
dne 1179
intro 1180
gen 1181
mp 85 1052 1182
intro 1183
= 399 71
imp 1185 47
all 1186
imp 1187 47
spec 1186 1 741
+ 112 5
= 1190 980
= 1 17
+ 52 5
= 1 1193
refl 25
law 1195
subst 1194 25 5 741 1196
refl 5
law 1198
subst 1192 5 25 1197 1199
= 1190 1
+ 86 37
s 25
s 1193
= 1 1204
= 1204 1
+ 37 86
+ 5 52
+ 1208 86
= 1209 1
+ 1 1087
= 1133 1090
spec 29 1 741
spec 28 86 1213
spec 1212 17 1214
+ 1 1112
+ 52 86
+ 5 1217
= 1218 8
+ 1 52
= 53 1220
spec 15 17 741
spec 1221 86 1222
refl 1216
law 1224
subst 1219 1112 1087 1223 1225
+ 1208 1
= 1227 1139
spec 23 1 741
spec 22 17 1229
spec 1228 86 1230
subst 1210 1216 1211 1226 1231
subst 1210 1211 1202 1215 1232
s 37
= 1 1209
+ 37 0
s 1236
+ 1208 0
s 1238
= 1239 980
add0 37
law 1241
refl 1237
law 1243
subst 1240 1236 37 1242 1244
addS 37 0
law 1246
subst 1210 1237 1234 1245 1247
refl 1207
law 1249
subst 1235 1207 1234 1248 1250
= 1204 980
spec 1221 1 1222
refl 1203
law 1254
subst 1252 25 37 1253 1255
subst 1206 1234 1207 1251 1256
subst 1206 1207 1202 1233 1257
subst 1205 1203 1202 1258 1255
+ 86 52
+ 1260 5
= 1261 1
+ 86 1193
= 1263 87
refl 1100
law 1265
subst 1264 25 37 1253 1266
+ 1260 1
+ 86 53
= 1268 1269
spec 1103 17 1104
spec 1270 1 1271
subst 1262 1100 1202 1267 1272
= 1190 13
= 112 1
= 1 1217
= 1217 1
+ 52 0
s 1278
= 1279 980
add0 17
law 1281
refl 1116
law 1283
subst 1280 1075 17 1282 1284
addS 17 0
law 1286
subst 1277 1116 71 1285 1287
refl 1112
law 1289
subst 1276 1112 71 1288 1290
subst 1275 1112 1087 1223 1291
refl 72
law 1293
subst 1274 71 1087 1292 1294
subst 1201 1099 1202 1273 1295
subst 1201 1202 1203 1259 1296
subst 1191 25 5 1200 1297
mp 73 1189 1298
intro 1299
mp 1188 741 1300
intro 1301
gen 1302
mp 60 741 1303
intro 1304
dne 1305
intro 1306
gen 1307
gen 1308
mp 79 1184 1309
intro 1310
+ 113 1
= 1312 17
imp 1313 47
all 1314
imp 1315 47
+ 129 1
= 1317 52
imp 1318 47
all 1319
imp 1320 47
+ 113 8
= 1322 17
spec 1319 8 741
+ 129 18
= 1325 1
= 1 52
+ 113 5
= 1 1328
refl 53
law 1330
subst 1329 53 17 741 1331
refl 17
law 1333
subst 1327 17 53 1332 1334
= 1325 13
= 1 113
+ 129 17
= 1 1338
refl 1328
law 1340
subst 1339 1328 52 741 1341
refl 52
law 1343
subst 1337 52 1328 1342 1344
+ 5 113
+ 1 1346
+ 1328 1
+ 1338 5
= 1 1349
= 1349 1
+ 1346 1
+ 17 129
+ 1353 5
= 1354 1
+ 1 113
+ 5 1356
spec 1141 1 1142
spec 27 113 1358
+ 5 1312
+ 129 5
+ 17 1361
= 1362 25
+ 1 129
= 1317 1364
spec 15 113 741
spec 1365 1 1366
refl 1360
law 1368
subst 1363 1312 1356 1367 1369
+ 1353 1
+ 17 1317
= 1371 1372
+ 1193 1
= 1374 1138
all 1375
spec 23 5 741
spec 1376 113 1377
spec 1373 1 1378
subst 1355 1360 1357 1370 1379
subst 1355 1357 1347 1359 1380
= 1349 13
spec 1365 5 1366
refl 1348
law 1384
subst 1382 1328 1346 1383 1385
subst 1351 1352 1347 1381 1386
subst 1350 1348 1347 1387 1385
+ 113 13
+ 5 17
+ 129 1390
= 1391 1
+ 1 1328
+ 5 1338
= 1394 8
refl 1393
law 1396
subst 1395 1328 1346 1383 1397
+ 129 8
+ 5 1317
= 1399 1400
+ 205 8
+ 205 1
+ 5 1403
= 1402 1404
all 1405
spec 29 113 741
spec 1406 1 1407
spec 1401 5 1408
subst 1392 1393 1347 1398 1409
= 1325 1317
refl 1322
law 1412
subst 1411 8 13 1095 1413
subst 1326 1389 1347 1410 1414
subst 1326 1347 1348 1388 1415
subst 1336 1328 52 1345 1416
subst 1326 53 17 1335 1417
mp 1323 1324 1418
intro 1419
mp 1321 741 1420
intro 1421
gen 1422
mp 56 741 1423
intro 1424
dne 1425
mp 1316 741 1426
intro 1427
gen 1428
mp 56 741 1429
intro 1430
dne 1431
intro 1432
intro 1433
gen 1434
gen 1435
gen 1436
mp 70 1311 1437
intro 1438
spec 48 1 741
spec 3 1 741
mp 3 1440 1441
intro 1442
gen 1443
mp 51 1439 1444
intro 1445
* 0 980
= 1447 0
imp 44 1448
all 1449
* 0 0
= 1451 0
ind 44
mul0 0
law 1454
mp 1452 1453 1455
* 0 6
= 1457 1
+ 43 0
* 0 5
+ 1460 0
= 1461 1
add0 43
law 1463
subst 1462 43 0 741 1464
mulS 0 1
law 1466
subst 1458 1459 0 1465 1467
intro 1468
gen 1469
mp 1450 1456 1470
mp 45 1446 1471
intro 1472
= 53 25
= 52 17
imp 1474 1475
= 1312 8
= 113 5
imp 1477 1478
all 1479
spec 35 17 741
spec 1480 5 1481
spec 1476 1 1482
= 1193 1
= 1208 1
spec 14 5 1149
subst 1485 13 8 1486 741
subst 1484 37 8 1487 1253
mp 31 1483 1488
intro 1489
gen 1490
gen 1491
gen 1492
mp 42 1473 1493
intro 1494
+ 17 980
= 1496 1056
imp 1497 32
imp 33 1498
all 1499
= 1057 974
= 5 1
imp 1501 1502
ind 33
= 17 1
= 1075 1
subst 1506 974 1 1156 741
subst 1505 1057 1 1507 1081
intro 1508
mp 1503 1504 1509
= 1203 9
inj 25 8
law 1512
+ 52 6
= 1514 1
addS 5 1
law 1516
subst 1515 1056 9 1517 741
= 1 1514
addS 17 1
law 1520
refl 1496
law 1522
subst 1519 1496 1203 1521 1523
subst 1206 1496 9 1518 1524
mp 1511 1513 1525
mp 31 741 1526
intro 1527
intro 1528
gen 1529
mp 1500 1510 1530
gen 1531
gen 1532
mp 36 1495 1533
intro 1534
+ 52 18
= 1536 1
+ 52 17
+ 1538 5
= 1539 1
+ 1390 1
+ 17 52
+ 1542 1
+ 17 53
= 1543 1544
spec 1376 17 1377
spec 1545 1 1546
= 1539 13
spec 1221 5 1222
refl 19
law 1550
subst 1548 18 1390 1549 1551
subst 1540 1541 26 1547 1552
= 1 1539
+ 1538 1
+ 52 25
= 1555 1556
= 1348 1322
all 1558
spec 23 17 741
spec 1559 5 1560
spec 1557 1 1561
subst 1554 19 20 1562 1551
subst 1537 19 26 1553 1563
gen 1564
gen 1565
gen 1566
mp 30 1535 1567
intro 1568
+ 18 980
+ 17 1056
= 1570 1571
imp 21 1572
all 1573
+ 8 0
+ 5 974
= 1575 1576
ind 21
+ 18 0
= 1579 1
= 18 25
= 1 1057
refl 974
law 1583
subst 1582 974 1 1156 1584
refl 8
law 1586
subst 1581 1 974 1585 1587
add0 8
law 1589
subst 1580 8 1576 1588 1590
mp 1577 1578 1591
+ 1538 6
= 1593 1
s 19
s 1539
= 1596 1
s 20
s 1536
= 1599 1
+ 17 9
+ 52 497
= 1602 53
= 1 1071
subst 1604 1056 9 1517 1168
refl 1601
law 1606
subst 1603 9 1056 1605 1607
= 1 1602
addS 17 8
law 1610
subst 1609 1601 1598 1611 1607
subst 1600 1601 1571 1608 1612
= 1596 980
refl 1595
law 1615
subst 1614 19 20 741 1616
subst 1597 1598 1571 1613 1617
addS 18 1
law 1619
subst 1594 1595 1571 1618 1620
intro 1621
gen 1622
mp 1574 1592 1623
gen 1624
gen 1625
mp 24 1569 1626
intro 1627
+ 980 5
= 1056 1629
imp 14 1630
all 1631
= 974 2
ind 14
= 1057 1
+ 0 5
= 1 1636
refl 2
law 1638
subst 1637 2 1 1441 1639
subst 1635 1 2 1640 1156
mp 1633 1634 1641
= 497 1
s 13
+ 6 17
= 1 1645
spec 11 1 741
spec 10 5 1647
refl 1629
law 1649
subst 1646 1629 1644 1648 1650
= 497 980
refl 9
law 1653
subst 1652 8 13 741 1654
subst 1643 1644 1629 1651 1655
subst 1072 9 1629 1656 1517
intro 1657
gen 1658
mp 1632 1642 1659
gen 1660
mp 16 1628 1661
intro 1662
+ 6 980
s 1056
= 1664 1665
imp 10 1666
all 1667
+ 980 0
= 1669 1153
ind 10
+ 6 0
= 1672 1
= 6 980
refl 980
law 1675
subst 1674 1 974 1585 1676
add0 980
law 1678
subst 1673 980 1153 1677 1679
mp 1670 1671 1680
+ 71 6
= 1682 1
s 7
s 1073
= 1685 1
s 9
s 497
= 1688 980
refl 1687
law 1690
subst 1689 9 1056 1605 1691
= 1685 980
refl 1684
law 1694
subst 1693 7 9 741 1695
subst 1686 1687 1665 1692 1696
addS 6 1
law 1698
subst 1683 1684 1665 1697 1699
intro 1700
gen 1701
mp 1668 1681 1702
gen 1703
mp 12 1663 1704
intro 1705
+ 0 980
= 1707 980
imp 3 1708
all 1709
= 971 0
ind 3
mp 1711 1712 973
+ 0 6
= 1714 1
s 2
s 1636
= 1717 980
refl 1716
law 1719
subst 1718 2 1 741 1720
addS 0 1
law 1722
subst 1715 1716 980 1721 1723
intro 1724
gen 1725
mp 1710 1713 1726
mp 4 1706 1727"
run_cmd PeanisMeta.Checked.install ``target ``certificate `BernEmptyLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = 0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n10) + n16) = (Nat.succ ((Nat.succ n2) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n5)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n11 = 0) → (n12 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n11) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n11) → False)) → False) → ((((n11 * n12) + n14) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ n2)) + n14) = n5) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n5 + n14) = (Nat.succ n2)) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n5 + n14) = (Nat.succ n2)) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ n2)) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n5) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n5) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n5) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n7 = (n9 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = 0)) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n10) + n16) = (Nat.succ ((Nat.succ n2) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n10)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n5))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n15))) + n11)))))))) ∧ ((((n11 = 0) → (n12 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n11)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n11)) ∧ (((n11 * n12) + n14) = n10))))) ∧ ((((∃ n14 : Nat, (((Nat.succ (Nat.succ n2)) + n14) = n5)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n5 + n14) = (Nat.succ n2))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n5 + n14) = (Nat.succ n2)) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ n2))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n5)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n5) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n5) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n9 = (n12 * n13)))))))))) ∧ (n7 = (n9 * n8)))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7)))))))))))))))))) :=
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
end BernEmptyLinked
