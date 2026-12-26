import Replay

namespace PellFundGenerationCompleteLinked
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
= 116 22
imp 911 18
all 912
imp 913 18
= 116 105
imp 915 18
all 916
imp 917 18
s 110
+ 919 12
* 59 14
s 921
= 920 922
imp 923 18
all 924
imp 925 18
* 12 922
+ 927 110
= 22 928
imp 929 18
all 930
imp 931 18
imp 932 18
imp 926 933
imp 934 18
= 60 32
imp 936 18
all 937
imp 938 18
imp 939 344
all 940
all 941
all 942
imp 943 18
imp 935 944
imp 945 18
imp 946 18
imp 31 947
imp 948 18
imp 949 18
all 950
imp 951 18
imp 952 18
all 953
imp 954 18
imp 955 18
imp 918 956
imp 957 18
imp 958 18
all 959
imp 960 18
imp 914 961
imp 731 962
imp 910 963
imp 155 964
imp 124 965
imp 901 966
imp 850 967
imp 673 968
imp 829 969
imp 827 970
all 971
all 972
all 973
all 974
all 975
all 976
all 977
all 978
all 979
all 980
imp 981 18
imp 825 982
imp 983 18
imp 981 984
imp 825 985"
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
s 50
+ 120 37
= 121 10
imp 122 40
all 123
imp 124 40
+ 54 37
= 126 51
imp 127 40
all 128
imp 129 40
+ 9 10
= 126 131
imp 132 40
all 133
imp 134 40
+ 32 3
* 136 136
+ 137 32
+ 3 3
* 139 139
+ 140 3
+ 138 141
* 142 142
+ 143 138
s 144
+ 145 37
* 32 54
s 147
= 146 148
imp 149 40
all 150
imp 151 40
* 37 148
+ 153 144
= 51 154
imp 155 40
all 156
imp 157 40
imp 158 40
imp 152 159
imp 160 40
+ 5 6
* 162 162
+ 163 5
* 131 131
+ 165 9
+ 164 166
* 167 167
+ 168 164
s 169
+ 170 37
* 120 54
s 172
= 171 173
imp 174 40
all 175
imp 176 40
* 37 173
+ 178 169
= 51 179
imp 180 40
all 181
imp 182 40
imp 183 40
imp 177 184
imp 185 40
= 121 6
imp 187 40
all 188
imp 189 40
s 51
+ 191 37
* 120 10
s 193
= 192 194
imp 195 40
all 196
imp 197 40
* 37 194
+ 199 51
= 9 200
imp 201 40
all 202
imp 203 40
imp 204 40
imp 198 205
imp 206 40
s 54
+ 208 37
s 120
* 210 10
s 211
= 209 212
imp 213 40
all 214
imp 215 40
* 37 212
+ 217 54
= 9 218
imp 219 40
all 220
imp 221 40
imp 222 40
imp 216 223
imp 224 40
= 0 169
+ 50 51
* 227 227
+ 228 50
* 126 126
+ 230 54
+ 229 231
* 232 232
+ 233 229
= 1 234
v n21
* 5 236
v n20
* 6 238
+ 237 239
v n23
v n19
* 9 242
v n18
* 10 244
+ 243 245
* 241 246
v n22
* 10 242
* 9 244
+ 249 250
* 248 251
+ 247 252
+ 240 253
+ 254 51
* 6 236
* 5 238
+ 256 257
* 248 246
* 241 251
+ 259 260
+ 258 261
+ 262 50
= 255 263
* 5 242
* 6 244
+ 265 266
* 9 236
* 10 238
+ 268 269
+ 267 270
+ 271 37
* 6 242
* 5 244
+ 273 274
* 10 236
* 9 238
+ 276 277
+ 275 278
+ 279 54
= 272 280
imp 281 40
imp 56 282
imp 283 40
imp 284 40
imp 264 285
imp 286 40
imp 287 40
imp 53 288
imp 289 40
imp 290 40
imp 235 291
imp 292 40
imp 293 40
imp 226 294
imp 295 40
imp 296 40
all 297
imp 298 40
imp 299 40
all 300
imp 301 40
imp 302 40
all 303
imp 304 40
imp 305 40
all 306
imp 307 40
imp 308 40
all 309
imp 310 40
imp 311 40
all 312
imp 313 40
imp 314 40
all 315
imp 316 40
imp 317 40
all 318
imp 319 40
imp 225 320
imp 207 321
imp 190 322
all 323
all 324
all 325
imp 326 40
imp 186 327
imp 328 40
imp 329 40
imp 161 330
imp 331 40
imp 332 40
all 333
imp 334 40
imp 335 40
all 336
imp 337 40
imp 338 40
imp 135 339
imp 340 40
imp 341 40
all 342
imp 343 40
imp 130 344
imp 125 345
imp 119 346
imp 56 347
imp 53 348
imp 108 349
imp 34 350
imp 12 351
imp 8 352
imp 4 353
all 354
all 355
all 356
all 357
all 358
all 359
all 360
all 361
all 362
all 363
+ 6 9
* 365 365
+ 366 6
* 90 90
+ 368 10
+ 367 369
* 370 370
+ 371 367
s 372
+ 373 37
= 374 148
imp 375 40
all 376
imp 377 40
+ 153 372
= 51 379
imp 380 40
all 381
imp 382 40
imp 383 40
imp 378 384
imp 385 40
= 121 3
imp 387 40
all 388
imp 389 40
+ 257 273
v n17
* 10 392
+ 250 393
* 248 394
* 9 392
+ 245 396
* 236 397
+ 395 398
+ 391 399
+ 400 51
+ 239 265
* 236 394
* 248 397
+ 403 404
+ 402 405
+ 406 50
= 401 407
* 6 392
+ 274 409
+ 277 249
+ 410 411
+ 412 37
* 5 392
+ 266 414
+ 269 243
+ 415 416
+ 417 54
= 413 418
imp 419 40
imp 56 420
imp 421 40
imp 422 40
imp 408 423
imp 424 40
imp 425 40
imp 53 426
imp 427 40
imp 428 40
imp 235 429
imp 430 40
imp 431 40
imp 226 432
imp 433 40
imp 434 40
all 435
imp 436 40
imp 437 40
all 438
imp 439 40
imp 440 40
all 441
imp 442 40
imp 443 40
all 444
imp 445 40
imp 446 40
all 447
imp 448 40
imp 449 40
all 450
imp 451 40
imp 452 40
all 453
imp 454 40
imp 455 40
all 456
imp 457 40
imp 225 458
imp 207 459
imp 390 460
all 461
all 462
all 463
imp 464 40
imp 386 465
imp 466 40
imp 467 40
imp 161 468
imp 469 40
imp 470 40
all 471
imp 472 40
imp 473 40
all 474
imp 475 40
= 32 50
= 3 51
= 3 54
= 3 37
imp 480 40
imp 479 481
imp 482 40
imp 483 40
imp 478 484
imp 485 40
imp 486 40
imp 477 487
imp 488 40
imp 476 489
all 490
all 491
all 492
all 493
all 494
all 495
all 496
all 497
all 498
all 499
s 5
* 501 54
s 502
= 374 503
imp 504 40
all 505
imp 506 40
* 37 503
+ 508 372
= 51 509
imp 510 40
all 511
imp 512 40
imp 513 40
imp 507 514
imp 515 40
v n10
= 121 517
imp 518 40
all 519
imp 520 40
imp 521 322
all 522
all 523
all 524
imp 525 40
imp 516 526
imp 527 40
imp 528 40
imp 161 529
imp 530 40
imp 531 40
all 532
imp 533 40
imp 534 40
all 535
imp 536 40
imp 537 40
all 538
imp 539 40
imp 540 40
all 541
imp 542 40
imp 543 40
all 544
imp 545 40
imp 546 40
all 547
imp 548 40
all 549
all 550
all 551
all 552
all 553
all 554
all 555
+ 517 0
* 557 557
+ 558 517
+ 1 5
* 560 560
+ 561 1
+ 559 562
* 563 563
+ 564 559
s 565
+ 566 37
s 87
* 568 54
s 569
= 567 570
imp 571 40
all 572
imp 573 40
* 37 570
+ 575 565
= 51 576
imp 577 40
all 578
imp 579 40
imp 580 40
imp 574 581
imp 582 40
v n14
= 121 584
imp 585 40
all 586
imp 587 40
v n25
* 5 589
v n24
* 6 591
+ 590 592
v n27
* 9 241
* 10 248
+ 595 596
* 594 597
v n26
* 10 241
* 9 248
+ 600 601
* 599 602
+ 598 603
+ 593 604
+ 605 51
* 6 589
* 5 591
+ 607 608
* 599 597
* 594 602
+ 610 611
+ 609 612
+ 613 50
= 606 614
* 5 241
* 6 248
+ 616 617
* 9 589
* 10 591
+ 619 620
+ 618 621
+ 622 37
* 6 241
* 5 248
+ 624 625
* 10 589
* 9 591
+ 627 628
+ 626 629
+ 630 54
= 623 631
imp 632 40
imp 56 633
imp 634 40
imp 635 40
imp 615 636
imp 637 40
imp 638 40
imp 53 639
imp 640 40
imp 641 40
imp 235 642
imp 643 40
imp 644 40
imp 226 645
imp 646 40
imp 647 40
all 648
imp 649 40
imp 650 40
all 651
imp 652 40
imp 653 40
all 654
imp 655 40
imp 656 40
all 657
imp 658 40
imp 659 40
all 660
imp 661 40
imp 662 40
all 663
imp 664 40
imp 665 40
all 666
imp 667 40
imp 668 40
all 669
imp 670 40
imp 225 671
imp 207 672
imp 588 673
all 674
all 675
all 676
imp 677 40
imp 583 678
imp 679 40
imp 680 40
imp 161 681
imp 682 40
imp 683 40
all 684
imp 685 40
imp 686 40
all 687
imp 688 40
= 374 570
imp 690 40
all 691
imp 692 40
+ 575 372
= 51 694
imp 695 40
all 696
imp 697 40
imp 698 40
imp 693 699
imp 700 40
imp 701 678
imp 702 40
imp 703 40
imp 161 704
imp 705 40
imp 706 40
all 707
imp 708 40
imp 709 40
all 710
imp 711 40
= 5 50
= 6 51
= 9 54
= 10 37
imp 716 40
imp 715 717
imp 718 40
imp 719 40
imp 714 720
imp 721 40
imp 722 40
imp 713 723
imp 724 40
imp 712 725
imp 689 726
all 727
all 728
all 729
all 730
all 731
all 732
all 733
all 734
all 735
all 736
all 737
all 738
all 739
all 740
all 741
s 568
* 743 54
s 744
= 374 745
imp 746 40
all 747
imp 748 40
* 37 745
+ 750 372
= 51 751
imp 752 40
all 753
imp 754 40
imp 755 40
imp 749 756
imp 757 40
s 584
= 121 759
imp 760 40
all 761
imp 762 40
imp 763 673
all 764
all 765
all 766
imp 767 40
imp 758 768
imp 769 40
imp 770 40
imp 161 771
imp 772 40
imp 773 40
all 774
imp 775 40
imp 776 40
all 777
imp 778 40
* 5 60
* 6 87
+ 780 781
* 9 517
* 10 0
+ 783 784
* 584 785
* 10 517
* 9 0
+ 787 788
* 65 789
+ 786 790
+ 782 791
+ 792 51
* 6 60
* 5 87
+ 794 795
* 65 785
* 584 789
+ 797 798
+ 796 799
+ 800 50
= 793 801
* 5 517
* 6 0
+ 803 804
* 9 60
* 10 87
+ 806 807
+ 805 808
+ 809 37
* 6 517
* 5 0
+ 811 812
* 10 60
* 9 87
+ 814 815
+ 813 816
+ 817 54
= 810 818
imp 819 40
imp 56 820
imp 821 40
imp 822 40
imp 802 823
imp 824 40
imp 825 40
imp 53 826
imp 827 40
imp 779 828
imp 689 829
all 830
all 831
all 832
all 833
all 834
all 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
all 844
* 10 63
* 9 67
+ 846 847
+ 59 848
+ 849 3
* 9 63
* 10 67
+ 851 852
+ 73 853
+ 854 32
= 850 855
* 517 67
+ 114 857
+ 59 858
+ 859 3
* 517 63
+ 861 110
+ 73 862
+ 863 32
= 860 864
imp 865 40
imp 56 866
imp 867 40
imp 868 40
imp 53 869
imp 870 40
imp 537 871
all 872
all 873
all 874
all 875
all 876
imp 856 877
imp 56 878
imp 53 879
imp 12 880
all 881
all 882
all 883
all 884
all 885
all 886
imp 537 125
all 888
all 889
all 890
all 891
all 892
imp 125 893
imp 856 894
imp 56 895
imp 53 896
imp 12 897
all 898
all 899
all 900
all 901
all 902
all 903
= 209 51
imp 905 40
all 906
imp 907 40
s 501
* 909 54
s 910
= 374 911
imp 912 40
all 913
imp 914 40
* 37 911
+ 916 372
= 51 917
imp 918 40
all 919
imp 920 40
imp 921 40
imp 915 922
imp 923 40
s 517
= 121 925
imp 926 40
all 927
imp 928 40
imp 929 322
all 930
all 931
all 932
imp 933 40
imp 924 934
imp 935 40
imp 936 40
imp 161 937
imp 938 40
imp 939 40
all 940
imp 941 40
imp 942 40
all 943
imp 944 40
imp 945 908
all 946
all 947
all 948
all 949
all 950
imp 908 951
imp 125 952
imp 856 953
imp 56 954
imp 53 955
imp 12 956
all 957
all 958
all 959
all 960
all 961
all 962
imp 963 40
imp 904 964
imp 965 40
imp 966 40
imp 887 967
imp 968 40
imp 969 40
imp 845 970
imp 971 40
imp 972 40
imp 742 973
imp 974 40
imp 975 40
imp 556 976
imp 977 40
imp 978 40
imp 500 979
imp 980 40
hyp
mp 981 982 982
mp 364 983 982
intro 984
intro 985
intro 986"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellFundGenerationCompleteLinked.verified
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
end PellFundGenerationCompleteLinked
