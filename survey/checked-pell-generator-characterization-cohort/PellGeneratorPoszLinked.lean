import Replay

namespace PellGeneratorPoszLinked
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
v n7
s 47
* 48 14
s 49
= 46 50
imp 51 18
all 52
imp 53 18
* 12 50
+ 55 44
= 22 56
imp 57 18
all 58
imp 59 18
imp 60 18
imp 54 61
imp 62 18
s 38
+ 64 12
v n10
= 65 66
imp 67 18
all 68
imp 69 18
s 22
+ 71 12
* 64 37
s 73
= 72 74
imp 75 18
all 76
imp 77 18
* 12 74
+ 79 22
= 33 80
imp 81 18
all 82
imp 83 18
imp 84 18
imp 78 85
imp 86 18
s 14
+ 88 12
s 64
* 90 37
s 91
= 89 92
imp 93 18
all 94
imp 95 18
* 12 92
+ 97 14
= 33 98
imp 99 18
all 100
imp 101 18
imp 102 18
imp 96 103
imp 104 18
v n9
+ 47 32
* 107 107
+ 108 47
+ 33 37
* 110 110
+ 111 33
+ 109 112
* 113 113
+ 114 109
= 106 115
v n8
+ 38 22
* 118 118
+ 119 38
+ 14 12
* 121 121
+ 122 14
+ 120 123
* 124 124
+ 125 120
= 117 126
* 38 22
= 128 0
v n21
* 47 130
v n20
* 32 132
+ 131 133
v n23
v n19
* 33 136
v n18
* 37 138
+ 137 139
* 135 140
v n22
* 37 136
* 33 138
+ 143 144
* 142 145
+ 141 146
+ 134 147
+ 148 22
* 32 130
* 47 132
+ 150 151
* 142 140
* 135 145
+ 153 154
+ 152 155
+ 156 38
= 149 157
* 14 12
= 159 0
* 47 136
* 32 138
+ 161 162
* 33 130
* 37 132
+ 164 165
+ 163 166
+ 167 12
* 32 136
* 47 138
+ 169 170
* 37 130
* 33 132
+ 172 173
+ 171 174
+ 175 14
= 168 176
imp 177 18
imp 160 178
imp 179 18
imp 180 18
imp 158 181
imp 182 18
imp 183 18
imp 129 184
imp 185 18
imp 186 18
imp 127 187
imp 188 18
imp 189 18
imp 116 190
imp 191 18
imp 192 18
all 193
imp 194 18
imp 195 18
all 196
imp 197 18
imp 198 18
all 199
imp 200 18
imp 201 18
all 202
imp 203 18
imp 204 18
all 205
imp 206 18
imp 207 18
all 208
imp 209 18
imp 210 18
all 211
imp 212 18
imp 213 18
all 214
imp 215 18
imp 105 216
imp 87 217
imp 70 218
all 219
all 220
all 221
imp 222 18
imp 63 223
imp 224 18
imp 225 18
imp 31 226
imp 227 18
imp 228 18
all 229
imp 230 18
imp 231 18
all 232
imp 233 18
= 0 0
imp 235 234
= 37 0
+ 1 12
= 238 0
imp 239 18
all 240
imp 241 18
= 46 16
imp 243 18
all 244
imp 245 18
+ 23 44
= 22 247
imp 248 18
all 249
imp 250 18
imp 251 18
imp 246 252
imp 253 18
= 65 0
imp 255 18
all 256
imp 257 18
v n25
* 47 259
v n24
* 32 261
+ 260 262
v n27
* 33 135
* 37 142
+ 265 266
* 264 267
v n26
* 37 135
* 33 142
+ 270 271
* 269 272
+ 268 273
+ 263 274
+ 275 22
* 32 259
* 47 261
+ 277 278
* 269 267
* 264 272
+ 280 281
+ 279 282
+ 283 38
= 276 284
* 47 135
* 32 142
+ 286 287
* 33 259
* 37 261
+ 289 290
+ 288 291
+ 292 12
* 32 135
* 47 142
+ 294 295
* 37 259
* 33 261
+ 297 298
+ 296 299
+ 300 14
= 293 301
imp 302 18
imp 160 303
imp 304 18
imp 305 18
imp 285 306
imp 307 18
imp 308 18
imp 129 309
imp 310 18
imp 311 18
imp 127 312
imp 313 18
imp 314 18
imp 116 315
imp 316 18
imp 317 18
all 318
imp 319 18
imp 320 18
all 321
imp 322 18
imp 323 18
all 324
imp 325 18
imp 326 18
all 327
imp 328 18
imp 329 18
all 330
imp 331 18
imp 332 18
all 333
imp 334 18
imp 335 18
all 336
imp 337 18
imp 338 18
all 339
imp 340 18
imp 105 341
imp 87 342
imp 258 343
all 344
all 345
all 346
imp 347 18
imp 254 348
imp 349 18
imp 350 18
imp 31 351
imp 352 18
imp 353 18
all 354
imp 355 18
imp 356 18
all 357
imp 358 18
= 47 38
= 32 22
= 33 12
= 37 14
imp 363 18
imp 362 364
imp 365 18
imp 366 18
imp 361 367
imp 368 18
imp 369 18
imp 360 370
imp 371 18
imp 359 372
all 373
all 374
all 375
all 376
imp 242 377
imp 237 378
imp 379 18
imp 236 380
imp 381 18
imp 234 382
all 383
all 384
all 385
all 386
all 387
all 388
all 389
all 390
all 391
all 392
all 393"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
v n3
+ 94 1
= 95 17
imp 96 89
all 97
imp 98 89
= 25 5
imp 100 89
all 101
imp 102 89
= 95 5
imp 104 89
all 105
imp 106 89
imp 103 107
imp 99 108
all 109
all 110
all 111
= 7 5
imp 113 89
all 114
imp 115 89
imp 116 89
all 117
v n4
= 119 0
+ 51 1
= 121 0
imp 122 89
all 123
imp 124 89
+ 51 0
* 126 126
+ 127 51
+ 0 0
* 129 129
+ 130 0
+ 128 131
* 132 132
+ 133 128
s 134
+ 135 1
* 51 5
s 137
= 136 138
imp 139 89
all 140
imp 141 89
* 1 138
+ 143 134
= 17 144
imp 145 89
all 146
imp 147 89
imp 148 89
imp 142 149
imp 150 89
v n6
v n5
+ 152 153
* 154 154
+ 155 152
+ 119 94
* 157 157
+ 158 119
+ 156 159
* 160 160
+ 161 156
s 162
+ 163 1
= 164 138
imp 165 89
all 166
imp 167 89
+ 143 162
= 17 169
imp 170 89
all 171
imp 172 89
imp 173 89
imp 168 174
imp 175 89
s 94
+ 177 1
= 178 0
imp 179 89
all 180
imp 181 89
s 17
+ 183 1
* 177 119
s 185
= 184 186
imp 187 89
all 188
imp 189 89
* 1 186
+ 191 17
= 153 192
imp 193 89
all 194
imp 195 89
imp 196 89
imp 190 197
imp 198 89
s 177
* 200 119
s 201
= 7 202
imp 203 89
all 204
imp 205 89
* 1 202
+ 207 5
= 153 208
imp 209 89
all 210
imp 211 89
imp 212 89
imp 206 213
imp 214 89
v n9
v n7
+ 217 152
* 218 218
+ 219 217
+ 153 119
* 221 221
+ 222 153
+ 220 223
* 224 224
+ 225 220
= 216 226
v n8
+ 94 17
* 229 229
+ 230 94
* 8 8
+ 232 5
+ 231 233
* 234 234
+ 235 231
= 228 236
* 94 17
= 238 0
v n25
* 217 240
v n24
* 152 242
+ 241 243
v n27
v n23
* 153 246
v n22
* 119 248
+ 247 249
* 245 250
v n26
* 119 246
* 153 248
+ 253 254
* 252 255
+ 251 256
+ 244 257
+ 258 17
* 152 240
* 217 242
+ 260 261
* 252 250
* 245 255
+ 263 264
+ 262 265
+ 266 94
= 259 267
= 59 0
* 217 246
* 152 248
+ 270 271
* 153 240
* 119 242
+ 273 274
+ 272 275
+ 276 1
* 152 246
* 217 248
+ 278 279
* 119 240
* 153 242
+ 281 282
+ 280 283
+ 284 5
= 277 285
imp 286 89
imp 269 287
imp 288 89
imp 289 89
imp 268 290
imp 291 89
imp 292 89
imp 239 293
imp 294 89
imp 295 89
imp 237 296
imp 297 89
imp 298 89
imp 227 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 307 89
all 308
imp 309 89
imp 310 89
all 311
imp 312 89
imp 313 89
all 314
imp 315 89
imp 316 89
all 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 322 89
all 323
imp 324 89
imp 215 325
imp 199 326
imp 182 327
all 328
all 329
all 330
imp 331 89
imp 176 332
imp 333 89
imp 334 89
imp 151 335
imp 336 89
imp 337 89
all 338
imp 339 89
imp 340 89
all 341
imp 342 89
= 217 94
= 152 17
= 153 1
= 119 5
imp 347 89
imp 346 348
imp 349 89
imp 350 89
imp 345 351
imp 352 89
imp 353 89
imp 344 354
imp 355 89
imp 343 356
all 357
all 358
all 359
all 360
imp 125 361
imp 120 362
= 0 0
s 217
* 365 5
s 366
= 164 367
imp 368 89
all 369
imp 370 89
* 1 367
+ 372 162
= 17 373
imp 374 89
all 375
imp 376 89
imp 377 89
imp 371 378
imp 379 89
v n10
= 178 381
imp 382 89
all 383
imp 384 89
v n21
* 217 386
v n20
* 152 388
+ 387 389
v n19
* 153 391
v n18
* 119 393
+ 392 394
* 246 395
* 119 391
* 153 393
+ 397 398
* 248 399
+ 396 400
+ 390 401
+ 402 17
* 152 386
* 217 388
+ 404 405
* 248 395
* 246 399
+ 407 408
+ 406 409
+ 410 94
= 403 411
* 217 391
* 152 393
+ 413 414
* 153 386
* 119 388
+ 416 417
+ 415 418
+ 419 1
* 152 391
* 217 393
+ 421 422
* 119 386
* 153 388
+ 424 425
+ 423 426
+ 427 5
= 420 428
imp 429 89
imp 269 430
imp 431 89
imp 432 89
imp 412 433
imp 434 89
imp 435 89
imp 239 436
imp 437 89
imp 438 89
imp 237 439
imp 440 89
imp 441 89
imp 227 442
imp 443 89
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 453 89
all 454
imp 455 89
imp 456 89
all 457
imp 458 89
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 215 468
imp 199 469
imp 385 470
all 471
all 472
all 473
imp 474 89
imp 380 475
imp 476 89
imp 477 89
imp 151 478
imp 479 89
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 364 486
hyp
intro 488
mp 487 488 489
spec 117 0 488
= 2 0
imp 492 89
all 493
imp 494 89
= 121 5
imp 496 89
all 497
imp 498 89
imp 92 499
imp 125 500
= 121 17
imp 502 89
all 503
imp 504 89
imp 103 499
imp 505 506
all 507
spec 111 51 488
spec 508 0 509
spec 501 0 510
mp 125 511 488
spec 92 0 488
mp 495 512 513
mp 125 491 514
intro 515
dne 516
intro 517
intro 518
mp 363 490 519
intro 520
intro 521
gen 522
gen 523
gen 524
gen 525
gen 526
gen 527
gen 528
gen 529
gen 530
gen 531
gen 532
intro 533
s 1
= 535 0
nz 1
law 537
+ 5 535
+ 5 0
= 539 540
+ 1 6
+ 1 0
= 542 543
= 6 0
imp 544 545
+ 1 183
= 547 13
= 183 5
imp 548 549
all 550
spec 46 535 488
spec 551 0 552
spec 546 5 553
+ 17 6
= 555 1
+ 183 5
= 557 1
+ 17 0
= 1 559
add0 5
law 561
refl 540
law 563
subst 560 540 5 562 564
subst 558 5 540 565 488
+ 51 13
= 1 557
+ 51 5
+ 569 1
+ 51 17
+ 571 5
= 572 1
+ 51 8
+ 51 18
= 575 121
= 25 42
spec 15 5 488
spec 577 1 578
refl 574
law 580
subst 576 8 13 579 581
+ 571 1
+ 51 25
= 583 584
= 570 574
all 586
spec 23 51 488
spec 587 5 588
spec 585 1 589
subst 573 574 567 582 590
= 557 13
= 183 1
+ 5 51
spec 577 51 578
+ 17 51
= 1 596
= 596 1
s 540
s 559
= 600 535
refl 599
law 602
subst 601 540 5 562 603
addS 5 0
law 605
subst 598 599 6 604 606
refl 594
law 608
subst 597 594 6 607 609
subst 593 594 569 595 610
refl 7
law 612
subst 592 6 569 611 613
subst 558 570 567 591 614
subst 568 7 567 615 613
+ 5 121
+ 17 569
= 618 1
+ 17 121
= 620 584
+ 94 8
+ 5 95
= 622 623
all 624
spec 34 5 488
spec 625 51 626
spec 621 1 627
subst 619 574 567 582 628
= 555 25
= 6 1
+ 1 51
spec 15 1 488
spec 14 51 633
= 1 594
= 594 1
s 543
= 599 535
add0 1
law 639
refl 637
law 641
subst 638 543 1 640 642
addS 1 0
law 644
subst 636 637 535 643 645
refl 632
law 647
subst 635 632 535 646 648
subst 631 632 121 634 649
refl 539
law 651
subst 630 535 121 650 652
subst 556 617 567 629 653
subst 556 567 7 616 654
subst 556 7 540 566 655
mp 541 554 656
mp 536 538 657
mp 89 488 658
intro 659
gen 660
mp 115 488 661
intro 662
dne 663
intro 664
gen 665
mp 118 534 666
intro 667
+ 119 1
= 669 17
imp 670 89
all 671
imp 672 89
+ 153 1
= 674 94
imp 675 89
all 676
imp 677 89
+ 119 8
= 679 17
spec 676 8 488
+ 153 18
= 682 1
= 1 94
+ 119 5
= 1 685
refl 95
law 687
subst 686 95 17 488 688
refl 17
law 690
subst 684 17 95 689 691
= 682 13
= 1 119
+ 153 17
= 1 695
refl 685
law 697
subst 696 685 94 488 698
refl 94
law 700
subst 694 94 685 699 701
+ 5 119
+ 1 703
+ 685 1
+ 695 5
= 1 706
= 706 1
+ 703 1
+ 17 153
+ 710 5
= 711 1
+ 1 119
+ 5 713
spec 625 1 626
spec 32 119 715
+ 5 669
+ 153 5
+ 17 718
= 719 25
+ 1 153
= 674 721
spec 15 119 488
spec 722 1 723
refl 717
law 725
subst 720 669 713 724 726
+ 710 1
+ 17 674
= 728 729
+ 94 5
+ 731 1
= 732 622
all 733
spec 23 5 488
spec 734 119 735
spec 730 1 736
subst 712 717 714 727 737
subst 712 714 704 716 738
= 706 13
spec 722 5 723
refl 705
law 742
subst 740 685 703 741 743
subst 708 709 704 739 744
subst 707 705 704 745 743
+ 119 13
+ 5 17
+ 153 748
= 749 1
+ 1 685
+ 5 695
= 752 8
refl 751
law 754
subst 753 685 703 741 755
+ 153 8
+ 5 674
= 757 758
+ 152 8
+ 152 1
+ 5 761
= 760 762
all 763
spec 34 119 488
spec 764 1 765
spec 759 5 766
subst 750 751 704 756 767
= 682 674
refl 679
law 770
subst 769 8 13 579 771
subst 683 747 704 768 772
subst 683 704 705 746 773
subst 693 685 94 702 774
subst 683 95 17 692 775
mp 680 681 776
intro 777
mp 678 488 778
intro 779
gen 780
mp 98 488 781
intro 782
dne 783
mp 673 488 784
intro 785
gen 786
mp 98 488 787
intro 788
dne 789
intro 790
intro 791
gen 792
gen 793
gen 794
mp 112 668 795
intro 796
spec 90 1 488
spec 3 1 488
mp 3 798 799
intro 800
gen 801
mp 93 797 802
intro 803
* 69 535
* 5 535
* 17 806
= 805 807
imp 84 808
all 809
* 59 0
* 1 0
* 5 812
= 811 813
ind 84
* 69 0
= 816 1
= 0 1
* 5 0
* 17 0
= 820 70
= 1 819
mul0 1
law 823
refl 812
law 825
subst 822 812 0 824 826
refl 819
law 828
subst 821 0 812 827 829
= 1 820
mul0 5
law 832
subst 831 819 0 833 829
subst 818 819 813 830 834
mul0 59
law 836
subst 817 0 813 835 837
mp 814 815 838
* 238 6
= 840 1
+ 82 69
* 238 5
+ 843 238
= 844 1
+ 83 69
* 94 69
+ 847 238
= 848 1
+ 59 5
* 17 850
+ 69 17
* 94 852
* 94 1
= 853 854
* 17 6
= 1 856
mulS 5 1
law 858
refl 806
law 860
subst 857 806 850 859 861
refl 851
law 863
subst 855 850 806 862 864
= 1 853
+ 69 1
* 94 867
+ 847 854
= 868 869
* 119 8
* 119 5
* 119 1
+ 872 873
= 871 874
all 875
spec 74 17 488
spec 876 59 877
spec 870 5 878
subst 866 851 846 879 864
subst 849 851 807 865 880
+ 1 238
= 844 882
refl 842
law 884
subst 883 82 83 488 885
subst 845 846 807 881 886
mulS 69 1
law 888
subst 841 842 807 887 889
intro 890
gen 891
mp 810 839 892
gen 893
gen 894
mp 87 804 895
intro 896
* 229 5
= 898 1
* 1 18
* 5 229
= 901 1
* 1 17
+ 903 64
* 5 94
* 5 17
+ 905 906
= 907 1
+ 70 64
* 94 5
+ 910 906
+ 910 1
= 911 912
spec 66 1 488
spec 65 5 914
refl 909
law 916
subst 913 64 59 915 917
+ 1 906
= 907 919
spec 65 17 914
refl 904
law 922
subst 920 903 70 921 923
subst 908 909 77 918 924
* 5 95
+ 905 59
= 926 927
spec 74 1 488
spec 73 17 929
spec 928 5 930
subst 902 904 77 925 931
* 229 1
* 1 229
= 933 934
spec 66 18 488
spec 935 1 936
subst 899 900 77 932 937
gen 938
gen 939
gen 940
mp 81 897 941
intro 942
* 17 539
* 17 535
+ 69 945
= 944 946
imp 72 947
all 948
* 5 543
+ 59 819
= 950 951
ind 72
* 17 540
= 954 1
= 69 1
+ 59 0
+ 69 0
= 958 867
refl 957
law 960
subst 959 0 819 834 961
= 1 958
add0 59
law 964
subst 963 957 59 965 961
subst 956 957 951 962 966
= 954 70
refl 950
law 969
subst 968 543 1 640 970
subst 955 59 951 967 971
mp 952 953 972
* 94 555
= 974 1
* 17 9
s 18
* 94 977
= 978 1
+ 68 17
* 94 18
+ 981 94
= 982 1
+ 71 17
+ 238 910
+ 985 94
= 986 1
+ 70 17
+ 69 988
+ 910 94
+ 238 990
+ 238 1
= 991 992
* 94 6
= 1 994
mulS 17 1
law 996
refl 945
law 998
subst 995 945 988 997 999
refl 989
law 1001
subst 993 988 945 1000 1002
+ 985 1
+ 238 912
= 1004 1005
* 119 94
+ 1007 5
+ 1008 1
+ 1007 8
= 1009 1010
all 1011
spec 23 69 488
spec 1012 70 1013
spec 1006 17 1014
subst 987 989 946 1003 1015
+ 1 94
= 982 1017
refl 980
law 1019
subst 1018 68 71 488 1020
subst 983 984 946 1016 1021
mulS 17 8
law 1023
subst 979 980 946 1022 1024
= 974 854
addS 5 1
law 1027
refl 944
law 1029
subst 1026 539 9 1028 1030
subst 975 976 946 1025 1031
intro 1032
gen 1033
mp 949 973 1034
gen 1035
gen 1036
mp 75 943 1037
intro 1038
* 535 5
= 806 1040
imp 65 1041
all 1042
= 812 48
ind 65
= 819 1
* 0 5
= 1 1047
spec 49 1 488
refl 48
law 1050
subst 1048 48 0 1049 1051
subst 1046 0 48 1052 824
mp 1044 1045 1053
= 856 1
= 852 1
+ 64 5
* 6 17
= 1 1058
spec 62 1 488
spec 61 5 1060
refl 1040
law 1062
subst 1059 1040 1057 1061 1063
= 852 42
refl 850
law 1066
subst 1065 59 64 488 1067
subst 1056 1057 1040 1064 1068
subst 1055 850 1040 1069 859
intro 1070
gen 1071
mp 1043 1054 1072
gen 1073
mp 67 1039 1074
intro 1075
* 6 535
+ 806 535
= 1077 1078
imp 61 1079
all 1080
* 535 0
+ 812 0
= 1082 1083
ind 61
* 6 0
= 1086 1
+ 819 0
= 1 1088
add0 812
law 1090
refl 1083
law 1092
subst 1089 1083 812 1091 1093
subst 818 812 1083 1094 827
mul0 535
law 1096
subst 1087 0 1083 1095 1097
mp 1084 1085 1098
* 183 6
= 1100 1
+ 58 6
* 183 5
+ 1103 183
= 1104 1
+ 60 6
+ 69 5
+ 1107 183
= 1108 1
+ 60 5
s 1110
+ 1107 17
s 1112
= 1113 1
+ 850 1
s 1115
+ 852 5
s 1117
= 1118 1
+ 850 535
+ 852 6
= 1121 542
refl 1120
law 1123
subst 1122 850 806 862 1124
= 1 1121
addS 850 1
law 1127
subst 1126 1120 1116 1128 1124
subst 1119 1120 1078 1125 1129
= 1113 535
+ 1107 1
+ 867 5
= 1132 1133
+ 238 5
+ 1135 1
+ 992 5
= 1136 1137
all 1138
spec 29 59 488
spec 1139 1 1140
spec 1134 5 1141
refl 1111
law 1143
subst 1131 1110 1115 1142 1144
subst 1114 1116 1078 1130 1145
addS 60 5
law 1147
subst 1109 1111 1078 1146 1148
= 1104 547
refl 1102
law 1151
subst 1150 58 60 488 1152
subst 1105 1106 1078 1149 1153
mulS 6 1
law 1155
subst 1101 1102 1078 1154 1156
intro 1157
gen 1158
mp 1081 1099 1159
gen 1160
mp 63 1076 1161
intro 1162
* 51 535
= 1164 535
imp 56 1165
all 1166
* 51 0
= 1168 0
ind 56
mul0 51
law 1171
mp 1169 1170 1172
* 51 6
= 1174 1
+ 55 51
+ 137 51
= 1177 1
+ 55 0
s 1179
+ 137 0
s 1181
= 1182 1
s 55
= 138 535
refl 1184
law 1186
subst 1185 55 1 488 1187
= 1182 535
add0 55
law 1190
refl 1180
law 1192
subst 1189 1179 55 1191 1193
subst 1183 1184 535 1188 1194
addS 55 0
law 1196
subst 1178 1180 535 1195 1197
mulS 51 1
law 1199
subst 1175 1176 535 1198 1200
intro 1201
gen 1202
mp 1167 1173 1203
mp 57 1163 1204
intro 1205
* 5 51
= 1207 1
+ 812 1
+ 819 5
= 1210 1
= 1210 13
refl 1209
law 1213
subst 1212 812 0 824 1214
subst 1211 2 1 799 1215
mulS 1 0
law 1217
subst 1208 1209 1 1216 1218
gen 1219
mp 54 1206 1220
intro 1221
* 0 535
= 1223 0
imp 49 1224
all 1225
* 0 0
= 1227 0
ind 49
mul0 0
law 1230
mp 1228 1229 1231
* 0 6
= 1233 1
+ 48 0
+ 1047 0
= 1236 1
add0 48
law 1238
subst 1237 48 0 488 1239
mulS 0 1
law 1241
subst 1234 1235 0 1240 1242
intro 1243
gen 1244
mp 1226 1232 1245
mp 50 1222 1246
intro 1247
= 95 25
= 94 17
imp 1249 1250
= 669 8
imp 1252 347
all 1253
spec 40 17 488
spec 1254 5 1255
spec 1251 1 1256
= 731 1
+ 5 94
= 1259 1
spec 14 5 633
subst 1260 13 8 1261 488
= 95 1017
spec 15 17 488
spec 1263 1 1264
subst 1258 42 8 1262 1265
mp 36 1257 1266
intro 1267
gen 1268
gen 1269
gen 1270
mp 47 1248 1271
intro 1272
+ 17 535
= 1274 539
imp 1275 37
imp 38 1276
all 1277
= 540 543
= 5 1
imp 1279 1280
ind 38
= 17 1
= 559 1
subst 1284 543 1 640 488
subst 1283 540 1 1285 565
intro 1286
mp 1281 1282 1287
s 25
= 1289 9
inj 25 8
law 1291
s 731
= 1293 1
+ 94 6
= 1295 1
subst 1296 539 9 1028 488
= 1 1295
addS 17 1
law 1299
refl 1274
law 1301
subst 1298 1274 1289 1300 1302
subst 1294 1274 9 1297 1303
mp 1290 1292 1304
mp 36 488 1305
intro 1306
intro 1307
gen 1308
mp 1278 1288 1309
gen 1310
gen 1311
mp 41 1273 1312
intro 1313
+ 94 18
= 1315 1
+ 229 5
= 1317 1
+ 748 1
+ 17 94
+ 1320 1
+ 17 95
= 1321 1322
spec 734 17 735
spec 1323 1 1324
= 1317 13
spec 1263 5 1264
refl 19
law 1328
subst 1326 18 748 1327 1329
subst 1318 1319 31 1325 1330
= 1 1317
+ 229 1
+ 94 25
= 1333 1334
= 705 679
all 1336
spec 23 17 488
spec 1337 5 1338
spec 1335 1 1339
subst 1332 19 20 1340 1329
subst 1316 19 31 1331 1341
gen 1342
gen 1343
gen 1344
mp 35 1314 1345
intro 1346
+ 17 13
+ 731 17
= 1 1349
spec 1337 1 1338
spec 733 5 1351
refl 26
law 1353
subst 1350 26 1348 1352 1354
= 1315 95
refl 20
law 1357
subst 1356 8 13 579 1358
subst 1316 1348 26 1355 1359
subst 1318 20 26 1360 1340
gen 1361
gen 1362
gen 1363
mp 30 1347 1364
intro 1365
+ 18 535
+ 17 539
= 1367 1368
imp 21 1369
all 1370
+ 8 0
+ 5 543
= 1372 1373
ind 21
+ 18 0
= 1376 1
= 18 25
= 1 540
refl 543
law 1380
subst 1379 543 1 640 1381
refl 8
law 1383
subst 1378 1 543 1382 1384
add0 8
law 1386
subst 1377 8 1373 1385 1387
mp 1374 1375 1388
+ 229 6
= 1390 1
s 19
s 1317
= 1393 1
s 20
s 1315
= 1396 1
+ 17 9
+ 94 977
= 1399 95
= 1 555
subst 1401 539 9 1028 652
refl 1398
law 1403
subst 1400 9 539 1402 1404
= 1 1399
addS 17 8
law 1407
subst 1406 1398 1395 1408 1404
subst 1397 1398 1368 1405 1409
= 1393 535
refl 1392
law 1412
subst 1411 19 20 488 1413
subst 1394 1395 1368 1410 1414
addS 18 1
law 1416
subst 1391 1392 1368 1415 1417
intro 1418
gen 1419
mp 1371 1389 1420
gen 1421
gen 1422
mp 24 1366 1423
intro 1424
+ 535 5
= 539 1426
imp 14 1427
all 1428
= 543 2
ind 14
= 540 1
+ 0 5
= 1 1433
refl 2
law 1435
subst 1434 2 1 799 1436
subst 1432 1 2 1437 640
mp 1430 1431 1438
= 977 1
s 13
+ 6 17
= 1 1442
spec 11 1 488
spec 10 5 1444
refl 1426
law 1446
subst 1443 1426 1441 1445 1447
= 977 535
refl 9
law 1450
subst 1449 8 13 488 1451
subst 1440 1441 1426 1448 1452
subst 556 9 1426 1453 1028
intro 1454
gen 1455
mp 1429 1439 1456
gen 1457
mp 16 1425 1458
intro 1459
+ 6 535
s 539
= 1461 1462
imp 10 1463
all 1464
+ 535 0
= 1466 637
ind 10
+ 6 0
= 1469 1
= 6 535
refl 535
law 1472
subst 1471 1 543 1382 1473
add0 535
law 1475
subst 1470 535 637 1474 1476
mp 1467 1468 1477
+ 183 6
= 1479 1
s 7
s 557
= 1482 1
s 9
s 977
= 1485 535
refl 1484
law 1487
subst 1486 9 539 1402 1488
= 1482 535
refl 1481
law 1491
subst 1490 7 9 488 1492
subst 1483 1484 1462 1489 1493
addS 6 1
law 1495
subst 1480 1481 1462 1494 1496
intro 1497
gen 1498
mp 1465 1478 1499
gen 1500
mp 12 1460 1501
intro 1502
+ 0 535
= 1504 535
imp 3 1505
all 1506
= 129 0
ind 3
add0 0
law 1510
mp 1508 1509 1511
+ 0 6
= 1513 1
s 2
s 1433
= 1516 535
refl 1515
law 1518
subst 1517 2 1 488 1519
addS 0 1
law 1521
subst 1514 1515 535 1520 1522
intro 1523
gen 1524
mp 1507 1512 1525
mp 4 1503 1526"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellGeneratorPoszLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((0 = 0) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = 0) → False)) → False) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = 0) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n14) → ((n10 = n13) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (((0 = 0) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n11 : Nat, (((Nat.succ 0) + n11) = 0)) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = 0)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n14) ∧ (n10 = n13)))))))))))))))))))))))) :=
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
end PellGeneratorPoszLinked
