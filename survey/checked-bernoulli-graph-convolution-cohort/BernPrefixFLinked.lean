import Replay

namespace BernPrefixFLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n9
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n10
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n7
* 1 30
s 31
= 12 32
imp 33 6
all 34
imp 35 6
v n8
* 2 32
+ 38 10
= 37 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 36 44
imp 45 6
imp 29 46
imp 9 47
all 48
all 49
v n3
= 3 51
imp 52 6
all 53
imp 54 6
v n4
s 56
* 57 13
s 58
= 3 59
imp 60 6
all 61
imp 62 6
* 2 59
+ 64 0
= 20 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 63 70
imp 71 6
z
s 73
s 74
+ 75 2
* 74 10
s 77
= 76 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 74
= 0 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
v n14
= 3 92
imp 93 6
all 94
imp 95 6
* 1 51
s 97
= 12 98
imp 99 6
all 100
imp 101 6
* 2 98
+ 103 10
= 56 104
imp 105 6
all 106
imp 107 6
imp 108 6
imp 102 109
imp 110 6
* 1 10
s 112
+ 113 2
s 1
* 115 51
s 116
= 114 117
imp 118 6
all 119
imp 120 6
* 2 117
+ 122 112
= 56 123
imp 124 6
all 125
imp 126 6
imp 127 6
imp 121 128
imp 129 6
imp 111 130
imp 96 131
all 132
all 133
v n6
s 135
+ 136 2
v n12
s 138
* 139 10
s 140
= 137 141
imp 142 6
all 143
imp 144 6
* 2 141
+ 146 135
= 0 147
imp 148 6
all 149
imp 150 6
imp 151 6
imp 145 152
imp 153 6
imp 154 6
imp 134 155
imp 156 6
imp 157 6
imp 91 158
imp 159 6
imp 160 6
all 161
imp 162 6
imp 163 6
all 164
imp 165 6
= 3 139
imp 167 6
all 168
imp 169 6
imp 170 131
all 171
all 172
s 4
+ 174 2
s 20
s 176
* 177 10
s 178
= 175 179
imp 180 6
all 181
imp 182 6
* 2 179
+ 184 4
= 0 185
imp 186 6
all 187
imp 188 6
imp 189 6
imp 183 190
imp 191 6
imp 192 6
imp 173 193
imp 194 6
imp 195 6
imp 91 196
imp 197 6
imp 198 6
all 199
imp 200 6
imp 201 6
all 202
imp 203 6
= 0 73
= 10 73
imp 205 206
+ 74 2
= 208 51
imp 209 6
all 210
imp 211 6
= 12 56
imp 213 6
all 214
imp 215 6
* 51 0
+ 217 2
= 218 56
imp 219 6
imp 216 220
imp 221 6
imp 222 6
all 223
imp 224 6
imp 212 225
imp 226 6
imp 207 227
imp 228 6
+ 177 2
= 230 37
imp 231 6
all 232
imp 233 6
= 2 73
imp 234 235
+ 37 2
= 237 176
imp 238 6
all 239
imp 240 6
v n11
+ 242 51
v n13
s 244
= 243 245
v n18
s 247
= 3 248
imp 249 6
all 250
imp 251 6
imp 252 131
all 253
all 254
v n16
s 256
s 257
* 258 10
s 259
= 175 260
imp 261 6
all 262
imp 263 6
* 2 260
+ 265 4
= 0 266
imp 267 6
all 268
imp 269 6
imp 270 6
imp 264 271
imp 272 6
imp 273 6
imp 255 274
imp 275 6
imp 276 6
imp 91 277
imp 278 6
imp 279 6
all 280
imp 281 6
imp 282 6
all 283
imp 284 6
= 3 256
imp 286 6
all 287
imp 288 6
imp 289 131
all 290
all 291
+ 57 2
s 92
* 294 10
s 295
= 293 296
imp 297 6
all 298
imp 299 6
* 2 296
+ 301 56
= 0 302
imp 303 6
all 304
imp 305 6
imp 306 6
imp 300 307
imp 308 6
imp 309 6
imp 292 310
imp 311 6
imp 312 6
imp 91 313
imp 314 6
imp 315 6
all 316
imp 317 6
imp 318 6
all 319
imp 320 6
= 3 37
imp 322 6
all 323
imp 324 6
imp 325 131
all 326
all 327
s 51
+ 329 2
* 136 10
s 331
= 330 332
imp 333 6
all 334
imp 335 6
* 2 332
+ 337 51
= 0 338
imp 339 6
all 340
imp 341 6
imp 342 6
imp 336 343
imp 344 6
imp 345 6
imp 328 346
imp 347 6
imp 348 6
imp 91 349
imp 350 6
imp 351 6
all 352
imp 353 6
imp 354 6
all 355
imp 356 6
* 10 2
* 358 56
= 359 0
imp 360 6
imp 357 361
imp 362 6
imp 363 6
imp 321 364
imp 365 6
imp 366 6
imp 285 367
imp 368 6
imp 369 6
imp 246 370
imp 371 6
imp 372 6
all 373
imp 374 6
imp 375 6
all 376
imp 377 6
imp 378 6
all 379
imp 380 6
imp 381 6
all 382
imp 383 6
imp 241 384
imp 385 6
imp 236 386
imp 387 6
= 56 358
imp 389 6
imp 388 390
imp 391 6
imp 392 6
imp 229 393
imp 394 6
imp 395 6
imp 204 396
imp 397 6
imp 398 6
imp 166 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
* 2 10
= 0 414
imp 415 6
imp 413 416
imp 417 6
imp 418 6
imp 72 419
imp 420 6
imp 421 6
all 422
imp 423 6
imp 424 6
all 425
imp 426 6
* 57 30
s 428
= 3 429
imp 430 6
all 431
imp 432 6
* 2 429
+ 434 0
= 37 435
imp 436 6
all 437
imp 438 6
imp 439 6
imp 433 440
imp 441 6
imp 442 419
imp 443 6
imp 444 6
all 445
imp 446 6
imp 447 6
all 448
imp 449 6
imp 427 450
imp 55 451
imp 50 452
all 453
all 454
all 455
all 456
all 457
all 458
all 459
all 460"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n4
s 4
v n9
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n10
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
z
s 24
s 25
+ 26 2
v n1
* 25 28
s 29
= 27 30
imp 31 10
all 32
imp 33 10
* 2 30
+ 35 25
= 0 36
imp 37 10
all 38
imp 39 10
imp 40 10
imp 34 41
imp 42 10
v n14
= 3 44
imp 45 10
all 46
imp 47 10
s 28
+ 49 2
v n3
* 1 51
s 52
= 50 53
imp 54 10
all 55
imp 56 10
* 2 53
+ 58 28
= 4 59
imp 60 10
all 61
imp 62 10
imp 63 10
imp 57 64
imp 65 10
* 1 28
s 67
+ 68 2
s 1
* 70 51
s 71
= 69 72
imp 73 10
all 74
imp 75 10
* 2 72
+ 77 67
= 4 78
imp 79 10
all 80
imp 81 10
imp 82 10
imp 76 83
imp 84 10
imp 66 85
imp 48 86
all 87
all 88
v n6
s 90
+ 91 2
v n12
s 93
* 94 28
s 95
= 92 96
imp 97 10
all 98
imp 99 10
* 2 96
+ 101 90
= 0 102
imp 103 10
all 104
imp 105 10
imp 106 10
imp 100 107
imp 108 10
imp 109 10
imp 89 110
imp 111 10
imp 112 10
imp 43 113
imp 114 10
imp 115 10
all 116
imp 117 10
imp 118 10
all 119
imp 120 10
= 3 94
imp 122 10
all 123
imp 124 10
imp 125 86
all 126
all 127
v n5
s 129
+ 130 2
s 14
s 132
* 133 28
s 134
= 131 135
imp 136 10
all 137
imp 138 10
* 2 135
+ 140 129
= 0 141
imp 142 10
all 143
imp 144 10
imp 145 10
imp 139 146
imp 147 10
imp 148 10
imp 128 149
imp 150 10
imp 151 10
imp 43 152
imp 153 10
imp 154 10
all 155
imp 156 10
imp 157 10
all 158
imp 159 10
= 0 24
= 28 24
imp 161 162
+ 25 2
= 164 51
imp 165 10
all 166
imp 167 10
= 50 4
imp 169 10
all 170
imp 171 10
* 51 0
+ 173 2
= 174 4
imp 175 10
imp 172 176
imp 177 10
imp 178 10
all 179
imp 180 10
imp 168 181
imp 182 10
imp 163 183
imp 184 10
+ 133 2
v n8
= 186 187
imp 188 10
all 189
imp 190 10
= 2 24
imp 191 192
+ 187 2
= 194 132
imp 195 10
all 196
imp 197 10
v n11
+ 199 51
v n13
s 201
= 200 202
v n18
s 204
= 3 205
imp 206 10
all 207
imp 208 10
imp 209 86
all 210
all 211
v n16
s 213
s 214
* 215 28
s 216
= 131 217
imp 218 10
all 219
imp 220 10
* 2 217
+ 222 129
= 0 223
imp 224 10
all 225
imp 226 10
imp 227 10
imp 221 228
imp 229 10
imp 230 10
imp 212 231
imp 232 10
imp 233 10
imp 43 234
imp 235 10
imp 236 10
all 237
imp 238 10
imp 239 10
all 240
imp 241 10
= 3 213
imp 243 10
all 244
imp 245 10
imp 246 86
all 247
all 248
+ 5 2
s 44
* 251 28
s 252
= 250 253
imp 254 10
all 255
imp 256 10
* 2 253
+ 258 4
= 0 259
imp 260 10
all 261
imp 262 10
imp 263 10
imp 257 264
imp 265 10
imp 266 10
imp 249 267
imp 268 10
imp 269 10
imp 43 270
imp 271 10
imp 272 10
all 273
imp 274 10
imp 275 10
all 276
imp 277 10
= 3 187
imp 279 10
all 280
imp 281 10
imp 282 86
all 283
all 284
s 51
+ 286 2
* 91 28
s 288
= 287 289
imp 290 10
all 291
imp 292 10
* 2 289
+ 294 51
= 0 295
imp 296 10
all 297
imp 298 10
imp 299 10
imp 293 300
imp 301 10
imp 302 10
imp 285 303
imp 304 10
imp 305 10
imp 43 306
imp 307 10
imp 308 10
all 309
imp 310 10
imp 311 10
all 312
imp 313 10
* 28 2
* 315 4
= 316 0
imp 317 10
imp 314 318
imp 319 10
imp 320 10
imp 278 321
imp 322 10
imp 323 10
imp 242 324
imp 325 10
imp 326 10
imp 203 327
imp 328 10
imp 329 10
all 330
imp 331 10
imp 332 10
all 333
imp 334 10
imp 335 10
all 336
imp 337 10
imp 338 10
all 339
imp 340 10
imp 198 341
imp 342 10
imp 193 343
imp 344 10
= 4 315
imp 346 10
imp 345 347
imp 348 10
imp 349 10
imp 185 350
imp 351 10
imp 352 10
imp 160 353
imp 354 10
imp 355 10
imp 121 356
imp 357 10
imp 358 10
all 359
imp 360 10
imp 361 10
all 362
imp 363 10
imp 364 10
all 365
imp 366 10
imp 367 10
all 368
imp 369 10
* 2 28
= 0 371
imp 372 10
imp 370 373
imp 374 10
imp 375 10
imp 23 376
imp 377 10
imp 378 10
all 379
imp 380 10
imp 381 10
all 382
hyp
* 130 187
s 385
= 3 386
imp 387 10
all 388
imp 389 10
* 2 386
+ 391 0
= 6 392
imp 393 10
all 394
imp 395 10
imp 396 10
imp 390 397
imp 398 10
v n15
= 3 400
imp 401 10
all 402
imp 403 10
imp 404 86
all 405
all 406
* 202 28
s 408
= 92 409
imp 410 10
all 411
imp 412 10
* 2 409
+ 414 90
= 0 415
imp 416 10
all 417
imp 418 10
imp 419 10
imp 413 420
imp 421 10
imp 422 10
imp 407 423
imp 424 10
imp 425 10
imp 43 426
imp 427 10
imp 428 10
all 429
imp 430 10
imp 431 10
all 432
imp 433 10
= 3 202
imp 435 10
all 436
imp 437 10
imp 438 86
all 439
all 440
s 199
s 442
* 443 28
s 444
= 131 445
imp 446 10
all 447
imp 448 10
* 2 445
+ 450 129
= 0 451
imp 452 10
all 453
imp 454 10
imp 455 10
imp 449 456
imp 457 10
imp 458 10
imp 441 459
imp 460 10
imp 461 10
imp 43 462
imp 463 10
imp 464 10
all 465
imp 466 10
imp 467 10
all 468
imp 469 10
+ 443 2
= 471 6
imp 472 10
all 473
imp 474 10
imp 475 192
+ 6 2
= 477 442
imp 478 10
all 479
imp 480 10
+ 93 51
= 482 251
v n19
s 484
= 3 485
imp 486 10
all 487
imp 488 10
imp 489 86
all 490
all 491
v n17
s 493
s 494
* 495 28
s 496
= 131 497
imp 498 10
all 499
imp 500 10
* 2 497
+ 502 129
= 0 503
imp 504 10
all 505
imp 506 10
imp 507 10
imp 501 508
imp 509 10
imp 510 10
imp 492 511
imp 512 10
imp 513 10
imp 43 514
imp 515 10
imp 516 10
all 517
imp 518 10
imp 519 10
all 520
imp 521 10
= 3 493
imp 523 10
all 524
imp 525 10
imp 526 86
all 527
all 528
s 400
* 530 28
s 531
= 250 532
imp 533 10
all 534
imp 535 10
* 2 532
+ 537 4
= 0 538
imp 539 10
all 540
imp 541 10
imp 542 10
imp 536 543
imp 544 10
imp 545 10
imp 529 546
imp 547 10
imp 548 10
imp 43 549
imp 550 10
imp 551 10
all 552
imp 553 10
imp 554 10
all 555
imp 556 10
imp 557 321
imp 558 10
imp 559 10
imp 522 560
imp 561 10
imp 562 10
imp 483 563
imp 564 10
imp 565 10
all 566
imp 567 10
imp 568 10
all 569
imp 570 10
imp 571 10
all 572
imp 573 10
imp 574 10
all 575
imp 576 10
imp 481 577
imp 578 10
imp 476 579
imp 580 10
imp 581 347
imp 582 10
imp 583 10
imp 185 584
imp 585 10
imp 586 10
imp 470 587
imp 588 10
imp 589 10
imp 434 590
imp 591 10
imp 592 10
all 593
imp 594 10
imp 595 10
all 596
imp 597 10
imp 598 10
all 599
imp 600 10
imp 601 10
all 602
imp 603 10
= 51 371
imp 605 10
imp 604 606
imp 607 10
imp 608 10
imp 399 609
imp 610 10
imp 611 10
all 612
imp 613 10
imp 614 10
all 615
imp 616 10
* 91 6
s 618
= 3 619
imp 620 10
all 621
imp 622 10
* 2 619
+ 624 0
= 14 625
imp 626 10
all 627
imp 628 10
imp 629 10
imp 623 630
imp 631 10
= 92 253
imp 633 10
all 634
imp 635 10
+ 258 90
= 0 637
imp 638 10
all 639
imp 640 10
imp 641 10
imp 636 642
imp 643 10
imp 644 10
imp 249 645
imp 646 10
imp 647 10
imp 43 648
imp 649 10
imp 650 10
all 651
imp 652 10
imp 653 10
all 654
imp 655 10
= 3 251
imp 657 10
all 658
imp 659 10
imp 660 86
all 661
all 662
s 94
* 664 28
s 665
= 131 666
imp 667 10
all 668
imp 669 10
* 2 666
+ 671 129
= 0 672
imp 673 10
all 674
imp 675 10
imp 676 10
imp 670 677
imp 678 10
imp 679 10
imp 663 680
imp 681 10
imp 682 10
imp 43 683
imp 684 10
imp 685 10
all 686
imp 687 10
imp 688 10
all 689
imp 690 10
+ 664 2
= 692 14
imp 693 10
all 694
imp 695 10
imp 696 192
+ 14 2
= 698 94
imp 699 10
all 700
imp 701 10
+ 201 51
= 703 530
v n20
s 705
= 3 706
imp 707 10
all 708
imp 709 10
imp 710 86
all 711
all 712
s 205
* 714 28
s 715
= 131 716
imp 717 10
all 718
imp 719 10
* 2 716
+ 721 129
= 0 722
imp 723 10
all 724
imp 725 10
imp 726 10
imp 720 727
imp 728 10
imp 729 10
imp 713 730
imp 731 10
imp 732 10
imp 43 733
imp 734 10
imp 735 10
all 736
imp 737 10
imp 738 10
all 739
imp 740 10
= 3 204
imp 742 10
all 743
imp 744 10
imp 745 86
all 746
all 747
* 214 28
s 749
= 250 750
imp 751 10
all 752
imp 753 10
* 2 750
+ 755 4
= 0 756
imp 757 10
all 758
imp 759 10
imp 760 10
imp 754 761
imp 762 10
imp 763 10
imp 748 764
imp 765 10
imp 766 10
imp 43 767
imp 768 10
imp 769 10
all 770
imp 771 10
imp 772 10
all 773
imp 774 10
imp 775 321
imp 776 10
imp 777 10
imp 741 778
imp 779 10
imp 780 10
imp 704 781
imp 782 10
imp 783 10
all 784
imp 785 10
imp 786 10
all 787
imp 788 10
imp 789 10
all 790
imp 791 10
imp 792 10
all 793
imp 794 10
imp 702 795
imp 796 10
imp 697 797
imp 798 10
imp 799 347
imp 800 10
imp 801 10
imp 185 802
imp 803 10
imp 804 10
imp 691 805
imp 806 10
imp 807 10
imp 656 808
imp 809 10
imp 810 10
all 811
imp 812 10
imp 813 10
all 814
imp 815 10
imp 816 10
all 817
imp 818 10
imp 819 10
all 820
imp 821 10
= 4 371
imp 823 10
imp 822 824
imp 825 10
imp 826 10
imp 632 827
imp 828 10
imp 829 10
all 830
imp 831 10
imp 832 10
all 833
imp 834 10
= 287 386
imp 836 10
all 837
imp 838 10
+ 391 51
= 6 840
imp 841 10
all 842
imp 843 10
imp 844 10
imp 839 845
imp 846 10
* 2 0
= 51 848
imp 849 10
imp 604 850
imp 851 10
imp 852 10
imp 847 853
imp 854 10
imp 855 10
all 856
imp 857 10
spec 833 28 384
v n7
* 5 860
s 861
= 3 862
imp 863 10
all 864
imp 865 10
* 2 862
+ 867 0
= 187 868
imp 869 10
all 870
imp 871 10
imp 872 10
imp 866 873
imp 874 10
imp 875 376
imp 876 10
spec 856 2 384
= 250 129
imp 879 10
all 880
imp 881 10
= 131 90
imp 883 10
all 884
imp 885 10
* 130 14
s 887
= 50 888
imp 889 10
all 890
imp 891 10
* 2 888
+ 893 28
= 199 894
imp 895 10
all 896
imp 897 10
imp 898 10
imp 892 899
imp 900 10
= 50 386
imp 902 10
all 903
imp 904 10
+ 391 28
= 6 906
imp 907 10
all 908
imp 909 10
imp 910 10
imp 905 911
imp 912 10
imp 901 913
imp 886 914
= 3 860
imp 916 10
all 917
imp 918 10
* 1 199
s 920
= 50 921
imp 922 10
all 923
imp 924 10
* 2 921
+ 926 28
= 93 927
imp 928 10
all 929
imp 930 10
imp 931 10
imp 925 932
imp 933 10
* 1 6
s 935
= 50 936
imp 937 10
all 938
imp 939 10
* 2 936
+ 941 28
= 14 942
imp 943 10
all 944
imp 945 10
imp 946 10
imp 940 947
imp 948 10
imp 934 949
imp 919 950
all 951
spec 952 51 384
spec 915 28 953
mp 882 954 384
mp 23 955 384
mp 875 384 956
mp 370 384 384
mp 372 958 384
intro 959
mp 375 957 960
intro 961
mp 877 878 962
intro 963
mp 858 859 964
intro 965
intro 966
mp 372 384 384
intro 968
intro 969
mp 374 384 970
intro 971
dne 972
mp 372 967 973
intro 974
intro 958
intro 976
mp 374 384 977
intro 978
dne 979
mp 370 975 980
intro 981
mp 375 384 384
intro 983
intro 984
mp 377 384 985
intro 986
dne 987
mp 375 982 988
intro 989
mp 23 384 384
intro 991
intro 992
mp 377 384 993
intro 994
dne 995
mp 23 990 996
intro 997
mp 378 998 384
mp 835 384 999
intro 1000
gen 1001
mp 380 384 1002
intro 1003
dne 1004
mp 617 384 1005
intro 1006
gen 1007
mp 383 384 1008
intro 1009
dne 1010
intro 1011
intro 1012
intro 1013
gen 1014
gen 1015
gen 1016
gen 1017
gen 1018
gen 1019
gen 1020
gen 1021"
run_cmd PeanisMeta.Checked.install ``target ``certificate `BernPrefixFLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False))))) → (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n10) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n6)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n11 = 0) → (n12 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n11) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n11) → False)) → False) → ((((n11 * n12) + n14) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ n4)) + n14) = n6) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n6 + n14) = (Nat.succ n4)) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n6 + n14) = (Nat.succ n4)) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ n4)) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n6) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n7 = (n9 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n10) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n6)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n11 = 0) → (n12 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n11) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n11) → False)) → False) → ((((n11 * n12) + n14) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ n4)) + n14) = n6) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n6 + n14) = (Nat.succ n4)) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n6 + n14) = (Nat.succ n4)) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ n4)) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n6) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n7 = (n9 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))))))) → ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n5)) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n10) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n10)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n6))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n15))) + n11)))))))) ∧ ((((n11 = 0) → (n12 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n11)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n11)) ∧ (((n11 * n12) + n14) = n10))))) ∧ ((((∃ n14 : Nat, (((Nat.succ (Nat.succ n4)) + n14) = n6)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n6 + n14) = (Nat.succ n4))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n6 + n14) = (Nat.succ n4)) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ n4))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n6)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n9 = (n12 * n13)))))))))) ∧ (n7 = (n9 * n8)))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n10) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n10)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n6))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n15))) + n11)))))))) ∧ ((((n11 = 0) → (n12 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n11)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n11)) ∧ (((n11 * n12) + n14) = n10))))) ∧ ((((∃ n14 : Nat, (((Nat.succ (Nat.succ n4)) + n14) = n6)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n6 + n14) = (Nat.succ n4))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n6 + n14) = (Nat.succ n4)) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ n4))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n6)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n9 = (n12 * n13)))))))))) ∧ (n7 = (n9 * n8))))))))))))))))) :=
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
end BernPrefixFLinked
