import Replay

namespace FaulOddFirstSumLinked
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
v n3
s 22
+ 23 2
v n4
s 25
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
v n5
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
* 23 25
s 53
= 52 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 45 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n11
* 46 68
s 69
= 52 70
imp 71 8
all 72
imp 73 8
v n12
* 2 70
+ 76 12
= 75 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 74 82
imp 83 8
v n10
s 85
+ 86 2
= 87 45
imp 88 8
all 89
imp 90 8
= 2 0
imp 91 92
+ 45 2
= 94 85
imp 95 8
all 96
imp 97 8
v n8
+ 99 22
v n13
= 100 101
s 1
+ 103 2
= 104 6
imp 105 8
all 106
imp 107 8
+ 13 1
= 12 109
imp 110 8
all 111
imp 112 8
imp 113 8
imp 108 114
imp 115 8
v n18
= 52 117
imp 118 8
all 119
imp 120 8
* 51 22
s 122
= 44 123
imp 124 8
all 125
imp 126 8
* 2 123
+ 128 4
= 25 129
imp 130 8
all 131
imp 132 8
imp 133 8
imp 127 134
imp 135 8
* 51 4
s 137
+ 138 2
s 51
* 140 22
s 141
= 139 142
imp 143 8
all 144
imp 145 8
* 2 142
+ 147 137
= 25 148
imp 149 8
all 150
imp 151 8
imp 152 8
imp 146 153
imp 154 8
imp 136 155
imp 121 156
all 157
all 158
+ 46 2
v n16
s 161
* 162 4
s 163
= 160 164
imp 165 8
all 166
imp 167 8
* 2 164
+ 169 45
= 12 170
imp 171 8
all 172
imp 173 8
imp 174 8
imp 168 175
imp 176 8
imp 177 8
imp 159 178
imp 179 8
imp 180 8
imp 116 181
imp 182 8
imp 183 8
all 184
imp 185 8
imp 186 8
all 187
imp 188 8
= 52 101
imp 190 8
all 191
imp 192 8
imp 193 156
all 194
all 195
+ 26 2
s 68
* 198 4
s 199
= 197 200
imp 201 8
all 202
imp 203 8
* 2 200
+ 205 25
= 12 206
imp 207 8
all 208
imp 209 8
imp 210 8
imp 204 211
imp 212 8
imp 213 8
imp 196 214
imp 215 8
imp 216 8
imp 116 217
imp 218 8
imp 219 8
all 220
imp 221 8
imp 222 8
all 223
imp 224 8
= 52 99
imp 226 8
all 227
imp 228 8
imp 229 156
all 230
all 231
v n6
s 233
* 234 4
s 235
= 24 236
imp 237 8
all 238
imp 239 8
* 2 236
+ 241 22
= 12 242
imp 243 8
all 244
imp 245 8
imp 246 8
imp 240 247
imp 248 8
imp 249 8
imp 232 250
imp 251 8
imp 252 8
imp 116 253
imp 254 8
imp 255 8
all 256
imp 257 8
imp 258 8
all 259
imp 260 8
* 4 2
* 262 25
= 263 12
imp 264 8
imp 261 265
imp 266 8
imp 267 8
imp 225 268
imp 269 8
imp 270 8
imp 189 271
imp 272 8
imp 273 8
imp 102 274
imp 275 8
imp 276 8
all 277
imp 278 8
imp 279 8
all 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 98 288
imp 289 8
imp 93 290
imp 291 8
= 12 262
imp 293 8
imp 292 294
imp 295 8
imp 296 8
imp 84 297
imp 298 8
imp 299 8
all 300
imp 301 8
imp 302 8
all 303
imp 304 8
+ 12 4
s 306
+ 307 2
s 23
* 309 25
s 310
= 308 311
imp 312 8
all 313
imp 314 8
* 2 311
+ 316 306
= 45 317
imp 318 8
all 319
imp 320 8
imp 321 8
imp 315 322
imp 323 8
imp 324 8
imp 305 325
imp 326 8
imp 327 8
imp 67 328
imp 329 8
imp 330 8
all 331
imp 332 8
imp 333 8
all 334
imp 335 8
imp 50 336
all 337
imp 338 8
imp 42 339
imp 340 8
imp 341 8
imp 21 342
imp 343 8
imp 344 8
all 345
imp 346 8
imp 347 8
all 348
imp 349 8
= 197 236
imp 351 8
all 352
imp 353 8
+ 241 25
= 12 355
imp 356 8
all 357
imp 358 8
imp 359 8
imp 354 360
imp 361 8
v n7
= 44 363
imp 364 8
all 365
imp 366 8
* 46 101
s 368
= 52 369
imp 370 8
all 371
imp 372 8
v n14
* 2 369
+ 375 12
= 374 376
imp 377 8
all 378
imp 379 8
imp 380 8
imp 373 381
imp 382 8
s 75
+ 384 2
= 385 45
imp 386 8
all 387
imp 388 8
imp 389 92
= 94 75
imp 391 8
all 392
imp 393 8
v n15
= 100 395
v n20
= 52 397
imp 398 8
all 399
imp 400 8
imp 401 156
all 402
all 403
s 117
* 405 4
s 406
= 160 407
imp 408 8
all 409
imp 410 8
* 2 407
+ 412 45
= 12 413
imp 414 8
all 415
imp 416 8
imp 417 8
imp 411 418
imp 419 8
imp 420 8
imp 404 421
imp 422 8
imp 423 8
imp 116 424
imp 425 8
imp 426 8
all 427
imp 428 8
imp 429 8
all 430
imp 431 8
imp 432 271
imp 433 8
imp 434 8
imp 396 435
imp 436 8
imp 437 8
all 438
imp 439 8
imp 440 8
all 441
imp 442 8
imp 443 8
all 444
imp 445 8
imp 446 8
all 447
imp 448 8
imp 394 449
imp 450 8
imp 390 451
imp 452 8
imp 453 294
imp 454 8
imp 455 8
imp 383 456
imp 457 8
imp 458 8
all 459
imp 460 8
imp 461 8
all 462
imp 463 8
imp 464 325
imp 465 8
imp 466 8
imp 67 467
imp 468 8
imp 469 8
all 470
imp 471 8
imp 472 8
all 473
imp 474 8
imp 367 475
all 476
imp 477 8
imp 362 478
imp 479 8
imp 480 8
imp 21 481
imp 482 8
imp 483 8
all 484
imp 485 8
imp 486 8
all 487
imp 488 8
* 234 99
s 490
= 52 491
imp 492 8
all 493
imp 494 8
v n9
* 2 491
+ 497 12
= 496 498
imp 499 8
all 500
imp 501 8
imp 502 8
imp 495 503
imp 504 8
s 363
+ 506 2
= 507 233
imp 508 8
all 509
imp 510 8
imp 511 92
+ 233 2
= 513 363
imp 514 8
all 515
imp 516 8
+ 496 22
= 518 85
= 52 395
imp 520 8
all 521
imp 522 8
imp 523 156
all 524
all 525
s 101
* 527 4
s 528
= 160 529
imp 530 8
all 531
imp 532 8
* 2 529
+ 534 45
= 12 535
imp 536 8
all 537
imp 538 8
imp 539 8
imp 533 540
imp 541 8
imp 542 8
imp 526 543
imp 544 8
imp 545 8
imp 116 546
imp 547 8
imp 548 8
all 549
imp 550 8
imp 551 8
all 552
imp 553 8
= 52 374
imp 555 8
all 556
imp 557 8
imp 558 156
all 559
all 560
* 384 4
s 562
= 197 563
imp 564 8
all 565
imp 566 8
* 2 563
+ 568 25
= 12 569
imp 570 8
all 571
imp 572 8
imp 573 8
imp 567 574
imp 575 8
imp 576 8
imp 561 577
imp 578 8
imp 579 8
imp 116 580
imp 581 8
imp 582 8
all 583
imp 584 8
imp 585 8
all 586
imp 587 8
imp 588 268
imp 589 8
imp 590 8
imp 554 591
imp 592 8
imp 593 8
imp 519 594
imp 595 8
imp 596 8
all 597
imp 598 8
imp 599 8
all 600
imp 601 8
imp 602 8
all 603
imp 604 8
imp 605 8
all 606
imp 607 8
imp 517 608
imp 609 8
imp 512 610
imp 611 8
imp 612 294
imp 613 8
imp 614 8
imp 505 615
imp 616 8
imp 617 8
all 618
imp 619 8
imp 620 8
all 621
imp 622 8
+ 4 2
= 12 624
imp 625 8
imp 623 626
imp 627 8
imp 628 8
imp 489 629
imp 630 8
imp 631 8
all 632
imp 633 8
imp 634 8
all 635
imp 636 8
imp 350 637
all 638
all 639
all 640
all 641
all 642
= 24 6
imp 644 8
all 645
imp 646 8
+ 13 22
= 12 648
imp 649 8
all 650
imp 651 8
imp 652 8
imp 647 653
imp 654 8
= 44 0
imp 656 8
all 657
imp 658 8
* 46 85
s 660
= 52 661
imp 662 8
all 663
imp 664 8
* 2 661
+ 666 12
= 68 667
imp 668 8
all 669
imp 670 8
imp 671 8
imp 665 672
imp 673 8
s 496
+ 675 2
= 676 45
imp 677 8
all 678
imp 679 8
imp 680 92
= 94 496
imp 682 8
all 683
imp 684 8
= 100 75
v n17
= 52 687
imp 688 8
all 689
imp 690 8
imp 691 156
all 692
all 693
s 395
* 695 4
s 696
= 160 697
imp 698 8
all 699
imp 700 8
* 2 697
+ 702 45
= 12 703
imp 704 8
all 705
imp 706 8
imp 707 8
imp 701 708
imp 709 8
imp 710 8
imp 694 711
imp 712 8
imp 713 8
imp 116 714
imp 715 8
imp 716 8
all 717
imp 718 8
imp 719 8
all 720
imp 721 8
imp 722 271
imp 723 8
imp 724 8
imp 686 725
imp 726 8
imp 727 8
all 728
imp 729 8
imp 730 8
all 731
imp 732 8
imp 733 8
all 734
imp 735 8
imp 736 8
all 737
imp 738 8
imp 685 739
imp 740 8
imp 681 741
imp 742 8
imp 743 294
imp 744 8
imp 745 8
imp 674 746
imp 747 8
imp 748 8
all 749
imp 750 8
imp 751 8
all 752
imp 753 8
imp 754 325
imp 755 8
imp 756 8
imp 67 757
imp 758 8
imp 759 8
all 760
imp 761 8
imp 762 8
all 763
imp 764 8
imp 659 765
all 766
imp 767 8
imp 655 768
imp 769 8
imp 770 8
imp 21 771
imp 772 8
imp 773 8
all 774
imp 775 8
imp 776 8
all 777
imp 778 8
imp 779 92
all 780
all 781
all 782
all 783
* 1 233
s 785
= 52 786
imp 787 8
all 788
imp 789 8
* 2 786
+ 791 12
= 363 792
imp 793 8
all 794
imp 795 8
imp 796 8
imp 790 797
imp 798 8
= 160 0
imp 800 8
all 801
imp 802 8
imp 803 92
+ 0 2
= 805 45
imp 806 8
all 807
imp 808 8
+ 0 22
= 810 99
= 160 200
imp 812 8
all 813
imp 814 8
+ 205 45
= 12 816
imp 817 8
all 818
imp 819 8
imp 820 8
imp 815 821
imp 822 8
imp 823 8
imp 196 824
imp 825 8
imp 826 8
imp 116 827
imp 828 8
imp 829 8
all 830
imp 831 8
imp 832 8
all 833
imp 834 8
= 52 0
imp 836 8
all 837
imp 838 8
imp 839 156
all 840
all 841
= 197 6
imp 843 8
all 844
imp 845 8
+ 13 25
= 12 847
imp 848 8
all 849
imp 850 8
imp 851 8
imp 846 852
imp 853 8
imp 854 8
imp 842 855
imp 856 8
imp 857 8
imp 116 858
imp 859 8
imp 860 8
all 861
imp 862 8
imp 863 8
all 864
imp 865 8
imp 866 268
imp 867 8
imp 868 8
imp 835 869
imp 870 8
imp 871 8
imp 811 872
imp 873 8
imp 874 8
all 875
imp 876 8
imp 877 8
all 878
imp 879 8
imp 880 8
all 881
imp 882 8
imp 883 8
all 884
imp 885 8
imp 809 886
imp 887 8
imp 804 888
imp 889 8
= 22 262
imp 891 8
imp 890 892
imp 893 8
imp 894 8
imp 799 895
imp 896 8
imp 897 8
all 898
imp 899 8
imp 900 8
all 901
imp 902 8
* 1 25
s 904
= 44 905
imp 906 8
all 907
imp 908 8
* 2 905
+ 910 4
= 45 911
imp 912 8
all 913
imp 914 8
imp 915 8
imp 909 916
imp 917 8
= 4 2
imp 918 919
imp 903 920
all 921
all 922
all 923
all 924
all 925
* 103 4
s 927
= 197 928
imp 929 8
all 930
imp 931 8
* 2 928
+ 933 25
= 12 934
imp 935 8
all 936
imp 937 8
imp 938 8
imp 932 939
imp 940 8
= 44 1
imp 942 8
all 943
imp 944 8
imp 945 336
all 946
imp 947 8
imp 941 948
imp 949 8
imp 950 8
imp 21 951
imp 952 8
imp 953 8
all 954
imp 955 8
imp 956 8
all 957
imp 958 8
imp 959 920
all 960
all 961
all 962
all 963
all 964
imp 926 965
imp 784 966
imp 643 967"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
s 0
+ 5 1
v n1
* 5 7
s 8
= 6 9
bot
imp 10 11
all 12
imp 13 11
v n2
* 1 9
+ 16 0
= 15 17
imp 18 11
all 19
imp 20 11
imp 21 11
imp 14 22
imp 23 11
v n3
s 25
+ 26 1
v n4
s 28
s 29
* 30 7
s 31
= 27 32
imp 33 11
all 34
imp 35 11
* 1 32
+ 37 25
= 15 38
imp 39 11
all 40
imp 41 11
imp 42 11
imp 36 43
imp 44 11
s 7
+ 46 1
v n5
s 48
= 47 49
imp 50 11
all 51
imp 52 11
s 15
+ 54 1
* 26 28
s 56
= 55 57
imp 58 11
all 59
imp 60 11
* 1 57
+ 62 15
= 48 63
imp 64 11
all 65
imp 66 11
imp 67 11
imp 61 68
imp 69 11
v n11
* 49 71
s 72
= 55 73
imp 74 11
all 75
imp 76 11
v n12
* 1 73
+ 79 15
= 78 80
imp 81 11
all 82
imp 83 11
imp 84 11
imp 77 85
imp 86 11
v n10
s 88
+ 89 1
= 90 48
imp 91 11
all 92
imp 93 11
= 1 0
imp 94 95
+ 48 1
= 97 88
imp 98 11
all 99
imp 100 11
v n8
+ 102 25
v n13
= 103 104
s 5
+ 106 1
= 107 9
imp 108 11
all 109
imp 110 11
+ 16 5
= 15 112
imp 113 11
all 114
imp 115 11
imp 116 11
imp 111 117
imp 118 11
v n18
= 55 120
imp 121 11
all 122
imp 123 11
* 54 25
s 125
= 47 126
imp 127 11
all 128
imp 129 11
* 1 126
+ 131 7
= 28 132
imp 133 11
all 134
imp 135 11
imp 136 11
imp 130 137
imp 138 11
* 54 7
s 140
+ 141 1
s 54
* 143 25
s 144
= 142 145
imp 146 11
all 147
imp 148 11
* 1 145
+ 150 140
= 28 151
imp 152 11
all 153
imp 154 11
imp 155 11
imp 149 156
imp 157 11
imp 139 158
imp 124 159
all 160
all 161
+ 49 1
v n16
s 164
* 165 7
s 166
= 163 167
imp 168 11
all 169
imp 170 11
* 1 167
+ 172 48
= 15 173
imp 174 11
all 175
imp 176 11
imp 177 11
imp 171 178
imp 179 11
imp 180 11
imp 162 181
imp 182 11
imp 183 11
imp 119 184
imp 185 11
imp 186 11
all 187
imp 188 11
imp 189 11
all 190
imp 191 11
= 55 104
imp 193 11
all 194
imp 195 11
imp 196 159
all 197
all 198
+ 29 1
s 71
* 201 7
s 202
= 200 203
imp 204 11
all 205
imp 206 11
* 1 203
+ 208 28
= 15 209
imp 210 11
all 211
imp 212 11
imp 213 11
imp 207 214
imp 215 11
imp 216 11
imp 199 217
imp 218 11
imp 219 11
imp 119 220
imp 221 11
imp 222 11
all 223
imp 224 11
imp 225 11
all 226
imp 227 11
= 55 102
imp 229 11
all 230
imp 231 11
imp 232 159
all 233
all 234
v n6
s 236
* 237 7
s 238
= 27 239
imp 240 11
all 241
imp 242 11
* 1 239
+ 244 25
= 15 245
imp 246 11
all 247
imp 248 11
imp 249 11
imp 243 250
imp 251 11
imp 252 11
imp 235 253
imp 254 11
imp 255 11
imp 119 256
imp 257 11
imp 258 11
all 259
imp 260 11
imp 261 11
all 262
imp 263 11
* 7 1
* 265 28
= 266 15
imp 267 11
imp 264 268
imp 269 11
imp 270 11
imp 228 271
imp 272 11
imp 273 11
imp 192 274
imp 275 11
imp 276 11
imp 105 277
imp 278 11
imp 279 11
all 280
imp 281 11
imp 282 11
all 283
imp 284 11
imp 285 11
all 286
imp 287 11
imp 288 11
all 289
imp 290 11
imp 101 291
imp 292 11
imp 96 293
imp 294 11
= 15 265
imp 296 11
imp 295 297
imp 298 11
imp 299 11
imp 87 300
imp 301 11
imp 302 11
all 303
imp 304 11
imp 305 11
all 306
imp 307 11
+ 15 7
s 309
+ 310 1
s 26
* 312 28
s 313
= 311 314
imp 315 11
all 316
imp 317 11
* 1 314
+ 319 309
= 48 320
imp 321 11
all 322
imp 323 11
imp 324 11
imp 318 325
imp 326 11
imp 327 11
imp 308 328
imp 329 11
imp 330 11
imp 70 331
imp 332 11
imp 333 11
all 334
imp 335 11
imp 336 11
all 337
imp 338 11
imp 53 339
all 340
imp 341 11
imp 45 342
imp 343 11
imp 344 11
imp 24 345
imp 346 11
imp 347 11
all 348
imp 349 11
imp 350 11
all 351
imp 352 11
= 200 239
imp 354 11
all 355
imp 356 11
+ 244 28
= 15 358
imp 359 11
all 360
imp 361 11
imp 362 11
imp 357 363
imp 364 11
v n7
= 47 366
imp 367 11
all 368
imp 369 11
* 49 104
s 371
= 55 372
imp 373 11
all 374
imp 375 11
v n14
* 1 372
+ 378 15
= 377 379
imp 380 11
all 381
imp 382 11
imp 383 11
imp 376 384
imp 385 11
s 78
+ 387 1
= 388 48
imp 389 11
all 390
imp 391 11
imp 392 95
= 97 78
imp 394 11
all 395
imp 396 11
v n15
= 103 398
v n20
= 55 400
imp 401 11
all 402
imp 403 11
imp 404 159
all 405
all 406
s 120
* 408 7
s 409
= 163 410
imp 411 11
all 412
imp 413 11
* 1 410
+ 415 48
= 15 416
imp 417 11
all 418
imp 419 11
imp 420 11
imp 414 421
imp 422 11
imp 423 11
imp 407 424
imp 425 11
imp 426 11
imp 119 427
imp 428 11
imp 429 11
all 430
imp 431 11
imp 432 11
all 433
imp 434 11
imp 435 274
imp 436 11
imp 437 11
imp 399 438
imp 439 11
imp 440 11
all 441
imp 442 11
imp 443 11
all 444
imp 445 11
imp 446 11
all 447
imp 448 11
imp 449 11
all 450
imp 451 11
imp 397 452
imp 453 11
imp 393 454
imp 455 11
imp 456 297
imp 457 11
imp 458 11
imp 386 459
imp 460 11
imp 461 11
all 462
imp 463 11
imp 464 11
all 465
imp 466 11
imp 467 328
imp 468 11
imp 469 11
imp 70 470
imp 471 11
imp 472 11
all 473
imp 474 11
imp 475 11
all 476
imp 477 11
imp 370 478
all 479
imp 480 11
imp 365 481
imp 482 11
imp 483 11
imp 24 484
imp 485 11
imp 486 11
all 487
imp 488 11
imp 489 11
all 490
imp 491 11
* 237 102
s 493
= 55 494
imp 495 11
all 496
imp 497 11
v n9
* 1 494
+ 500 15
= 499 501
imp 502 11
all 503
imp 504 11
imp 505 11
imp 498 506
imp 507 11
s 366
+ 509 1
= 510 236
imp 511 11
all 512
imp 513 11
imp 514 95
+ 236 1
= 516 366
imp 517 11
all 518
imp 519 11
+ 499 25
= 521 88
= 55 398
imp 523 11
all 524
imp 525 11
imp 526 159
all 527
all 528
s 104
* 530 7
s 531
= 163 532
imp 533 11
all 534
imp 535 11
* 1 532
+ 537 48
= 15 538
imp 539 11
all 540
imp 541 11
imp 542 11
imp 536 543
imp 544 11
imp 545 11
imp 529 546
imp 547 11
imp 548 11
imp 119 549
imp 550 11
imp 551 11
all 552
imp 553 11
imp 554 11
all 555
imp 556 11
= 55 377
imp 558 11
all 559
imp 560 11
imp 561 159
all 562
all 563
* 387 7
s 565
= 200 566
imp 567 11
all 568
imp 569 11
* 1 566
+ 571 28
= 15 572
imp 573 11
all 574
imp 575 11
imp 576 11
imp 570 577
imp 578 11
imp 579 11
imp 564 580
imp 581 11
imp 582 11
imp 119 583
imp 584 11
imp 585 11
all 586
imp 587 11
imp 588 11
all 589
imp 590 11
imp 591 271
imp 592 11
imp 593 11
imp 557 594
imp 595 11
imp 596 11
imp 522 597
imp 598 11
imp 599 11
all 600
imp 601 11
imp 602 11
all 603
imp 604 11
imp 605 11
all 606
imp 607 11
imp 608 11
all 609
imp 610 11
imp 520 611
imp 612 11
imp 515 613
imp 614 11
imp 615 297
imp 616 11
imp 617 11
imp 508 618
imp 619 11
imp 620 11
all 621
imp 622 11
imp 623 11
all 624
imp 625 11
+ 7 1
= 15 627
imp 628 11
imp 626 629
imp 630 11
imp 631 11
imp 492 632
imp 633 11
imp 634 11
all 635
imp 636 11
imp 637 11
all 638
imp 639 11
imp 353 640
all 641
all 642
all 643
all 644
all 645
imp 646 646
= 27 9
imp 648 11
all 649
imp 650 11
+ 16 25
= 15 652
imp 653 11
all 654
imp 655 11
imp 656 11
imp 651 657
imp 658 11
= 47 0
imp 660 11
all 661
imp 662 11
* 49 88
s 664
= 55 665
imp 666 11
all 667
imp 668 11
* 1 665
+ 670 15
= 71 671
imp 672 11
all 673
imp 674 11
imp 675 11
imp 669 676
imp 677 11
s 499
+ 679 1
= 680 48
imp 681 11
all 682
imp 683 11
imp 684 95
= 97 499
imp 686 11
all 687
imp 688 11
= 103 78
v n17
= 55 691
imp 692 11
all 693
imp 694 11
imp 695 159
all 696
all 697
s 398
* 699 7
s 700
= 163 701
imp 702 11
all 703
imp 704 11
* 1 701
+ 706 48
= 15 707
imp 708 11
all 709
imp 710 11
imp 711 11
imp 705 712
imp 713 11
imp 714 11
imp 698 715
imp 716 11
imp 717 11
imp 119 718
imp 719 11
imp 720 11
all 721
imp 722 11
imp 723 11
all 724
imp 725 11
imp 726 274
imp 727 11
imp 728 11
imp 690 729
imp 730 11
imp 731 11
all 732
imp 733 11
imp 734 11
all 735
imp 736 11
imp 737 11
all 738
imp 739 11
imp 740 11
all 741
imp 742 11
imp 689 743
imp 744 11
imp 685 745
imp 746 11
imp 747 297
imp 748 11
imp 749 11
imp 678 750
imp 751 11
imp 752 11
all 753
imp 754 11
imp 755 11
all 756
imp 757 11
imp 758 328
imp 759 11
imp 760 11
imp 70 761
imp 762 11
imp 763 11
all 764
imp 765 11
imp 766 11
all 767
imp 768 11
imp 663 769
all 770
imp 771 11
imp 659 772
imp 773 11
imp 774 11
imp 24 775
imp 776 11
imp 777 11
all 778
imp 779 11
imp 780 11
all 781
imp 782 11
imp 783 95
all 784
all 785
all 786
all 787
imp 788 788
* 5 236
s 790
= 55 791
imp 792 11
all 793
imp 794 11
* 1 791
+ 796 15
= 366 797
imp 798 11
all 799
imp 800 11
imp 801 11
imp 795 802
imp 803 11
= 163 0
imp 805 11
all 806
imp 807 11
imp 808 95
= 2 48
imp 810 11
all 811
imp 812 11
+ 0 25
= 814 102
= 163 203
imp 816 11
all 817
imp 818 11
+ 208 48
= 15 820
imp 821 11
all 822
imp 823 11
imp 824 11
imp 819 825
imp 826 11
imp 827 11
imp 199 828
imp 829 11
imp 830 11
imp 119 831
imp 832 11
imp 833 11
all 834
imp 835 11
imp 836 11
all 837
imp 838 11
= 55 0
imp 840 11
all 841
imp 842 11
imp 843 159
all 844
all 845
= 200 9
imp 847 11
all 848
imp 849 11
+ 16 28
= 15 851
imp 852 11
all 853
imp 854 11
imp 855 11
imp 850 856
imp 857 11
imp 858 11
imp 846 859
imp 860 11
imp 861 11
imp 119 862
imp 863 11
imp 864 11
all 865
imp 866 11
imp 867 11
all 868
imp 869 11
imp 870 271
imp 871 11
imp 872 11
imp 839 873
imp 874 11
imp 875 11
imp 815 876
imp 877 11
imp 878 11
all 879
imp 880 11
imp 881 11
all 882
imp 883 11
imp 884 11
all 885
imp 886 11
imp 887 11
all 888
imp 889 11
imp 813 890
imp 891 11
imp 809 892
imp 893 11
= 25 265
imp 895 11
imp 894 896
imp 897 11
imp 898 11
imp 804 899
imp 900 11
imp 901 11
all 902
imp 903 11
imp 904 11
all 905
imp 906 11
* 5 28
s 908
= 47 909
imp 910 11
all 911
imp 912 11
* 1 909
+ 914 7
= 48 915
imp 916 11
all 917
imp 918 11
imp 919 11
imp 913 920
imp 921 11
= 7 1
imp 922 923
imp 907 924
all 925
all 926
all 927
all 928
all 929
imp 930 930
imp 663 478
all 932
imp 933 11
imp 858 934
imp 935 11
imp 936 11
imp 24 937
imp 938 11
imp 939 11
all 940
imp 941 11
imp 942 11
all 943
imp 944 11
* 5 102
s 946
= 55 947
imp 948 11
all 949
imp 950 11
* 1 947
+ 952 15
= 499 953
imp 954 11
all 955
imp 956 11
imp 957 11
imp 951 958
imp 959 11
= 510 0
imp 961 11
all 962
imp 963 11
imp 964 95
= 2 366
imp 966 11
all 967
imp 968 11
= 814 88
imp 557 873
imp 971 11
imp 972 11
imp 970 973
imp 974 11
imp 975 11
all 976
imp 977 11
imp 978 11
all 979
imp 980 11
imp 981 11
all 982
imp 983 11
imp 984 11
all 985
imp 986 11
imp 969 987
imp 988 11
imp 965 989
imp 990 11
imp 991 297
imp 992 11
imp 993 11
imp 960 994
imp 995 11
imp 996 11
all 997
imp 998 11
imp 999 11
all 1000
imp 1001 11
= 25 627
imp 1003 11
imp 1002 1004
imp 1005 11
imp 1006 11
imp 945 1007
imp 1008 11
imp 1009 11
all 1010
imp 1011 11
imp 1012 11
all 1013
* 106 7
s 1015
= 200 1016
imp 1017 11
all 1018
imp 1019 11
* 1 1016
+ 1021 28
= 15 1022
imp 1023 11
all 1024
imp 1025 11
imp 1026 11
imp 1020 1027
imp 1028 11
= 47 5
imp 1030 11
all 1031
imp 1032 11
imp 1033 339
all 1034
imp 1035 11
imp 1029 1036
imp 1037 11
imp 1038 11
imp 24 1039
imp 1040 11
imp 1041 11
all 1042
imp 1043 11
imp 1044 11
all 1045
imp 1046 11
= 27 1016
imp 1048 11
all 1049
imp 1050 11
+ 1021 25
= 15 1052
imp 1053 11
all 1054
imp 1055 11
imp 1056 11
imp 1051 1057
imp 1058 11
* 49 78
s 1060
= 55 1061
imp 1062 11
all 1063
imp 1064 11
* 1 1061
+ 1066 15
= 104 1067
imp 1068 11
all 1069
imp 1070 11
imp 1071 11
imp 1065 1072
imp 1073 11
+ 201 1
= 1075 48
imp 1076 11
all 1077
imp 1078 11
imp 1079 95
= 97 71
imp 1081 11
all 1082
imp 1083 11
= 103 377
v n19
= 55 1086
imp 1087 11
all 1088
imp 1089 11
imp 1090 159
all 1091
all 1092
s 691
* 1094 7
s 1095
= 163 1096
imp 1097 11
all 1098
imp 1099 11
* 1 1096
+ 1101 48
= 15 1102
imp 1103 11
all 1104
imp 1105 11
imp 1106 11
imp 1100 1107
imp 1108 11
imp 1109 11
imp 1093 1110
imp 1111 11
imp 1112 11
imp 119 1113
imp 1114 11
imp 1115 11
all 1116
imp 1117 11
imp 1118 11
all 1119
imp 1120 11
imp 1121 274
imp 1122 11
imp 1123 11
imp 1085 1124
imp 1125 11
imp 1126 11
all 1127
imp 1128 11
imp 1129 11
all 1130
imp 1131 11
imp 1132 11
all 1133
imp 1134 11
imp 1135 11
all 1136
imp 1137 11
imp 1084 1138
imp 1139 11
imp 1080 1140
imp 1141 11
imp 1142 297
imp 1143 11
imp 1144 11
imp 1074 1145
imp 1146 11
imp 1147 11
all 1148
imp 1149 11
imp 1150 11
all 1151
imp 1152 11
imp 1153 328
imp 1154 11
imp 1155 11
imp 70 1156
imp 1157 11
imp 1158 11
all 1159
imp 1160 11
imp 1161 11
all 1162
imp 1163 11
imp 1033 1164
all 1165
imp 1166 11
imp 1059 1167
imp 1168 11
imp 1169 11
imp 24 1170
imp 1171 11
imp 1172 11
all 1173
imp 1174 11
imp 1175 11
all 1176
imp 1177 11
* 49 377
s 1179
= 55 1180
imp 1181 11
all 1182
imp 1183 11
* 1 1180
+ 1185 15
= 398 1186
imp 1187 11
all 1188
imp 1189 11
imp 1190 11
imp 1184 1191
imp 1192 11
+ 530 1
= 1194 48
imp 1195 11
all 1196
imp 1197 11
imp 1198 95
= 97 104
imp 1200 11
all 1201
imp 1202 11
= 103 164
v n21
= 55 1205
imp 1206 11
all 1207
imp 1208 11
imp 1209 159
all 1210
all 1211
s 1086
* 1213 7
s 1214
= 163 1215
imp 1216 11
all 1217
imp 1218 11
* 1 1215
+ 1220 48
= 15 1221
imp 1222 11
all 1223
imp 1224 11
imp 1225 11
imp 1219 1226
imp 1227 11
imp 1228 11
imp 1212 1229
imp 1230 11
imp 1231 11
imp 119 1232
imp 1233 11
imp 1234 11
all 1235
imp 1236 11
imp 1237 11
all 1238
imp 1239 11
imp 1240 274
imp 1241 11
imp 1242 11
imp 1204 1243
imp 1244 11
imp 1245 11
all 1246
imp 1247 11
imp 1248 11
all 1249
imp 1250 11
imp 1251 11
all 1252
imp 1253 11
imp 1254 11
all 1255
imp 1256 11
imp 1203 1257
imp 1258 11
imp 1199 1259
imp 1260 11
imp 1261 297
imp 1262 11
imp 1263 11
imp 1193 1264
imp 1265 11
imp 1266 11
all 1267
imp 1268 11
imp 1269 11
all 1270
imp 1271 11
imp 1272 328
imp 1273 11
imp 1274 11
imp 70 1275
imp 1276 11
imp 1277 11
all 1278
imp 1279 11
imp 1280 11
all 1281
imp 1282 11
imp 663 1283
all 1284
imp 1285 11
imp 858 1286
imp 1287 11
imp 1288 11
imp 24 1289
imp 1290 11
imp 1291 11
all 1292
imp 1293 11
imp 1294 11
all 1295
imp 1296 11
* 5 499
s 1298
= 55 1299
imp 1300 11
all 1301
imp 1302 11
* 1 1299
+ 1304 15
= 88 1305
imp 1306 11
all 1307
imp 1308 11
imp 1309 11
imp 1303 1310
imp 1311 11
s 102
+ 1313 1
= 1314 0
imp 1315 11
all 1316
imp 1317 11
imp 1318 95
= 2 102
imp 1320 11
all 1321
imp 1322 11
= 814 71
= 55 164
imp 1325 11
all 1326
imp 1327 11
imp 1328 159
all 1329
all 1330
s 377
* 1332 7
s 1333
= 163 1334
imp 1335 11
all 1336
imp 1337 11
* 1 1334
+ 1339 48
= 15 1340
imp 1341 11
all 1342
imp 1343 11
imp 1344 11
imp 1338 1345
imp 1346 11
imp 1347 11
imp 1331 1348
imp 1349 11
imp 1350 11
imp 119 1351
imp 1352 11
imp 1353 11
all 1354
imp 1355 11
imp 1356 11
all 1357
imp 1358 11
imp 1359 873
imp 1360 11
imp 1361 11
imp 1324 1362
imp 1363 11
imp 1364 11
all 1365
imp 1366 11
imp 1367 11
all 1368
imp 1369 11
imp 1370 11
all 1371
imp 1372 11
imp 1373 11
all 1374
imp 1375 11
imp 1323 1376
imp 1377 11
imp 1319 1378
imp 1379 11
imp 1380 297
imp 1381 11
imp 1382 11
imp 1312 1383
imp 1384 11
imp 1385 11
all 1386
imp 1387 11
imp 1388 11
all 1389
imp 1390 11
imp 1391 629
imp 1392 11
imp 1393 11
imp 1297 1394
imp 1395 11
imp 1396 11
all 1397
imp 1398 11
imp 1399 11
all 1400
imp 1401 11
imp 1178 1402
imp 53 478
all 1404
imp 1405 11
imp 45 1406
imp 1407 11
imp 1408 11
imp 24 1409
imp 1410 11
imp 1411 11
all 1412
imp 1413 11
imp 1414 11
all 1415
imp 1416 11
* 49 398
s 1418
= 55 1419
imp 1420 11
all 1421
imp 1422 11
* 1 1419
+ 1424 15
= 164 1425
imp 1426 11
all 1427
imp 1428 11
imp 1429 11
imp 1423 1430
imp 1431 11
+ 1332 1
= 1433 48
imp 1434 11
all 1435
imp 1436 11
imp 1437 95
= 97 377
imp 1439 11
all 1440
imp 1441 11
= 103 691
v n22
= 55 1444
imp 1445 11
all 1446
imp 1447 11
imp 1448 159
all 1449
all 1450
s 400
* 1452 7
s 1453
= 163 1454
imp 1455 11
all 1456
imp 1457 11
* 1 1454
+ 1459 48
= 15 1460
imp 1461 11
all 1462
imp 1463 11
imp 1464 11
imp 1458 1465
imp 1466 11
imp 1467 11
imp 1451 1468
imp 1469 11
imp 1470 11
imp 119 1471
imp 1472 11
imp 1473 11
all 1474
imp 1475 11
imp 1476 11
all 1477
imp 1478 11
imp 1479 274
imp 1480 11
imp 1481 11
imp 1443 1482
imp 1483 11
imp 1484 11
all 1485
imp 1486 11
imp 1487 11
all 1488
imp 1489 11
imp 1490 11
all 1491
imp 1492 11
imp 1493 11
all 1494
imp 1495 11
imp 1442 1496
imp 1497 11
imp 1438 1498
imp 1499 11
imp 1500 297
imp 1501 11
imp 1502 11
imp 1432 1503
imp 1504 11
imp 1505 11
all 1506
imp 1507 11
imp 1508 11
all 1509
imp 1510 11
imp 1511 328
imp 1512 11
imp 1513 11
imp 70 1514
imp 1515 11
imp 1516 11
all 1517
imp 1518 11
imp 1519 11
all 1520
imp 1521 11
imp 370 1522
all 1523
imp 1524 11
imp 365 1525
imp 1526 11
imp 1527 11
imp 24 1528
imp 1529 11
imp 1530 11
all 1531
imp 1532 11
imp 1533 11
all 1534
imp 1535 11
* 237 88
s 1537
= 55 1538
imp 1539 11
all 1540
imp 1541 11
* 1 1538
+ 1543 15
= 71 1544
imp 1545 11
all 1546
imp 1547 11
imp 1548 11
imp 1542 1549
imp 1550 11
= 680 236
imp 1552 11
all 1553
imp 1554 11
imp 1555 95
= 516 499
imp 1557 11
all 1558
imp 1559 11
= 521 78
imp 726 594
imp 1562 11
imp 1563 11
imp 1561 1564
imp 1565 11
imp 1566 11
all 1567
imp 1568 11
imp 1569 11
all 1570
imp 1571 11
imp 1572 11
all 1573
imp 1574 11
imp 1575 11
all 1576
imp 1577 11
imp 1560 1578
imp 1579 11
imp 1556 1580
imp 1581 11
imp 1582 297
imp 1583 11
imp 1584 11
imp 1551 1585
imp 1586 11
imp 1587 11
all 1588
imp 1589 11
imp 1590 11
all 1591
imp 1592 11
imp 1593 629
imp 1594 11
imp 1595 11
imp 1536 1596
imp 1597 11
imp 1598 11
all 1599
imp 1600 11
imp 1601 11
all 1602
imp 1603 11
imp 1417 1604
all 1605
imp 1193 300
imp 1607 11
imp 1608 11
all 1609
imp 1610 11
imp 1611 11
all 1612
imp 1613 11
imp 1614 328
imp 1615 11
imp 1616 11
imp 70 1617
imp 1618 11
imp 1619 11
all 1620
imp 1621 11
imp 1622 11
all 1623
imp 1624 11
imp 53 1625
all 1626
imp 1627 11
imp 45 1628
imp 1629 11
imp 1630 11
imp 24 1631
imp 1632 11
imp 1633 11
all 1634
imp 1635 11
imp 1636 11
all 1637
imp 1638 11
* 49 164
s 1640
= 55 1641
imp 1642 11
all 1643
imp 1644 11
* 1 1641
+ 1646 15
= 691 1647
imp 1648 11
all 1649
imp 1650 11
imp 1651 11
imp 1645 1652
imp 1653 11
imp 1654 459
imp 1655 11
imp 1656 11
all 1657
imp 1658 11
imp 1659 11
all 1660
imp 1661 11
imp 1662 328
imp 1663 11
imp 1664 11
imp 70 1665
imp 1666 11
imp 1667 11
all 1668
imp 1669 11
imp 1670 11
all 1671
imp 1672 11
imp 370 1673
all 1674
imp 1675 11
imp 365 1676
imp 1677 11
imp 1678 11
imp 24 1679
imp 1680 11
imp 1681 11
all 1682
imp 1683 11
imp 1684 11
all 1685
imp 1686 11
* 237 71
s 1688
= 55 1689
imp 1690 11
all 1691
imp 1692 11
* 1 1689
+ 1694 15
= 78 1695
imp 1696 11
all 1697
imp 1698 11
imp 1699 11
imp 1693 1700
imp 1701 11
imp 1702 618
imp 1703 11
imp 1704 11
all 1705
imp 1706 11
imp 1707 11
all 1708
imp 1709 11
imp 1710 629
imp 1711 11
imp 1712 11
imp 1687 1713
imp 1714 11
imp 1715 11
all 1716
imp 1717 11
imp 1718 11
all 1719
imp 1720 11
imp 1639 1721
all 1722
all 1723
= 164 80
imp 1725 11
all 1726
imp 1727 11
imp 1728 11
imp 77 1729
imp 1730 11
imp 1731 300
imp 1732 11
imp 1733 11
all 1734
imp 1735 11
imp 1736 11
all 1737
imp 1738 11
imp 1739 328
imp 1740 11
imp 1741 11
imp 70 1742
imp 1743 11
imp 1744 11
all 1745
imp 1746 11
imp 1747 11
all 1748
imp 1749 11
imp 53 1750
all 1751
imp 1752 11
imp 45 1753
imp 1754 11
imp 1755 11
imp 24 1756
imp 1757 11
imp 1758 11
all 1759
imp 1760 11
imp 1761 11
all 1762
imp 1763 11
= 120 379
imp 1765 11
all 1766
imp 1767 11
imp 1768 11
imp 376 1769
imp 1770 11
imp 1771 459
imp 1772 11
imp 1773 11
all 1774
imp 1775 11
imp 1776 11
all 1777
imp 1778 11
imp 1779 328
imp 1780 11
imp 1781 11
imp 70 1782
imp 1783 11
imp 1784 11
all 1785
imp 1786 11
imp 1787 11
all 1788
imp 1789 11
imp 370 1790
all 1791
imp 1792 11
imp 365 1793
imp 1794 11
imp 1795 11
imp 24 1796
imp 1797 11
imp 1798 11
all 1799
imp 1800 11
imp 1801 11
all 1802
imp 1803 11
= 104 501
imp 1805 11
all 1806
imp 1807 11
imp 1808 11
imp 498 1809
imp 1810 11
imp 1811 618
imp 1812 11
imp 1813 11
all 1814
imp 1815 11
imp 1816 11
all 1817
imp 1818 11
imp 1819 629
imp 1820 11
imp 1821 11
imp 1804 1822
imp 1823 11
imp 1824 11
all 1825
imp 1826 11
imp 1827 11
all 1828
imp 1829 11
imp 1764 1830
all 1831
all 1832
all 1833
hyp
mp 646 1835 1835
spec 645 28 1836
spec 1834 25 1837
spec 1724 15 1838
spec 1606 0 1839
spec 1403 7 1840
mp 1047 1841 1835
= 15 7
= 25 15
= 28 1
+ 1 7
= 1846 25
= 1 15
imp 659 1286
imp 1849 11
imp 1850 11
imp 24 1851
imp 1852 11
imp 1853 11
all 1854
imp 1855 11
imp 1856 11
all 1857
imp 1858 11
imp 1859 95
imp 1432 750
imp 1861 11
imp 1862 11
all 1863
imp 1864 11
imp 1865 11
all 1866
imp 1867 11
imp 1868 328
imp 1869 11
imp 1870 11
imp 70 1871
imp 1872 11
imp 1873 11
all 1874
imp 1875 11
imp 1876 11
all 1877
imp 1878 11
imp 663 1879
all 1880
imp 1881 11
imp 659 1882
imp 1883 11
imp 1884 11
imp 24 1885
imp 1886 11
imp 1887 11
all 1888
imp 1889 11
imp 1890 11
all 1891
imp 1892 11
imp 1893 95
all 1894
= 691 671
imp 1896 11
all 1897
imp 1898 11
imp 1899 11
imp 669 1900
imp 1901 11
imp 1902 750
imp 1903 11
imp 1904 11
all 1905
imp 1906 11
imp 1907 11
all 1908
imp 1909 11
imp 1910 328
imp 1911 11
imp 1912 11
imp 70 1913
imp 1914 11
imp 1915 11
all 1916
imp 1917 11
imp 1918 11
all 1919
imp 1920 11
imp 663 1921
all 1922
imp 1923 11
imp 659 1924
imp 1925 11
imp 1926 11
imp 24 1927
imp 1928 11
imp 1929 11
all 1930
imp 1931 11
imp 1932 11
all 1933
imp 1934 11
imp 1935 95
all 1936
all 1937
mp 788 1835 1835
spec 787 236 1939
spec 1938 48 1940
spec 1895 28 1941
spec 1860 7 1942
mp 945 1943 1835
refl 7
law 1945
subst 1848 7 0 1944 1946
= 2 25
= 1 7
= 27 791
imp 1950 11
all 1951
imp 1952 11
+ 796 25
= 366 1954
imp 1955 11
all 1956
imp 1957 11
imp 1958 11
imp 1953 1959
imp 1960 11
imp 1380 896
imp 1962 11
imp 1963 11
imp 1312 1964
imp 1965 11
imp 1966 11
all 1967
imp 1968 11
imp 1969 11
all 1970
imp 1971 11
* 5 366
s 1973
= 47 1974
imp 1975 11
all 1976
imp 1977 11
* 1 1974
+ 1979 7
= 102 1980
imp 1981 11
all 1982
imp 1983 11
imp 1984 11
imp 1978 1985
imp 1986 11
imp 1987 923
imp 1972 1988
* 5 88
s 1990
= 55 1991
imp 1992 11
all 1993
imp 1994 11
* 1 1991
+ 1996 15
= 71 1997
imp 1998 11
all 1999
imp 2000 11
imp 2001 11
imp 1995 2002
imp 2003 11
= 680 0
imp 2005 11
all 2006
imp 2007 11
imp 2008 95
= 2 499
imp 2010 11
all 2011
imp 2012 11
= 814 78
imp 726 873
imp 2015 11
imp 2016 11
imp 2014 2017
imp 2018 11
imp 2019 11
all 2020
imp 2021 11
imp 2022 11
all 2023
imp 2024 11
imp 2025 11
all 2026
imp 2027 11
imp 2028 11
all 2029
imp 2030 11
imp 2013 2031
imp 2032 11
imp 2009 2033
imp 2034 11
imp 2035 896
imp 2036 11
imp 2037 11
imp 2004 2038
imp 2039 11
imp 2040 11
all 2041
imp 2042 11
imp 2043 11
all 2044
imp 2045 11
= 47 947
imp 2047 11
all 2048
imp 2049 11
+ 952 7
= 499 2051
imp 2052 11
all 2053
imp 2054 11
imp 2055 11
imp 2050 2056
imp 2057 11
imp 2058 923
imp 2046 2059
all 2060
* 5 71
s 2062
= 55 2063
imp 2064 11
all 2065
imp 2066 11
* 1 2063
+ 2068 15
= 78 2069
imp 2070 11
all 2071
imp 2072 11
imp 2073 11
imp 2067 2074
imp 2075 11
imp 2076 899
imp 2077 11
imp 2078 11
all 2079
imp 2080 11
imp 2081 11
all 2082
imp 2083 11
= 47 1299
imp 2085 11
all 2086
imp 2087 11
+ 1304 7
= 88 2089
imp 2090 11
all 2091
imp 2092 11
imp 2093 11
imp 2088 2094
imp 2095 11
imp 2096 923
imp 2084 2097
all 2098
all 2099
= 104 797
imp 2101 11
all 2102
imp 2103 11
imp 2104 11
imp 795 2105
imp 2106 11
imp 2107 899
imp 2108 11
imp 2109 11
all 2110
imp 2111 11
imp 2112 11
all 2113
imp 2114 11
= 71 915
imp 2116 11
all 2117
imp 2118 11
imp 2119 11
imp 913 2120
imp 2121 11
imp 2122 923
imp 2115 2123
all 2124
all 2125
all 2126
mp 930 1835 1835
spec 929 236 2128
spec 2127 48 2129
spec 2100 28 2130
spec 2061 1 2131
spec 1989 15 2132
mp 1002 2133 1835
mp 1961 2134 1835
refl 1
law 2136
subst 1949 1 15 2135 2137
spec 3 15 1835
subst 1948 15 1 2138 2139
subst 1847 0 7 1947 2140
subst 1845 627 15 2141 1835
intro 2142
mp 1003 1835 1835
intro 2144
intro 2145
mp 1005 1835 2146
intro 2147
dne 2148
mp 1003 2143 2149
intro 2150
mp 1002 1835 1835
intro 2152
intro 2153
mp 1005 1835 2154
intro 2155
dne 2156
mp 1002 2151 2157
intro 2158
mp 1006 1835 1835
intro 2160
intro 2161
mp 1008 1835 2162
intro 2163
dne 2164
mp 1006 2159 2165
intro 2166
mp 945 1835 1835
intro 2168
intro 2169
mp 1008 1835 2170
intro 2171
dne 2172
mp 945 2167 2173
intro 2174
mp 1009 2175 1835
mp 1844 1835 2176
intro 2177
gen 2178
mp 1011 1835 2179
intro 2180
dne 2181
mp 1843 1835 2182
intro 2183
gen 2184
mp 1014 1842 2185
intro 2186
dne 2187
intro 2188
intro 2189
gen 2190
gen 2191
gen 2192
gen 2193
gen 2194
intro 2195
intro 2196
intro 2197
intro 2198
intro 1835
mp 931 2199 2200
intro 2201
mp 789 2202 2200
intro 2203
mp 647 2204 2200
intro 2205
s 1
+ 0 2207
= 2208 2207
imp 3 2209
all 2210
+ 0 0
= 2212 0
ind 3
add0 0
law 2215
mp 2213 2214 2216
+ 0 46
= 2218 1
s 2
+ 0 7
s 2221
= 2222 2207
refl 2220
law 2224
subst 2223 2 1 1835 2225
addS 0 1
law 2227
subst 2219 2220 2207 2226 2228
intro 2229
gen 2230
mp 2211 2217 2231
mp 4 2206 2232"
run_cmd PeanisMeta.Checked.install ``target ``certificate `FaulOddFirstSumLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n6 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = 0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n9)) → False)) → False) → False)) → False) → ((((((((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n6) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n6 + n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n6 + n11) = n2) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n6) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n8 = (n9 * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = 0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + n5)) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = 0) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((0 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((0 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n4)) → False)) → False) → False)) → False) → (n3 = n4)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + n3)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ 0)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n4)) → False)) → False) → False)) → False) → (n3 = n4))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n6 = (n7 * n8)))))) ∧ (n4 = (n5 + n6)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = 0)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n9)))) ∧ ((((∃ n11 : Nat, (((Nat.succ n2) + n11) = n6)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n6 + n11) = n2)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n6 + n11) = n2) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n6)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (n8 = (n9 * n10)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))) → (n3 = 0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + n5)))) ∧ ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = 0)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((0 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((0 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n3 = (n5 * n6)))))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n4)))) → (n3 = n4)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + n3)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ 0))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n4)))) → (n3 = n4))))))))))) :=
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
end FaulOddFirstSumLinked
