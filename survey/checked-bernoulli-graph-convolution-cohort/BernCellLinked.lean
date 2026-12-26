import Replay

namespace BernCellLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n5
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n2
s 11
+ 12 2
v n8
* 1 14
s 15
= 13 16
imp 17 7
all 18
imp 19 7
v n9
* 2 16
+ 22 11
= 21 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 20 28
imp 29 7
v n1
s 31
+ 32 2
v n6
* 1 34
s 35
= 33 36
imp 37 7
all 38
imp 39 7
v n7
* 2 36
+ 42 31
= 41 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 40 48
imp 49 7
* 31 2
z
= 51 52
s 52
s 54
+ 55 2
* 54 31
s 57
= 56 58
imp 59 7
all 60
imp 61 7
* 2 58
+ 63 54
= 11 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
v n10
s 72
= 13 73
imp 74 7
all 75
imp 76 7
* 12 0
s 78
= 33 79
imp 80 7
all 81
imp 82 7
v n4
* 2 79
+ 85 31
= 84 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 83 91
imp 92 7
* 12 31
s 94
+ 95 2
s 12
* 97 0
s 98
= 96 99
imp 100 7
all 101
imp 102 7
* 2 99
+ 104 94
= 84 105
imp 106 7
all 107
imp 108 7
imp 109 7
imp 103 110
imp 111 7
imp 93 112
imp 77 113
all 114
all 115
+ 5 2
s 14
s 118
* 119 31
s 120
= 117 121
imp 122 7
all 123
imp 124 7
* 2 121
+ 126 4
= 11 127
imp 128 7
all 129
imp 130 7
imp 131 7
imp 125 132
imp 133 7
imp 134 7
imp 116 135
imp 136 7
imp 137 7
imp 71 138
imp 139 7
imp 140 7
all 141
imp 142 7
imp 143 7
all 144
imp 145 7
+ 54 2
= 147 58
imp 148 7
all 149
imp 150 7
+ 63 52
= 11 152
imp 153 7
all 154
imp 155 7
imp 156 7
imp 151 157
imp 158 7
s 84
+ 160 2
* 118 31
s 162
= 161 163
imp 164 7
all 165
imp 166 7
* 2 163
+ 168 84
= 11 169
imp 170 7
all 171
imp 172 7
imp 173 7
imp 167 174
imp 175 7
= 33 21
imp 177 7
all 178
imp 179 7
* 1 84
s 181
= 13 182
imp 183 7
all 184
imp 185 7
* 2 182
+ 187 11
= 4 188
imp 189 7
all 190
imp 191 7
imp 192 7
imp 186 193
imp 194 7
v n18
* 5 196
s 197
= 13 198
imp 199 7
all 200
imp 201 7
v n19
* 2 198
+ 204 11
= 203 205
imp 206 7
all 207
imp 208 7
imp 209 7
imp 202 210
imp 211 7
v n21
= 13 213
imp 214 7
all 215
imp 216 7
imp 217 113
all 218
all 219
s 34
+ 221 2
s 203
* 223 31
s 224
= 222 225
imp 226 7
all 227
imp 228 7
* 2 225
+ 230 34
= 11 231
imp 232 7
all 233
imp 234 7
imp 235 7
imp 229 236
imp 237 7
imp 238 7
imp 220 239
imp 240 7
imp 241 7
imp 71 242
imp 243 7
imp 244 7
all 245
imp 246 7
imp 247 7
all 248
imp 249 7
v n13
s 251
= 13 252
imp 253 7
all 254
imp 255 7
imp 256 113
all 257
all 258
v n11
s 260
s 261
* 262 31
s 263
= 117 264
imp 265 7
all 266
imp 267 7
* 2 264
+ 269 4
= 11 270
imp 271 7
all 272
imp 273 7
imp 274 7
imp 268 275
imp 276 7
imp 277 7
imp 259 278
imp 279 7
imp 280 7
imp 71 281
imp 282 7
imp 283 7
all 284
imp 285 7
imp 286 7
all 287
imp 288 7
= 11 52
= 31 52
imp 290 291
= 147 0
imp 293 7
all 294
imp 295 7
= 33 84
imp 297 7
all 298
imp 299 7
* 0 11
+ 301 2
= 302 84
imp 303 7
imp 300 304
imp 305 7
imp 306 7
all 307
imp 308 7
imp 296 309
imp 310 7
imp 292 311
imp 312 7
v n17
s 314
s 315
+ 316 2
= 317 21
imp 318 7
all 319
imp 320 7
= 2 52
imp 321 322
+ 21 2
= 324 315
imp 325 7
all 326
imp 327 7
v n12
+ 329 0
v n20
s 331
= 330 332
v n25
s 334
= 13 335
imp 336 7
all 337
imp 338 7
imp 339 113
all 340
all 341
v n23
s 343
s 344
* 345 31
s 346
= 117 347
imp 348 7
all 349
imp 350 7
* 2 347
+ 352 4
= 11 353
imp 354 7
all 355
imp 356 7
imp 357 7
imp 351 358
imp 359 7
imp 360 7
imp 342 361
imp 362 7
imp 363 7
imp 71 364
imp 365 7
imp 366 7
all 367
imp 368 7
imp 369 7
all 370
imp 371 7
= 13 314
imp 373 7
all 374
imp 375 7
imp 376 113
all 377
all 378
v n15
s 380
* 381 31
s 382
= 161 383
imp 384 7
all 385
imp 386 7
* 2 383
+ 388 84
= 11 389
imp 390 7
all 391
imp 392 7
imp 393 7
imp 387 394
imp 395 7
imp 396 7
imp 379 397
imp 398 7
imp 399 7
imp 71 400
imp 401 7
imp 402 7
all 403
imp 404 7
imp 405 7
all 406
imp 407 7
= 13 14
imp 409 7
all 410
imp 411 7
imp 412 113
all 413
all 414
* 221 31
s 416
= 3 417
imp 418 7
all 419
imp 420 7
* 2 417
+ 422 0
= 11 423
imp 424 7
all 425
imp 426 7
imp 427 7
imp 421 428
imp 429 7
imp 430 7
imp 415 431
imp 432 7
imp 433 7
imp 71 434
imp 435 7
imp 436 7
all 437
imp 438 7
imp 439 7
all 440
imp 441 7
* 51 84
= 443 11
imp 444 7
imp 442 445
imp 446 7
imp 447 7
imp 408 448
imp 449 7
imp 450 7
imp 372 451
imp 452 7
imp 453 7
imp 333 454
imp 455 7
imp 456 7
all 457
imp 458 7
imp 459 7
all 460
imp 461 7
imp 462 7
all 463
imp 464 7
imp 465 7
all 466
imp 467 7
imp 328 468
imp 469 7
imp 323 470
imp 471 7
= 84 51
imp 473 7
imp 472 474
imp 475 7
imp 476 7
imp 313 477
imp 478 7
imp 479 7
imp 289 480
imp 481 7
imp 482 7
imp 250 483
imp 484 7
imp 485 7
all 486
imp 487 7
imp 488 7
all 489
imp 490 7
imp 491 7
all 492
imp 493 7
imp 494 7
all 495
imp 496 7
* 2 31
= 11 498
imp 499 7
imp 497 500
imp 501 7
imp 502 7
imp 212 503
imp 504 7
imp 505 7
all 506
imp 507 7
imp 508 7
all 509
imp 510 7
+ 11 31
s 512
+ 513 2
s 1
* 515 84
s 516
= 514 517
imp 518 7
all 519
imp 520 7
* 2 517
+ 522 512
= 4 523
imp 524 7
all 525
imp 526 7
imp 527 7
imp 521 528
imp 529 7
imp 530 7
imp 511 531
imp 532 7
imp 533 7
imp 195 534
imp 535 7
imp 536 7
all 537
imp 538 7
imp 539 7
all 540
imp 541 7
imp 180 542
all 543
imp 544 7
imp 176 545
imp 546 7
imp 547 7
imp 159 548
imp 549 7
imp 550 7
all 551
imp 552 7
imp 553 7
all 554
imp 555 7
= 3 163
imp 557 7
all 558
imp 559 7
+ 168 0
= 11 561
imp 562 7
all 563
imp 564 7
imp 565 7
imp 560 566
imp 567 7
v n16
* 5 569
s 570
= 13 571
imp 572 7
all 573
imp 574 7
* 2 571
+ 576 11
= 314 577
imp 578 7
all 579
imp 580 7
imp 581 7
imp 575 582
imp 583 7
imp 584 503
imp 585 7
imp 586 7
all 587
imp 588 7
imp 589 7
all 590
imp 591 7
imp 592 531
imp 593 7
imp 594 7
imp 195 595
imp 596 7
imp 597 7
all 598
imp 599 7
imp 600 7
all 601
imp 602 7
imp 180 603
all 604
imp 605 7
imp 568 606
imp 607 7
imp 608 7
imp 159 609
imp 610 7
imp 611 7
all 612
imp 613 7
imp 614 7
all 615
imp 616 7
+ 84 31
+ 11 2
+ 0 619
= 618 620
imp 621 7
imp 617 622
imp 623 7
imp 624 7
imp 556 625
imp 626 7
imp 627 7
imp 146 628
imp 629 7
imp 630 7
all 631
imp 632 7
imp 633 7
all 634
imp 635 7
imp 636 7
all 637
imp 638 7
imp 639 7
imp 53 640
imp 641 7
imp 50 642
imp 30 643
imp 10 644
all 645
all 646
all 647
+ 31 2
= 649 11
imp 650 7
all 651
imp 652 7
= 3 160
imp 654 7
all 655
imp 656 7
imp 657 644
all 658
all 659
all 660
imp 653 661
imp 648 662
all 663
all 664
all 665
all 666
all 667
all 668
s 41
= 3 670
imp 671 7
all 672
imp 673 7
* 1 72
s 675
= 13 676
imp 677 7
all 678
imp 679 7
* 2 676
+ 681 11
= 260 682
imp 683 7
all 684
imp 685 7
imp 686 7
imp 680 687
imp 688 7
= 33 16
imp 690 7
all 691
imp 692 7
+ 22 31
= 21 694
imp 695 7
all 696
imp 697 7
imp 698 7
imp 693 699
imp 700 7
* 5 331
s 702
= 13 703
imp 704 7
all 705
imp 706 7
* 2 703
+ 708 11
= 213 709
imp 710 7
all 711
imp 712 7
imp 713 7
imp 707 714
imp 715 7
imp 716 503
imp 717 7
imp 718 7
all 719
imp 720 7
imp 721 7
all 722
imp 723 7
imp 724 531
imp 725 7
imp 726 7
imp 195 727
imp 728 7
imp 729 7
all 730
imp 731 7
imp 732 7
all 733
imp 734 7
imp 180 735
all 736
imp 737 7
imp 176 738
imp 739 7
imp 740 7
imp 159 741
imp 742 7
imp 743 7
all 744
imp 745 7
imp 746 7
all 747
imp 748 7
imp 568 545
imp 750 7
imp 751 7
imp 159 752
imp 753 7
imp 754 7
all 755
imp 756 7
imp 757 7
all 758
imp 759 7
imp 760 622
imp 761 7
imp 762 7
imp 749 763
imp 764 7
imp 765 7
imp 146 766
imp 767 7
imp 768 7
all 769
imp 770 7
imp 771 7
all 772
imp 773 7
imp 774 7
all 775
imp 776 7
imp 777 7
imp 53 778
imp 779 7
imp 701 780
imp 689 781
imp 674 782
all 783
all 784
all 785
+ 0 2
= 787 84
imp 788 7
all 789
imp 790 7
* 1 41
s 792
= 13 793
imp 794 7
all 795
imp 796 7
* 2 793
+ 798 11
= 14 799
imp 800 7
all 801
imp 802 7
imp 803 7
imp 797 804
imp 805 7
* 1 4
s 807
= 33 808
imp 809 7
all 810
imp 811 7
* 2 808
+ 813 31
= 34 814
imp 815 7
all 816
imp 817 7
imp 818 7
imp 812 819
imp 820 7
= 3 73
imp 822 7
all 823
imp 824 7
= 13 36
imp 826 7
all 827
imp 828 7
+ 42 11
= 41 830
imp 831 7
all 832
imp 833 7
imp 834 7
imp 829 835
imp 836 7
= 33 182
imp 838 7
all 839
imp 840 7
+ 187 31
= 4 842
imp 843 7
all 844
imp 845 7
imp 846 7
imp 841 847
imp 848 7
imp 176 606
imp 850 7
imp 851 7
imp 159 852
imp 853 7
imp 854 7
all 855
imp 856 7
imp 857 7
all 858
imp 859 7
v n14
* 5 861
s 862
= 13 863
imp 864 7
all 865
imp 866 7
* 2 863
+ 868 11
= 380 869
imp 870 7
all 871
imp 872 7
imp 873 7
imp 867 874
imp 875 7
imp 876 503
imp 877 7
imp 878 7
all 879
imp 880 7
imp 881 7
all 882
imp 883 7
imp 884 531
imp 885 7
imp 886 7
imp 195 887
imp 888 7
imp 889 7
all 890
imp 891 7
imp 892 7
all 893
imp 894 7
imp 180 895
all 896
imp 897 7
imp 568 898
imp 899 7
imp 900 7
imp 159 901
imp 902 7
imp 903 7
all 904
imp 905 7
imp 906 7
all 907
imp 908 7
imp 909 622
imp 910 7
imp 911 7
imp 860 912
imp 913 7
imp 914 7
imp 146 915
imp 916 7
imp 917 7
all 918
imp 919 7
imp 920 7
all 921
imp 922 7
imp 923 7
all 924
imp 925 7
imp 926 7
imp 53 927
imp 928 7
imp 849 929
imp 837 930
imp 825 931
all 932
all 933
all 934
* 670 0
s 936
= 222 937
imp 938 7
all 939
imp 940 7
* 2 937
+ 942 34
= 84 943
imp 944 7
all 945
imp 946 7
imp 947 7
imp 941 948
imp 949 7
* 670 31
s 951
= 117 952
imp 953 7
all 954
imp 955 7
* 2 952
+ 957 4
= 11 958
imp 959 7
all 960
imp 961 7
imp 962 7
imp 956 963
imp 964 7
imp 965 7
imp 950 966
imp 967 7
imp 968 7
imp 935 969
imp 970 7
imp 971 7
all 972
imp 973 7
imp 974 7
all 975
imp 976 7
imp 977 7
all 978
imp 979 7
imp 980 7
all 981
imp 982 7
imp 821 983
imp 806 984
imp 791 985
imp 786 986
all 987
all 988
all 989
all 990
all 991
all 992
all 993
all 994
imp 669 995"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n5
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n2
s 11
+ 12 2
v n8
* 1 14
s 15
= 13 16
imp 17 7
all 18
imp 19 7
v n9
* 2 16
+ 22 11
= 21 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 20 28
imp 29 7
v n1
s 31
+ 32 2
v n6
* 1 34
s 35
= 33 36
imp 37 7
all 38
imp 39 7
v n7
* 2 36
+ 42 31
= 41 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 40 48
imp 49 7
* 31 2
z
= 51 52
s 52
s 54
+ 55 2
* 54 31
s 57
= 56 58
imp 59 7
all 60
imp 61 7
* 2 58
+ 63 54
= 11 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
v n10
s 72
= 13 73
imp 74 7
all 75
imp 76 7
* 12 0
s 78
= 33 79
imp 80 7
all 81
imp 82 7
v n4
* 2 79
+ 85 31
= 84 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 83 91
imp 92 7
* 12 31
s 94
+ 95 2
s 12
* 97 0
s 98
= 96 99
imp 100 7
all 101
imp 102 7
* 2 99
+ 104 94
= 84 105
imp 106 7
all 107
imp 108 7
imp 109 7
imp 103 110
imp 111 7
imp 93 112
imp 77 113
all 114
all 115
+ 5 2
s 14
s 118
* 119 31
s 120
= 117 121
imp 122 7
all 123
imp 124 7
* 2 121
+ 126 4
= 11 127
imp 128 7
all 129
imp 130 7
imp 131 7
imp 125 132
imp 133 7
imp 134 7
imp 116 135
imp 136 7
imp 137 7
imp 71 138
imp 139 7
imp 140 7
all 141
imp 142 7
imp 143 7
all 144
imp 145 7
+ 54 2
= 147 58
imp 148 7
all 149
imp 150 7
+ 63 52
= 11 152
imp 153 7
all 154
imp 155 7
imp 156 7
imp 151 157
imp 158 7
s 84
+ 160 2
* 118 31
s 162
= 161 163
imp 164 7
all 165
imp 166 7
* 2 163
+ 168 84
= 11 169
imp 170 7
all 171
imp 172 7
imp 173 7
imp 167 174
imp 175 7
= 33 21
imp 177 7
all 178
imp 179 7
* 1 84
s 181
= 13 182
imp 183 7
all 184
imp 185 7
* 2 182
+ 187 11
= 4 188
imp 189 7
all 190
imp 191 7
imp 192 7
imp 186 193
imp 194 7
v n18
* 5 196
s 197
= 13 198
imp 199 7
all 200
imp 201 7
v n19
* 2 198
+ 204 11
= 203 205
imp 206 7
all 207
imp 208 7
imp 209 7
imp 202 210
imp 211 7
v n21
= 13 213
imp 214 7
all 215
imp 216 7
imp 217 113
all 218
all 219
s 34
+ 221 2
s 203
* 223 31
s 224
= 222 225
imp 226 7
all 227
imp 228 7
* 2 225
+ 230 34
= 11 231
imp 232 7
all 233
imp 234 7
imp 235 7
imp 229 236
imp 237 7
imp 238 7
imp 220 239
imp 240 7
imp 241 7
imp 71 242
imp 243 7
imp 244 7
all 245
imp 246 7
imp 247 7
all 248
imp 249 7
v n13
s 251
= 13 252
imp 253 7
all 254
imp 255 7
imp 256 113
all 257
all 258
v n11
s 260
s 261
* 262 31
s 263
= 117 264
imp 265 7
all 266
imp 267 7
* 2 264
+ 269 4
= 11 270
imp 271 7
all 272
imp 273 7
imp 274 7
imp 268 275
imp 276 7
imp 277 7
imp 259 278
imp 279 7
imp 280 7
imp 71 281
imp 282 7
imp 283 7
all 284
imp 285 7
imp 286 7
all 287
imp 288 7
= 11 52
= 31 52
imp 290 291
= 147 0
imp 293 7
all 294
imp 295 7
= 33 84
imp 297 7
all 298
imp 299 7
* 0 11
+ 301 2
= 302 84
imp 303 7
imp 300 304
imp 305 7
imp 306 7
all 307
imp 308 7
imp 296 309
imp 310 7
imp 292 311
imp 312 7
v n17
s 314
s 315
+ 316 2
= 317 21
imp 318 7
all 319
imp 320 7
= 2 52
imp 321 322
+ 21 2
= 324 315
imp 325 7
all 326
imp 327 7
v n12
+ 329 0
v n20
s 331
= 330 332
v n25
s 334
= 13 335
imp 336 7
all 337
imp 338 7
imp 339 113
all 340
all 341
v n23
s 343
s 344
* 345 31
s 346
= 117 347
imp 348 7
all 349
imp 350 7
* 2 347
+ 352 4
= 11 353
imp 354 7
all 355
imp 356 7
imp 357 7
imp 351 358
imp 359 7
imp 360 7
imp 342 361
imp 362 7
imp 363 7
imp 71 364
imp 365 7
imp 366 7
all 367
imp 368 7
imp 369 7
all 370
imp 371 7
= 13 314
imp 373 7
all 374
imp 375 7
imp 376 113
all 377
all 378
v n15
s 380
* 381 31
s 382
= 161 383
imp 384 7
all 385
imp 386 7
* 2 383
+ 388 84
= 11 389
imp 390 7
all 391
imp 392 7
imp 393 7
imp 387 394
imp 395 7
imp 396 7
imp 379 397
imp 398 7
imp 399 7
imp 71 400
imp 401 7
imp 402 7
all 403
imp 404 7
imp 405 7
all 406
imp 407 7
= 13 14
imp 409 7
all 410
imp 411 7
imp 412 113
all 413
all 414
* 221 31
s 416
= 3 417
imp 418 7
all 419
imp 420 7
* 2 417
+ 422 0
= 11 423
imp 424 7
all 425
imp 426 7
imp 427 7
imp 421 428
imp 429 7
imp 430 7
imp 415 431
imp 432 7
imp 433 7
imp 71 434
imp 435 7
imp 436 7
all 437
imp 438 7
imp 439 7
all 440
imp 441 7
* 51 84
= 443 11
imp 444 7
imp 442 445
imp 446 7
imp 447 7
imp 408 448
imp 449 7
imp 450 7
imp 372 451
imp 452 7
imp 453 7
imp 333 454
imp 455 7
imp 456 7
all 457
imp 458 7
imp 459 7
all 460
imp 461 7
imp 462 7
all 463
imp 464 7
imp 465 7
all 466
imp 467 7
imp 328 468
imp 469 7
imp 323 470
imp 471 7
= 84 51
imp 473 7
imp 472 474
imp 475 7
imp 476 7
imp 313 477
imp 478 7
imp 479 7
imp 289 480
imp 481 7
imp 482 7
imp 250 483
imp 484 7
imp 485 7
all 486
imp 487 7
imp 488 7
all 489
imp 490 7
imp 491 7
all 492
imp 493 7
imp 494 7
all 495
imp 496 7
* 2 31
= 11 498
imp 499 7
imp 497 500
imp 501 7
imp 502 7
imp 212 503
imp 504 7
imp 505 7
all 506
imp 507 7
imp 508 7
all 509
imp 510 7
+ 11 31
s 512
+ 513 2
s 1
* 515 84
s 516
= 514 517
imp 518 7
all 519
imp 520 7
* 2 517
+ 522 512
= 4 523
imp 524 7
all 525
imp 526 7
imp 527 7
imp 521 528
imp 529 7
imp 530 7
imp 511 531
imp 532 7
imp 533 7
imp 195 534
imp 535 7
imp 536 7
all 537
imp 538 7
imp 539 7
all 540
imp 541 7
imp 180 542
all 543
imp 544 7
imp 176 545
imp 546 7
imp 547 7
imp 159 548
imp 549 7
imp 550 7
all 551
imp 552 7
imp 553 7
all 554
imp 555 7
= 3 163
imp 557 7
all 558
imp 559 7
+ 168 0
= 11 561
imp 562 7
all 563
imp 564 7
imp 565 7
imp 560 566
imp 567 7
v n16
* 5 569
s 570
= 13 571
imp 572 7
all 573
imp 574 7
* 2 571
+ 576 11
= 314 577
imp 578 7
all 579
imp 580 7
imp 581 7
imp 575 582
imp 583 7
imp 584 503
imp 585 7
imp 586 7
all 587
imp 588 7
imp 589 7
all 590
imp 591 7
imp 592 531
imp 593 7
imp 594 7
imp 195 595
imp 596 7
imp 597 7
all 598
imp 599 7
imp 600 7
all 601
imp 602 7
imp 180 603
all 604
imp 605 7
imp 568 606
imp 607 7
imp 608 7
imp 159 609
imp 610 7
imp 611 7
all 612
imp 613 7
imp 614 7
all 615
imp 616 7
+ 84 31
+ 11 2
+ 0 619
= 618 620
imp 621 7
imp 617 622
imp 623 7
imp 624 7
imp 556 625
imp 626 7
imp 627 7
imp 146 628
imp 629 7
imp 630 7
all 631
imp 632 7
imp 633 7
all 634
imp 635 7
imp 636 7
all 637
imp 638 7
imp 639 7
imp 53 640
imp 641 7
imp 50 642
imp 30 643
imp 10 644
all 645
all 646
all 647
+ 31 2
= 649 11
imp 650 7
all 651
imp 652 7
= 3 160
imp 654 7
all 655
imp 656 7
imp 657 644
all 658
all 659
all 660
imp 653 661
imp 648 662
all 663
all 664
all 665
all 666
all 667
all 668
imp 669 669
s 21
= 3 671
imp 672 7
all 673
imp 674 7
= 13 36
imp 676 7
all 677
imp 678 7
v n14
+ 42 11
= 680 681
imp 682 7
all 683
imp 684 7
imp 685 7
imp 679 686
imp 687 7
= 33 182
imp 689 7
all 690
imp 691 7
+ 187 31
= 4 693
imp 694 7
all 695
imp 696 7
imp 697 7
imp 692 698
imp 699 7
v n24
= 701 577
imp 702 7
all 703
imp 704 7
imp 705 7
imp 575 706
imp 707 7
imp 708 503
imp 709 7
imp 710 7
all 711
imp 712 7
imp 713 7
all 714
imp 715 7
imp 716 531
imp 717 7
imp 718 7
imp 195 719
imp 720 7
imp 721 7
all 722
imp 723 7
imp 724 7
all 725
imp 726 7
imp 180 727
all 728
imp 729 7
imp 176 730
imp 731 7
imp 732 7
imp 159 733
imp 734 7
imp 735 7
all 736
imp 737 7
imp 738 7
all 739
imp 740 7
* 5 680
s 742
= 13 743
imp 744 7
all 745
imp 746 7
* 2 743
+ 748 11
= 380 749
imp 750 7
all 751
imp 752 7
imp 753 7
imp 747 754
imp 755 7
imp 756 503
imp 757 7
imp 758 7
all 759
imp 760 7
imp 761 7
all 762
imp 763 7
imp 764 531
imp 765 7
imp 766 7
imp 195 767
imp 768 7
imp 769 7
all 770
imp 771 7
imp 772 7
all 773
imp 774 7
imp 180 775
all 776
imp 777 7
imp 568 778
imp 779 7
imp 780 7
imp 159 781
imp 782 7
imp 783 7
all 784
imp 785 7
imp 786 7
all 787
imp 788 7
imp 789 622
imp 790 7
imp 791 7
imp 741 792
imp 793 7
imp 794 7
imp 146 795
imp 796 7
imp 797 7
all 798
imp 799 7
imp 800 7
all 801
imp 802 7
imp 803 7
all 804
imp 805 7
imp 806 7
imp 53 807
imp 808 7
imp 700 809
imp 688 810
imp 675 811
all 812
all 813
all 814
* 221 0
s 816
= 117 817
imp 818 7
all 819
imp 820 7
* 2 817
+ 822 4
= 260 823
imp 824 7
all 825
imp 826 7
imp 827 7
imp 821 828
imp 829 7
= 161 417
imp 831 7
all 832
imp 833 7
+ 422 84
= 11 835
imp 836 7
all 837
imp 838 7
imp 839 7
imp 834 840
imp 841 7
imp 842 7
imp 830 843
imp 844 7
imp 845 7
imp 815 846
imp 847 7
imp 848 7
all 849
imp 850 7
imp 851 7
all 852
imp 853 7
imp 854 7
all 855
imp 856 7
= 3 73
imp 858 7
all 859
imp 860 7
= 41 681
imp 862 7
all 863
imp 864 7
imp 865 7
imp 679 866
imp 867 7
imp 176 606
imp 869 7
imp 870 7
imp 159 871
imp 872 7
imp 873 7
all 874
imp 875 7
imp 876 7
all 877
imp 878 7
imp 879 792
imp 880 7
imp 881 7
imp 146 882
imp 883 7
imp 884 7
all 885
imp 886 7
imp 887 7
all 888
imp 889 7
imp 890 7
all 891
imp 892 7
imp 893 7
imp 53 894
imp 895 7
imp 700 896
imp 868 897
imp 861 898
all 899
all 900
all 901
s 41
* 903 0
s 904
= 222 905
imp 906 7
all 907
imp 908 7
* 2 905
+ 910 34
= 84 911
imp 912 7
all 913
imp 914 7
imp 915 7
imp 909 916
imp 917 7
* 903 31
s 919
= 117 920
imp 921 7
all 922
imp 923 7
* 2 920
+ 925 4
= 11 926
imp 927 7
all 928
imp 929 7
imp 930 7
imp 924 931
imp 932 7
imp 933 7
imp 918 934
imp 935 7
imp 936 7
imp 902 937
imp 938 7
imp 939 7
all 940
imp 941 7
imp 942 7
all 943
imp 944 7
imp 945 7
all 946
imp 947 7
imp 948 7
hyp
spec 949 41 950
= 3 118
imp 952 7
all 953
imp 954 7
* 1 329
s 956
= 13 957
imp 958 7
all 959
imp 960 7
* 2 957
+ 962 11
= 251 963
imp 964 7
all 965
imp 966 7
imp 967 7
imp 961 968
imp 969 7
v n22
* 5 971
s 972
= 13 973
imp 974 7
all 975
imp 976 7
* 2 973
+ 978 11
= 343 979
imp 980 7
all 981
imp 982 7
imp 983 7
imp 977 984
imp 985 7
imp 986 503
imp 987 7
imp 988 7
all 989
imp 990 7
imp 991 7
all 992
imp 993 7
imp 994 531
imp 995 7
imp 996 7
imp 195 997
imp 998 7
imp 999 7
all 1000
imp 1001 7
imp 1002 7
all 1003
imp 1004 7
imp 180 1005
all 1006
imp 1007 7
imp 176 1008
imp 1009 7
imp 1010 7
imp 159 1011
imp 1012 7
imp 1013 7
all 1014
imp 1015 7
imp 1016 7
all 1017
imp 1018 7
imp 1019 792
imp 1020 7
imp 1021 7
imp 146 1022
imp 1023 7
imp 1024 7
all 1025
imp 1026 7
imp 1027 7
all 1028
imp 1029 7
imp 1030 7
all 1031
imp 1032 7
imp 1033 7
imp 53 1034
imp 1035 7
imp 700 1036
imp 970 1037
imp 955 1038
all 1039
all 1040
all 1041
* 5 21
s 1043
= 161 1044
imp 1045 7
all 1046
imp 1047 7
* 2 1044
+ 1049 84
= 72 1050
imp 1051 7
all 1052
imp 1053 7
imp 1054 7
imp 1048 1055
imp 1056 7
* 5 31
s 1058
= 3 1059
imp 1060 7
all 1061
imp 1062 7
* 2 1059
+ 1064 0
= 11 1065
imp 1066 7
all 1067
imp 1068 7
imp 1069 7
imp 1063 1070
imp 1071 7
imp 1072 7
imp 1057 1073
imp 1074 7
imp 1075 7
imp 1042 1076
imp 1077 7
imp 1078 7
all 1079
imp 1080 7
imp 1081 7
all 1082
imp 1083 7
spec 855 34 950
= 3 903
imp 1086 7
all 1087
imp 1088 7
* 1 260
s 1090
= 13 1091
imp 1092 7
all 1093
imp 1094 7
* 2 1091
+ 1096 11
= 329 1097
imp 1098 7
all 1099
imp 1100 7
imp 1101 7
imp 1095 1102
imp 1103 7
= 72 693
imp 1105 7
all 1106
imp 1107 7
imp 1108 7
imp 692 1109
imp 1110 7
* 5 213
s 1112
= 13 1113
imp 1114 7
all 1115
imp 1116 7
* 2 1113
+ 1118 11
= 971 1119
imp 1120 7
all 1121
imp 1122 7
imp 1123 7
imp 1117 1124
imp 1125 7
imp 1126 503
imp 1127 7
imp 1128 7
all 1129
imp 1130 7
imp 1131 7
all 1132
imp 1133 7
imp 1134 531
imp 1135 7
imp 1136 7
imp 195 1137
imp 1138 7
imp 1139 7
all 1140
imp 1141 7
imp 1142 7
all 1143
imp 1144 7
imp 180 1145
all 1146
imp 1147 7
imp 176 1148
imp 1149 7
imp 1150 7
imp 159 1151
imp 1152 7
imp 1153 7
all 1154
imp 1155 7
imp 1156 7
all 1157
imp 1158 7
= 331 749
imp 1160 7
all 1161
imp 1162 7
imp 1163 7
imp 747 1164
imp 1165 7
imp 1166 503
imp 1167 7
imp 1168 7
all 1169
imp 1170 7
imp 1171 7
all 1172
imp 1173 7
imp 1174 531
imp 1175 7
imp 1176 7
imp 195 1177
imp 1178 7
imp 1179 7
all 1180
imp 1181 7
imp 1182 7
all 1183
imp 1184 7
imp 180 1185
all 1186
imp 1187 7
imp 568 1188
imp 1189 7
imp 1190 7
imp 159 1191
imp 1192 7
imp 1193 7
all 1194
imp 1195 7
imp 1196 7
all 1197
imp 1198 7
imp 1199 622
imp 1200 7
imp 1201 7
imp 1159 1202
imp 1203 7
imp 1204 7
imp 146 1205
imp 1206 7
imp 1207 7
all 1208
imp 1209 7
imp 1210 7
all 1211
imp 1212 7
imp 1213 7
all 1214
imp 1215 7
imp 1216 7
imp 53 1217
imp 1218 7
imp 1111 1219
imp 1104 1220
imp 1089 1221
all 1222
all 1223
all 1224
* 160 14
s 1226
= 3 1227
imp 1228 7
all 1229
imp 1230 7
* 2 1227
+ 1232 0
= 21 1233
imp 1234 7
all 1235
imp 1236 7
imp 1237 7
imp 1231 1238
imp 1239 7
* 160 31
s 1241
= 13 1242
imp 1243 7
all 1244
imp 1245 7
* 2 1242
+ 1247 11
= 41 1248
imp 1249 7
all 1250
imp 1251 7
imp 1252 7
imp 1246 1253
imp 1254 7
imp 1255 7
imp 1240 1256
imp 1257 7
imp 1258 7
imp 1225 1259
imp 1260 7
imp 1261 7
all 1262
imp 1263 7
spec 1082 4 950
= 3 221
imp 1266 7
all 1267
imp 1268 7
* 1 72
s 1270
= 13 1271
imp 1272 7
all 1273
imp 1274 7
* 2 1271
+ 1276 11
= 260 1277
imp 1278 7
all 1279
imp 1280 7
imp 1281 7
imp 1275 1282
imp 1283 7
= 33 16
imp 1285 7
all 1286
imp 1287 7
+ 22 31
= 21 1289
imp 1290 7
all 1291
imp 1292 7
imp 1293 7
imp 1288 1294
imp 1295 7
* 5 331
s 1297
= 13 1298
imp 1299 7
all 1300
imp 1301 7
* 2 1298
+ 1303 11
= 213 1304
imp 1305 7
all 1306
imp 1307 7
imp 1308 7
imp 1302 1309
imp 1310 7
imp 1311 503
imp 1312 7
imp 1313 7
all 1314
imp 1315 7
imp 1316 7
all 1317
imp 1318 7
imp 1319 531
imp 1320 7
imp 1321 7
imp 195 1322
imp 1323 7
imp 1324 7
all 1325
imp 1326 7
imp 1327 7
all 1328
imp 1329 7
imp 180 1330
all 1331
imp 1332 7
imp 176 1333
imp 1334 7
imp 1335 7
imp 159 1336
imp 1337 7
imp 1338 7
all 1339
imp 1340 7
imp 1341 7
all 1342
imp 1343 7
imp 568 545
imp 1345 7
imp 1346 7
imp 159 1347
imp 1348 7
imp 1349 7
all 1350
imp 1351 7
imp 1352 7
all 1353
imp 1354 7
imp 1355 622
imp 1356 7
imp 1357 7
imp 1344 1358
imp 1359 7
imp 1360 7
imp 146 1361
imp 1362 7
imp 1363 7
all 1364
imp 1365 7
imp 1366 7
all 1367
imp 1368 7
imp 1369 7
all 1370
imp 1371 7
imp 1372 7
imp 53 1373
imp 1374 7
imp 1296 1375
imp 1284 1376
imp 1269 1377
all 1378
all 1379
all 1380
* 1 41
s 1382
= 13 1383
imp 1384 7
all 1385
imp 1386 7
* 2 1383
+ 1388 11
= 14 1389
imp 1390 7
all 1391
imp 1392 7
imp 1393 7
imp 1387 1394
imp 1395 7
* 1 4
s 1397
= 33 1398
imp 1399 7
all 1400
imp 1401 7
* 2 1398
+ 1403 31
= 34 1404
imp 1405 7
all 1406
imp 1407 7
imp 1408 7
imp 1402 1409
imp 1410 7
imp 1411 7
imp 1396 1412
imp 1413 7
imp 1414 7
imp 1381 1415
imp 1416 7
spec 1262 84 950
+ 0 2
= 1419 84
imp 1420 7
all 1421
imp 1422 7
imp 1089 1377
all 1424
all 1425
all 1426
* 1 21
s 1428
= 33 1429
imp 1430 7
all 1431
imp 1432 7
* 2 1429
+ 1434 31
= 72 1435
imp 1436 7
all 1437
imp 1438 7
imp 1439 7
imp 1433 1440
imp 1441 7
* 5 203
s 1443
= 13 1444
imp 1445 7
all 1446
imp 1447 7
* 2 1444
+ 1449 11
= 331 1450
imp 1451 7
all 1452
imp 1453 7
imp 1454 7
imp 1448 1455
imp 1456 7
imp 1457 503
imp 1458 7
imp 1459 7
all 1460
imp 1461 7
imp 1462 7
all 1463
imp 1464 7
imp 1465 531
imp 1466 7
imp 1467 7
imp 195 1468
imp 1469 7
imp 1470 7
all 1471
imp 1472 7
imp 1473 7
all 1474
imp 1475 7
imp 180 1476
all 1477
imp 1478 7
imp 568 1479
imp 1480 7
imp 1481 7
imp 159 1482
imp 1483 7
imp 1484 7
all 1485
imp 1486 7
imp 1487 7
all 1488
imp 1489 7
imp 1490 622
imp 1491 7
imp 1492 7
imp 1159 1493
imp 1494 7
imp 1495 7
imp 146 1496
imp 1497 7
imp 1498 7
all 1499
imp 1500 7
imp 1501 7
all 1502
imp 1503 7
imp 1504 7
all 1505
imp 1506 7
imp 1507 7
imp 53 1508
imp 1509 7
imp 1442 1510
imp 1104 1511
imp 955 1512
all 1513
all 1514
all 1515
= 649 4
imp 1517 7
all 1518
imp 1519 7
imp 657 1512
all 1521
all 1522
all 1523
imp 1520 1524
imp 1516 1525
= 33 1271
imp 1527 7
all 1528
imp 1529 7
+ 1276 31
= 260 1531
imp 1532 7
all 1533
imp 1534 7
imp 1535 7
imp 1530 1536
imp 1537 7
imp 568 1333
imp 1539 7
imp 1540 7
imp 159 1541
imp 1542 7
imp 1543 7
all 1544
imp 1545 7
imp 1546 7
all 1547
imp 1548 7
imp 1549 622
imp 1550 7
imp 1551 7
imp 1019 1552
imp 1553 7
imp 1554 7
imp 146 1555
imp 1556 7
imp 1557 7
all 1558
imp 1559 7
imp 1560 7
all 1561
imp 1562 7
imp 1563 7
all 1564
imp 1565 7
imp 1566 7
imp 53 1567
imp 1568 7
imp 1538 1569
imp 970 1570
imp 10 1571
all 1572
all 1573
all 1574
imp 657 1571
all 1576
all 1577
all 1578
imp 653 1579
imp 1575 1580
all 1581
* 1 251
s 1583
= 13 1584
imp 1585 7
all 1586
imp 1587 7
* 2 1584
+ 1589 11
= 680 1590
imp 1591 7
all 1592
imp 1593 7
imp 1594 7
imp 1588 1595
imp 1596 7
= 329 43
imp 1598 7
all 1599
imp 1600 7
imp 1601 7
imp 40 1602
imp 1603 7
* 5 343
s 1605
= 13 1606
imp 1607 7
all 1608
imp 1609 7
* 2 1606
+ 1611 11
= 701 1612
imp 1613 7
all 1614
imp 1615 7
imp 1616 7
imp 1610 1617
imp 1618 7
imp 1619 503
imp 1620 7
imp 1621 7
all 1622
imp 1623 7
imp 1624 7
all 1625
imp 1626 7
imp 1627 531
imp 1628 7
imp 1629 7
imp 195 1630
imp 1631 7
imp 1632 7
all 1633
imp 1634 7
imp 1635 7
all 1636
imp 1637 7
imp 180 1638
all 1639
imp 1640 7
imp 176 1641
imp 1642 7
imp 1643 7
imp 159 1644
imp 1645 7
imp 1646 7
all 1647
imp 1648 7
imp 1649 7
all 1650
imp 1651 7
= 971 577
imp 1653 7
all 1654
imp 1655 7
imp 1656 7
imp 575 1657
imp 1658 7
imp 1659 503
imp 1660 7
imp 1661 7
all 1662
imp 1663 7
imp 1664 7
all 1665
imp 1666 7
imp 1667 531
imp 1668 7
imp 1669 7
imp 195 1670
imp 1671 7
imp 1672 7
all 1673
imp 1674 7
imp 1675 7
all 1676
imp 1677 7
imp 180 1678
all 1679
imp 1680 7
imp 568 1681
imp 1682 7
imp 1683 7
imp 159 1684
imp 1685 7
imp 1686 7
all 1687
imp 1688 7
imp 1689 7
all 1690
imp 1691 7
imp 1692 622
imp 1693 7
imp 1694 7
imp 1652 1695
imp 1696 7
imp 1697 7
imp 146 1698
imp 1699 7
imp 1700 7
all 1701
imp 1702 7
imp 1703 7
all 1704
imp 1705 7
imp 1706 7
all 1707
imp 1708 7
imp 1709 7
imp 53 1710
imp 1711 7
imp 1604 1712
imp 1597 1713
imp 10 1714
all 1715
all 1716
all 1717
imp 657 1714
all 1719
all 1720
all 1721
imp 653 1722
imp 1718 1723
all 1724
all 1725
* 1 680
s 1727
= 13 1728
imp 1729 7
all 1730
imp 1731 7
* 2 1728
+ 1733 11
= 380 1734
imp 1735 7
all 1736
imp 1737 7
imp 1738 7
imp 1732 1739
imp 1740 7
* 5 701
s 1742
= 13 1743
imp 1744 7
all 1745
imp 1746 7
* 2 1743
+ 1748 11
= 334 1749
imp 1750 7
all 1751
imp 1752 7
imp 1753 7
imp 1747 1754
imp 1755 7
imp 1756 503
imp 1757 7
imp 1758 7
all 1759
imp 1760 7
imp 1761 7
all 1762
imp 1763 7
imp 1764 531
imp 1765 7
imp 1766 7
imp 195 1767
imp 1768 7
imp 1769 7
all 1770
imp 1771 7
imp 1772 7
all 1773
imp 1774 7
imp 180 1775
all 1776
imp 1777 7
imp 176 1778
imp 1779 7
imp 1780 7
imp 159 1781
imp 1782 7
imp 1783 7
all 1784
imp 1785 7
imp 1786 7
all 1787
imp 1788 7
imp 1789 625
imp 1790 7
imp 1791 7
imp 146 1792
imp 1793 7
imp 1794 7
all 1795
imp 1796 7
imp 1797 7
all 1798
imp 1799 7
imp 1800 7
all 1801
imp 1802 7
imp 1803 7
imp 53 1804
imp 1805 7
imp 50 1806
imp 1741 1807
imp 10 1808
all 1809
all 1810
all 1811
imp 657 1808
all 1813
all 1814
all 1815
imp 653 1816
imp 1812 1817
all 1818
all 1819
all 1820
= 569 23
imp 1822 7
all 1823
imp 1824 7
imp 1825 7
imp 20 1826
imp 1827 7
v n26
= 1829 205
imp 1830 7
all 1831
imp 1832 7
imp 1833 7
imp 202 1834
imp 1835 7
imp 1836 503
imp 1837 7
imp 1838 7
all 1839
imp 1840 7
imp 1841 7
all 1842
imp 1843 7
imp 1844 531
imp 1845 7
imp 1846 7
imp 195 1847
imp 1848 7
imp 1849 7
all 1850
imp 1851 7
imp 1852 7
all 1853
imp 1854 7
imp 180 1855
all 1856
imp 1857 7
imp 176 1858
imp 1859 7
imp 1860 7
imp 159 1861
imp 1862 7
imp 1863 7
all 1864
imp 1865 7
imp 1866 7
all 1867
imp 1868 7
imp 1869 625
imp 1870 7
imp 1871 7
imp 146 1872
imp 1873 7
imp 1874 7
all 1875
imp 1876 7
imp 1877 7
all 1878
imp 1879 7
imp 1880 7
all 1881
imp 1882 7
imp 1883 7
imp 53 1884
imp 1885 7
imp 50 1886
imp 1828 1887
imp 10 1888
all 1889
all 1890
all 1891
imp 657 1888
all 1893
all 1894
all 1895
imp 653 1896
imp 1892 1897
all 1898
all 1899
all 1900
all 1901
mp 669 950 950
spec 668 41 1903
spec 1902 34 1904
spec 1821 4 1905
spec 1726 84 1906
spec 1582 0 1907
spec 1526 11 1908
mp 1427 1909 950
mp 1423 1910 950
mp 1381 950 1911
mp 1396 950 950
mp 1411 1913 950
intro 1914
mp 1414 1912 1915
intro 1916
mp 1417 1418 1917
intro 1918
mp 1264 1265 1919
intro 1920
mp 1084 1085 1921
intro 1922
mp 857 951 1923
intro 1924
intro 1925
intro 1926
intro 1927
intro 1928
gen 1929
gen 1930
gen 1931
gen 1932
gen 1933
gen 1934
gen 1935
gen 1936
intro 1937
intro 1938
intro 950
mp 670 1939 1940"
run_cmd PeanisMeta.Checked.install ``target ``certificate `BernCellLinked.verified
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
end BernCellLinked
