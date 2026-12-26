import CompositeCyclicIsoReplay

namespace CompositeCyclicIsoCompositeLinked_terminal
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : CompositeCyclicPA.Peanis.Form :=
  composite_cyclic_pa_table% "z
s 0
s 1
s 2
v n0
+ 3 4
v n2
= 5 6
bot
imp 7 8
all 9
imp 10 8
v n1
= 5 12
imp 13 8
all 14
imp 15 8
* 12 4
v n3
= 17 18
imp 19 8
all 20
imp 21 8
= 17 6
imp 23 8
all 24
imp 25 8
= 4 1
imp 26 27
imp 22 28
all 29
s 6
+ 31 4
v n4
* 33 18
= 32 34
imp 35 8
all 36
imp 37 8
s 12
+ 39 4
= 40 34
imp 41 8
all 42
imp 43 8
* 18 6
v n5
* 46 33
* 47 12
+ 45 48
* 47 4
+ 1 50
= 49 51
imp 52 8
all 53
imp 54 8
imp 55 8
all 56
imp 57 8
imp 58 8
imp 44 59
imp 60 8
imp 61 8
imp 38 62
imp 63 8
= 40 47
imp 65 8
all 66
imp 67 8
* 6 6
v n6
* 70 46
* 71 12
+ 69 72
* 71 4
+ 1 74
= 73 75
imp 76 8
all 77
imp 78 8
imp 79 8
all 80
imp 81 8
imp 82 8
imp 68 83
imp 84 8
imp 85 8
imp 68 86
imp 87 8
+ 2 4
* 1 12
s 90
= 89 91
imp 92 8
all 93
imp 94 8
* 4 91
+ 96 1
= 6 97
imp 98 8
all 99
imp 100 8
imp 101 8
imp 95 102
imp 103 8
= 32 70
imp 105 8
all 106
imp 107 8
* 31 18
s 109
= 40 110
imp 111 8
all 112
imp 113 8
* 4 110
+ 115 12
= 33 116
imp 117 8
all 118
imp 119 8
imp 120 8
imp 114 121
imp 122 8
v n9
* 12 124
s 125
+ 126 4
s 31
* 128 18
s 129
= 127 130
imp 131 8
all 132
imp 133 8
* 4 130
+ 135 125
= 33 136
imp 137 8
all 138
imp 139 8
imp 140 8
imp 134 141
imp 142 8
imp 123 143
imp 108 144
all 145
all 146
s 18
+ 148 4
s 33
* 150 12
s 151
= 149 152
imp 153 8
all 154
imp 155 8
* 4 152
+ 157 18
= 6 158
imp 159 8
all 160
imp 161 8
imp 162 8
imp 156 163
imp 164 8
imp 165 8
imp 147 166
imp 167 8
imp 168 8
imp 104 169
imp 170 8
imp 171 8
all 172
imp 173 8
imp 174 8
all 175
imp 176 8
v n8
v n7
* 178 179
* 180 12
+ 6 181
* 180 4
+ 33 183
= 182 184
imp 185 8
all 186
imp 187 8
imp 188 8
all 189
imp 190 8
imp 191 8
imp 177 192
* 12 178
s 194
+ 195 4
= 196 130
imp 197 8
all 198
imp 199 8
+ 135 194
= 33 201
imp 202 8
all 203
imp 204 8
imp 205 8
imp 200 206
imp 207 8
imp 123 208
imp 108 209
all 210
all 211
imp 212 166
imp 213 8
imp 214 8
imp 104 215
imp 216 8
imp 217 8
all 218
imp 219 8
imp 220 8
all 221
imp 222 8
imp 223 192
imp 224 8
imp 193 225
imp 226 8
all 227
all 228
imp 229 8
imp 88 230
imp 231 8
imp 232 8
all 233
imp 234 8
imp 64 235
all 236
all 237
imp 30 238
imp 16 239
imp 11 240
all 241
all 242
* 2 4
+ 244 1
= 6 245
imp 246 8
all 247
imp 248 8
= 12 1
imp 250 8
= 12 245
imp 252 8
all 253
imp 254 8
imp 27 8
imp 256 239
imp 255 257
imp 251 258
imp 249 259
all 260
all 261
imp 243 262"
noncomputable def certificate : CompositeCyclicPA.Peanis.Proof :=
  composite_cyclic_pa_table% "z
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
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
= 8 5
bot
imp 67 68
all 69
imp 70 68
all 71
= 2 5
imp 73 68
all 74
imp 75 68
all 76
v n4
+ 78 1
v n3
= 79 80
imp 81 68
all 82
imp 83 68
= 25 5
imp 85 68
all 86
imp 87 68
* 78 17
+ 89 1
* 80 5
= 90 91
imp 92 68
all 93
imp 94 68
imp 88 95
imp 84 96
all 97
all 98
all 99
all 100
s 17
+ 102 1
= 103 6
imp 104 68
all 105
imp 106 68
imp 88 107
all 108
all 109
= 1 0
imp 111 68
s 1
= 5 113
imp 114 68
all 115
imp 116 68
imp 112 117
all 118
= 5 1
imp 120 68
= 103 5
imp 122 68
all 123
imp 124 68
imp 121 125
imp 88 126
all 127
all 128
s 39
s 130
+ 131 1
= 132 17
imp 133 68
all 134
imp 135 68
= 132 5
imp 137 68
all 138
imp 139 68
= 44 80
imp 141 68
all 142
imp 143 68
= 44 17
imp 145 68
all 146
imp 147 68
= 1 39
imp 148 149
imp 144 150
all 151
* 78 80
= 103 153
imp 154 68
all 155
imp 156 68
= 7 153
imp 158 68
all 159
imp 160 68
* 80 17
v n5
* 163 78
* 164 5
+ 162 165
* 164 1
+ 39 167
= 166 168
imp 169 68
all 170
imp 171 68
imp 172 68
all 173
imp 174 68
imp 175 68
imp 161 176
imp 177 68
imp 178 68
imp 157 179
imp 180 68
= 7 164
imp 182 68
all 183
imp 184 68
* 17 17
v n6
* 187 163
* 188 5
+ 186 189
* 188 1
+ 39 191
= 190 192
imp 193 68
all 194
imp 195 68
imp 196 68
all 197
imp 198 68
imp 199 68
imp 185 200
imp 201 68
imp 202 68
imp 185 203
imp 204 68
+ 130 1
* 39 5
s 207
= 206 208
imp 209 68
all 210
imp 211 68
* 1 208
+ 213 39
= 17 214
imp 215 68
all 216
imp 217 68
imp 218 68
imp 212 219
imp 220 68
= 103 187
imp 222 68
all 223
imp 224 68
* 102 80
s 226
= 7 227
imp 228 68
all 229
imp 230 68
* 1 227
+ 232 5
= 78 233
imp 234 68
all 235
imp 236 68
imp 237 68
imp 231 238
imp 239 68
v n9
* 5 241
s 242
+ 243 1
s 102
* 245 80
s 246
= 244 247
imp 248 68
all 249
imp 250 68
* 1 247
+ 252 242
= 78 253
imp 254 68
all 255
imp 256 68
imp 257 68
imp 251 258
imp 259 68
imp 240 260
imp 225 261
all 262
all 263
s 80
+ 265 1
s 78
* 267 5
s 268
= 266 269
imp 270 68
all 271
imp 272 68
* 1 269
+ 274 80
= 17 275
imp 276 68
all 277
imp 278 68
imp 279 68
imp 273 280
imp 281 68
imp 282 68
imp 264 283
imp 284 68
imp 285 68
imp 221 286
imp 287 68
imp 288 68
all 289
imp 290 68
imp 291 68
all 292
imp 293 68
v n8
v n7
* 295 296
* 297 5
+ 17 298
* 297 1
+ 78 300
= 299 301
imp 302 68
all 303
imp 304 68
imp 305 68
all 306
imp 307 68
imp 308 68
imp 294 309
* 5 295
s 311
+ 312 1
= 313 247
imp 314 68
all 315
imp 316 68
+ 252 311
= 78 318
imp 319 68
all 320
imp 321 68
imp 322 68
imp 317 323
imp 324 68
imp 240 325
imp 225 326
all 327
all 328
imp 329 283
imp 330 68
imp 331 68
imp 221 332
imp 333 68
imp 334 68
all 335
imp 336 68
imp 337 68
all 338
imp 339 68
imp 340 309
imp 341 68
imp 310 342
imp 343 68
all 344
all 345
imp 346 68
imp 205 347
imp 348 68
imp 349 68
all 350
imp 351 68
imp 181 352
all 353
all 354
imp 152 355
imp 140 356
imp 136 357
all 358
all 359
imp 360 358
all 361
all 362
* 130 1
+ 364 39
= 5 365
imp 366 68
all 367
imp 368 68
imp 149 68
imp 370 140
imp 369 371
all 372
= 17 365
imp 374 68
all 375
imp 376 68
= 5 39
imp 378 68
imp 370 356
imp 369 380
imp 379 381
imp 377 382
imp 360 383
all 384
all 385
= 80 365
imp 387 68
all 388
imp 389 68
= 17 39
imp 391 68
= 44 78
imp 393 68
all 394
imp 395 68
imp 396 150
all 397
* 163 80
= 103 399
imp 400 68
all 401
imp 402 68
= 7 399
imp 404 68
all 405
imp 406 68
* 187 78
* 408 5
+ 162 409
* 408 1
+ 39 411
= 410 412
imp 413 68
all 414
imp 415 68
imp 416 68
all 417
imp 418 68
imp 419 68
imp 407 420
imp 421 68
imp 422 68
imp 403 423
imp 424 68
= 7 408
imp 426 68
all 427
imp 428 68
* 296 163
* 430 5
+ 186 431
* 430 1
+ 39 433
= 432 434
imp 435 68
all 436
imp 437 68
imp 438 68
all 439
imp 440 68
imp 441 68
imp 429 442
imp 443 68
imp 444 68
imp 429 445
imp 446 68
* 241 296
* 448 5
+ 17 449
* 448 1
+ 78 451
= 450 452
imp 453 68
all 454
imp 455 68
imp 456 68
all 457
imp 458 68
imp 459 68
imp 294 460
imp 340 460
imp 462 68
imp 461 463
imp 464 68
all 465
all 466
imp 467 68
imp 447 468
imp 469 68
imp 470 68
all 471
imp 472 68
imp 425 473
all 474
all 475
imp 398 476
imp 370 477
imp 369 478
imp 392 479
imp 390 480
imp 360 481
hyp
spec 385 5 483
spec 482 1 484
mp 360 485 483
gen 486
gen 487
intro 488
intro 489
= 132 80
imp 491 68
all 492
imp 493 68
imp 140 477
imp 494 495
imp 360 496
spec 362 5 483
spec 497 1 498
mp 360 499 483
spec 372 5 483
mp 377 501 483
mp 379 502 483
mp 136 500 503
spec 372 1 483
mp 369 505 483
mp 370 506 483
mp 140 504 507
mp 152 508 483
intro 509
intro 510
intro 511
intro 512
intro 513
intro 514
gen 515
gen 516
mp 386 490 517
intro 518
s 364
* 130 5
s 521
= 522 1
= 1 17
refl 5
law 525
subst 524 5 365 483 526
+ 1 1
+ 39 528
+ 521 39
= 1 530
= 530 1
+ 528 39
+ 5 5
+ 534 39
= 535 1
+ 39 1
+ 1 537
+ 5 537
+ 39 8
= 539 540
spec 34 1 483
spec 33 39 542
spec 541 1 543
+ 1 39
+ 1 545
+ 5 39
+ 5 547
= 548 8
spec 15 1 483
spec 14 39 550
refl 546
law 552
subst 549 545 537 551 553
+ 534 1
+ 5 8
= 555 556
spec 23 1 483
spec 22 1 558
spec 557 39 559
subst 536 546 538 554 560
subst 536 538 529 544 561
= 530 545
= 521 1
+ 39 39
* 565 1
* 565 5
= 567 1
+ 40 40
+ 207 207
= 570 1
+ 1 40
+ 5 207
= 573 8
spec 41 1 483
refl 572
law 576
subst 574 40 1 575 577
+ 1 207
= 570 579
refl 569
law 581
subst 580 40 1 575 582
subst 571 572 528 578 583
= 566 569
+ 39 5
* 586 1
+ 40 44
= 587 588
all 589
spec 65 39 483
spec 590 39 591
spec 585 1 592
subst 568 569 528 584 593
= 521 49
= 1 565
= 565 1
+ 39 0
s 598
= 599 113
add0 39
law 601
refl 599
law 603
subst 600 598 39 602 604
addS 39 0
law 606
subst 597 599 130 605 607
refl 565
law 609
subst 596 565 130 608 610
refl 364
law 612
subst 595 130 565 611 613
subst 564 566 528 594 614
refl 365
law 616
subst 563 364 528 615 617
subst 532 533 529 562 618
subst 531 365 529 619 617
s 528
= 1 535
+ 528 0
s 623
+ 534 0
s 625
= 626 113
add0 528
law 628
refl 624
law 630
subst 627 623 528 629 631
addS 528 0
law 633
subst 536 624 621 632 634
refl 533
law 636
subst 622 533 621 635 637
= 522 113
refl 520
law 640
subst 639 364 528 615 641
subst 523 621 533 638 642
subst 523 533 529 562 643
subst 523 529 365 620 644
subst 523 365 5 527 645
= 206 521
imp 647 68
all 648
imp 649 68
= 206 5
imp 651 68
all 652
imp 653 68
= 132 6
imp 655 68
all 656
imp 657 68
imp 654 658
spec 109 130 483
spec 659 364 660
* 130 17
= 8 662
imp 663 68
all 664
imp 665 68
* 130 39
= 667 1
= 1 130
refl 130
law 670
subst 669 130 565 611 671
* 565 39
= 673 1
* 39 39
+ 675 675
= 676 1
+ 39 675
= 678 537
spec 41 39 483
refl 678
law 681
subst 679 675 39 680 682
+ 1 675
= 676 684
refl 676
law 686
subst 685 675 39 680 687
subst 677 678 565 683 688
spec 585 39 592
subst 674 676 565 689 690
* 1 39
= 667 692
refl 667
law 694
subst 693 130 565 611 695
subst 668 673 565 691 696
subst 668 565 130 672 697
= 537 5
imp 699 68
all 700
imp 701 68
= 206 130
imp 703 68
all 704
imp 705 68
+ 667 1
= 707 521
imp 708 68
all 709
imp 710 68
imp 702 711
imp 706 712
+ 662 1
= 714 521
imp 715 68
all 716
imp 717 68
imp 88 718
imp 706 719
all 720
= 206 80
imp 722 68
all 723
imp 724 68
= 714 91
imp 726 68
all 727
imp 728 68
imp 88 729
imp 725 730
all 731
all 732
spec 100 130 483
spec 733 130 734
spec 721 39 735
spec 713 1 736
spec 71 130 483
mp 706 737 738
= 0 1
imp 740 68
imp 741 702
imp 76 742
spec 128 0 483
spec 743 1 744
spec 76 1 483
mp 76 745 746
refl 0
law 748
subst 111 0 1 483 749
mp 111 483 750
intro 751
mp 741 747 752
mp 702 739 753
subst 666 667 130 698 754
mp 650 661 755
subst 140 520 5 646 756
intro 757
= 17 1
* 130 0
+ 760 39
= 761 1
+ 0 39
spec 3 39 483
= 761 545
= 760 1
* 565 0
mul0 565
law 768
* 1 0
= 760 770
refl 760
law 772
subst 771 130 565 611 773
subst 766 767 0 769 774
refl 761
law 776
subst 765 760 0 775 777
subst 762 763 39 764 778
= 530 365
subst 780 1 0 483 617
subst 532 761 39 779 781
subst 759 365 39 782 483
mp 378 483 783
intro 784
mp 112 758 785
mp 136 483 786
intro 787
gen 788
mp 368 483 789
intro 790
dne 791
intro 792
intro 793
gen 794
mp 373 519 795
intro 796
spec 359 5 483
spec 496 1 798
intro 799
gen 800
gen 801
mp 363 797 802
intro 803
= 266 17
imp 805 68
all 806
imp 807 68
spec 118 1 483
mp 112 809 483
+ 267 1
= 811 80
imp 812 68
all 813
imp 814 68
spec 813 1 483
+ 267 5
= 817 1
+ 80 5
= 1 80
+ 78 17
= 1 821
refl 819
law 823
subst 822 819 17 483 824
refl 17
law 826
subst 820 17 819 825 827
= 817 79
subst 524 5 113 483 526
+ 1 80
+ 39 831
+ 80 113
+ 78 6
= 1 834
= 834 1
+ 80 537
+ 78 586
= 838 1
+ 80 1
+ 39 840
+ 78 5
+ 39 842
= 843 537
+ 1 78
= 79 845
spec 15 80 483
spec 846 1 847
refl 841
law 849
subst 844 840 831 848 850
+ 78 537
+ 39 79
= 852 853
+ 163 8
+ 163 1
+ 5 856
= 855 857
all 858
spec 34 80 483
spec 859 39 860
spec 854 1 861
subst 839 841 832 851 862
= 834 79
= 6 1
= 1 547
= 547 1
+ 1 0
s 868
+ 5 0
s 870
= 871 113
add0 1
law 873
refl 869
law 875
subst 872 868 1 874 876
addS 1 0
law 878
subst 867 869 113 877 879
refl 545
law 881
subst 866 545 113 880 882
subst 865 545 537 551 883
refl 833
law 885
subst 864 113 537 884 886
subst 836 837 832 863 887
subst 835 833 832 888 886
+ 39 80
+ 890 1
+ 39 78
+ 892 5
= 893 1
+ 892 1
= 895 853
+ 586 1
= 897 540
all 898
spec 23 39 483
spec 899 80 900
spec 896 1 901
subst 894 841 832 851 902
= 817 13
= 267 1
+ 80 39
spec 846 39 847
+ 78 39
= 1 908
= 908 1
+ 80 0
s 911
+ 78 0
s 913
= 914 113
add0 80
law 916
refl 912
law 918
subst 915 911 80 917 919
addS 80 0
law 921
subst 910 912 265 920 922
refl 906
law 924
subst 909 906 265 923 925
subst 905 906 890 907 926
refl 266
law 928
subst 904 265 890 927 929
subst 818 891 832 903 930
subst 818 832 833 889 931
subst 829 113 5 830 932
subst 818 819 17 828 933
mp 805 816 934
intro 935
mp 815 483 936
intro 937
gen 938
mp 116 810 939
intro 940
dne 941
mp 808 483 942
intro 943
= 17 5
= 80 1
= 80 840
= 1 5
refl 1
law 949
subst 948 1 0 483 950
= 1 911
+ 17 0
add0 17
law 954
refl 953
law 956
subst 952 953 17 955 957
subst 947 0 1 951 958
subst 946 25 5 483 959
mp 945 483 960
intro 961
dne 962
mp 808 483 963
intro 964
mp 112 944 965
intro 966
dne 967
mp 808 483 968
intro 969
gen 970
mp 87 483 971
intro 972
dne 973
intro 974
intro 975
gen 976
gen 977
mp 129 804 978
intro 979
= 113 0
imp 981 68
= 6 113
imp 983 68
all 984
imp 985 68
imp 982 986
imp 118 987
all 988
= 0 0
imp 990 68
= 0 113
imp 992 68
all 993
imp 994 68
imp 991 995
ind 118
mp 990 483 749
intro 998
dne 999
intro 1000
mp 996 997 1001
= 113 113
spec 984 1 483
refl 113
law 1005
mp 1003 1004 1006
intro 1007
intro 1008
intro 1009
gen 1010
mp 989 1002 1011
mp 119 980 1012
intro 1013
= 266 102
imp 1015 68
all 1016
imp 1017 68
spec 1016 1 483
+ 265 5
= 1020 113
= 1 819
refl 25
law 1023
subst 1022 25 5 483 1024
subst 524 5 25 1025 526
= 1020 1
+ 1 17
+ 39 1028
s 25
s 819
= 1 1031
= 1031 1
+ 1028 39
+ 5 80
+ 1035 39
= 1036 1
+ 39 17
+ 1 1038
spec 541 17 543
+ 17 39
+ 1 1041
+ 5 906
= 1043 8
= 840 831
spec 15 17 483
spec 1045 39 1046
refl 1042
law 1048
subst 1044 1041 1038 1047 1049
+ 1035 1
+ 5 840
= 1051 1052
spec 22 17 558
spec 1053 39 1054
subst 1037 1042 1039 1050 1055
subst 1037 1039 1029 1040 1056
s 1028
= 1 1036
+ 1028 0
s 1060
+ 1035 0
s 1062
= 1063 113
add0 1028
law 1065
refl 1061
law 1067
subst 1064 1060 1028 1066 1068
addS 1028 0
law 1070
subst 1037 1061 1058 1069 1071
refl 1034
law 1073
subst 1059 1034 1058 1072 1074
= 1031 113
spec 1045 1 1046
refl 1030
law 1078
subst 1076 25 1028 1077 1079
subst 1033 1058 1034 1075 1080
subst 1033 1034 1029 1057 1081
subst 1032 1030 1029 1082 1079
+ 1038 1
+ 890 5
= 1085 1
+ 39 25
+ 39 819
= 1088 537
refl 1087
law 1090
subst 1089 25 1028 1077 1091
= 891 841
spec 899 17 900
spec 1093 1 1094
subst 1086 1087 1029 1092 1095
= 1020 13
= 265 1
= 1 906
= 906 1
s 953
= 912 113
refl 1101
law 1103
subst 1102 953 17 955 1104
addS 17 0
law 1106
subst 1100 1101 102 1105 1107
refl 1041
law 1109
subst 1099 1041 102 1108 1110
subst 1098 1041 1038 1047 1111
refl 103
law 1113
subst 1097 102 1038 1112 1114
subst 1027 1084 1029 1096 1115
subst 1027 1029 1030 1083 1116
subst 1021 25 5 1026 1117
mp 104 1019 1118
intro 1119
mp 1018 483 1120
intro 1121
gen 1122
mp 87 483 1123
intro 1124
dne 1125
intro 1126
gen 1127
gen 1128
mp 110 1014 1129
intro 1130
+ 399 1
= 1132 89
imp 1133 68
all 1134
imp 1135 68
= 840 17
imp 1137 68
all 1138
+ 408 1
= 1140 399
imp 1141 68
all 1142
imp 1143 68
* 5 80
* 78 1
+ 1145 1146
+ 399 1147
= 1148 89
spec 1142 1147 483
* 17 78
+ 1151 49
+ 408 1152
* 1 80
= 1153 1154
+ 163 5
= 1 163
+ 187 17
= 1 1158
refl 1156
law 1160
subst 1159 1156 78 483 1161
refl 78
law 1163
subst 1157 78 1156 1162 1164
* 1158 5
+ 1151 1166
+ 408 1167
* 1158 1
= 1168 1169
= 1 842
refl 840
law 1172
subst 1171 840 17 483 1173
subst 820 17 840 1174 827
= 1168 1
* 1 163
* 80 163
+ 1145 1178
+ 1177 1179
+ 49 1180
* 1156 840
* 1158 842
= 1 1183
= 1183 1
+ 5 163
* 1186 831
+ 17 187
+ 5 78
* 1188 1189
= 1190 1
+ 49 1145
+ 1177 1178
+ 1192 1193
* 5 17
+ 1195 1151
* 5 187
* 78 187
+ 1197 1198
+ 1196 1199
= 1200 1
+ 1145 1193
+ 49 1202
+ 1151 1199
+ 1195 1204
+ 1195 1
= 1205 1206
+ 1197 1
+ 1151 1208
+ 1151 1
+ 1197 1210
= 1209 1211
+ 1178 8
+ 1178 1
+ 5 1214
= 1213 1215
all 1216
spec 34 1145 483
spec 1217 1177 1218
spec 1212 1178 1219
refl 1203
law 1221
subst 1207 1202 1180 1220 1222
+ 1196 1
+ 1195 1210
= 1224 1225
* 17 80
+ 1227 5
+ 1228 1
+ 1227 8
= 1229 1230
all 1231
spec 23 49 483
spec 1232 1145 1233
spec 1226 1193 1234
subst 1201 1203 1181 1223 1235
* 5 831
* 163 831
+ 1237 1238
* 17 1189
* 187 1189
+ 1240 1241
= 1242 1
+ 1192 1238
+ 1196 1241
= 1245 1224
= 1241 1
* 163 1
+ 1248 399
* 187 5
+ 1250 408
= 1251 1
+ 1177 399
+ 1197 408
= 1254 1208
* 187 1
* 1 187
= 1256 1257
spec 51 163 483
spec 1258 80 1259
refl 1253
law 1261
subst 1255 399 1178 1260 1262
+ 1 408
= 1251 1264
spec 1258 1 1259
refl 1249
law 1267
subst 1265 1248 1177 1266 1268
subst 1252 1253 1193 1263 1269
* 187 8
+ 1250 1256
= 1271 1272
* 296 8
* 296 5
* 296 1
+ 1275 1276
= 1274 1277
all 1278
spec 59 163 483
spec 1279 1 1280
spec 1273 80 1281
subst 1247 1249 1193 1270 1282
refl 1244
law 1284
subst 1246 1238 1193 1283 1285
+ 1 1241
= 1242 1287
= 1240 1
+ 44 1145
+ 54 1151
+ 1 1151
= 1291 1292
* 1 17
= 55 1294
spec 51 5 483
spec 1295 1 1296
refl 1290
law 1298
subst 1293 44 49 1297 1299
* 80 8
* 80 1
+ 91 1302
= 1301 1303
all 1304
spec 59 5 483
spec 1305 1 1306
spec 57 80 1307
subst 1289 1290 1192 1300 1308
refl 1239
law 1310
subst 1288 1237 1192 1309 1311
subst 1243 1244 1194 1286 1312
* 1188 1
+ 55 1256
= 1314 1315
* 819 1
+ 1302 44
= 1317 1318
all 1319
spec 65 5 483
spec 1320 163 1321
spec 1316 831 1322
subst 1191 1239 1194 1313 1323
subst 1191 1194 1181 1236 1324
* 1186 840
* 1188 842
= 1327 1314
refl 1326
law 1329
subst 1328 840 831 848 1330
* 1 842
= 1183 1332
+ 187 1
+ 1 187
= 1334 1335
spec 15 163 483
spec 1336 5 1337
refl 1182
law 1339
subst 1333 1156 1186 1338 1340
subst 1185 1326 1187 1331 1341
subst 1185 1187 1181 1325 1342
subst 1184 1182 1181 1343 1340
+ 1177 1145
+ 49 1345
+ 1178 1346
+ 1197 1151
+ 1195 1348
+ 1198 1349
= 1350 1
+ 1178 1345
+ 49 1352
+ 1198 1348
+ 1195 1354
= 1355 1206
= 1354 1
+ 1178 1145
+ 1177 1358
+ 1198 1151
+ 1197 1360
= 1361 1208
+ 1198 1
+ 1 1198
= 1363 1364
spec 15 1178 483
spec 1365 1145 1366
refl 1359
law 1368
subst 1362 1358 1179 1367 1369
+ 1198 1208
+ 1197 1363
= 1371 1372
* 163 296
+ 1374 8
+ 1374 1
+ 5 1376
= 1375 1377
all 1378
spec 34 1178 483
spec 1379 1177 1380
spec 1373 1145 1381
subst 1357 1359 1180 1370 1382
refl 1353
law 1384
subst 1356 1352 1180 1383 1385
+ 1198 1206
+ 1195 1363
= 1387 1388
spec 1379 49 1380
spec 1389 1345 1390
subst 1351 1353 1181 1386 1391
* 1156 1
+ 1145 1393
+ 1178 1394
+ 1198 1167
= 1396 1363
= 1167 1
+ 49 1177
+ 1145 1399
+ 1195 1197
+ 1151 1401
= 1402 1
+ 1145 1177
+ 49 1404
+ 1151 1197
+ 1195 1406
= 1407 1206
= 1210 1292
spec 15 1145 483
spec 1409 1177 1410
refl 1405
law 1412
subst 1408 1404 1345 1411 1413
+ 1151 1206
= 1415 1225
spec 1217 49 1218
spec 1416 1177 1417
subst 1403 1405 1346 1414 1418
= 1167 1210
= 1166 1
* 1186 1
* 1188 5
= 1423 1
+ 44 1248
+ 54 1250
= 1426 1
+ 49 1248
+ 1195 1250
= 1429 1206
refl 1428
law 1431
subst 1430 1248 1177 1266 1432
+ 1 1250
= 1426 1434
refl 1425
law 1436
subst 1435 44 49 1297 1437
subst 1427 1428 1399 1433 1438
spec 1316 1 1322
subst 1424 1425 1399 1439 1440
= 1166 49
refl 1393
law 1443
subst 1442 1156 1186 1338 1444
subst 1421 1422 1399 1441 1445
refl 1394
law 1447
subst 1420 1393 1399 1446 1448
subst 1398 1400 1346 1419 1449
refl 1395
law 1451
subst 1397 1394 1346 1450 1452
+ 1 1167
= 1168 1454
+ 399 1394
refl 1456
law 1457
subst 1455 399 1178 1260 1458
subst 1176 1395 1347 1453 1459
subst 1176 1347 1181 1392 1460
subst 1176 1181 1182 1344 1461
subst 1170 840 17 1175 1462
subst 1155 1156 78 1165 1463
mp 1149 1150 1464
intro 1465
mp 1144 483 1466
intro 1467
gen 1468
mp 1139 483 1469
intro 1470
dne 1471
mp 1136 483 1472
intro 1473
gen 1474
mp 83 483 1475
intro 1476
dne 1477
intro 1478
intro 1479
gen 1480
gen 1481
gen 1482
gen 1483
mp 101 1131 1484
intro 1485
spec 74 1 483
spec 3 1 483
mp 3 1487 1488
intro 1489
gen 1490
mp 77 1486 1491
intro 1492
= 868 1
spec 69 0 483
mp 1494 1495 874
intro 1496
gen 1497
mp 72 1493 1498
intro 1499
+ 80 17
* 1501 5
= 1502 1
* 1 18
* 5 1501
= 1505 1
+ 1294 49
+ 1145 1195
= 1508 1
+ 55 49
+ 91 1195
+ 91 1
= 1511 1512
spec 51 1 483
spec 50 5 1514
refl 1510
law 1516
subst 1513 49 44 1515 1517
+ 1 1195
= 1508 1519
spec 50 17 1514
refl 1507
law 1522
subst 1520 1294 55 1521 1523
subst 1509 1510 62 1518 1524
* 5 840
+ 1145 44
= 1526 1527
spec 59 1 483
spec 58 17 1529
spec 1528 5 1530
subst 1506 1507 62 1525 1531
* 1501 1
* 1 1501
= 1533 1534
spec 51 18 483
spec 1535 1 1536
subst 1503 1504 62 1532 1537
gen 1538
gen 1539
gen 1540
mp 66 1500 1541
intro 1542
+ 5 113
* 17 1544
* 17 113
+ 54 1546
= 1545 1547
imp 57 1548
all 1549
* 5 868
* 5 0
+ 44 1552
= 1551 1553
ind 57
* 17 870
= 1556 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 1560 1561
* 17 0
= 1 1563
mul0 5
law 1565
refl 1552
law 1567
subst 1564 1552 0 1566 1568
refl 1559
law 1570
subst 1562 0 1552 1569 1571
= 1 1560
add0 44
law 1574
subst 1573 1559 44 1575 1571
subst 1558 1559 1553 1572 1576
= 1556 55
refl 1551
law 1579
subst 1578 868 1 874 1580
subst 1557 44 1553 1577 1581
mp 1554 1555 1582
+ 17 6
* 80 1584
= 1585 1
* 17 9
s 18
* 80 1588
= 1589 1
+ 53 17
* 80 18
+ 1592 80
= 1593 1
+ 56 17
+ 162 91
+ 1596 80
= 1597 1
+ 55 17
+ 54 1599
+ 91 80
+ 162 1601
+ 162 1
= 1602 1603
* 80 6
= 1 1605
mulS 17 1
law 1607
refl 1546
law 1609
subst 1606 1546 1599 1608 1610
refl 1600
law 1612
subst 1604 1599 1546 1611 1613
+ 1596 1
+ 162 1512
= 1615 1616
+ 153 5
+ 1618 1
+ 153 8
= 1619 1620
all 1621
spec 23 54 483
spec 1622 55 1623
spec 1617 17 1624
subst 1598 1600 1547 1614 1625
= 1593 831
refl 1591
law 1628
subst 1627 53 56 483 1629
subst 1594 1595 1547 1626 1630
mulS 17 8
law 1632
subst 1590 1591 1547 1631 1633
= 1585 1302
addS 5 1
law 1636
refl 1545
law 1638
subst 1635 1544 9 1637 1639
subst 1586 1587 1547 1634 1640
intro 1641
gen 1642
mp 1550 1583 1643
gen 1644
gen 1645
mp 60 1543 1646
intro 1647
* 5 113
* 113 5
= 1649 1650
imp 50 1651
all 1652
= 770 36
ind 50
= 1552 1
* 0 5
= 1 1657
spec 37 1 483
refl 36
law 1660
subst 1658 36 0 1659 1661
mul0 1
law 1663
subst 1656 0 36 1662 1664
mp 1654 1655 1665
* 17 6
= 1667 1
+ 44 5
+ 54 17
= 1670 1
+ 49 5
* 6 17
= 1 1673
spec 47 1 483
spec 46 5 1675
refl 1650
law 1677
subst 1674 1650 1672 1676 1678
= 1670 1028
refl 1669
law 1681
subst 1680 44 49 483 1682
subst 1671 1672 1650 1679 1683
mulS 5 1
law 1685
subst 1668 1669 1650 1684 1686
intro 1687
gen 1688
mp 1653 1666 1689
gen 1690
mp 52 1648 1691
intro 1692
* 6 113
+ 1649 113
= 1694 1695
imp 46 1696
all 1697
* 113 0
+ 770 0
= 1699 1700
ind 46
* 6 0
= 1703 1
+ 1552 0
= 1 1705
add0 770
law 1707
refl 1700
law 1709
subst 1706 1700 770 1708 1710
= 1 1552
refl 770
law 1713
subst 1712 770 0 1664 1714
subst 740 770 1700 1711 1715
mul0 113
law 1717
subst 1704 0 1700 1716 1718
mp 1701 1702 1719
* 102 6
= 1721 1
+ 43 6
* 102 5
+ 1724 102
= 1725 1
+ 45 6
+ 54 5
+ 1728 102
= 1729 1
+ 45 5
s 1731
+ 1728 17
s 1733
= 1734 1
+ 1669 1
s 1736
+ 1670 5
s 1738
= 1739 1
+ 1669 113
+ 1670 6
+ 1 6
= 1742 1743
= 1 1667
refl 1649
law 1746
subst 1745 1649 1669 1686 1747
refl 1741
law 1749
subst 1744 1669 1649 1748 1750
= 1 1742
addS 1669 1
law 1753
subst 1752 1741 1737 1754 1750
subst 1740 1741 1695 1751 1755
= 1734 113
+ 1728 1
+ 1561 5
= 1758 1759
+ 162 5
+ 1761 1
+ 1603 5
= 1762 1763
all 1764
spec 29 44 483
spec 1765 1 1766
spec 1760 5 1767
refl 1732
law 1769
subst 1757 1731 1736 1768 1770
subst 1735 1737 1695 1756 1771
addS 45 5
law 1773
subst 1730 1732 1695 1772 1774
+ 1 102
= 1725 1776
refl 1723
law 1778
subst 1777 43 45 483 1779
subst 1726 1727 1695 1775 1780
mulS 6 1
law 1782
subst 1722 1723 1695 1781 1783
intro 1784
gen 1785
mp 1698 1720 1786
gen 1787
mp 48 1693 1788
intro 1789
* 39 113
= 1791 113
imp 41 1792
all 1793
* 39 0
= 1795 0
ind 41
mul0 39
law 1798
mp 1796 1797 1799
* 39 6
= 1801 1
+ 40 39
+ 207 39
= 1804 1
+ 40 0
s 1806
+ 207 0
s 1808
= 1809 1
s 40
= 208 113
refl 1811
law 1813
subst 1812 40 1 483 1814
= 1809 113
add0 40
law 1817
refl 1807
law 1819
subst 1816 1806 40 1818 1820
subst 1810 1811 113 1815 1821
addS 40 0
law 1823
subst 1805 1807 113 1822 1824
mulS 39 1
law 1826
subst 1802 1803 113 1825 1827
intro 1828
gen 1829
mp 1794 1800 1830
mp 42 1790 1831
intro 1832
* 0 113
= 1834 0
imp 37 1835
all 1836
* 0 0
= 1838 0
ind 37
mul0 0
law 1841
mp 1839 1840 1842
* 0 6
= 1844 1
+ 36 0
+ 1657 0
= 1847 1
add0 36
law 1849
subst 1848 36 0 483 1850
mulS 0 1
law 1852
subst 1845 1846 0 1851 1853
intro 1854
gen 1855
mp 1837 1843 1856
mp 38 1833 1857
intro 1858
+ 80 18
= 1860 1
+ 1501 5
= 1862 1
+ 5 17
+ 1864 1
+ 17 80
+ 1866 1
+ 17 840
= 1867 1868
+ 819 1
+ 80 8
= 1870 1871
all 1872
spec 23 5 483
spec 1873 17 1874
spec 1869 1 1875
= 1862 13
spec 1045 5 1046
refl 19
law 1879
subst 1877 18 1864 1878 1880
subst 1863 1865 31 1876 1881
= 1 1862
+ 1501 1
+ 80 25
= 1884 1885
+ 842 1
+ 78 8
= 1887 1888
all 1889
spec 23 17 483
spec 1890 5 1891
spec 1886 1 1892
subst 1883 19 20 1893 1880
subst 1861 19 31 1882 1894
gen 1895
gen 1896
gen 1897
mp 35 1859 1898
intro 1899
+ 17 13
+ 819 17
= 1 1902
spec 1890 1 1891
spec 1872 5 1904
refl 26
law 1906
subst 1903 26 1901 1905 1907
= 1860 840
= 25 1028
spec 15 5 483
spec 1910 1 1911
refl 20
law 1913
subst 1909 8 13 1912 1914
subst 1861 1901 26 1908 1915
subst 1863 20 26 1916 1893
gen 1917
gen 1918
gen 1919
mp 30 1900 1920
intro 1921
+ 18 113
+ 17 1544
= 1923 1924
imp 21 1925
all 1926
+ 8 0
+ 5 868
= 1928 1929
ind 21
+ 18 0
= 1932 1
= 18 25
= 1 870
refl 868
law 1936
subst 1935 868 1 874 1937
refl 8
law 1939
subst 1934 1 868 1938 1940
add0 8
law 1942
subst 1933 8 1929 1941 1943
mp 1930 1931 1944
+ 1501 6
= 1946 1
s 19
s 1862
= 1949 1
s 20
s 1860
= 1952 1
+ 17 9
+ 80 1588
= 1955 840
= 1 1584
refl 1544
law 1958
subst 1957 1544 9 1637 1959
refl 1954
law 1961
subst 1956 9 1544 1960 1962
= 1 1955
addS 17 8
law 1965
subst 1964 1954 1951 1966 1962
subst 1953 1954 1924 1963 1967
= 1949 113
refl 1948
law 1970
subst 1969 19 20 483 1971
subst 1950 1951 1924 1968 1972
addS 18 1
law 1974
subst 1947 1948 1924 1973 1975
intro 1976
gen 1977
mp 1927 1945 1978
gen 1979
gen 1980
mp 24 1922 1981
intro 1982
+ 113 5
= 1544 1984
imp 14 1985
all 1986
= 868 2
ind 14
= 870 1
+ 0 5
= 1 1991
refl 2
law 1993
subst 1992 2 1 1488 1994
subst 1990 1 2 1995 874
mp 1988 1989 1996
= 1584 1
= 1588 1
s 13
+ 6 17
= 1 2001
spec 11 1 483
spec 10 5 2003
refl 1984
law 2005
subst 2002 1984 2000 2004 2006
= 1588 113
refl 9
law 2009
subst 2008 8 13 483 2010
subst 1999 2000 1984 2007 2011
subst 1998 9 1984 2012 1637
intro 2013
gen 2014
mp 1987 1997 2015
gen 2016
mp 16 1983 2017
intro 2018
+ 6 113
s 1544
= 2020 2021
imp 10 2022
all 2023
+ 113 0
= 2025 869
ind 10
+ 6 0
= 2028 1
subst 983 1 868 1938 1006
add0 113
law 2031
subst 2029 113 869 2030 2032
mp 2026 2027 2033
+ 102 6
= 2035 1
s 7
+ 102 5
s 2038
= 2039 1
s 9
s 1588
= 2042 113
refl 2041
law 2044
subst 2043 9 1544 1960 2045
= 2039 113
refl 2037
law 2048
subst 2047 7 9 483 2049
subst 2040 2041 2021 2046 2050
addS 6 1
law 2052
subst 2036 2037 2021 2051 2053
intro 2054
gen 2055
mp 2024 2034 2056
gen 2057
mp 12 2019 2058
intro 2059
+ 0 113
= 2061 113
imp 3 2062
all 2063
+ 0 0
= 2065 0
ind 3
add0 0
law 2068
mp 2066 2067 2069
+ 0 6
= 2071 1
s 2
s 1991
= 2074 113
refl 2073
law 2076
subst 2075 2 1 483 2077
addS 0 1
law 2079
subst 2072 2073 113 2078 2080
intro 2081
gen 2082
mp 2064 2070 2083
mp 4 2060 2084"
run_cmd CompositeCyclicPA.PeanisMeta.Checked.install ``target ``certificate `CompositeCyclicIsoCompositeLinked_terminal.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ CompositeCyclicPA.Peanis.Derives .pa [] target :=
  (CompositeCyclicPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : CompositeCyclicPA.Peanis.Env) : CompositeCyclicPA.Peanis.Holds ρ target :=
  CompositeCyclicPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ CompositeCyclicPA.Peanis.Derives .pa [] .bot := CompositeCyclicPA.Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 * n1)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 * n1)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False)))))))))))) :=
  CompositeCyclicPA.Peanis.export_negative verified CompositeCyclicPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1)) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 * n1))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n0 * n1))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))))))) → (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))))) → False)) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))))))) → False))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (((n1 = (Nat.succ 0)) → False) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 * n1))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n0 * n1))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))))))) → (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))))) → False)) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))))))) → False)))))))))))))))) :=
  CompositeCyclicPA.Peanis.export_correct verified CompositeCyclicPA.Peanis.emptyEnv em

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
end CompositeCyclicIsoCompositeLinked_terminal
