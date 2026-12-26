import SquarefreeCheckedReplay

namespace SquarefreeGcdReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
* 0 0
v n0
* 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
= 2 11
imp 9 12
all 13
v n2
* 15 2
v n4
= 16 17
imp 18 6
all 19
imp 20 6
v n3
= 16 22
imp 23 6
all 24
imp 25 6
* 0 2
= 27 4
imp 28 6
all 29
imp 30 6
= 27 17
imp 32 6
all 33
imp 34 6
= 27 22
imp 36 6
all 37
imp 38 6
imp 35 39
imp 31 40
all 41
imp 42 6
imp 26 43
imp 44 6
imp 45 6
imp 21 46
imp 47 6
= 27 15
imp 49 6
all 50
imp 51 6
imp 35 12
imp 52 53
all 54
imp 36 55
imp 48 56
imp 14 57
all 58
all 59
all 60
all 61"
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
* 0 1
= 31 0
all 32
* 6 1
* 5 1
+ 35 1
= 34 36
all 37
all 38
* 1 5
= 35 40
all 41
all 42
* 17 8
* 17 5
* 17 1
+ 45 46
= 44 47
all 48
all 49
all 50
* 45 1
* 17 35
= 52 53
all 54
all 55
all 56
v n3
* 58 1
= 59 17
bot
imp 60 61
all 62
imp 63 61
= 46 5
imp 65 61
all 66
imp 67 61
= 59 5
imp 69 61
all 70
imp 71 61
imp 68 72
imp 64 73
all 74
all 75
all 76
v n5
= 35 78
imp 79 61
all 80
imp 81 61
= 35 58
imp 83 61
all 84
imp 85 61
* 5 5
* 87 1
= 88 78
imp 89 61
all 90
imp 91 61
v n6
= 88 93
imp 94 61
all 95
imp 96 61
s 0
= 1 98
imp 97 99
hyp
spec 100 1 101
* 17 17
* 103 1
= 104 93
imp 105 61
all 106
imp 107 61
= 46 58
imp 109 61
all 110
* 58 58
* 112 1
v n7
= 113 114
imp 115 61
all 116
imp 117 61
* 103 35
= 119 93
spec 116 35 101
* 112 45
= 122 1
* 45 46
* 58 17
* 58 5
* 125 126
= 127 1
v n4
* 129 46
* 78 126
= 131 1
* 129 58
* 78 1
= 131 134
refl 130
law 136
subst 135 46 58 101 137
subst 132 133 93 101 138
* 1 126
= 127 140
refl 124
law 142
subst 141 45 129 101 143
subst 128 130 93 139 144
* 5 103
* 1 146
= 1 127
* 5 17
* 1 17
* 149 150
* 17 58
* 5 58
* 152 153
= 154 1
* 1 103
* 5 156
* 5 112
* 17 158
= 159 1
* 40 103
* 149 1
* 5 46
= 162 163
spec 56 1 101
spec 55 5 165
spec 164 103 166
* 35 103
* 45 112
* 1 112
= 169 170
= 46 150
spec 42 5 101
spec 172 1 173
refl 168
law 175
subst 171 35 40 174 176
= 1 169
* 126 1
* 58 35
= 179 180
all 181
spec 56 5 101
spec 182 1 183
spec 54 103 184
subst 178 168 157 185 176
subst 160 168 161 177 186
subst 160 161 147 167 187
* 17 150
* 5 189
* 58 153
* 17 191
= 192 46
= 191 1
* 150 17
* 153 1
* 5 59
= 196 197
spec 55 17 165
spec 198 17 199
* 46 17
* 126 58
* 1 58
= 202 203
= 59 203
spec 42 17 101
spec 205 1 206
refl 201
law 208
subst 204 46 150 207 209
= 1 202
* 129 5
* 212 1
* 129 35
= 213 214
all 215
spec 56 17 101
spec 216 1 217
spec 181 17 218
subst 211 201 189 219 209
subst 194 201 195 210 220
subst 194 195 156 200 221
refl 190
law 223
subst 193 189 156 222 224
* 152 1
* 17 59
= 226 227
spec 182 17 183
spec 228 150 229
subst 155 190 157 225 230
subst 155 157 147 188 231
* 149 46
* 152 126
= 234 226
refl 233
law 236
subst 235 46 150 207 237
spec 205 5 206
subst 141 45 149 239 143
subst 128 233 151 238 240
subst 128 151 147 232 241
subst 148 124 147 242 143
* 103 40
* 112 149
= 245 1
* 1 149
* 17 247
* 5 152
* 58 249
= 250 1
* 17 149
* 1 252
* 58 152
* 5 254
= 255 35
= 254 1
* 149 17
spec 228 17 229
* 45 17
* 125 58
= 261 203
refl 260
law 263
subst 262 45 149 239 264
= 1 261
* 125 1
* 58 46
= 267 268
spec 216 5 217
spec 269 17 270
subst 266 260 252 271 264
subst 257 260 258 265 272
subst 257 258 146 259 273
refl 253
law 275
subst 256 252 146 274 276
* 150 149
spec 198 149 199
* 46 149
* 126 152
* 1 152
= 281 282
refl 280
law 284
subst 283 46 150 207 285
= 1 281
spec 181 149 218
subst 287 280 248 288 285
subst 251 280 278 286 289
subst 251 278 253 279 290
subst 251 253 147 277 291
* 17 40
* 17 293
* 58 149
* 58 295
= 296 59
= 295 1
* 1 45
* 5 125
= 300 35
refl 299
law 302
subst 301 45 149 239 303
* 150 5
spec 198 5 199
* 46 5
* 126 17
= 308 150
refl 307
law 310
subst 309 46 150 207 311
= 1 308
spec 181 5 218
subst 313 307 293 314 311
subst 298 307 305 312 315
subst 298 305 299 306 316
subst 298 299 247 304 317
refl 294
law 319
subst 297 293 247 318 320
* 58 59
= 113 322
spec 216 17 217
spec 323 40 324
subst 246 294 248 321 325
subst 246 248 147 292 326
= 122 113
refl 119
law 329
subst 328 35 40 174 330
subst 123 244 147 327 331
subst 123 147 124 243 332
subst 123 124 93 145 333
mp 120 121 334
intro 335
mp 118 101 336
intro 337
gen 338
mp 111 101 339
intro 340
dne 341
mp 108 101 342
intro 343
gen 344
mp 85 101 345
intro 346
dne 347
mp 92 102 348
intro 349
= 35 129
imp 351 61
all 352
imp 353 61
= 35 93
imp 355 61
all 356
imp 357 61
imp 82 354
imp 358 359
= 59 129
imp 361 61
all 362
imp 363 61
all 360
imp 365 61
imp 364 366
= 59 78
imp 368 61
all 369
imp 370 61
imp 367 61
imp 372 61
imp 371 373
mp 372 101 101
intro 375
intro 376
mp 374 101 377
intro 378
dne 379
mp 365 101 101
intro 381
intro 382
mp 367 380 383
intro 384
dne 385
spec 360 1 386
mp 82 387 101
mp 354 388 101
mp 86 350 389
intro 390
= 46 78
imp 392 61
all 393
imp 394 61
= 35 17
imp 396 61
all 397
imp 398 61
imp 111 61
imp 72 68
imp 400 401
spec 76 1 101
spec 75 5 403
spec 402 129 404
mp 399 405 101
= 149 129
spec 393 17 101
= 152 1
= 1 125
refl 45
law 411
subst 410 45 149 239 412
subst 409 45 129 101 413
mp 407 408 414
intro 415
mp 395 406 416
mp 82 391 417
intro 418
intro 419
gen 420
intro 421
intro 422
intro 423
gen 424
gen 425
gen 426
gen 427
intro 428
* 129 1
= 430 17
imp 431 61
all 432
imp 433 61
= 134 58
imp 435 61
all 436
imp 437 61
= 214 17
spec 436 35 101
* 78 45
= 441 1
* 78 17
* 443 5
= 444 1
= 444 40
refl 213
law 447
subst 446 212 58 101 448
subst 445 59 17 101 449
= 1 444
* 443 1
* 78 46
= 452 453
* 93 5
* 455 1
* 93 35
= 456 457
all 458
spec 56 129 101
spec 459 5 460
spec 454 1 461
subst 451 213 214 462 448
subst 442 213 17 450 463
mp 439 440 464
intro 465
mp 438 101 466
intro 467
gen 468
mp 63 101 469
intro 470
dne 471
mp 434 101 472
intro 473
gen 474
mp 63 101 475
intro 476
dne 477
intro 478
intro 479
gen 480
gen 481
gen 482
mp 77 429 483
intro 484
s 1
* 45 486
* 5 486
* 17 488
= 487 489
imp 54 490
all 491
* 35 0
* 1 0
* 5 494
= 493 495
ind 54
* 45 0
= 498 1
= 0 1
* 5 0
* 17 0
= 502 46
= 1 501
mul0 1
law 505
refl 494
law 507
subst 504 494 0 506 508
refl 501
law 510
subst 503 0 494 509 511
= 1 502
mul0 5
law 514
subst 513 501 0 515 511
subst 500 501 495 512 516
mul0 35
law 518
subst 499 0 495 517 519
mp 496 497 520
* 125 6
= 522 1
+ 52 45
* 125 5
+ 525 125
= 526 1
+ 53 45
* 58 45
+ 529 125
= 530 1
+ 35 5
* 17 532
+ 45 17
* 58 534
= 535 59
* 17 6
= 1 537
mulS 5 1
law 539
refl 488
law 541
subst 538 488 532 540 542
refl 533
law 544
subst 536 532 488 543 545
= 1 535
+ 45 1
* 58 548
+ 529 59
= 549 550
* 129 8
+ 212 430
= 552 553
all 554
spec 50 17 101
spec 555 35 556
spec 551 5 557
subst 547 533 528 558 545
subst 531 533 489 546 559
+ 1 125
= 526 561
refl 524
law 563
subst 562 52 53 101 564
subst 527 528 489 560 565
mulS 45 1
law 567
subst 523 524 489 566 568
intro 569
gen 570
mp 492 521 571
gen 572
gen 573
mp 57 485 574
intro 575
+ 5 486
* 17 577
* 17 486
+ 45 579
= 578 580
imp 48 581
all 582
+ 1 0
* 5 584
+ 35 501
= 585 586
ind 48
+ 5 0
* 17 589
= 590 1
= 45 1
+ 35 0
+ 45 0
= 594 548
refl 593
law 596
subst 595 0 501 516 597
= 1 594
add0 35
law 600
subst 599 593 35 601 597
subst 592 593 586 598 602
= 590 46
add0 1
law 605
refl 585
law 607
subst 604 584 1 606 608
subst 591 35 586 603 609
mp 587 588 610
+ 17 6
* 58 612
= 613 1
* 17 9
s 18
* 58 616
= 617 1
+ 44 17
* 58 18
+ 620 58
= 621 1
+ 47 17
+ 125 126
+ 624 58
= 625 1
+ 46 17
+ 45 627
+ 126 58
+ 125 629
+ 125 1
= 630 631
* 58 6
= 1 633
mulS 17 1
law 635
refl 579
law 637
subst 634 579 627 636 638
refl 628
law 640
subst 632 627 579 639 641
+ 624 1
+ 126 1
+ 125 644
= 643 645
+ 133 5
+ 647 1
+ 133 8
= 648 649
all 650
spec 23 45 101
spec 651 46 652
spec 646 17 653
subst 626 628 580 642 654
+ 1 58
= 621 656
refl 619
law 658
subst 657 44 47 101 659
subst 622 623 580 655 660
mulS 17 8
law 662
subst 618 619 580 661 663
= 613 59
addS 5 1
law 666
refl 578
law 668
subst 665 577 9 667 669
subst 614 615 580 664 670
intro 671
gen 672
mp 583 611 673
gen 674
gen 675
mp 51 576 676
intro 677
* 486 5
= 488 679
imp 41 680
all 681
= 494 31
ind 41
= 501 1
* 0 5
= 1 686
spec 32 1 101
refl 31
law 689
subst 687 31 0 688 690
subst 685 0 31 691 506
mp 683 684 692
= 537 1
= 534 1
+ 40 5
* 6 17
= 1 697
spec 38 1 101
spec 37 5 699
refl 679
law 701
subst 698 679 696 700 702
+ 1 17
= 534 704
refl 532
law 706
subst 705 35 40 101 707
subst 695 696 679 703 708
subst 694 532 679 709 540
intro 710
gen 711
mp 682 693 712
gen 713
mp 43 678 714
intro 715
* 6 486
+ 488 486
= 717 718
imp 37 719
all 720
* 486 0
+ 494 0
= 722 723
ind 37
* 6 0
= 726 1
+ 501 0
= 1 728
add0 494
law 730
refl 723
law 732
subst 729 723 494 731 733
subst 500 494 723 734 509
mul0 486
law 736
subst 727 0 723 735 737
mp 724 725 738
s 17
* 740 6
= 741 1
+ 34 6
* 740 5
+ 744 740
= 745 1
+ 36 6
+ 45 5
+ 748 740
= 749 1
+ 36 5
s 751
+ 748 17
s 753
= 754 1
+ 532 1
s 756
+ 534 5
s 758
= 759 1
+ 532 486
+ 534 6
+ 1 6
= 762 763
refl 761
law 765
subst 764 532 488 543 766
= 1 762
addS 532 1
law 769
subst 768 761 757 770 766
subst 760 761 718 767 771
= 754 486
+ 748 1
+ 548 5
= 774 775
+ 125 5
+ 777 1
+ 631 5
= 778 779
all 780
spec 29 35 101
spec 781 1 782
spec 776 5 783
refl 752
law 785
subst 773 751 756 784 786
subst 755 757 718 772 787
addS 36 5
law 789
subst 750 752 718 788 790
+ 1 740
= 745 792
refl 743
law 794
subst 793 34 36 101 795
subst 746 747 718 791 796
mulS 6 1
law 798
subst 742 743 718 797 799
intro 800
gen 801
mp 721 739 802
gen 803
mp 39 716 804
intro 805
* 0 486
= 807 0
imp 32 808
all 809
* 0 0
= 811 0
ind 32
mul0 0
law 814
mp 812 813 815
* 0 6
= 817 1
+ 31 0
+ 686 0
= 820 1
add0 31
law 822
subst 821 31 0 101 823
mulS 0 1
law 825
subst 818 819 0 824 826
intro 827
gen 828
mp 810 816 829
mp 33 806 830
intro 831
+ 58 17
+ 833 5
= 834 1
+ 58 18
= 836 1
+ 17 13
+ 58 5
+ 839 17
= 1 840
+ 839 1
+ 58 8
= 842 843
+ 129 5
+ 845 1
+ 129 8
= 846 847
all 848
spec 23 17 101
spec 849 1 850
spec 844 5 851
refl 26
law 853
subst 841 26 838 852 854
+ 58 1
= 836 856
= 25 704
spec 15 5 101
spec 858 1 859
refl 20
law 861
subst 857 8 13 860 862
subst 837 838 26 855 863
+ 833 1
+ 58 25
= 865 866
spec 849 5 850
spec 867 1 868
subst 835 20 26 864 869
gen 870
gen 871
gen 872
mp 30 832 873
intro 874
+ 18 486
+ 17 577
= 876 877
imp 21 878
all 879
+ 8 0
+ 5 584
= 881 882
ind 21
+ 18 0
= 885 1
= 18 25
= 1 589
refl 584
law 889
subst 888 584 1 606 890
refl 8
law 892
subst 887 1 584 891 893
add0 8
law 895
subst 886 8 882 894 896
mp 883 884 897
+ 833 6
= 899 1
s 19
s 834
= 902 1
s 20
s 836
= 905 1
+ 17 9
+ 58 616
= 908 856
= 1 612
refl 577
law 911
subst 910 577 9 667 912
refl 907
law 914
subst 909 9 577 913 915
= 1 908
addS 17 8
law 918
subst 917 907 904 919 915
subst 906 907 877 916 920
= 902 486
refl 901
law 923
subst 922 19 20 101 924
subst 903 904 877 921 925
addS 18 1
law 927
subst 900 901 877 926 928
intro 929
gen 930
mp 880 898 931
gen 932
gen 933
mp 24 875 934
intro 935
+ 486 5
= 577 937
imp 14 938
all 939
= 584 2
ind 14
= 589 1
+ 0 5
= 1 944
spec 3 1 101
refl 2
law 947
subst 945 2 1 946 948
subst 943 1 2 949 606
mp 941 942 950
= 612 1
= 616 1
s 13
+ 6 17
= 1 955
spec 11 1 101
spec 10 5 957
refl 937
law 959
subst 956 937 954 958 960
= 616 486
refl 9
law 963
subst 962 8 13 101 964
subst 953 954 937 961 965
subst 952 9 937 966 667
intro 967
gen 968
mp 940 951 969
gen 970
mp 16 936 971
intro 972
+ 6 486
s 577
= 974 975
imp 10 976
all 977
+ 486 0
s 584
= 979 980
ind 10
+ 6 0
= 983 1
= 6 486
refl 486
law 986
subst 985 1 584 891 987
add0 486
law 989
subst 984 486 980 988 990
mp 981 982 991
+ 740 6
= 993 1
s 7
+ 740 5
s 996
= 997 1
s 9
s 616
= 1000 486
refl 999
law 1002
subst 1001 9 577 913 1003
= 997 486
refl 995
law 1006
subst 1005 7 9 101 1007
subst 998 999 975 1004 1008
addS 6 1
law 1010
subst 994 995 975 1009 1011
intro 1012
gen 1013
mp 978 992 1014
gen 1015
mp 12 973 1016
intro 1017
+ 0 486
= 1019 486
imp 3 1020
all 1021
+ 0 0
= 1023 0
ind 3
add0 0
law 1026
mp 1024 1025 1027
+ 0 6
= 1029 1
s 2
s 944
= 1032 486
refl 1031
law 1034
subst 1033 2 1 101 1035
addS 0 1
law 1037
subst 1030 1031 486 1036 1038
intro 1039
gen 1040
mp 1022 1028 1041
mp 4 1018 1042"
run_cmd PeanisMeta.Checked.install ``target ``certificate `SquarefreeGcdReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, ((((n4 * n4) * n5) = n0) → False)) → False) → (n4 = (Nat.succ 0)))) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((n2 * n3) = n0) → (∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, (((n4 * n4) * n5) = n0)) → (n4 = (Nat.succ 0)))) → (((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n2))))))) → (((n2 * n3) = n0) → (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0)))))))))))) :=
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
end SquarefreeGcdReplay
