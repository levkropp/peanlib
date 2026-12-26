import RootRoundingReplay

namespace V2Proof_v2_nat_of_le_succ
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n0
+ 0 1
v n1
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 2 3
imp 10 6
all 11
imp 12 6
imp 13 6
s 1
= 3 15
imp 14 16
imp 9 17
all 18
all 19"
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
= 8 6
bot
imp 37 38
all 39
imp 40 38
all 41
= 5 1
= 25 5
imp 44 38
all 45
imp 46 38
imp 43 47
all 48
all 49
v n3
+ 51 1
= 52 17
imp 53 38
all 54
imp 55 38
= 52 5
imp 57 38
all 58
imp 59 38
imp 47 60
imp 56 61
all 62
all 63
all 64
+ 51 5
+ 66 1
= 67 18
imp 68 38
all 69
imp 70 38
imp 71 56
all 72
all 73
all 74
= 1 0
imp 76 38
s 1
= 5 78
imp 79 38
all 80
imp 81 38
imp 77 82
all 83
imp 43 38
s 17
+ 86 1
= 87 5
imp 88 38
all 89
imp 90 38
imp 85 91
imp 47 92
all 93
all 94
= 87 6
imp 96 38
all 97
imp 98 38
imp 99 47
all 100
all 101
= 25 6
imp 103 38
all 104
imp 105 38
imp 80 47
imp 106 107
imp 107 106
imp 109 38
imp 108 110
imp 111 38
all 112
all 113
hyp
= 52 6
imp 116 38
all 117
imp 118 38
= 17 78
imp 120 38
imp 121 60
imp 119 122
imp 122 119
imp 124 38
imp 123 125
imp 126 38
spec 113 5 115
spec 127 1 128
mp 108 115 115
intro 130
intro 131
mp 111 129 132
intro 133
dne 134
mp 106 135 115
mp 80 136 115
mp 47 115 137
intro 138
dne 139
intro 140
intro 141
gen 142
gen 143
intro 144
s 51
+ 146 1
= 147 6
imp 148 38
all 149
imp 150 38
imp 151 60
spec 101 5 115
spec 152 1 153
= 17 1
imp 155 38
= 147 5
imp 157 38
all 158
imp 159 38
imp 156 160
imp 60 161
spec 94 5 115
spec 162 78 163
mp 106 164 115
mp 80 165 115
mp 99 154 166
intro 167
intro 168
mp 108 115 169
v n4
+ 171 1
= 172 17
imp 173 38
all 174
imp 175 38
= 172 5
imp 177 38
all 178
imp 179 38
imp 47 180
imp 176 181
all 182
spec 64 5 115
spec 183 1 184
spec 62 78 185
mp 80 115 115
mp 47 186 187
spec 41 1 115
mp 41 188 189
mp 106 115 190
intro 191
imp 155 60
spec 49 5 115
spec 193 78 194
mp 79 195 115
mp 106 115 196
intro 197
mp 80 192 198
intro 199
dne 200
intro 201
mp 109 170 202
intro 203
gen 204
gen 205
mp 114 145 206
intro 207
s 0
+ 17 209
+ 210 1
+ 5 209
= 211 212
imp 213 38
all 214
imp 215 38
+ 171 5
+ 217 1
= 218 18
imp 219 38
all 220
imp 221 38
imp 222 176
all 223
spec 74 5 115
spec 224 1 225
spec 72 209 226
= 87 212
imp 228 38
all 229
imp 230 38
= 211 86
imp 232 38
all 233
imp 234 38
+ 51 209
+ 236 1
= 237 146
imp 238 38
all 239
imp 240 38
= 237 5
imp 242 38
all 243
imp 244 38
imp 160 245
imp 241 246
+ 1 209
+ 171 209
+ 249 1
= 250 17
imp 251 38
all 252
imp 253 38
= 250 5
imp 255 38
all 256
imp 257 38
imp 47 258
imp 254 259
all 260
spec 64 212 115
spec 261 6 262
spec 247 248 263
= 212 6
= 210 1
imp 266 245
spec 49 212 115
spec 267 6 268
+ 209 5
= 1 86
= 86 1
+ 1 17
= 25 273
spec 15 5 115
spec 274 209 275
= 1 210
+ 5 0
s 278
+ 17 0
s 280
= 281 78
add0 5
law 283
refl 279
law 285
subst 282 278 5 284 286
addS 5 0
law 288
subst 266 279 6 287 289
refl 212
law 291
subst 277 212 6 290 292
subst 272 212 270 276 293
refl 6
law 295
subst 271 6 270 294 296
subst 266 270 6 297 276
mp 265 269 298
mp 235 264 299
= 7 212
imp 301 38
all 302
imp 303 38
= 147 86
imp 305 38
all 306
imp 307 38
imp 91 160
imp 308 309
s 171
+ 311 1
= 312 17
imp 313 38
all 314
imp 315 38
= 312 5
imp 317 38
all 318
imp 319 38
imp 47 320
imp 316 321
all 322
spec 64 6 115
spec 323 78 324
spec 310 248 325
mp 99 326 115
= 78 248
= 6 1
imp 329 91
spec 49 78 115
spec 330 248 331
+ 209 1
= 1 212
spec 15 1 115
spec 14 209 335
refl 248
law 337
subst 334 248 333 336 338
= 212 1
+ 1 0
s 341
= 279 78
add0 1
law 344
refl 342
law 346
subst 343 341 1 345 347
addS 1 0
law 349
subst 340 342 78 348 350
subst 334 248 78 351 338
subst 329 248 333 336 352
subst 329 333 248 339 353
mp 328 332 354
mp 304 327 355
mp 231 300 356
mp 216 227 357
intro 358
gen 359
gen 360
mp 102 208 361
intro 362
= 147 17
imp 364 38
all 365
imp 366 38
spec 83 1 115
mp 77 368 115
= 312 51
imp 370 38
all 371
imp 372 38
spec 371 1 115
+ 311 5
= 375 1
= 1 51
+ 171 17
= 1 378
refl 66
law 380
subst 379 66 17 115 381
refl 17
law 383
subst 377 17 66 382 384
= 375 172
= 1 17
refl 5
law 388
subst 387 5 78 115 389
+ 1 51
+ 209 391
+ 51 78
+ 171 6
= 1 394
= 394 1
+ 51 333
+ 171 270
= 398 1
+ 209 52
+ 209 217
= 401 333
+ 1 171
= 172 403
spec 15 51 115
spec 404 1 405
refl 400
law 407
subst 402 52 391 406 408
+ 171 333
+ 209 172
= 410 411
v n5
+ 413 8
+ 413 1
+ 5 415
= 414 416
all 417
spec 29 51 115
spec 418 209 419
spec 412 1 420
subst 399 400 392 409 421
= 394 172
refl 393
law 424
subst 423 78 333 353 425
subst 396 397 392 422 426
subst 395 393 392 427 425
+ 209 51
+ 429 1
+ 209 171
+ 431 5
= 432 1
+ 431 1
= 434 411
+ 270 1
+ 209 8
= 436 437
all 438
spec 23 209 115
spec 439 51 440
spec 435 1 441
subst 433 400 392 409 442
= 375 13
= 311 1
spec 404 209 405
= 1 249
= 249 1
+ 51 0
s 449
+ 171 0
s 451
= 452 78
add0 51
law 454
refl 450
law 456
subst 453 449 51 455 457
addS 51 0
law 459
subst 448 450 146 458 460
refl 236
law 462
subst 447 236 146 461 463
subst 445 236 429 446 464
refl 147
law 466
subst 444 146 429 465 467
subst 376 430 392 443 468
subst 376 392 393 428 469
subst 386 78 5 390 470
subst 376 66 17 385 471
mp 364 374 472
intro 473
mp 373 115 474
intro 475
gen 476
mp 81 369 477
intro 478
dne 479
mp 367 115 480
intro 481
= 51 1
= 51 52
= 1 5
refl 1
law 486
subst 485 1 0 115 487
= 1 449
add0 17
law 490
refl 280
law 492
subst 489 280 17 491 493
subst 484 0 1 488 494
subst 483 25 5 115 495
mp 32 115 496
intro 497
dne 498
mp 367 115 499
intro 500
mp 77 482 501
intro 502
dne 503
mp 367 115 504
intro 505
gen 506
mp 46 115 507
intro 508
dne 509
intro 510
intro 511
gen 512
gen 513
mp 95 363 514
intro 515
= 78 0
imp 517 38
= 6 78
imp 519 38
all 520
imp 521 38
imp 518 522
imp 83 523
all 524
= 0 0
imp 526 38
= 0 78
imp 528 38
all 529
imp 530 38
imp 527 531
ind 83
refl 0
law 534
mp 526 115 535
intro 536
dne 537
intro 538
mp 532 533 539
= 78 78
spec 520 1 115
refl 78
law 543
mp 541 542 544
intro 545
intro 546
intro 547
gen 548
mp 525 540 549
mp 84 516 550
intro 551
= 172 51
imp 553 38
all 554
imp 555 38
spec 554 1 115
+ 52 5
= 558 18
= 218 52
= 217 51
imp 560 561
+ 413 17
+ 563 1
= 564 8
= 563 5
imp 565 566
all 567
spec 35 52 115
spec 568 17 569
spec 562 5 570
+ 217 17
= 572 1
+ 5 51
+ 1 574
+ 378 5
= 1 576
= 576 1
+ 574 1
+ 17 171
+ 580 5
= 581 1
+ 5 391
+ 51 8
+ 5 52
= 584 585
all 586
spec 29 5 115
spec 587 1 588
spec 27 51 589
+ 17 217
= 591 25
refl 585
law 593
subst 592 52 391 406 594
+ 580 1
+ 17 172
= 596 597
= 67 584
all 599
spec 23 5 115
spec 600 51 601
spec 598 1 602
subst 582 585 583 595 603
subst 582 583 575 590 604
= 576 13
spec 404 5 405
refl 67
law 608
subst 606 66 574 607 609
subst 578 579 575 605 610
subst 577 67 575 611 609
+ 391 5
+ 5 171
+ 614 17
= 615 1
+ 1 66
+ 5 378
= 618 8
refl 617
law 620
subst 619 66 574 607 621
+ 614 1
+ 5 172
= 623 624
spec 23 1 115
spec 22 51 626
spec 625 5 627
subst 616 617 575 622 628
= 572 273
refl 558
law 631
subst 630 52 391 406 632
subst 573 613 575 629 633
subst 573 575 67 612 634
subst 573 67 18 115 635
mp 559 571 636
mp 53 557 637
intro 638
mp 556 115 639
intro 640
gen 641
mp 70 115 642
intro 643
dne 644
intro 645
gen 646
gen 647
gen 648
mp 75 552 649
intro 650
= 415 51
imp 652 38
all 653
imp 654 38
+ 171 8
= 656 17
spec 653 8 115
+ 413 18
= 659 1
= 1 217
refl 52
law 662
subst 661 52 17 115 663
subst 377 17 52 664 384
= 659 13
= 1 171
= 1 563
refl 217
law 669
subst 668 217 51 115 670
refl 51
law 672
subst 667 51 217 671 673
+ 1 614
+ 563 5
= 1 676
= 676 1
+ 17 413
+ 679 5
= 680 1
+ 5 403
spec 27 171 589
+ 413 5
+ 17 684
= 685 25
+ 1 413
= 415 687
spec 15 171 115
spec 688 1 689
refl 624
law 691
subst 686 172 403 690 692
+ 679 1
+ 17 415
= 694 695
spec 600 171 601
spec 696 1 697
subst 681 624 682 693 698
subst 681 682 675 683 699
= 676 13
spec 688 5 689
refl 218
law 703
subst 701 217 614 702 704
subst 678 623 675 700 705
subst 677 218 675 706 704
+ 171 13
+ 5 17
+ 413 709
= 710 1
+ 1 217
+ 5 563
= 713 8
refl 712
law 715
subst 714 217 614 702 716
v n6
+ 718 8
+ 718 1
+ 5 720
= 719 721
all 722
spec 29 171 115
spec 723 1 724
spec 417 5 725
subst 711 712 675 717 726
= 659 415
spec 274 1 275
refl 656
law 730
subst 728 8 13 729 731
subst 660 708 675 727 732
subst 660 675 218 707 733
subst 666 217 51 674 734
subst 660 52 17 665 735
mp 657 658 736
intro 737
mp 655 115 738
intro 739
gen 740
mp 55 115 741
intro 742
dne 743
mp 176 115 744
intro 745
gen 746
mp 55 115 747
intro 748
dne 749
intro 750
intro 751
gen 752
gen 753
gen 754
mp 65 651 755
intro 756
= 278 1
spec 45 0 115
= 280 1
subst 760 5 1 115 284
mp 758 759 761
intro 762
intro 763
gen 764
gen 765
mp 50 757 766
intro 767
= 248 78
spec 39 209 115
= 1 6
subst 771 78 333 353 544
subst 340 333 78 772 336
mp 769 770 773
intro 774
gen 775
mp 42 768 776
intro 777
+ 17 78
+ 5 78
= 779 780
imp 781 32
imp 33 782
all 783
= 278 341
imp 785 43
ind 33
subst 760 341 1 345 115
= 1 280
refl 278
law 790
subst 789 278 5 284 791
subst 155 278 1 788 792
intro 793
mp 786 787 794
s 25
= 796 9
inj 25 8
law 798
s 66
= 800 1
+ 51 6
= 802 1
addS 5 1
law 804
subst 803 780 9 805 115
= 1 802
addS 17 1
law 808
refl 779
law 810
subst 807 779 796 809 811
subst 801 779 9 806 812
mp 797 799 813
mp 31 115 814
intro 815
intro 816
gen 817
mp 784 795 818
gen 819
gen 820
mp 36 778 821
intro 822
+ 51 18
= 824 1
+ 51 17
+ 826 5
= 827 1
+ 709 1
+ 17 51
+ 830 1
+ 17 52
= 831 832
spec 600 17 601
spec 833 1 834
= 827 13
= 52 391
spec 15 17 115
spec 837 5 838
refl 19
law 840
subst 836 18 709 839 841
subst 828 829 26 835 842
= 1 827
+ 826 1
+ 51 25
= 845 846
= 218 656
all 848
spec 23 17 115
spec 849 5 850
spec 847 1 851
subst 844 19 20 852 841
subst 825 19 26 843 853
gen 854
gen 855
gen 856
mp 30 823 857
intro 858
+ 18 78
+ 17 780
= 860 861
imp 21 862
all 863
+ 8 0
+ 5 341
= 865 866
ind 21
+ 18 0
= 869 1
= 18 25
= 1 278
refl 341
law 873
subst 872 341 1 345 874
refl 8
law 876
subst 871 1 341 875 877
add0 8
law 879
subst 870 8 866 878 880
mp 867 868 881
+ 826 6
= 883 1
s 19
s 827
= 886 1
s 20
s 824
= 889 1
+ 17 9
s 18
+ 51 892
= 893 52
+ 17 6
= 1 895
refl 780
law 897
subst 896 780 9 805 898
refl 891
law 900
subst 894 9 780 899 901
= 1 893
addS 17 8
law 904
subst 903 891 888 905 901
subst 890 891 861 902 906
= 886 78
refl 885
law 909
subst 908 19 20 115 910
subst 887 888 861 907 911
addS 18 1
law 913
subst 884 885 861 912 914
intro 915
gen 916
mp 864 882 917
gen 918
gen 919
mp 24 859 920
intro 921
+ 78 5
= 780 923
imp 14 924
all 925
= 341 2
ind 14
+ 0 5
= 1 929
spec 3 1 115
refl 2
law 932
subst 930 2 1 931 933
subst 758 1 2 934 345
mp 927 928 935
= 895 1
= 892 1
s 13
+ 6 17
= 1 940
spec 11 1 115
spec 10 5 942
refl 923
law 944
subst 941 923 939 943 945
= 892 78
refl 9
law 948
subst 947 8 13 115 949
subst 938 939 923 946 950
subst 937 9 923 951 805
intro 952
gen 953
mp 926 936 954
gen 955
mp 16 922 956
intro 957
+ 6 78
s 780
= 959 960
imp 10 961
all 962
+ 78 0
= 964 342
ind 10
+ 6 0
= 967 1
subst 519 1 341 875 544
add0 78
law 970
subst 968 78 342 969 971
mp 965 966 972
+ 86 6
= 974 1
s 7
+ 86 5
s 977
= 978 1
s 9
s 892
= 981 78
refl 980
law 983
subst 982 9 780 899 984
= 978 78
refl 976
law 987
subst 986 7 9 115 988
subst 979 980 960 985 989
addS 6 1
law 991
subst 975 976 960 990 992
intro 993
gen 994
mp 963 973 995
gen 996
mp 12 958 997
intro 998
+ 0 78
= 1000 78
imp 3 1001
all 1002
+ 0 0
= 1004 0
ind 3
add0 0
law 1007
mp 1005 1006 1008
+ 0 6
= 1010 1
s 2
s 929
= 1013 78
refl 1012
law 1015
subst 1014 2 1 115 1016
addS 0 1
law 1018
subst 1011 1012 78 1017 1019
intro 1020
gen 1021
mp 1003 1009 1022
mp 4 999 1023"
run_cmd PeanisMeta.Checked.install ``target ``certificate `V2Proof_v2_nat_of_le_succ.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False) → ((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → False) → (n0 = (Nat.succ n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1))) → (((∃ n2 : Nat, ((n0 + n2) = n1)) → False) → (n0 = (Nat.succ n1)))))) :=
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
end V2Proof_v2_nat_of_le_succ
