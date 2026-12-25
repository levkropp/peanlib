import IntTrancheReplays

namespace Replay_modeq_auto_8d9e5ab29d3373e8
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n5
v n2
v n4
v n3
+ 2 3
v n1
* 4 5
+ 0 1
v n0
* 7 8
+ 6 9
+ 1 10
+ 0 11
* 7 5
* 4 8
+ 13 14
+ 3 15
+ 2 16
= 12 17
bot
imp 18 19
all 20
imp 21 19
imp 22 19
all 23
imp 24 19
all 25
all 26
all 27
all 28"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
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
v n4
v n3
+ 68 17
* 69 39
+ 67 5
* 71 1
+ 70 72
+ 5 73
+ 67 74
* 71 39
* 69 1
+ 76 77
+ 17 78
+ 68 79
= 75 80
bot
imp 81 82
all 83
imp 84 82
v n5
+ 67 68
* 87 5
+ 86 17
* 89 1
+ 88 90
+ 17 91
+ 86 92
* 89 5
* 87 1
+ 94 95
+ 68 96
+ 67 97
= 93 98
imp 99 82
all 100
imp 101 82
imp 102 82
hyp
spec 103 39 104
* 18 39
+ 68 1
* 107 0
+ 106 108
+ 1 109
+ 68 110
* 107 39
* 18 0
+ 112 113
+ 5 114
+ 17 115
= 111 116
spec 83 0 104
* 71 0
+ 70 119
+ 5 120
+ 67 121
= 122 1
+ 17 68
+ 5 124
+ 1 125
* 69 0
+ 76 127
+ 17 128
+ 68 129
= 1 130
= 130 1
+ 5 68
+ 1 133
+ 17 134
+ 17 67
+ 5 136
+ 68 137
= 138 1
+ 17 133
+ 1 140
+ 68 136
+ 5 142
= 143 8
+ 68 25
+ 17 107
= 145 146
+ 67 8
+ 67 1
+ 5 149
= 148 150
all 151
spec 34 17 104
spec 152 5 153
spec 147 68 154
refl 141
law 156
subst 144 140 125 155 157
+ 68 8
+ 5 107
= 159 160
spec 152 1 153
spec 161 133 162
subst 139 141 126 158 163
= 130 107
= 129 1
+ 1 68
+ 5 167
all 161
spec 34 5 104
spec 169 1 170
spec 32 68 171
= 129 25
= 128 1
+ 167 0
add0 167
law 176
+ 167 113
+ 5 67
+ 179 127
+ 179 1
= 180 181
= 127 1
+ 5 17
* 184 0
mul0 184
law 186
* 1 0
= 127 188
= 107 167
spec 15 17 104
spec 190 5 191
refl 113
law 193
subst 189 18 184 192 194
subst 183 185 0 187 195
refl 178
law 197
subst 182 113 0 196 198
+ 1 127
= 128 200
= 76 1
* 167 39
* 179 39
= 204 1
* 68 39
+ 40 206
* 5 39
* 67 39
+ 208 209
= 210 1
+ 1 206
+ 5 209
= 213 8
spec 41 68 104
refl 212
law 216
subst 214 206 68 215 217
+ 1 209
= 210 219
spec 41 1 104
refl 207
law 222
subst 220 40 1 221 223
subst 211 212 167 218 224
* 179 1
* 67 1
+ 44 227
= 226 228
spec 65 1 104
spec 64 68 230
spec 229 39 231
subst 205 207 167 225 232
= 76 40
+ 1 67
= 149 235
spec 15 68 104
spec 236 1 237
refl 112
law 239
subst 234 107 167 238 240
subst 202 203 167 233 241
refl 114
law 243
subst 201 112 167 242 244
subst 174 178 175 199 245
subst 174 175 167 177 246
refl 115
law 248
subst 173 114 167 247 249
subst 166 168 134 172 250
refl 116
law 252
subst 165 115 134 251 253
subst 132 135 126 164 254
subst 131 116 126 255 253
+ 1 184
+ 68 257
+ 67 125
= 259 1
+ 68 184
+ 1 261
+ 67 124
+ 5 263
= 264 8
= 263 1
+ 5 69
+ 17 87
= 268 25
spec 236 17 237
refl 267
law 271
subst 269 69 124 270 272
+ 67 25
+ 17 149
= 274 275
+ 86 8
+ 86 1
+ 5 278
= 277 279
all 280
spec 34 68 104
spec 281 5 282
spec 276 17 283
subst 266 267 125 273 284
refl 262
law 286
subst 265 261 125 285 287
spec 281 1 282
spec 151 184 289
subst 260 262 126 288 290
= 122 149
= 121 8
= 120 1
+ 184 0
add0 184
law 296
+ 184 108
+ 124 119
+ 124 1
= 299 300
= 119 1
* 167 0
mul0 167
law 304
= 119 188
refl 108
law 307
subst 306 107 167 238 308
subst 302 303 0 305 309
refl 298
law 311
subst 301 108 0 310 312
+ 1 119
= 120 314
= 70 1
* 184 39
* 124 39
= 318 1
* 17 39
+ 208 320
+ 320 206
= 322 1
+ 5 320
+ 17 206
= 325 25
spec 41 17 104
refl 324
law 328
subst 326 320 17 327 329
= 322 212
spec 41 5 104
refl 321
law 333
subst 331 208 5 332 334
subst 323 324 184 330 335
* 124 1
* 68 1
+ 55 338
= 337 339
+ 68 5
* 341 1
+ 338 44
= 342 343
all 344
spec 65 5 104
spec 345 17 346
spec 340 39 347
subst 319 321 184 336 348
= 70 40
refl 106
law 351
subst 350 18 184 192 352
subst 316 317 184 349 353
refl 109
law 355
subst 315 106 184 354 356
subst 294 298 295 313 357
subst 294 295 184 297 358
refl 110
law 360
subst 293 109 184 359 361
refl 111
law 363
subst 292 110 257 362 364
subst 123 258 126 291 365
subst 123 126 116 256 366
mp 117 118 367
intro 368
mp 85 105 369
intro 370
gen 371
gen 372
gen 373
gen 374
intro 375
* 69 5
= 377 1
* 1 18
* 5 69
= 380 1
* 1 17
+ 382 49
* 5 68
* 5 17
+ 384 385
= 386 1
+ 55 49
* 68 5
+ 389 385
+ 389 1
= 390 391
spec 51 1 104
spec 50 5 393
refl 388
law 395
subst 392 49 44 394 396
+ 1 385
= 386 398
spec 50 17 393
refl 383
law 401
subst 399 382 55 400 402
subst 387 388 62 397 403
* 5 107
+ 384 44
= 405 406
spec 59 1 104
spec 58 17 408
spec 407 5 409
subst 381 383 62 404 410
* 1 69
= 77 412
spec 51 18 104
spec 413 1 414
subst 378 379 62 411 415
gen 416
gen 417
gen 418
mp 66 376 419
intro 420
s 1
+ 5 422
* 17 423
* 17 422
+ 54 425
= 424 426
imp 57 427
all 428
+ 1 0
* 5 430
* 5 0
+ 44 432
= 431 433
ind 57
+ 5 0
* 17 436
= 437 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 441 442
* 17 0
= 1 444
mul0 5
law 446
refl 432
law 448
subst 445 432 0 447 449
refl 440
law 451
subst 443 0 432 450 452
= 1 441
add0 44
law 455
subst 454 440 44 456 452
subst 439 440 433 453 457
= 437 55
add0 1
law 460
refl 431
law 462
subst 459 430 1 461 463
subst 438 44 433 458 464
mp 434 435 465
+ 17 6
* 68 467
= 468 1
* 17 9
s 18
* 68 471
= 472 1
+ 53 17
* 68 18
+ 475 68
= 476 1
+ 56 17
* 68 17
+ 479 389
+ 480 68
= 481 1
+ 55 17
+ 54 483
+ 389 68
+ 479 485
+ 479 1
= 486 487
* 68 6
= 1 489
mulS 17 1
law 491
refl 425
law 493
subst 490 425 483 492 494
refl 484
law 496
subst 488 483 425 495 497
+ 480 1
+ 479 391
= 499 500
* 67 68
+ 502 5
+ 503 1
+ 502 8
= 504 505
all 506
spec 23 54 104
spec 507 55 508
spec 501 17 509
subst 482 484 426 498 510
= 476 167
refl 474
law 513
subst 512 53 56 104 514
subst 477 478 426 511 515
mulS 17 8
law 517
subst 473 474 426 516 518
= 468 338
addS 5 1
law 521
refl 424
law 523
subst 520 423 9 522 524
subst 469 470 426 519 525
intro 526
gen 527
mp 429 466 528
gen 529
gen 530
mp 60 421 531
intro 532
* 5 422
* 422 5
= 534 535
imp 50 536
all 537
= 188 36
ind 50
= 432 1
* 0 5
= 1 542
spec 37 1 104
refl 36
law 545
subst 543 36 0 544 546
mul0 1
law 548
subst 541 0 36 547 549
mp 539 540 550
* 17 6
= 552 1
+ 44 5
+ 54 17
= 555 1
+ 49 5
* 6 17
= 1 558
spec 47 1 104
spec 46 5 560
refl 535
law 562
subst 559 535 557 561 563
+ 1 17
= 555 565
refl 554
law 567
subst 566 44 49 104 568
subst 556 557 535 564 569
mulS 5 1
law 571
subst 553 554 535 570 572
intro 573
gen 574
mp 538 551 575
gen 576
mp 52 533 577
intro 578
* 6 422
+ 534 422
= 580 581
imp 46 582
all 583
* 422 0
+ 188 0
= 585 586
ind 46
* 6 0
= 589 1
= 0 1
+ 432 0
= 1 592
add0 188
law 594
refl 586
law 596
subst 593 586 188 595 597
= 1 432
refl 188
law 600
subst 599 188 0 549 601
subst 591 188 586 598 602
mul0 422
law 604
subst 590 0 586 603 605
mp 587 588 606
s 17
* 608 6
= 609 1
+ 43 6
* 608 5
+ 612 608
= 613 1
+ 45 6
+ 54 5
+ 616 608
= 617 1
+ 45 5
s 619
+ 616 17
s 621
= 622 1
+ 554 1
s 624
+ 555 5
s 626
= 627 1
+ 554 422
+ 555 6
+ 1 6
= 630 631
= 1 552
refl 534
law 634
subst 633 534 554 572 635
refl 629
law 637
subst 632 554 534 636 638
= 1 630
addS 554 1
law 641
subst 640 629 625 642 638
subst 628 629 581 639 643
= 622 422
+ 616 1
+ 442 5
= 646 647
+ 479 5
+ 649 1
+ 487 5
= 650 651
all 652
spec 29 44 104
spec 653 1 654
spec 648 5 655
refl 620
law 657
subst 645 619 624 656 658
subst 623 625 581 644 659
addS 45 5
law 661
subst 618 620 581 660 662
+ 1 608
= 613 664
refl 611
law 666
subst 665 43 45 104 667
subst 614 615 581 663 668
mulS 6 1
law 670
subst 610 611 581 669 671
intro 672
gen 673
mp 584 607 674
gen 675
mp 48 579 676
intro 677
= 208 1
+ 188 1
+ 432 5
= 681 1
spec 3 1 104
= 681 13
refl 680
law 685
subst 684 188 0 549 686
subst 682 2 1 683 687
mulS 1 0
law 689
subst 679 680 1 688 690
gen 691
mp 42 678 692
intro 693
* 0 422
= 695 0
imp 37 696
all 697
* 0 0
= 699 0
ind 37
mul0 0
law 702
mp 700 701 703
* 0 6
= 705 1
+ 36 0
+ 542 0
= 708 1
add0 36
law 710
subst 709 36 0 104 711
mulS 0 1
law 713
subst 706 707 0 712 714
intro 715
gen 716
mp 698 704 717
mp 38 694 718
intro 719
+ 68 18
= 721 1
+ 69 5
= 723 1
+ 184 1
= 300 146
+ 341 1
= 727 159
all 728
spec 23 5 104
spec 729 17 730
spec 726 1 731
= 723 13
refl 19
law 734
subst 733 18 184 192 735
subst 724 725 31 732 736
= 1 723
+ 69 1
= 739 145
+ 71 1
= 741 148
all 742
spec 23 17 104
spec 743 5 744
spec 740 1 745
subst 738 19 20 746 735
subst 722 19 31 737 747
gen 748
gen 749
gen 750
mp 35 720 751
intro 752
+ 17 13
+ 341 17
= 1 755
spec 743 1 744
spec 728 5 757
refl 26
law 759
subst 756 26 754 758 760
= 721 107
= 25 565
spec 15 5 104
spec 763 1 764
refl 20
law 766
subst 762 8 13 765 767
subst 722 754 26 761 768
subst 724 20 26 769 746
gen 770
gen 771
gen 772
mp 30 753 773
intro 774
+ 18 422
+ 17 423
= 776 777
imp 21 778
all 779
+ 8 0
+ 5 430
= 781 782
ind 21
+ 18 0
= 785 1
= 18 25
= 1 436
refl 430
law 789
subst 788 430 1 461 790
refl 8
law 792
subst 787 1 430 791 793
add0 8
law 795
subst 786 8 782 794 796
mp 783 784 797
+ 69 6
= 799 1
s 19
s 723
= 802 1
s 20
s 721
= 805 1
+ 17 9
+ 68 471
= 808 107
= 1 467
refl 423
law 811
subst 810 423 9 522 812
refl 807
law 814
subst 809 9 423 813 815
= 1 808
addS 17 8
law 818
subst 817 807 804 819 815
subst 806 807 777 816 820
= 802 422
refl 801
law 823
subst 822 19 20 104 824
subst 803 804 777 821 825
addS 18 1
law 827
subst 800 801 777 826 828
intro 829
gen 830
mp 780 798 831
gen 832
gen 833
mp 24 775 834
intro 835
+ 422 5
= 423 837
imp 14 838
all 839
= 430 2
ind 14
= 436 1
+ 0 5
= 1 844
refl 2
law 846
subst 845 2 1 683 847
subst 843 1 2 848 461
mp 841 842 849
= 467 1
= 471 1
s 13
+ 6 17
= 1 854
spec 11 1 104
spec 10 5 856
refl 837
law 858
subst 855 837 853 857 859
= 471 422
refl 9
law 862
subst 861 8 13 104 863
subst 852 853 837 860 864
subst 851 9 837 865 522
intro 866
gen 867
mp 840 850 868
gen 869
mp 16 836 870
intro 871
+ 6 422
s 423
= 873 874
imp 10 875
all 876
+ 422 0
s 430
= 878 879
ind 10
+ 6 0
= 882 1
= 6 422
refl 422
law 885
subst 884 1 430 791 886
add0 422
law 888
subst 883 422 879 887 889
mp 880 881 890
+ 608 6
= 892 1
s 7
+ 608 5
s 895
= 896 1
s 9
s 471
= 899 422
refl 898
law 901
subst 900 9 423 813 902
= 896 422
refl 894
law 905
subst 904 7 9 104 906
subst 897 898 874 903 907
addS 6 1
law 909
subst 893 894 874 908 910
intro 911
gen 912
mp 877 891 913
gen 914
mp 12 872 915
intro 916
+ 0 422
= 918 422
imp 3 919
all 920
+ 0 0
= 922 0
ind 3
add0 0
law 925
mp 923 924 926
+ 0 6
= 928 1
s 2
s 844
= 931 422
refl 930
law 933
subst 932 2 1 104 934
addS 0 1
law 936
subst 929 930 422 935 937
intro 938
gen 939
mp 921 927 940
mp 4 917 941"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n3 + (((n1 + n2) * n4) + ((n0 + n3) * n5)))) = (n1 + (n2 + (((n0 + n3) * n4) + ((n1 + n2) * n5))))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n3 + (((n1 + n2) * n4) + ((n0 + n3) * n5)))) = (n1 + (n2 + (((n0 + n3) * n4) + ((n1 + n2) * n5))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_modeq_auto_8d9e5ab29d3373e8
