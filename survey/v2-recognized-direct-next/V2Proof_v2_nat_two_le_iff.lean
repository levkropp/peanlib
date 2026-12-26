import RootRoundingReplay

namespace V2Proof_v2_nat_two_le_iff
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
= 3 0
imp 11 7
= 3 1
imp 13 7
imp 14 7
imp 12 15
imp 16 7
imp 10 17
imp 17 10
imp 19 7
imp 18 20
imp 21 7
all 22"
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
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
v n3
+ 49 1
= 50 17
imp 51 44
all 52
imp 53 44
= 25 5
imp 55 44
all 56
imp 57 44
= 50 5
imp 59 44
all 60
imp 61 44
imp 58 62
imp 54 63
all 64
all 65
all 66
= 7 5
imp 68 44
all 69
imp 70 44
imp 71 44
all 72
= 1 0
imp 74 44
s 1
= 5 76
imp 77 44
all 78
imp 79 44
imp 75 80
all 81
= 5 1
imp 83 44
s 17
+ 85 1
= 86 5
imp 87 44
all 88
imp 89 44
imp 84 90
imp 58 91
all 92
all 93
s 0
= 1 95
imp 96 44
imp 97 44
imp 75 98
imp 99 44
s 95
+ 101 1
= 102 5
imp 103 44
all 104
imp 105 44
imp 100 106
imp 106 100
hyp
+ 95 1
= 110 0
imp 111 44
all 112
imp 113 44
spec 72 0 109
= 102 0
imp 116 44
all 117
imp 118 44
= 110 101
imp 120 44
all 121
imp 122 44
= 110 5
imp 124 44
all 125
imp 126 44
imp 106 127
imp 123 128
= 110 17
imp 130 44
all 131
imp 132 44
imp 58 127
imp 133 134
all 135
spec 66 95 109
spec 136 101 137
spec 129 0 138
+ 95 95
= 140 101
spec 121 95 109
= 1 101
= 1 140
= 140 1
+ 95 0
s 146
= 147 76
add0 95
law 149
refl 147
law 151
subst 148 146 95 150 152
addS 95 0
law 154
subst 145 147 101 153 155
refl 140
law 157
subst 144 140 101 156 158
refl 101
law 160
subst 143 101 140 159 161
mp 141 142 162
intro 163
mp 123 139 164
subst 106 1 0 109 109
mp 119 165 166
mp 114 115 167
intro 168
mp 75 109 169
= 102 95
imp 171 44
all 172
imp 173 44
spec 72 95 109
= 102 101
imp 176 44
all 177
imp 178 44
imp 106 106
imp 179 180
= 102 17
imp 182 44
all 183
imp 184 44
imp 58 106
imp 185 186
all 187
spec 66 101 109
spec 188 101 189
spec 181 95 190
+ 101 0
= 192 101
spec 177 0 109
= 192 1
+ 140 0
add0 140
law 197
+ 1 0
= 192 199
refl 192
law 201
subst 200 101 140 159 202
subst 195 196 140 198 203
subst 195 140 101 162 204
mp 193 194 205
intro 206
mp 179 191 207
subst 106 1 95 109 109
mp 174 208 209
mp 174 175 210
intro 211
mp 97 170 212
intro 213
intro 214
mp 108 109 215
= 95 1
imp 217 44
imp 218 106
imp 127 219
spec 93 95 109
spec 220 1 221
= 0 1
imp 223 44
imp 224 127
imp 47 225
spec 93 0 109
spec 226 1 227
spec 47 1 109
mp 47 228 229
mp 75 109 109
intro 231
intro 232
mp 99 109 233
intro 234
dne 235
refl 0
law 237
subst 74 0 1 109 238
mp 74 236 239
intro 240
mp 224 230 241
mp 127 222 242
mp 97 109 109
intro 244
intro 245
mp 99 109 246
intro 247
dne 248
refl 95
law 250
subst 96 95 1 109 251
mp 96 249 252
intro 253
mp 218 243 254
intro 255
mp 107 216 256
intro 257
gen 258
intro 259
s 49
+ 261 1
= 262 17
imp 263 44
all 264
imp 265 44
spec 81 1 109
mp 75 267 109
v n4
s 269
+ 270 1
= 271 49
imp 272 44
all 273
imp 274 44
spec 273 1 109
+ 270 5
= 277 1
+ 49 5
= 1 49
+ 269 17
= 1 281
refl 279
law 283
subst 282 279 17 109 284
refl 17
law 286
subst 280 17 279 285 287
+ 269 1
= 277 289
= 1 17
refl 5
law 292
subst 291 5 76 109 293
+ 1 49
+ 95 295
+ 49 76
+ 269 6
= 1 298
= 298 1
+ 49 110
+ 95 5
+ 269 302
= 303 1
+ 95 50
+ 269 5
+ 95 306
= 307 110
+ 1 269
= 289 309
spec 15 49 109
spec 310 1 311
refl 305
law 313
subst 308 50 295 312 314
+ 269 110
+ 95 289
= 316 317
v n5
+ 319 8
+ 319 1
+ 5 321
= 320 322
all 323
spec 29 49 109
spec 324 95 325
spec 318 1 326
subst 304 305 296 315 327
= 298 289
= 6 1
+ 1 95
spec 15 1 109
spec 14 95 332
+ 5 95
= 1 334
= 334 1
s 199
+ 5 0
s 338
= 339 76
add0 1
law 341
refl 337
law 343
subst 340 199 1 342 344
addS 1 0
law 346
subst 336 337 76 345 347
refl 331
law 349
subst 335 331 76 348 350
subst 330 331 110 333 351
refl 297
law 353
subst 329 76 110 352 354
subst 300 301 296 328 355
subst 299 297 296 356 354
+ 95 49
+ 358 1
+ 95 269
+ 360 5
= 361 1
+ 360 1
= 363 317
+ 302 1
+ 95 8
= 365 366
all 367
spec 23 95 109
spec 368 49 369
spec 364 1 370
subst 362 305 296 315 371
= 277 13
= 270 1
+ 49 95
spec 310 95 311
+ 269 95
= 1 377
= 377 1
+ 49 0
s 380
+ 269 0
s 382
= 383 76
add0 49
law 385
refl 381
law 387
subst 384 380 49 386 388
addS 49 0
law 390
subst 379 381 261 389 391
refl 375
law 393
subst 378 375 261 392 394
subst 374 375 358 376 395
refl 262
law 397
subst 373 261 358 396 398
subst 278 359 296 372 399
subst 278 296 297 357 400
subst 290 76 5 294 401
subst 278 279 17 288 402
mp 263 276 403
intro 404
mp 275 109 405
intro 406
gen 407
mp 79 268 408
intro 409
dne 410
mp 266 109 411
intro 412
= 49 1
= 49 50
= 1 5
refl 1
law 417
subst 416 1 0 109 418
= 1 380
+ 17 0
add0 17
law 422
refl 421
law 424
subst 420 421 17 423 425
subst 415 0 1 419 426
subst 414 25 5 109 427
mp 32 109 428
intro 429
dne 430
mp 266 109 431
intro 432
mp 75 413 433
intro 434
dne 435
mp 266 109 436
intro 437
gen 438
mp 57 109 439
intro 440
dne 441
intro 442
intro 443
gen 444
gen 445
mp 94 260 446
intro 447
= 76 0
imp 449 44
= 6 76
imp 451 44
all 452
imp 453 44
imp 450 454
imp 81 455
all 456
= 0 0
imp 458 44
= 0 76
imp 460 44
all 461
imp 462 44
imp 459 463
ind 81
mp 458 109 238
intro 466
dne 467
intro 468
mp 464 465 469
= 76 76
spec 452 1 109
refl 76
law 473
mp 471 472 474
intro 475
intro 476
intro 477
gen 478
mp 457 470 479
mp 82 448 480
intro 481
nz 1
law 483
+ 5 76
= 485 338
+ 1 6
= 487 199
= 6 0
imp 488 489
+ 1 85
= 491 13
= 85 5
imp 492 493
all 494
spec 41 76 109
spec 495 0 496
spec 490 5 497
+ 17 6
= 499 1
+ 85 5
= 501 1
= 1 421
add0 5
law 504
refl 338
law 506
subst 503 338 5 505 507
subst 502 5 338 508 109
+ 95 13
= 1 501
+ 95 17
+ 512 5
= 513 1
+ 95 18
= 515 110
= 25 37
spec 15 5 109
spec 517 1 518
refl 366
law 520
subst 516 8 13 519 521
+ 512 1
+ 95 25
= 523 524
spec 368 5 369
spec 525 1 526
subst 514 366 510 522 527
= 501 13
= 85 1
spec 517 95 518
+ 17 95
= 1 532
= 532 1
s 421
= 535 76
refl 339
law 537
subst 536 338 5 505 538
addS 5 0
law 540
subst 534 339 6 539 541
refl 334
law 543
subst 533 334 6 542 544
subst 530 334 302 531 545
refl 7
law 547
subst 529 6 302 546 548
subst 502 365 510 528 549
subst 511 7 510 550 548
+ 5 110
+ 17 302
= 553 1
+ 17 110
= 555 524
+ 49 8
+ 5 50
= 557 558
all 559
spec 29 5 109
spec 560 95 561
spec 556 1 562
subst 554 366 510 522 563
= 499 25
refl 485
law 566
subst 565 76 110 352 567
subst 500 552 510 564 568
subst 500 510 7 551 569
subst 500 7 338 509 570
mp 486 498 571
mp 449 484 572
mp 44 109 573
intro 574
gen 575
mp 70 109 576
intro 577
dne 578
intro 579
gen 580
mp 73 482 581
intro 582
= 289 17
imp 584 44
all 585
imp 586 44
= 321 49
imp 588 44
all 589
imp 590 44
+ 269 8
= 592 17
spec 589 8 109
+ 319 18
= 595 1
= 1 306
refl 50
law 598
subst 597 50 17 109 599
subst 280 17 50 600 287
= 595 13
= 1 269
+ 319 17
= 1 604
refl 306
law 606
subst 605 306 49 109 607
refl 49
law 609
subst 603 49 306 608 610
+ 5 269
+ 1 612
+ 306 1
+ 604 5
= 1 615
= 615 1
+ 612 1
+ 17 319
+ 619 5
= 620 1
+ 5 309
spec 560 1 561
spec 27 269 623
+ 5 289
+ 319 5
+ 17 626
= 627 25
+ 1 319
= 321 629
spec 15 269 109
spec 630 1 631
refl 625
law 633
subst 628 289 309 632 634
+ 619 1
+ 17 321
= 636 637
+ 279 1
= 639 557
all 640
spec 23 5 109
spec 641 269 642
spec 638 1 643
subst 621 625 622 635 644
subst 621 622 613 624 645
= 615 13
spec 630 5 631
refl 614
law 649
subst 647 306 612 648 650
subst 617 618 613 646 651
subst 616 614 613 652 650
+ 269 13
+ 5 17
+ 319 655
= 656 1
+ 1 306
+ 5 604
= 659 8
refl 658
law 661
subst 660 306 612 648 662
v n6
+ 664 8
+ 664 1
+ 5 666
= 665 667
all 668
spec 29 269 109
spec 669 1 670
spec 323 5 671
subst 657 658 613 663 672
= 595 321
refl 592
law 675
subst 674 8 13 519 676
subst 596 654 613 673 677
subst 596 613 614 653 678
subst 602 306 49 611 679
subst 596 50 17 601 680
mp 593 594 681
intro 682
mp 591 109 683
intro 684
gen 685
mp 53 109 686
intro 687
dne 688
mp 587 109 689
intro 690
gen 691
mp 53 109 692
intro 693
dne 694
intro 695
intro 696
gen 697
gen 698
gen 699
mp 67 583 700
intro 701
spec 45 1 109
spec 3 1 109
mp 3 703 704
intro 705
gen 706
mp 48 702 707
intro 708
= 50 25
= 49 17
imp 710 711
= 289 8
= 269 5
imp 713 714
all 715
spec 35 17 109
spec 716 5 717
spec 712 1 718
= 279 1
+ 5 49
= 721 1
spec 14 5 332
subst 722 13 8 723 109
= 50 295
spec 15 17 109
spec 725 1 726
subst 720 37 8 724 727
mp 31 719 728
intro 729
gen 730
gen 731
gen 732
mp 42 709 733
intro 734
+ 17 76
= 736 485
imp 737 32
imp 33 738
all 739
= 338 199
imp 741 83
ind 33
= 17 1
= 421 1
subst 745 199 1 342 109
subst 744 338 1 746 508
intro 747
mp 742 743 748
s 25
= 750 9
inj 25 8
law 752
s 279
= 754 1
+ 49 6
= 756 1
addS 5 1
law 758
subst 757 485 9 759 109
= 1 756
addS 17 1
law 762
refl 736
law 764
subst 761 736 750 763 765
subst 755 736 9 760 766
mp 751 753 767
mp 31 109 768
intro 769
intro 770
gen 771
mp 740 749 772
gen 773
gen 774
mp 36 735 775
intro 776
+ 49 18
= 778 1
+ 49 17
+ 780 5
= 781 1
+ 655 1
+ 17 49
+ 784 1
+ 17 50
= 785 786
spec 641 17 642
spec 787 1 788
= 781 13
spec 725 5 726
refl 19
law 792
subst 790 18 655 791 793
subst 782 783 26 789 794
= 1 781
+ 780 1
+ 49 25
= 797 798
= 614 592
all 800
spec 23 17 109
spec 801 5 802
spec 799 1 803
subst 796 19 20 804 793
subst 779 19 26 795 805
gen 806
gen 807
gen 808
mp 30 777 809
intro 810
+ 18 76
+ 17 485
= 812 813
imp 21 814
all 815
+ 8 0
+ 5 199
= 817 818
ind 21
+ 18 0
= 821 1
= 18 25
= 1 338
refl 199
law 825
subst 824 199 1 342 826
refl 8
law 828
subst 823 1 199 827 829
add0 8
law 831
subst 822 8 818 830 832
mp 819 820 833
+ 780 6
= 835 1
s 19
s 781
= 838 1
s 20
s 778
= 841 1
+ 17 9
s 18
+ 49 844
= 845 50
= 1 499
subst 847 485 9 759 567
refl 843
law 849
subst 846 9 485 848 850
= 1 845
addS 17 8
law 853
subst 852 843 840 854 850
subst 842 843 813 851 855
= 838 76
refl 837
law 858
subst 857 19 20 109 859
subst 839 840 813 856 860
addS 18 1
law 862
subst 836 837 813 861 863
intro 864
gen 865
mp 816 834 866
gen 867
gen 868
mp 24 811 869
intro 870
+ 76 5
= 485 872
imp 14 873
all 874
= 199 2
ind 14
= 338 1
+ 0 5
= 1 879
refl 2
law 881
subst 880 2 1 704 882
subst 878 1 2 883 342
mp 876 877 884
= 844 1
s 13
+ 6 17
= 1 888
spec 11 1 109
spec 10 5 890
refl 872
law 892
subst 889 872 887 891 893
= 844 76
refl 9
law 896
subst 895 8 13 109 897
subst 886 887 872 894 898
subst 500 9 872 899 759
intro 900
gen 901
mp 875 885 902
gen 903
mp 16 871 904
intro 905
+ 6 76
s 485
= 907 908
imp 10 909
all 910
+ 76 0
= 912 337
ind 10
+ 6 0
= 915 1
subst 451 1 199 827 474
add0 76
law 918
subst 916 76 337 917 919
mp 913 914 920
+ 85 6
= 922 1
s 7
s 501
= 925 1
s 9
s 844
= 928 76
refl 927
law 930
subst 929 9 485 848 931
= 925 76
refl 924
law 934
subst 933 7 9 109 935
subst 926 927 908 932 936
addS 6 1
law 938
subst 923 924 908 937 939
intro 940
gen 941
mp 911 921 942
gen 943
mp 12 906 944
intro 945
+ 0 76
= 947 76
imp 3 948
all 949
+ 0 0
= 951 0
ind 3
add0 0
law 954
mp 952 953 955
+ 0 6
= 957 1
s 2
s 879
= 960 76
refl 959
law 962
subst 961 2 1 109 963
addS 0 1
law 965
subst 958 959 76 964 966
intro 967
gen 968
mp 950 956 969
mp 4 946 970"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → False)) → False)) → ((((((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (((n0 = 0) → False) ∧ ((n0 = (Nat.succ 0)) → False))) ∧ ((((n0 = 0) → False) ∧ ((n0 = (Nat.succ 0)) → False)) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end V2Proof_v2_nat_two_le_iff

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace V2Proof_v2_nat_two_le_iff
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end V2Proof_v2_nat_two_le_iff
