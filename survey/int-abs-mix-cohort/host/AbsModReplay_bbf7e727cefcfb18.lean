import IntMoreReplays

namespace Replay_absmod_auto_bbf7e727cefcfb18
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
z
v n1
* 1 2
s 1
s 4
v n0
* 5 6
+ 3 7
+ 1 8
+ 0 9
* 5 2
* 1 6
+ 11 12
+ 0 13
+ 1 14
= 10 15
bot
imp 16 17
all 18
imp 19 17
imp 20 17
all 21
imp 22 17
+ 0 8
+ 0 24
+ 1 13
+ 1 26
= 25 27
imp 28 17
all 29
imp 30 17
imp 31 17
all 32
imp 33 17
imp 34 17
imp 23 35
imp 36 17
all 37"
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
s 0
* 34 1
= 35 1
all 36
* 6 1
* 5 1
+ 39 1
= 38 40
all 41
all 42
* 1 5
= 39 44
all 45
all 46
* 17 8
* 17 5
* 17 1
+ 49 50
= 48 51
all 52
all 53
all 54
* 18 1
+ 50 39
= 56 57
all 58
all 59
all 60
* 0 5
s 34
* 63 1
+ 62 64
+ 17 65
+ 17 66
* 63 5
+ 68 31
+ 0 69
+ 0 70
= 67 71
bot
imp 72 73
all 74
imp 75 73
imp 76 73
all 77
imp 78 73
+ 0 65
+ 17 80
+ 17 69
+ 0 82
= 81 83
imp 84 73
all 85
imp 86 73
imp 87 73
all 88
imp 89 73
hyp
* 0 0
+ 92 64
+ 0 93
+ 5 94
* 63 0
+ 96 31
+ 5 97
+ 0 98
= 95 99
imp 100 73
all 101
imp 102 73
spec 88 0 91
+ 92 96
+ 0 105
+ 1 106
+ 96 92
+ 1 108
+ 0 109
= 107 110
spec 101 0 91
+ 5 106
= 113 1
+ 5 108
+ 0 115
= 1 116
= 116 1
spec 3 1 91
= 116 2
= 115 1
+ 1 0
add0 1
law 123
= 115 8
= 108 1
+ 0 0
add0 0
law 128
+ 0 92
= 130 2
mul0 0
law 132
refl 130
law 134
subst 131 92 0 133 135
+ 1 92
= 108 137
= 96 1
+ 34 34
* 140 0
mul0 140
law 142
* 1 0
= 96 144
= 1 140
= 140 1
+ 34 0
s 148
s 1
= 149 150
add0 34
law 152
refl 149
law 154
subst 151 148 34 153 155
addS 34 0
law 157
subst 147 149 63 156 158
refl 140
law 160
subst 146 140 63 159 161
refl 96
law 163
subst 145 63 140 162 164
subst 139 141 0 143 165
refl 108
law 167
subst 138 96 0 166 168
subst 126 130 127 136 169
subst 126 127 0 129 170
refl 109
law 172
subst 125 108 0 171 173
subst 121 122 1 124 174
refl 110
law 176
subst 120 109 1 175 177
subst 118 2 1 119 178
subst 117 110 1 179 177
= 113 8
= 106 1
= 106 2
= 105 1
+ 0 96
= 185 2
refl 185
law 187
subst 186 96 0 166 188
+ 1 96
= 105 190
refl 105
law 192
subst 191 92 0 133 193
subst 184 185 127 189 194
subst 184 127 0 129 195
refl 106
law 197
subst 183 105 0 196 198
subst 182 127 0 129 199
refl 107
law 201
subst 181 106 0 200 202
subst 114 122 1 124 203
subst 114 1 110 180 204
mp 111 112 205
intro 206
mp 103 104 207
intro 208
mp 90 91 209
+ 5 65
+ 5 211
= 212 71
imp 213 73
all 214
imp 215 73
spec 77 1 91
+ 31 96
+ 1 218
+ 1 219
+ 64 92
+ 0 221
+ 0 222
= 220 223
spec 214 0 91
+ 62 96
+ 5 226
+ 5 227
= 228 1
+ 1 1
+ 68 92
+ 0 231
+ 0 232
= 1 233
= 233 1
+ 0 230
spec 3 230 91
= 233 2
= 232 1
= 232 2
= 231 1
+ 230 0
add0 230
law 243
+ 230 92
+ 5 5
+ 246 92
+ 246 1
= 247 248
refl 245
law 250
subst 249 92 0 133 251
= 231 137
= 68 1
* 140 1
* 140 5
= 256 1
+ 35 35
* 34 5
+ 259 259
= 260 1
+ 1 35
+ 5 259
= 263 8
spec 36 1 91
refl 262
law 266
subst 264 35 1 265 267
+ 1 259
= 260 269
refl 258
law 271
subst 270 35 1 265 272
subst 261 262 230 268 273
= 255 258
+ 34 5
* 276 1
+ 35 39
= 277 278
all 279
spec 60 34 91
spec 280 34 281
spec 275 1 282
subst 257 258 230 274 283
= 68 44
refl 64
law 286
subst 285 63 140 162 287
subst 254 255 230 284 288
refl 221
law 290
subst 253 64 230 289 291
subst 241 245 242 252 292
subst 241 242 230 244 293
refl 222
law 295
subst 240 221 230 294 296
subst 239 236 230 237 297
refl 223
law 299
subst 238 222 230 298 300
subst 235 236 230 237 301
subst 234 223 230 302 300
= 228 8
= 227 1
= 227 8
= 226 1
= 226 190
spec 32 1 91
refl 218
law 310
subst 308 31 0 309 311
subst 307 185 127 189 312
subst 307 127 0 129 313
refl 219
law 315
subst 306 218 0 314 316
subst 305 122 1 124 317
refl 220
law 319
subst 304 219 1 318 320
subst 229 230 223 303 321
mp 224 225 322
intro 323
mp 216 217 324
intro 325
mp 79 210 326
intro 327
gen 328
intro 329
v n3
+ 331 17
* 332 5
= 333 1
* 1 18
* 5 332
= 336 1
* 1 17
+ 338 44
* 5 331
* 5 17
+ 340 341
= 342 1
+ 50 44
* 331 5
+ 345 341
+ 345 1
= 346 347
spec 46 1 91
spec 45 5 349
refl 344
law 351
subst 348 44 39 350 352
+ 1 341
= 342 354
spec 45 17 349
refl 339
law 357
subst 355 338 50 356 358
subst 343 344 57 353 359
+ 331 1
* 5 361
+ 340 39
= 362 363
spec 54 1 91
spec 53 17 365
spec 364 5 366
subst 337 339 57 360 367
* 332 1
* 1 332
= 369 370
spec 46 18 91
spec 371 1 372
subst 334 335 57 368 373
gen 374
gen 375
gen 376
mp 61 330 377
intro 378
+ 5 150
* 17 380
* 17 150
+ 49 382
= 381 383
imp 52 384
all 385
* 5 122
* 5 0
+ 39 388
= 387 389
ind 52
+ 5 0
* 17 392
= 393 1
= 49 1
+ 39 0
+ 49 0
+ 49 1
= 397 398
* 17 0
= 1 400
mul0 5
law 402
refl 388
law 404
subst 401 388 0 403 405
refl 396
law 407
subst 399 0 388 406 408
= 1 397
add0 39
law 411
subst 410 396 39 412 408
subst 395 396 389 409 413
= 393 50
refl 387
law 416
subst 415 122 1 124 417
subst 394 39 389 414 418
mp 390 391 419
+ 17 6
* 331 421
= 422 1
* 17 9
s 18
* 331 425
= 426 1
+ 48 17
* 331 18
+ 429 331
= 430 1
+ 51 17
* 331 17
+ 433 345
+ 434 331
= 435 1
+ 50 17
+ 49 437
+ 345 331
+ 433 439
+ 433 1
= 440 441
* 331 6
= 1 443
mulS 17 1
law 445
refl 382
law 447
subst 444 382 437 446 448
refl 438
law 450
subst 442 437 382 449 451
+ 434 1
+ 433 347
= 453 454
v n4
* 456 331
+ 457 5
+ 458 1
+ 457 8
= 459 460
all 461
spec 23 49 91
spec 462 50 463
spec 455 17 464
subst 436 438 383 452 465
+ 1 331
= 430 467
refl 428
law 469
subst 468 48 51 91 470
subst 431 432 383 466 471
mulS 17 8
law 473
subst 427 428 383 472 474
* 331 1
= 422 476
addS 5 1
law 478
refl 381
law 480
subst 477 380 9 479 481
subst 423 424 383 475 482
intro 483
gen 484
mp 386 420 485
gen 486
gen 487
mp 55 379 488
intro 489
* 5 150
* 150 5
= 491 492
imp 45 493
all 494
= 144 31
ind 45
= 388 1
= 1 62
refl 31
law 500
subst 499 31 0 309 501
mul0 1
law 503
subst 498 0 31 502 504
mp 496 497 505
* 17 6
= 507 1
+ 39 5
+ 49 17
= 510 1
+ 44 5
* 6 17
= 1 513
spec 42 1 91
spec 41 5 515
refl 492
law 517
subst 514 492 512 516 518
+ 1 17
= 510 520
refl 509
law 522
subst 521 39 44 91 523
subst 511 512 492 519 524
mulS 5 1
law 526
subst 508 509 492 525 527
intro 528
gen 529
mp 495 506 530
gen 531
mp 47 490 532
intro 533
* 6 150
+ 491 150
= 535 536
imp 41 537
all 538
* 150 0
+ 144 0
= 540 541
ind 41
* 6 0
= 544 1
= 0 1
+ 388 0
= 1 547
add0 144
law 549
refl 541
law 551
subst 548 541 144 550 552
= 1 388
refl 144
law 555
subst 554 144 0 504 556
subst 546 144 541 553 557
mul0 150
law 559
subst 545 0 541 558 560
mp 542 543 561
s 17
* 563 6
= 564 1
+ 38 6
* 563 5
+ 567 563
= 568 1
+ 40 6
+ 49 5
+ 571 563
= 572 1
+ 40 5
s 574
+ 571 17
s 576
= 577 1
+ 509 1
s 579
+ 510 5
s 581
= 582 1
+ 509 150
+ 510 6
+ 1 6
= 585 586
= 1 507
refl 491
law 589
subst 588 491 509 527 590
refl 584
law 592
subst 587 509 491 591 593
= 1 585
addS 509 1
law 596
subst 595 584 580 597 593
subst 583 584 536 594 598
= 577 150
+ 571 1
+ 398 5
= 601 602
+ 433 5
+ 604 1
+ 441 5
= 605 606
all 607
spec 29 39 91
spec 608 1 609
spec 603 5 610
refl 575
law 612
subst 600 574 579 611 613
subst 578 580 536 599 614
addS 40 5
law 616
subst 573 575 536 615 617
+ 1 563
= 568 619
refl 566
law 621
subst 620 38 40 91 622
subst 569 570 536 618 623
mulS 6 1
law 625
subst 565 566 536 624 626
intro 627
gen 628
mp 539 562 629
gen 630
mp 43 534 631
intro 632
* 34 150
= 634 150
imp 36 635
all 636
* 34 0
= 638 0
ind 36
mul0 34
law 641
mp 639 640 642
* 34 6
= 644 1
+ 35 34
+ 259 34
= 647 1
+ 35 0
s 649
+ 259 0
s 651
= 652 1
s 35
s 259
= 655 150
refl 654
law 657
subst 656 35 1 91 658
= 652 150
add0 35
law 661
refl 650
law 663
subst 660 649 35 662 664
subst 653 654 150 659 665
addS 35 0
law 667
subst 648 650 150 666 668
mulS 34 1
law 670
subst 645 646 150 669 671
intro 672
gen 673
mp 637 643 674
mp 37 633 675
intro 676
* 0 150
= 678 0
imp 32 679
all 680
= 92 0
ind 32
mp 682 683 133
* 0 6
= 685 1
+ 31 0
+ 62 0
= 688 1
add0 31
law 690
subst 689 31 0 91 691
mulS 0 1
law 693
subst 686 687 0 692 694
intro 695
gen 696
mp 681 684 697
mp 33 677 698
intro 699
+ 332 5
= 701 1
+ 331 18
= 703 1
+ 17 13
+ 331 5
+ 706 17
= 1 707
+ 706 1
+ 331 8
= 709 710
+ 456 5
+ 712 1
+ 456 8
= 713 714
all 715
spec 23 17 91
spec 716 1 717
spec 711 5 718
refl 26
law 720
subst 708 26 705 719 721
= 703 361
= 25 520
spec 15 5 91
spec 724 1 725
refl 20
law 727
subst 723 8 13 726 728
subst 704 705 26 722 729
+ 332 1
+ 331 25
= 731 732
spec 716 5 717
spec 733 1 734
subst 702 20 26 730 735
gen 736
gen 737
gen 738
mp 30 700 739
intro 740
+ 18 150
+ 17 380
= 742 743
imp 21 744
all 745
+ 8 0
+ 5 122
= 747 748
ind 21
+ 18 0
= 751 1
= 18 25
= 1 392
refl 122
law 755
subst 754 122 1 124 756
refl 8
law 758
subst 753 1 122 757 759
add0 8
law 761
subst 752 8 748 760 762
mp 749 750 763
+ 332 6
= 765 1
s 19
s 701
= 768 1
s 20
s 703
= 771 1
+ 17 9
+ 331 425
= 774 361
= 1 421
refl 380
law 777
subst 776 380 9 479 778
refl 773
law 780
subst 775 9 380 779 781
= 1 774
addS 17 8
law 784
subst 783 773 770 785 781
subst 772 773 743 782 786
= 768 150
refl 767
law 789
subst 788 19 20 91 790
subst 769 770 743 787 791
addS 18 1
law 793
subst 766 767 743 792 794
intro 795
gen 796
mp 746 764 797
gen 798
gen 799
mp 24 741 800
intro 801
+ 150 5
= 380 803
imp 14 804
all 805
= 122 2
ind 14
= 392 1
+ 0 5
= 1 810
refl 2
law 812
subst 811 2 1 119 813
subst 809 1 2 814 124
mp 807 808 815
= 421 1
= 425 1
s 13
+ 6 17
= 1 820
spec 11 1 91
spec 10 5 822
refl 803
law 824
subst 821 803 819 823 825
= 425 150
refl 9
law 828
subst 827 8 13 91 829
subst 818 819 803 826 830
subst 817 9 803 831 479
intro 832
gen 833
mp 806 816 834
gen 835
mp 16 802 836
intro 837
+ 6 150
s 380
= 839 840
imp 10 841
all 842
+ 150 0
s 122
= 844 845
ind 10
+ 6 0
= 848 1
= 6 150
refl 150
law 851
subst 850 1 122 757 852
add0 150
law 854
subst 849 150 845 853 855
mp 846 847 856
+ 563 6
= 858 1
s 7
+ 563 5
s 861
= 862 1
s 9
s 425
= 865 150
refl 864
law 867
subst 866 9 380 779 868
= 862 150
refl 860
law 871
subst 870 7 9 91 872
subst 863 864 840 869 873
addS 6 1
law 875
subst 859 860 840 874 876
intro 877
gen 878
mp 843 857 879
gen 880
mp 12 838 881
intro 882
+ 0 150
= 884 150
imp 3 885
all 886
= 127 0
ind 3
mp 888 889 129
+ 0 6
= 891 1
s 2
s 810
= 894 150
refl 893
law 896
subst 895 2 1 91 897
addS 0 1
law 899
subst 892 893 150 898 900
intro 901
gen 902
mp 887 890 903
mp 4 883 904"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + (0 + ((0 * n1) + ((Nat.succ (Nat.succ 0)) * n2)))) = (0 + (n0 + (((Nat.succ (Nat.succ 0)) * n1) + (0 * n2))))) → False)) → False) → False)) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + (n0 + ((0 * n1) + ((Nat.succ (Nat.succ 0)) * n2)))) = (0 + (0 + (((Nat.succ (Nat.succ 0)) * n1) + (0 * n2))))) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + (0 + ((0 * n1) + ((Nat.succ (Nat.succ 0)) * n2)))) = (0 + (n0 + (((Nat.succ (Nat.succ 0)) * n1) + (0 * n2))))))) ∧ (∃ n1 : Nat, (∃ n2 : Nat, ((n0 + (n0 + ((0 * n1) + ((Nat.succ (Nat.succ 0)) * n2)))) = (0 + (0 + (((Nat.succ (Nat.succ 0)) * n1) + (0 * n2))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_absmod_auto_bbf7e727cefcfb18
