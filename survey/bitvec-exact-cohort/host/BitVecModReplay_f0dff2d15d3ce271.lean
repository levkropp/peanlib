import IntMoreReplays

namespace Replay_bvmod_auto_f0dff2d15d3ce271
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
v n4
v n1
* 1 2
v n0
+ 3 4
= 0 5
v n2
+ 4 7
+ 8 3
+ 0 7
z
* 1 11
+ 10 12
= 9 13
* 4 7
* 2 7
* 1 16
+ 15 17
* 0 7
+ 19 12
= 18 20
bot
imp 21 22
imp 14 23
imp 24 22
imp 6 25
all 26
all 27
all 28
all 29
all 30"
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
* 18 1
+ 46 35
= 52 53
all 54
all 55
all 56
* 45 1
* 17 35
= 58 59
all 60
all 61
all 62
* 1 17
v n4
* 5 17
* 65 66
+ 64 67
v n3
* 69 17
* 65 0
+ 70 71
= 68 72
+ 1 17
* 65 5
+ 74 75
+ 69 17
+ 77 71
= 76 78
hyp
+ 5 69
v n5
* 82 17
+ 81 83
= 84 1
+ 75 1
+ 86 17
+ 83 5
+ 88 69
= 89 1
+ 65 69
= 91 1
+ 17 69
* 82 0
+ 91 94
= 1 95
= 95 1
+ 93 0
add0 93
law 99
+ 93 71
+ 69 65
+ 102 94
+ 102 1
= 103 104
mul0 65
law 106
refl 101
law 108
subst 105 71 0 107 109
+ 1 94
= 95 111
+ 65 1
+ 1 65
= 113 114
spec 15 69 80
spec 115 17 116
refl 78
law 118
subst 112 77 93 117 119
subst 97 101 98 110 120
subst 97 98 93 100 121
subst 96 78 93 122 119
subst 92 93 78 123 117
+ 1 69
= 89 125
= 1 65
refl 69
law 128
subst 127 69 86 80 129
refl 87
law 131
subst 126 86 69 130 132
subst 90 77 78 124 133
* 5 65
+ 135 17
+ 1 136
= 1 89
+ 1 135
+ 139 17
* 17 82
+ 5 141
+ 142 1
+ 141 1
+ 5 144
= 143 145
spec 23 1 80
spec 22 135 147
spec 146 17 148
= 88 1
+ 135 1
+ 1 141
= 144 152
spec 15 135 80
spec 153 1 154
= 88 13
* 82 1
* 1 82
= 157 158
spec 42 65 80
spec 159 5 160
refl 86
law 162
subst 156 75 135 161 163
subst 150 151 139 155 164
subst 126 86 139 165 132
subst 90 140 137 149 166
subst 138 87 137 167 132
+ 74 135
+ 81 141
= 170 1
+ 17 135
+ 1 172
+ 69 141
+ 5 174
= 175 8
+ 69 1
= 177 125
spec 15 17 80
spec 178 135 179
refl 173
law 181
subst 176 172 136 180 182
+ 81 1
+ 5 177
= 184 185
spec 22 17 147
spec 186 135 187
subst 171 173 137 183 188
= 84 184
refl 76
law 191
subst 190 75 135 161 192
subst 85 169 137 189 193
subst 85 137 87 168 194
subst 85 87 78 134 195
mp 79 80 196
* 5 69
* 17 69
* 82 199
+ 198 200
= 201 1
* 86 17
* 88 69
= 204 1
* 65 69
= 206 1
+ 206 94
= 1 208
= 208 1
+ 199 0
add0 199
law 212
+ 199 71
* 69 65
+ 215 94
+ 215 1
= 216 217
refl 214
law 219
subst 218 71 0 107 220
= 208 111
* 65 1
* 1 65
= 223 224
spec 42 69 80
spec 225 17 226
refl 72
law 228
subst 222 70 199 227 229
subst 210 214 211 221 230
subst 210 211 199 213 231
subst 209 72 199 232 229
subst 207 199 72 233 227
* 1 69
= 204 235
refl 203
law 237
subst 236 86 69 130 238
subst 205 70 72 234 239
* 17 65
* 5 241
+ 64 242
= 1 204
* 139 17
* 142 69
= 246 1
* 135 17
+ 64 248
* 141 69
+ 198 250
+ 198 1
= 251 252
= 250 1
* 65 17
* 5 255
* 82 69
* 17 257
= 258 46
spec 159 17 160
refl 256
law 261
subst 259 255 241 260 262
* 141 1
* 17 157
= 264 265
* 69 5
* 267 1
* 69 35
= 268 269
all 270
spec 62 5 80
spec 271 65 272
spec 266 17 273
subst 254 256 242 263 274
refl 249
law 276
subst 253 248 242 275 277
* 142 1
+ 35 264
= 279 280
spec 56 1 80
spec 55 135 282
spec 281 17 283
subst 247 249 243 278 284
subst 236 86 139 165 238
subst 205 245 243 285 286
subst 244 203 243 287 238
= 201 252
= 200 1
* 75 17
* 83 69
= 292 235
refl 291
law 294
subst 293 75 135 161 295
= 1 292
* 83 1
* 82 46
= 298 299
v n6
* 301 5
* 302 1
* 301 35
= 303 304
all 305
spec 62 65 80
spec 306 5 307
spec 300 17 308
subst 297 291 67 309 295
subst 290 291 248 296 310
subst 290 248 256 274 311
subst 290 256 242 263 312
refl 68
law 314
subst 289 67 242 313 315
subst 202 243 203 288 316
subst 202 203 72 240 317
mp 73 197 318
intro 319
intro 320
gen 321
gen 322
gen 323
gen 324
gen 325
intro 326
s 1
* 45 328
* 5 328
* 17 330
= 329 331
imp 60 332
all 333
* 35 0
* 1 0
* 5 336
= 335 337
ind 60
* 45 0
= 340 1
= 0 1
* 5 0
* 17 0
= 344 46
= 1 343
mul0 1
law 347
refl 336
law 349
subst 346 336 0 348 350
refl 343
law 352
subst 345 0 336 351 353
= 1 344
mul0 5
law 356
subst 355 343 0 357 353
subst 342 343 337 354 358
mul0 35
law 360
subst 341 0 337 359 361
mp 338 339 362
* 70 6
= 364 1
+ 58 45
* 70 5
+ 367 70
= 368 1
+ 59 45
* 69 45
+ 371 70
= 372 1
+ 35 5
* 17 374
+ 45 17
* 69 376
* 69 1
= 377 378
* 17 6
= 1 380
mulS 5 1
law 382
refl 330
law 384
subst 381 330 374 383 385
refl 375
law 387
subst 379 374 330 386 388
= 1 377
+ 45 1
* 69 391
+ 371 378
= 392 393
* 65 8
+ 75 223
= 395 396
all 397
spec 50 17 80
spec 398 35 399
spec 394 5 400
subst 390 375 370 401 388
subst 373 375 331 389 402
+ 1 70
= 368 404
refl 366
law 406
subst 405 58 59 80 407
subst 369 370 331 403 408
mulS 45 1
law 410
subst 365 366 331 409 411
intro 412
gen 413
mp 334 363 414
gen 415
gen 416
mp 63 327 417
intro 418
* 77 5
= 420 1
* 1 18
* 5 77
= 423 1
+ 64 40
+ 198 66
= 426 1
+ 46 40
+ 267 66
+ 267 1
= 429 430
spec 42 1 80
spec 41 5 432
refl 428
law 434
subst 431 40 35 433 435
+ 1 66
= 426 437
spec 41 17 432
refl 425
law 440
subst 438 64 46 439 441
subst 427 428 53 436 442
* 5 177
+ 198 35
= 444 445
spec 50 1 80
spec 49 17 447
spec 446 5 448
subst 424 425 53 443 449
* 77 1
* 1 77
= 451 452
spec 42 18 80
spec 453 1 454
subst 421 422 53 450 455
gen 456
gen 457
gen 458
mp 57 419 459
intro 460
+ 5 328
* 17 462
* 17 328
+ 45 464
= 463 465
imp 48 466
all 467
+ 1 0
* 5 469
+ 35 343
= 470 471
ind 48
+ 5 0
* 17 474
= 475 1
= 45 1
+ 35 0
+ 45 0
= 479 391
refl 478
law 481
subst 480 0 343 358 482
= 1 479
add0 35
law 485
subst 484 478 35 486 482
subst 477 478 471 483 487
= 475 46
add0 1
law 490
refl 470
law 492
subst 489 469 1 491 493
subst 476 35 471 488 494
mp 472 473 495
+ 17 6
* 69 497
= 498 1
* 17 9
s 18
* 69 501
= 502 1
+ 44 17
* 69 18
+ 505 69
= 506 1
+ 47 17
+ 70 267
+ 509 69
= 510 1
+ 46 17
+ 45 512
+ 267 69
+ 70 514
+ 70 1
= 515 516
* 69 6
= 1 518
mulS 17 1
law 520
refl 464
law 522
subst 519 464 512 521 523
refl 513
law 525
subst 517 512 464 524 526
+ 509 1
+ 70 430
= 528 529
+ 206 5
+ 531 1
+ 206 8
= 532 533
all 534
spec 23 45 80
spec 535 46 536
spec 530 17 537
subst 511 513 465 527 538
= 506 125
refl 504
law 541
subst 540 44 47 80 542
subst 507 508 465 539 543
mulS 17 8
law 545
subst 503 504 465 544 546
= 498 378
addS 5 1
law 549
refl 463
law 551
subst 548 462 9 550 552
subst 499 500 465 547 553
intro 554
gen 555
mp 468 496 556
gen 557
gen 558
mp 51 461 559
intro 560
* 328 5
= 330 562
imp 41 563
all 564
= 336 31
ind 41
= 343 1
* 0 5
= 1 569
spec 32 1 80
refl 31
law 572
subst 570 31 0 571 573
subst 568 0 31 574 348
mp 566 567 575
= 380 1
= 376 1
+ 40 5
* 6 17
= 1 580
spec 38 1 80
spec 37 5 582
refl 562
law 584
subst 581 562 579 583 585
= 376 74
refl 374
law 588
subst 587 35 40 80 589
subst 578 579 562 586 590
subst 577 374 562 591 383
intro 592
gen 593
mp 565 576 594
gen 595
mp 43 561 596
intro 597
* 6 328
+ 330 328
= 599 600
imp 37 601
all 602
* 328 0
+ 336 0
= 604 605
ind 37
* 6 0
= 608 1
+ 343 0
= 1 610
add0 336
law 612
refl 605
law 614
subst 611 605 336 613 615
subst 342 336 605 616 351
mul0 328
law 618
subst 609 0 605 617 619
mp 606 607 620
s 17
* 622 6
= 623 1
+ 34 6
* 622 5
+ 626 622
= 627 1
+ 36 6
+ 45 5
+ 630 622
= 631 1
+ 36 5
s 633
+ 630 17
s 635
= 636 1
+ 374 1
s 638
+ 376 5
s 640
= 641 1
+ 374 328
+ 376 6
+ 1 6
= 644 645
refl 643
law 647
subst 646 374 330 386 648
= 1 644
addS 374 1
law 651
subst 650 643 639 652 648
subst 642 643 600 649 653
= 636 328
+ 630 1
+ 391 5
= 656 657
+ 70 5
+ 659 1
+ 516 5
= 660 661
all 662
spec 29 35 80
spec 663 1 664
spec 658 5 665
refl 634
law 667
subst 655 633 638 666 668
subst 637 639 600 654 669
addS 36 5
law 671
subst 632 634 600 670 672
+ 1 622
= 627 674
refl 625
law 676
subst 675 34 36 80 677
subst 628 629 600 673 678
mulS 6 1
law 680
subst 624 625 600 679 681
intro 682
gen 683
mp 603 621 684
gen 685
mp 39 598 686
intro 687
* 0 328
= 689 0
imp 32 690
all 691
* 0 0
= 693 0
ind 32
mul0 0
law 696
mp 694 695 697
* 0 6
= 699 1
+ 31 0
+ 569 0
= 702 1
add0 31
law 704
subst 703 31 0 80 705
mulS 0 1
law 707
subst 700 701 0 706 708
intro 709
gen 710
mp 692 698 711
mp 33 688 712
intro 713
+ 77 5
= 715 1
+ 69 18
= 717 1
+ 17 13
+ 69 5
+ 720 17
= 1 721
+ 720 1
+ 69 8
= 723 724
+ 65 5
+ 726 1
+ 65 8
= 727 728
all 729
spec 23 17 80
spec 730 1 731
spec 725 5 732
refl 26
law 734
subst 722 26 719 733 735
= 717 177
= 25 74
spec 15 5 80
spec 738 1 739
refl 20
law 741
subst 737 8 13 740 742
subst 718 719 26 736 743
+ 77 1
+ 69 25
= 745 746
spec 730 5 731
spec 747 1 748
subst 716 20 26 744 749
gen 750
gen 751
gen 752
mp 30 714 753
intro 754
+ 18 328
+ 17 462
= 756 757
imp 21 758
all 759
+ 8 0
+ 5 469
= 761 762
ind 21
+ 18 0
= 765 1
= 18 25
= 1 474
refl 469
law 769
subst 768 469 1 491 770
refl 8
law 772
subst 767 1 469 771 773
add0 8
law 775
subst 766 8 762 774 776
mp 763 764 777
+ 77 6
= 779 1
s 19
s 715
= 782 1
s 20
s 717
= 785 1
+ 17 9
+ 69 501
= 788 177
= 1 497
refl 462
law 791
subst 790 462 9 550 792
refl 787
law 794
subst 789 9 462 793 795
= 1 788
addS 17 8
law 798
subst 797 787 784 799 795
subst 786 787 757 796 800
= 782 328
refl 781
law 803
subst 802 19 20 80 804
subst 783 784 757 801 805
addS 18 1
law 807
subst 780 781 757 806 808
intro 809
gen 810
mp 760 778 811
gen 812
gen 813
mp 24 755 814
intro 815
+ 328 5
= 462 817
imp 14 818
all 819
= 469 2
ind 14
= 474 1
+ 0 5
= 1 824
spec 3 1 80
refl 2
law 827
subst 825 2 1 826 828
subst 823 1 2 829 491
mp 821 822 830
= 497 1
= 501 1
s 13
+ 6 17
= 1 835
spec 11 1 80
spec 10 5 837
refl 817
law 839
subst 836 817 834 838 840
= 501 328
refl 9
law 843
subst 842 8 13 80 844
subst 833 834 817 841 845
subst 832 9 817 846 550
intro 847
gen 848
mp 820 831 849
gen 850
mp 16 816 851
intro 852
+ 6 328
s 462
= 854 855
imp 10 856
all 857
+ 328 0
s 469
= 859 860
ind 10
+ 6 0
= 863 1
= 6 328
refl 328
law 866
subst 865 1 469 771 867
add0 328
law 869
subst 864 328 860 868 870
mp 861 862 871
+ 622 6
= 873 1
s 7
+ 622 5
s 876
= 877 1
s 9
s 501
= 880 328
refl 879
law 882
subst 881 9 462 793 883
= 877 328
refl 875
law 886
subst 885 7 9 80 887
subst 878 879 855 884 888
addS 6 1
law 890
subst 874 875 855 889 891
intro 892
gen 893
mp 858 872 894
gen 895
mp 12 853 896
intro 897
+ 0 328
= 899 328
imp 3 900
all 901
+ 0 0
= 903 0
ind 3
add0 0
law 906
mp 904 905 907
+ 0 6
= 909 1
s 2
s 824
= 912 328
refl 911
law 914
subst 913 2 1 80 915
addS 0 1
law 917
subst 910 911 328 916 918
intro 919
gen 920
mp 902 908 921
mp 4 898 922"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n1 = ((n0 * n3) + n4)) → (((((n4 + n2) + (n0 * n3)) = ((n1 + n2) + (n0 * 0))) → ((((n4 * n2) + (n0 * (n3 * n2))) = ((n1 * n2) + (n0 * 0))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n1 = ((n0 * n3) + n4)) → ((((n4 + n2) + (n0 * n3)) = ((n1 + n2) + (n0 * 0))) ∧ (((n4 * n2) + (n0 * (n3 * n2))) = ((n1 * n2) + (n0 * 0)))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_bvmod_auto_f0dff2d15d3ce271
