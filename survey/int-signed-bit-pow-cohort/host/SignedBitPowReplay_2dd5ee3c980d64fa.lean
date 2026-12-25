import IntMoreReplays

namespace Replay_sbitpow_auto_2dd5ee3c980d64fa
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n1
v n0
* 3 4
* 2 5
* 4 2
* 3 7
= 6 8
+ 4 0
+ 3 10
+ 3 0
+ 4 12
= 11 13
bot
imp 14 15
imp 9 16
imp 17 15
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
+ 25 5
= 19 26
all 27
all 28
all 29
* 0 1
= 31 0
all 32
s 0
* 1 34
= 35 1
all 36
* 34 1
= 38 1
all 39
* 6 1
* 5 1
+ 42 1
= 41 43
all 44
all 45
* 1 5
= 42 47
all 48
all 49
* 17 8
* 17 5
* 17 1
+ 52 53
= 51 54
all 55
all 56
all 57
* 18 1
+ 53 42
= 59 60
all 61
all 62
all 63
+ 1 0
+ 5 65
+ 5 0
+ 1 67
= 66 68
s 34
* 70 42
* 1 70
* 5 72
= 71 73
hyp
* 70 52
= 76 1
+ 47 47
* 5 70
* 17 79
= 1 80
= 80 1
+ 1 1
* 5 83
+ 5 5
* 17 85
= 86 1
+ 42 42
+ 52 52
= 89 1
+ 47 42
* 5 17
+ 92 52
+ 92 1
= 93 94
* 1 17
= 53 96
spec 49 5 75
spec 97 1 98
refl 91
law 100
subst 95 42 47 99 101
+ 1 52
= 89 103
refl 88
law 105
subst 104 42 47 99 106
subst 90 91 78 102 107
v n3
* 109 8
* 109 5
* 109 1
+ 111 112
= 110 113
all 114
spec 57 5 75
spec 115 1 116
spec 55 1 117
subst 87 88 78 108 118
= 80 53
= 79 1
+ 34 34
* 1 122
* 5 122
= 124 1
+ 35 35
* 5 34
+ 127 127
= 128 1
+ 1 35
+ 5 127
= 131 8
spec 36 1 75
refl 130
law 134
subst 132 35 1 133 135
+ 1 127
= 128 137
refl 126
law 139
subst 138 35 1 133 140
subst 129 130 83 136 141
+ 34 1
* 5 143
+ 127 42
= 144 145
spec 57 1 75
spec 56 34 147
spec 146 34 148
subst 125 126 83 142 149
= 79 42
= 1 122
= 122 1
+ 34 0
s 154
s 1
= 155 156
add0 34
law 158
refl 155
law 160
subst 157 154 34 159 161
addS 34 0
law 163
subst 153 155 70 162 164
refl 122
law 166
subst 152 122 70 165 167
refl 72
law 169
subst 151 70 122 168 170
subst 121 123 83 150 171
refl 73
law 173
subst 120 72 83 172 174
subst 82 84 78 119 175
subst 81 73 78 176 174
* 122 47
* 122 92
= 179 1
* 34 47
+ 181 181
* 34 92
+ 183 183
= 184 1
+ 47 181
+ 92 183
= 187 94
spec 39 47 75
refl 186
law 190
subst 188 181 47 189 191
+ 1 183
= 184 193
refl 182
law 195
subst 194 181 47 189 196
subst 185 186 78 192 197
* 122 1
+ 38 38
= 199 200
+ 34 5
* 202 1
+ 38 42
= 203 204
all 205
spec 63 34 75
spec 206 34 207
spec 201 47 208
subst 180 182 78 198 209
* 122 42
* 122 52
= 212 199
refl 211
law 214
subst 213 42 47 99 215
* 1 52
= 76 217
refl 71
law 219
subst 218 70 122 168 220
subst 77 211 178 216 221
subst 77 178 78 210 222
subst 77 78 73 177 223
mp 74 75 224
+ 17 67
= 226 1
+ 17 0
+ 5 228
= 1 229
= 229 8
add0 5
law 232
refl 68
law 234
subst 231 67 5 233 235
subst 230 68 13 236 235
+ 1 17
= 25 238
spec 15 5 75
spec 239 1 240
= 226 25
add0 1
law 243
refl 66
law 245
subst 242 65 1 244 246
subst 227 8 13 241 247
subst 227 13 68 237 248
mp 69 225 249
intro 250
gen 251
gen 252
intro 253
+ 109 17
* 255 5
= 256 1
* 1 18
* 5 255
= 259 1
+ 96 47
* 5 109
+ 262 92
= 263 1
+ 53 47
+ 111 92
+ 111 1
= 266 267
spec 49 1 75
spec 48 5 269
refl 265
law 271
subst 268 47 42 270 272
+ 1 92
= 263 274
spec 48 17 269
refl 261
law 277
subst 275 96 53 276 278
subst 264 265 60 273 279
+ 109 1
* 5 281
+ 262 42
= 282 283
spec 56 17 147
spec 284 5 285
subst 260 261 60 280 286
* 255 1
* 1 255
= 288 289
spec 49 18 75
spec 290 1 291
subst 257 258 60 287 292
gen 293
gen 294
gen 295
mp 64 254 296
intro 297
+ 5 156
* 17 299
* 17 156
+ 52 301
= 300 302
imp 55 303
all 304
* 5 65
* 5 0
+ 42 307
= 306 308
ind 55
* 17 67
= 311 1
= 52 1
+ 42 0
+ 52 0
+ 52 1
= 315 316
* 17 0
= 1 318
mul0 5
law 320
refl 307
law 322
subst 319 307 0 321 323
refl 314
law 325
subst 317 0 307 324 326
= 1 315
add0 42
law 329
subst 328 314 42 330 326
subst 313 314 308 327 331
= 311 53
refl 306
law 334
subst 333 65 1 244 335
subst 312 42 308 332 336
mp 309 310 337
+ 17 6
* 109 339
= 340 1
* 17 9
s 18
* 109 343
= 344 1
+ 51 17
* 109 18
+ 347 109
= 348 1
+ 54 17
* 109 17
+ 351 111
+ 352 109
= 353 1
+ 53 17
+ 52 355
+ 111 109
+ 351 357
+ 351 1
= 358 359
* 109 6
= 1 361
mulS 17 1
law 363
refl 301
law 365
subst 362 301 355 364 366
refl 356
law 368
subst 360 355 301 367 369
+ 352 1
+ 351 267
= 371 372
v n4
* 374 109
+ 375 5
+ 376 1
+ 375 8
= 377 378
all 379
spec 23 52 75
spec 380 53 381
spec 373 17 382
subst 354 356 302 370 383
+ 1 109
= 348 385
refl 346
law 387
subst 386 51 54 75 388
subst 349 350 302 384 389
mulS 17 8
law 391
subst 345 346 302 390 392
= 340 112
addS 5 1
law 395
refl 300
law 397
subst 394 299 9 396 398
subst 341 342 302 393 399
intro 400
gen 401
mp 305 338 402
gen 403
gen 404
mp 58 298 405
intro 406
* 5 156
* 156 5
= 408 409
imp 48 410
all 411
* 1 0
= 413 31
ind 48
= 307 1
* 0 5
= 1 417
spec 32 1 75
refl 31
law 420
subst 418 31 0 419 421
mul0 1
law 423
subst 416 0 31 422 424
mp 414 415 425
* 17 6
= 427 1
+ 42 5
+ 52 17
= 430 1
+ 47 5
* 6 17
= 1 433
spec 45 1 75
spec 44 5 435
refl 409
law 437
subst 434 409 432 436 438
= 430 238
refl 429
law 441
subst 440 42 47 75 442
subst 431 432 409 439 443
mulS 5 1
law 445
subst 428 429 409 444 446
intro 447
gen 448
mp 412 426 449
gen 450
mp 50 407 451
intro 452
* 6 156
+ 408 156
= 454 455
imp 44 456
all 457
* 156 0
+ 413 0
= 459 460
ind 44
* 6 0
= 463 1
= 0 1
+ 307 0
= 1 466
add0 413
law 468
refl 460
law 470
subst 467 460 413 469 471
= 1 307
refl 413
law 474
subst 473 413 0 424 475
subst 465 413 460 472 476
mul0 156
law 478
subst 464 0 460 477 479
mp 461 462 480
s 17
* 482 6
= 483 1
+ 41 6
* 482 5
+ 486 482
= 487 1
+ 43 6
+ 52 5
+ 490 482
= 491 1
+ 43 5
s 493
+ 490 17
s 495
= 496 1
+ 429 1
s 498
+ 430 5
s 500
= 501 1
+ 429 156
+ 430 6
+ 1 6
= 504 505
= 1 427
refl 408
law 508
subst 507 408 429 446 509
refl 503
law 511
subst 506 429 408 510 512
= 1 504
addS 429 1
law 515
subst 514 503 499 516 512
subst 502 503 455 513 517
= 496 156
+ 490 1
+ 316 5
= 520 521
+ 351 5
+ 523 1
+ 359 5
= 524 525
all 526
spec 29 42 75
spec 527 1 528
spec 522 5 529
refl 494
law 531
subst 519 493 498 530 532
subst 497 499 455 518 533
addS 43 5
law 535
subst 492 494 455 534 536
+ 1 482
= 487 538
refl 485
law 540
subst 539 41 43 75 541
subst 488 489 455 537 542
mulS 6 1
law 544
subst 484 485 455 543 545
intro 546
gen 547
mp 458 481 548
gen 549
mp 46 453 550
intro 551
* 34 156
= 553 156
imp 39 554
all 555
* 34 0
= 557 0
ind 39
mul0 34
law 560
mp 558 559 561
* 34 6
= 563 1
+ 38 34
* 34 5
+ 566 34
= 567 1
+ 38 0
s 569
+ 566 0
s 571
= 572 1
s 38
s 566
= 575 156
refl 574
law 577
subst 576 38 1 75 578
= 572 156
add0 38
law 581
refl 570
law 583
subst 580 569 38 582 584
subst 573 574 156 579 585
addS 38 0
law 587
subst 568 570 156 586 588
mulS 34 1
law 590
subst 564 565 156 589 591
intro 592
gen 593
mp 556 562 594
mp 40 552 595
intro 596
= 127 1
+ 413 1
+ 307 5
= 600 1
spec 3 1 75
= 600 13
refl 599
law 604
subst 603 413 0 424 605
subst 601 2 1 602 606
mulS 1 0
law 608
subst 598 599 1 607 609
gen 610
mp 37 597 611
intro 612
* 0 156
= 614 0
imp 32 615
all 616
* 0 0
= 618 0
ind 32
mul0 0
law 621
mp 619 620 622
* 0 6
= 624 1
+ 31 0
+ 417 0
= 627 1
add0 31
law 629
subst 628 31 0 75 630
mulS 0 1
law 632
subst 625 626 0 631 633
intro 634
gen 635
mp 617 623 636
mp 33 613 637
intro 638
+ 255 5
= 640 1
+ 109 18
= 642 1
+ 17 13
+ 109 5
+ 645 17
= 1 646
+ 645 1
+ 109 8
= 648 649
+ 374 5
+ 651 1
+ 374 8
= 652 653
all 654
spec 23 17 75
spec 655 1 656
spec 650 5 657
refl 26
law 659
subst 647 26 644 658 660
= 642 281
refl 20
law 663
subst 662 8 13 241 664
subst 643 644 26 661 665
+ 255 1
+ 109 25
= 667 668
spec 655 5 656
spec 669 1 670
subst 641 20 26 666 671
gen 672
gen 673
gen 674
mp 30 639 675
intro 676
+ 18 156
+ 17 299
= 678 679
imp 21 680
all 681
+ 8 0
= 683 66
ind 21
+ 18 0
= 686 1
= 18 25
= 1 67
refl 65
law 690
subst 689 65 1 244 691
refl 8
law 693
subst 688 1 65 692 694
add0 8
law 696
subst 687 8 66 695 697
mp 684 685 698
+ 255 6
= 700 1
s 19
s 640
= 703 1
s 20
s 642
= 706 1
+ 17 9
+ 109 343
= 709 281
= 1 339
refl 299
law 712
subst 711 299 9 396 713
refl 708
law 715
subst 710 9 299 714 716
= 1 709
addS 17 8
law 719
subst 718 708 705 720 716
subst 707 708 679 717 721
= 703 156
refl 702
law 724
subst 723 19 20 75 725
subst 704 705 679 722 726
addS 18 1
law 728
subst 701 702 679 727 729
intro 730
gen 731
mp 682 699 732
gen 733
gen 734
mp 24 677 735
intro 736
+ 156 5
= 299 738
imp 14 739
all 740
= 65 2
ind 14
= 67 1
+ 0 5
= 1 745
refl 2
law 747
subst 746 2 1 602 748
subst 744 1 2 749 244
mp 742 743 750
= 339 1
= 343 1
s 13
+ 6 17
= 1 755
spec 11 1 75
spec 10 5 757
refl 738
law 759
subst 756 738 754 758 760
= 343 156
refl 9
law 763
subst 762 8 13 75 764
subst 753 754 738 761 765
subst 752 9 738 766 396
intro 767
gen 768
mp 741 751 769
gen 770
mp 16 737 771
intro 772
+ 6 156
s 299
= 774 775
imp 10 776
all 777
+ 156 0
s 65
= 779 780
ind 10
+ 6 0
= 783 1
= 6 156
refl 156
law 786
subst 785 1 65 692 787
add0 156
law 789
subst 784 156 780 788 790
mp 781 782 791
+ 482 6
= 793 1
s 7
+ 482 5
s 796
= 797 1
s 9
s 343
= 800 156
refl 799
law 802
subst 801 9 299 714 803
= 797 156
refl 795
law 806
subst 805 7 9 75 807
subst 798 799 775 804 808
addS 6 1
law 810
subst 794 795 775 809 811
intro 812
gen 813
mp 778 792 814
gen 815
mp 12 773 816
intro 817
+ 0 156
= 819 156
imp 3 820
all 821
+ 0 0
= 823 0
ind 3
add0 0
law 826
mp 824 825 827
+ 0 6
= 829 1
s 2
s 745
= 832 156
refl 831
law 834
subst 833 2 1 75 835
addS 0 1
law 837
subst 830 831 156 836 838
intro 839
gen 840
mp 822 828 841
mp 4 818 842"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * (n0 * n1)) = (n0 * (n1 * (Nat.succ (Nat.succ 0))))) → (((n0 + (n1 + 0)) = (n1 + (n0 + 0))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * (n0 * n1)) = (n0 * (n1 * (Nat.succ (Nat.succ 0))))) ∧ ((n0 + (n1 + 0)) = (n1 + (n0 + 0)))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_sbitpow_auto_2dd5ee3c980d64fa
