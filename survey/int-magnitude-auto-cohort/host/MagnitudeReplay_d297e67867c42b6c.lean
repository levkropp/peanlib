import IntMoreReplays

namespace Replay_magnitude_auto_d297e67867c42b6c
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
+ 0 0
= 1 1
* 0 0
+ 3 3
+ 4 0
= 5 5
s 0
+ 7 0
+ 0 7
= 8 9
* 7 7
+ 11 3
+ 12 0
* 0 7
* 7 0
+ 14 15
+ 16 7
= 13 17
= 9 8
= 17 13
v n0
s 21
s 22
+ 23 0
+ 7 21
s 25
+ 0 26
= 24 27
s 7
+ 29 21
+ 0 30
= 24 31
* 7 30
+ 33 3
+ 34 0
* 0 30
+ 36 15
+ 37 23
= 35 38
= 27 24
= 31 24
= 38 35
bot
imp 42 43
imp 41 44
imp 45 43
imp 46 43
imp 40 47
imp 48 43
imp 49 43
imp 39 50
imp 51 43
imp 52 43
imp 32 53
imp 54 43
imp 55 43
imp 28 56
imp 57 43
imp 58 43
imp 20 59
imp 60 43
imp 61 43
imp 19 62
imp 63 43
imp 64 43
imp 19 65
imp 66 43
imp 67 43
imp 18 68
imp 69 43
imp 70 43
imp 10 71
imp 72 43
imp 73 43
imp 10 74
imp 75 43
imp 76 43
imp 6 77
imp 78 43
imp 79 43
imp 2 80
imp 81 43
imp 82 43
imp 2 83
imp 84 43
all 85"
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
* 0 1
= 25 0
all 26
s 0
* 28 1
= 29 1
all 30
* 17 8
* 17 5
* 17 1
+ 33 34
= 32 35
all 36
all 37
all 38
+ 0 0
= 40 40
* 0 0
+ 42 42
+ 43 0
= 44 44
+ 28 0
+ 0 28
= 46 47
* 28 28
+ 49 42
+ 50 0
* 0 28
* 28 0
+ 52 53
+ 54 28
= 51 55
= 47 46
= 55 51
s 1
s 59
+ 60 0
+ 28 1
s 62
+ 0 63
= 61 64
s 28
+ 66 1
+ 0 67
= 61 68
* 28 67
+ 70 42
+ 71 0
* 0 67
+ 73 53
+ 74 60
= 72 75
= 64 61
= 68 61
= 75 72
bot
imp 79 80
imp 78 81
imp 82 80
imp 83 80
imp 77 84
imp 85 80
imp 86 80
imp 76 87
imp 88 80
imp 89 80
imp 69 90
imp 91 80
imp 92 80
imp 65 93
imp 94 80
imp 95 80
imp 58 96
imp 97 80
imp 98 80
imp 57 99
imp 100 80
imp 101 80
imp 57 102
imp 103 80
imp 104 80
imp 56 105
imp 106 80
imp 107 80
imp 48 108
imp 109 80
imp 110 80
imp 48 111
imp 112 80
imp 113 80
imp 45 114
imp 115 80
imp 116 80
imp 41 117
imp 118 80
hyp
refl 40
law 121
mp 41 120 122
refl 44
law 124
mp 45 120 125
= 46 1
= 1 47
spec 3 28 120
refl 47
law 130
subst 128 47 28 129 131
add0 28
law 133
subst 127 28 47 132 134
mp 48 120 135
= 51 1
= 1 55
= 55 1
+ 1 28
= 55 140
= 54 1
add0 0
law 143
+ 0 53
= 145 2
mul0 28
law 147
refl 145
law 149
subst 146 53 0 148 150
+ 1 53
= 54 152
spec 26 28 120
refl 54
law 155
subst 153 52 0 154 156
subst 142 145 40 151 157
subst 142 40 0 144 158
refl 55
law 160
subst 141 54 0 159 161
subst 139 47 28 129 162
subst 138 55 28 163 161
+ 1 0
= 51 165
= 50 1
+ 28 42
= 168 62
mul0 0
law 170
refl 168
law 172
subst 169 42 0 171 173
+ 1 42
= 50 175
spec 30 28 120
refl 50
law 178
subst 176 49 28 177 179
subst 167 168 46 174 180
subst 167 46 28 134 181
refl 51
law 183
subst 166 50 28 182 184
subst 137 46 28 134 185
subst 137 28 55 164 186
mp 56 120 187
= 47 1
= 1 46
refl 46
law 191
subst 190 46 28 134 192
subst 189 28 46 193 129
mp 57 120 194
= 1 51
subst 196 51 28 186 184
subst 139 28 51 197 163
mp 58 120 198
s 6
+ 200 0
= 201 1
+ 28 62
+ 28 5
s 204
+ 0 205
= 1 206
= 206 1
+ 0 203
spec 3 203 120
= 206 2
= 205 1
+ 62 28
+ 204 28
= 214 1
+ 28 140
+ 5 28
+ 28 217
= 218 62
spec 15 1 120
spec 14 28 220
refl 216
law 222
subst 219 140 62 221 223
+ 204 1
+ 28 8
= 225 226
all 227
spec 23 28 120
spec 228 1 229
spec 227 28 230
subst 215 216 203 224 231
= 1 214
+ 62 0
s 234
+ 204 0
s 236
= 237 59
add0 62
law 239
refl 235
law 241
subst 238 234 62 240 242
addS 62 0
law 244
subst 215 235 63 243 245
refl 213
law 247
subst 233 213 63 246 248
subst 212 213 203 232 249
refl 64
law 251
subst 211 63 203 250 252
subst 208 209 203 210 253
subst 207 64 203 254 252
+ 203 0
add0 203
law 257
= 201 165
= 200 1
= 200 59
= 6 1
= 1 217
= 217 1
s 165
+ 5 0
s 266
= 267 59
add0 1
law 269
refl 265
law 271
subst 268 165 1 270 272
addS 1 0
law 274
subst 264 265 59 273 275
refl 140
law 277
subst 263 140 59 276 278
subst 262 140 62 221 279
refl 60
law 281
subst 261 59 62 280 282
subst 260 63 213 249 283
subst 260 213 203 232 284
refl 61
law 286
subst 259 60 203 285 287
subst 202 256 203 258 288
subst 202 203 64 255 289
mp 65 120 290
+ 66 5
+ 0 292
= 1 293
= 293 1
= 293 2
= 292 1
+ 28 28
+ 298 1
= 299 203
spec 228 28 229
spec 300 1 301
= 292 13
= 1 298
= 298 1
s 46
= 306 59
refl 306
law 308
subst 307 46 28 134 309
addS 28 0
law 311
subst 305 306 66 310 312
refl 298
law 314
subst 304 298 66 313 315
refl 67
law 317
subst 303 66 298 316 318
subst 297 299 203 302 319
refl 68
law 321
subst 296 67 203 320 322
subst 295 209 203 210 323
subst 294 68 203 324 322
subst 202 203 68 325 289
mp 69 120 326
* 28 292
+ 328 42
+ 329 0
= 330 1
* 0 292
+ 332 53
+ 333 200
= 1 334
= 334 1
+ 0 60
+ 0 200
= 338 2
refl 337
law 340
subst 339 60 203 285 341
+ 1 200
= 334 343
= 333 1
= 333 152
= 332 1
* 0 203
spec 26 203 120
= 332 25
refl 73
law 351
subst 350 67 203 320 352
subst 347 348 0 349 353
refl 74
law 355
subst 346 73 0 354 356
subst 345 145 40 151 357
subst 345 40 0 144 358
refl 75
law 360
subst 344 74 0 359 361
subst 336 337 209 342 362
subst 336 209 203 210 363
subst 335 75 203 364 361
= 330 165
= 329 1
+ 203 42
+ 28 204
+ 369 42
+ 369 1
= 370 371
refl 368
law 373
subst 372 42 0 171 374
= 329 175
= 328 1
* 28 203
* 28 369
= 379 1
* 28 62
+ 49 381
* 28 204
+ 49 383
= 384 1
+ 28 381
+ 28 383
= 387 62
= 383 1
+ 49 29
* 28 5
+ 49 391
= 392 1
+ 28 29
+ 28 391
= 395 62
spec 30 1 120
refl 394
law 398
subst 396 29 1 397 399
+ 1 391
= 392 401
refl 390
law 403
subst 402 49 28 177 404
subst 393 394 62 400 405
= 381 390
* 28 8
+ 391 29
= 408 409
all 410
spec 38 28 120
spec 411 28 412
spec 407 1 413
subst 389 390 62 406 414
refl 386
law 416
subst 388 381 62 415 417
+ 1 383
= 384 419
refl 382
law 421
subst 420 49 28 177 422
subst 385 386 203 418 423
spec 407 62 413
subst 380 382 203 424 425
= 328 29
refl 70
law 428
subst 427 67 203 320 429
subst 377 378 203 426 430
refl 71
law 432
subst 376 70 203 431 433
subst 367 368 256 375 434
subst 367 256 203 258 435
refl 72
law 437
subst 366 71 203 436 438
subst 331 256 203 258 439
subst 331 203 75 365 440
mp 76 120 441
= 1 201
subst 443 61 203 289 287
subst 208 203 61 444 254
mp 77 120 445
subst 295 203 61 444 324
mp 78 120 447
= 1 330
subst 449 72 203 440 438
subst 336 203 72 450 364
mp 79 448 451
intro 452
mp 83 446 453
intro 454
mp 86 442 455
intro 456
mp 89 327 457
intro 458
mp 92 291 459
intro 460
mp 95 199 461
intro 462
mp 98 195 463
intro 464
mp 101 195 465
intro 466
mp 104 188 467
intro 468
mp 107 136 469
intro 470
mp 110 136 471
intro 472
mp 113 126 473
intro 474
mp 116 123 475
intro 476
mp 119 123 477
intro 478
gen 479
intro 480
+ 5 59
* 17 482
* 17 59
+ 33 484
= 483 485
imp 36 486
all 487
* 5 165
* 5 1
* 5 0
+ 490 491
= 489 492
ind 36
* 17 266
= 495 1
= 33 1
+ 490 0
+ 33 0
+ 33 1
= 499 500
* 17 0
= 1 502
mul0 5
law 504
refl 491
law 506
subst 503 491 0 505 507
refl 498
law 509
subst 501 0 491 508 510
= 1 499
add0 490
law 513
subst 512 498 490 514 510
subst 497 498 492 511 515
= 495 34
refl 489
law 518
subst 517 165 1 270 519
subst 496 490 492 516 520
mp 493 494 521
v n3
+ 17 6
* 523 524
= 525 1
* 17 9
s 18
* 523 528
= 529 1
+ 32 17
* 523 18
+ 532 523
= 533 1
+ 35 17
* 523 17
* 523 5
+ 536 537
+ 538 523
= 539 1
+ 34 17
+ 33 541
+ 537 523
+ 536 543
+ 536 1
= 544 545
* 523 6
= 1 547
mulS 17 1
law 549
refl 484
law 551
subst 548 484 541 550 552
refl 542
law 554
subst 546 541 484 553 555
+ 538 1
+ 537 1
+ 536 558
= 557 559
v n4
* 561 523
+ 562 5
+ 563 1
+ 562 8
= 564 565
all 566
spec 23 33 120
spec 567 34 568
spec 560 17 569
subst 540 542 485 556 570
+ 1 523
= 533 572
refl 531
law 574
subst 573 32 35 120 575
subst 534 535 485 571 576
mulS 17 8
law 578
subst 530 531 485 577 579
* 523 1
= 525 581
addS 5 1
law 583
refl 483
law 585
subst 582 482 9 584 586
subst 526 527 485 580 587
intro 588
gen 589
mp 488 522 590
gen 591
gen 592
mp 39 481 593
intro 594
* 28 59
= 596 59
imp 30 597
all 598
= 53 0
ind 30
mp 600 601 148
* 28 6
= 603 1
+ 29 28
+ 391 28
= 606 1
+ 29 0
s 608
+ 391 0
s 610
= 611 1
s 29
s 391
= 614 59
refl 613
law 616
subst 615 29 1 120 617
= 611 59
add0 29
law 620
refl 609
law 622
subst 619 608 29 621 623
subst 612 613 59 618 624
addS 29 0
law 626
subst 607 609 59 625 627
mulS 28 1
law 629
subst 604 605 59 628 630
intro 631
gen 632
mp 599 602 633
mp 31 595 634
intro 635
* 0 59
= 637 0
imp 26 638
all 639
= 42 0
ind 26
mp 641 642 171
* 0 6
= 644 1
+ 25 0
* 0 5
+ 647 0
= 648 1
add0 25
law 650
subst 649 25 0 120 651
mulS 0 1
law 653
subst 645 646 0 652 654
intro 655
gen 656
mp 640 643 657
mp 27 636 658
intro 659
+ 18 59
+ 17 482
= 661 662
imp 21 663
all 664
+ 8 0
+ 5 165
= 666 667
ind 21
+ 18 0
= 670 1
+ 17 1
= 18 672
= 1 266
refl 165
law 675
subst 674 165 1 270 676
refl 8
law 678
subst 673 1 165 677 679
add0 8
law 681
subst 671 8 667 680 682
mp 668 669 683
+ 523 17
+ 685 6
= 686 1
s 19
+ 685 5
s 689
= 690 1
s 20
+ 523 18
s 693
= 694 1
+ 17 9
+ 523 528
+ 523 1
= 697 698
= 1 524
refl 482
law 701
subst 700 482 9 584 702
refl 696
law 704
subst 699 9 482 703 705
= 1 697
addS 17 8
law 708
subst 707 696 692 709 705
subst 695 696 662 706 710
= 690 59
refl 688
law 713
subst 712 19 20 120 714
subst 691 692 662 711 715
addS 18 1
law 717
subst 687 688 662 716 718
intro 719
gen 720
mp 665 684 721
gen 722
gen 723
mp 24 660 724
intro 725
+ 59 5
= 482 727
imp 14 728
all 729
= 165 2
ind 14
= 266 1
+ 0 5
= 1 734
spec 3 1 120
refl 2
law 737
subst 735 2 1 736 738
subst 733 1 2 739 270
mp 731 732 740
= 524 1
= 528 1
s 13
+ 6 17
= 1 745
spec 11 1 120
spec 10 5 747
refl 727
law 749
subst 746 727 744 748 750
= 528 59
refl 9
law 753
subst 752 8 13 120 754
subst 743 744 727 751 755
subst 742 9 727 756 584
intro 757
gen 758
mp 730 741 759
gen 760
mp 16 726 761
intro 762
+ 6 59
s 482
= 764 765
imp 10 766
all 767
+ 59 0
= 769 265
ind 10
+ 6 0
= 772 1
= 6 59
refl 59
law 775
subst 774 1 165 677 776
add0 59
law 778
subst 773 59 265 777 779
mp 770 771 780
s 17
+ 782 6
= 783 1
s 7
+ 782 5
s 786
= 787 1
s 9
s 528
= 790 59
refl 789
law 792
subst 791 9 482 703 793
= 787 59
refl 785
law 796
subst 795 7 9 120 797
subst 788 789 765 794 798
addS 6 1
law 800
subst 784 785 765 799 801
intro 802
gen 803
mp 768 781 804
gen 805
mp 12 763 806
intro 807
+ 0 59
= 809 59
imp 3 810
all 811
= 40 0
ind 3
mp 813 814 144
+ 0 6
= 816 1
s 2
s 734
= 819 59
refl 818
law 821
subst 820 2 1 120 822
addS 0 1
law 824
subst 817 818 59 823 825
intro 826
gen 827
mp 812 815 828
mp 4 808 829"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((0 + 0) = (0 + 0)) → (((((0 + 0) = (0 + 0)) → (((((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) → ((((((((Nat.succ 0) * ((Nat.succ (Nat.succ 0)) + n0)) + (0 * 0)) + 0) = (((0 * ((Nat.succ (Nat.succ 0)) + n0)) + ((Nat.succ 0) * 0)) + (Nat.succ (Nat.succ n0)))) → (((((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((0 * ((Nat.succ (Nat.succ 0)) + n0)) + ((Nat.succ 0) * 0)) + (Nat.succ (Nat.succ n0))) = ((((Nat.succ 0) * ((Nat.succ (Nat.succ 0)) + n0)) + (0 * 0)) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((0 + 0) = (0 + 0)) ∧ (((0 + 0) = (0 + 0)) ∧ (((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + 0)) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) ∧ ((((((Nat.succ 0) * ((Nat.succ (Nat.succ 0)) + n0)) + (0 * 0)) + 0) = (((0 * ((Nat.succ (Nat.succ 0)) + n0)) + ((Nat.succ 0) * 0)) + (Nat.succ (Nat.succ n0)))) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((((0 * ((Nat.succ (Nat.succ 0)) + n0)) + ((Nat.succ 0) * 0)) + (Nat.succ (Nat.succ n0))) = ((((Nat.succ 0) * ((Nat.succ (Nat.succ 0)) + n0)) + (0 * 0)) + 0))))))))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_magnitude_auto_d297e67867c42b6c
