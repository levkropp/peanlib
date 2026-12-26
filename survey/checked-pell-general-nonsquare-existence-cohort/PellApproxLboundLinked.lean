import Replay

namespace PellApproxLboundLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n4
= 12 13
imp 14 6
all 15
imp 16 6
* 13 0
+ 18 10
s 19
+ 20 2
* 13 4
= 21 22
imp 23 6
all 24
imp 25 6
imp 17 26
imp 9 27
all 28
all 29
all 30
all 31
s 13
+ 33 2
z
s 35
s 36
s 37
s 38
v n5
* 39 40
+ 41 37
= 34 42
imp 43 6
all 44
imp 45 6
= 3 42
imp 47 6
all 48
imp 49 6
= 12 42
imp 51 6
all 52
imp 53 6
s 4
+ 55 2
= 56 42
imp 57 6
all 58
imp 59 6
* 42 13
+ 61 0
* 42 62
+ 63 10
* 42 64
+ 65 4
s 66
+ 67 2
* 42 42
* 42 69
* 42 70
= 68 71
imp 72 6
all 73
imp 74 6
imp 60 75
imp 54 76
imp 50 77
imp 46 78
all 79
all 80
all 81
all 82
all 83
imp 32 84"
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
= 5 1
= 25 5
bot
imp 32 33
all 34
imp 35 33
imp 31 36
all 37
all 38
v n3
+ 40 1
= 41 17
imp 42 33
all 43
imp 44 33
= 41 5
imp 46 33
all 47
imp 48 33
imp 36 49
imp 45 50
all 51
all 52
all 53
s 40
+ 55 1
= 56 5
imp 57 33
all 58
imp 59 33
s 17
+ 61 1
v n4
= 62 63
imp 64 33
all 65
imp 66 33
* 63 40
+ 68 17
s 69
+ 70 1
* 63 5
= 71 72
imp 73 33
all 74
imp 75 33
imp 67 76
imp 60 77
all 78
all 79
all 80
all 81
imp 82 82
s 0
s 84
s 85
s 86
v n5
* 87 88
+ 89 85
* 90 63
+ 91 40
s 92
+ 93 1
* 90 90
= 94 95
imp 96 33
all 97
imp 98 33
* 90 92
+ 100 17
s 101
+ 102 1
* 90 95
= 103 104
imp 105 33
all 106
imp 107 33
* 90 101
+ 109 5
s 110
+ 111 1
* 90 104
= 112 113
imp 114 33
all 115
imp 116 33
= 112 111
imp 118 33
all 119
imp 120 33
v n6
* 87 122
+ 123 85
* 124 88
+ 125 63
* 124 126
+ 127 40
* 124 128
+ 129 17
s 130
+ 131 1
= 132 131
imp 133 33
all 134
imp 135 33
= 132 5
imp 137 33
all 138
imp 139 33
imp 140 140
imp 136 141
* 87 63
+ 143 85
* 144 144
* 144 145
* 144 146
v n7
* 87 148
+ 149 85
* 150 122
+ 151 88
* 150 152
+ 153 63
* 150 154
+ 155 40
s 156
+ 157 1
= 158 17
imp 159 33
all 160
imp 161 33
= 158 5
imp 163 33
all 164
imp 165 33
imp 36 166
imp 162 167
all 168
* 144 40
+ 170 17
* 144 171
+ 172 5
* 144 173
+ 174 1
s 175
hyp
spec 53 176 177
spec 169 176 178
spec 142 147 179
= 176 176
= 111 1
imp 182 140
spec 38 176 177
spec 183 176 184
refl 176
law 186
mp 181 185 187
mp 121 180 188
+ 113 1
= 190 113
imp 191 33
all 192
imp 193 33
* 124 124
* 124 195
* 124 196
= 132 197
imp 198 33
all 199
imp 200 33
+ 197 1
= 202 5
imp 203 33
all 204
imp 205 33
imp 206 140
imp 201 207
spec 169 147 178
spec 208 147 209
= 7 90
imp 211 33
all 212
imp 213 33
s 128
+ 215 1
= 216 5
imp 217 33
all 218
imp 219 33
= 62 124
imp 221 33
all 222
imp 223 33
* 124 5
= 132 225
imp 226 33
all 227
imp 228 33
imp 224 229
imp 220 230
s 154
+ 232 1
= 233 5
imp 234 33
all 235
imp 236 33
= 62 150
imp 238 33
all 239
imp 240 33
+ 155 17
s 242
+ 243 1
* 150 5
= 244 245
imp 246 33
all 247
imp 248 33
imp 241 249
imp 237 250
all 251
v n8
* 87 253
+ 254 85
= 62 255
imp 256 33
all 257
imp 258 33
* 255 40
+ 260 17
s 261
+ 262 1
* 255 5
= 263 264
imp 265 33
all 266
imp 267 33
imp 259 268
imp 60 269
all 270
all 271
mp 82 177 177
spec 81 144 273
spec 272 173 274
spec 252 1 275
spec 231 146 276
mp 108 277 177
mp 214 278 177
mp 117 210 279
= 147 147
= 113 1
imp 282 206
spec 38 147 177
spec 283 147 284
refl 147
law 286
mp 281 285 287
mp 194 280 288
mp 117 189 289
intro 290
= 62 90
imp 292 33
all 293
imp 294 33
s 126
+ 296 1
= 297 5
imp 298 33
all 299
imp 300 33
= 56 124
imp 302 33
all 303
imp 304 33
= 216 225
imp 306 33
all 307
imp 308 33
imp 305 309
imp 301 310
s 152
+ 312 1
= 313 5
imp 314 33
all 315
imp 316 33
+ 153 17
s 318
+ 319 1
= 320 245
imp 321 33
all 322
imp 323 33
imp 241 324
imp 317 325
all 326
spec 272 171 274
spec 327 5 328
spec 311 145 329
mp 99 330 177
mp 295 331 177
mp 108 291 332
intro 333
= 56 90
imp 335 33
all 336
imp 337 33
s 63
+ 339 1
= 340 90
imp 341 33
all 342
imp 343 33
s 88
+ 345 1
= 346 5
imp 347 33
all 348
imp 349 33
= 340 124
imp 351 33
all 352
imp 353 33
= 297 225
imp 355 33
all 356
imp 357 33
imp 354 358
imp 350 359
s 122
+ 361 1
= 362 5
imp 363 33
all 364
imp 365 33
+ 151 17
s 367
+ 368 1
= 369 245
imp 370 33
all 371
imp 372 33
imp 241 373
imp 366 374
all 375
spec 272 40 274
spec 376 17 377
spec 360 144 378
mp 344 379 177
mp 338 380 177
mp 99 334 381
intro 382
intro 383
intro 384
intro 385
gen 386
gen 387
gen 388
gen 389
gen 390
intro 391
intro 392
intro 177
mp 83 393 394
intro 395
+ 63 1
= 397 17
imp 398 33
all 399
imp 400 33
+ 88 1
= 402 40
imp 403 33
all 404
imp 405 33
+ 63 8
= 407 17
spec 404 8 177
+ 88 18
= 410 1
= 1 40
+ 63 5
= 1 413
refl 41
law 415
subst 414 41 17 177 416
refl 17
law 418
subst 412 17 41 417 419
= 410 13
= 1 63
+ 88 17
= 1 423
refl 413
law 425
subst 424 413 40 177 426
refl 40
law 428
subst 422 40 413 427 429
+ 5 63
+ 1 431
+ 413 1
+ 423 5
= 1 434
= 434 1
+ 431 1
+ 17 88
+ 438 5
= 439 1
+ 1 63
+ 5 441
+ 40 8
+ 5 41
= 443 444
all 445
spec 29 5 177
spec 446 1 447
spec 27 63 448
+ 5 397
+ 88 5
+ 17 451
= 452 25
+ 1 88
= 402 454
spec 15 63 177
spec 455 1 456
refl 450
law 458
subst 453 397 441 457 459
+ 438 1
+ 17 402
= 461 462
+ 40 5
+ 464 1
= 465 443
all 466
spec 23 5 177
spec 467 63 468
spec 463 1 469
subst 440 450 442 460 470
subst 440 442 432 449 471
= 434 13
spec 455 5 456
refl 433
law 475
subst 473 413 431 474 476
subst 436 437 432 472 477
subst 435 433 432 478 476
+ 63 13
+ 5 17
+ 88 481
= 482 1
+ 1 413
+ 5 423
= 485 8
refl 484
law 487
subst 486 413 431 474 488
+ 88 8
+ 5 402
= 490 491
+ 122 8
+ 122 1
+ 5 494
= 493 495
all 496
spec 29 63 177
spec 497 1 498
spec 492 5 499
subst 483 484 432 489 500
= 410 402
+ 1 17
= 25 503
spec 15 5 177
spec 504 1 505
refl 407
law 507
subst 502 8 13 506 508
subst 411 480 432 501 509
subst 411 432 433 479 510
subst 421 413 40 430 511
subst 411 41 17 420 512
mp 408 409 513
intro 514
mp 406 177 515
intro 516
gen 517
mp 44 177 518
intro 519
dne 520
mp 401 177 521
intro 522
gen 523
mp 44 177 524
intro 525
dne 526
intro 527
intro 528
gen 529
gen 530
gen 531
mp 54 396 532
intro 533
+ 5 0
= 535 1
spec 34 0 177
+ 17 0
= 538 1
add0 5
law 540
subst 539 5 1 177 541
mp 536 537 542
intro 543
intro 544
gen 545
gen 546
mp 39 534 547
intro 548
+ 40 18
= 550 1
+ 40 17
+ 552 5
= 553 1
+ 481 1
+ 17 40
+ 556 1
+ 17 41
= 557 558
spec 467 17 468
spec 559 1 560
= 553 13
+ 1 40
= 41 563
spec 15 17 177
spec 564 5 565
refl 19
law 567
subst 562 18 481 566 568
subst 554 555 26 561 569
= 1 553
+ 552 1
+ 40 25
= 572 573
= 433 407
all 575
spec 23 17 177
spec 576 5 577
spec 574 1 578
subst 571 19 20 579 568
subst 551 19 26 570 580
gen 581
gen 582
gen 583
mp 30 549 584
intro 585
s 1
+ 18 587
+ 5 587
+ 17 589
= 588 590
imp 21 591
all 592
+ 8 0
+ 1 0
+ 5 595
= 594 596
ind 21
+ 18 0
= 599 1
= 18 25
= 1 535
add0 1
law 603
refl 595
law 605
subst 602 595 1 604 606
refl 8
law 608
subst 601 1 595 607 609
add0 8
law 611
subst 600 8 596 610 612
mp 597 598 613
+ 552 6
= 615 1
s 19
s 553
= 618 1
s 20
s 550
= 621 1
+ 17 9
s 18
+ 40 624
= 625 41
+ 17 6
= 1 627
addS 5 1
law 629
refl 589
law 631
subst 628 589 9 630 632
refl 623
law 634
subst 626 9 589 633 635
= 1 625
addS 17 8
law 638
subst 637 623 620 639 635
subst 622 623 590 636 640
= 618 587
refl 617
law 643
subst 642 19 20 177 644
subst 619 620 590 641 645
addS 18 1
law 647
subst 616 617 590 646 648
intro 649
gen 650
mp 593 614 651
gen 652
gen 653
mp 24 586 654
intro 655
+ 587 5
= 589 657
imp 14 658
all 659
= 595 2
ind 14
+ 0 5
= 1 663
spec 3 1 177
refl 2
law 666
subst 664 2 1 665 667
subst 536 1 2 668 604
mp 661 662 669
= 627 1
= 624 1
s 13
+ 6 17
= 1 674
spec 11 1 177
spec 10 5 676
refl 657
law 678
subst 675 657 673 677 679
= 624 587
refl 9
law 682
subst 681 8 13 177 683
subst 672 673 657 680 684
subst 671 9 657 685 630
intro 686
gen 687
mp 660 670 688
gen 689
mp 16 656 690
intro 691
+ 6 587
s 589
= 693 694
imp 10 695
all 696
+ 587 0
s 595
= 698 699
ind 10
+ 6 0
= 702 1
= 6 587
refl 587
law 705
subst 704 1 595 607 706
add0 587
law 708
subst 703 587 699 707 709
mp 700 701 710
+ 61 6
= 712 1
s 7
+ 61 5
s 715
= 716 1
s 9
s 624
= 719 587
refl 718
law 721
subst 720 9 589 633 722
= 716 587
refl 714
law 725
subst 724 7 9 177 726
subst 717 718 694 723 727
addS 6 1
law 729
subst 713 714 694 728 730
intro 731
gen 732
mp 697 711 733
gen 734
mp 12 692 735
intro 736
+ 0 587
= 738 587
imp 3 739
all 740
+ 0 0
= 742 0
ind 3
add0 0
law 745
mp 743 744 746
+ 0 6
= 748 1
s 2
s 663
= 751 587
refl 750
law 753
subst 752 2 1 177 754
addS 0 1
law 756
subst 749 750 587 755 757
intro 758
gen 759
mp 741 747 760
mp 4 737 761"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellApproxLboundLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ ((n0 * n1) + n2)) + n4) = (n0 * n3)) → False)) → False))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n1) + n2)) + n3)) + n4)) + n5) = ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → (∃ n4 : Nat, (((Nat.succ ((n0 * n1) + n2)) + n4) = (n0 * n3))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → (∃ n5 : Nat, (((Nat.succ (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n1) + n2)) + n3)) + n4)) + n5) = ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))))))))))))) :=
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
end PellApproxLboundLinked
