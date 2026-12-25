import IntMoreReplays

namespace Replay_absdvd_auto_e9fe5239fd0ed232
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
bot
imp 4 5
v n2
+ 7 1
* 7 0
= 8 9
imp 10 5
all 11
imp 12 5
+ 3 1
+ 7 9
= 14 15
imp 16 5
all 17
imp 18 5
imp 19 5
imp 13 20
imp 21 5
imp 6 22
all 23
all 24"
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
= 2 5
bot
imp 56 57
all 58
imp 59 57
all 60
= 1 0
imp 62 57
s 1
= 5 64
imp 65 57
all 66
imp 67 57
imp 63 68
all 69
+ 17 49
= 2 71
imp 72 57
all 73
imp 74 57
= 25 49
imp 76 57
all 77
imp 78 57
hyp
spec 69 1 80
= 39 0
= 50 0
= 1 5
refl 1
law 85
subst 84 1 0 80 86
mul0 5
law 88
subst 83 0 1 87 89
mp 82 80 90
intro 91
mp 63 81 92
v n3
+ 94 1
* 94 17
= 95 96
imp 97 57
all 98
imp 99 57
+ 17 50
= 101 49
spec 98 50 80
* 94 5
+ 94 104
* 94 1
= 105 106
= 1 17
refl 5
law 109
subst 108 5 64 80 110
= 105 1
* 1 17
+ 113 17
* 17 64
* 94 6
= 1 116
= 116 1
+ 34 1
* 17 119
+ 34 5
* 94 121
= 122 1
+ 17 113
+ 1 94
= 95 125
spec 15 17 80
spec 126 113 127
* 17 34
+ 129 50
* 94 34
+ 131 104
= 132 1
= 105 95
* 1 94
= 106 135
spec 46 17 80
spec 136 1 137
refl 101
law 139
subst 134 50 113 138 140
+ 1 104
= 132 142
spec 36 17 80
refl 130
law 145
subst 143 129 17 144 146
subst 133 101 124 141 147
* 94 119
+ 131 106
= 149 150
v n4
* 152 8
* 152 5
* 152 1
+ 154 155
= 153 156
all 157
spec 54 17 80
spec 158 34 159
spec 151 1 160
subst 123 130 124 148 161
subst 123 124 114 128 162
= 116 106
= 6 1
+ 1 34
spec 15 1 80
spec 14 34 167
+ 5 34
= 1 169
= 169 1
+ 1 0
s 172
+ 5 0
s 174
= 175 64
add0 1
law 177
refl 173
law 179
subst 176 172 1 178 180
addS 1 0
law 182
subst 171 173 64 181 183
refl 166
law 185
subst 170 166 64 184 186
subst 165 166 119 168 187
refl 115
law 189
subst 164 64 119 188 190
subst 118 120 114 163 191
subst 117 115 114 192 190
subst 112 124 114 128 141
subst 112 114 115 193 194
subst 107 64 5 111 195
mp 102 103 196
intro 197
mp 100 80 198
intro 199
gen 200
mp 67 93 201
intro 202
dne 203
mp 79 80 204
+ 5 39
spec 60 206 80
mp 75 205 207
intro 208
intro 209
gen 210
gen 211
intro 212
= 64 0
imp 214 57
= 6 64
imp 216 57
all 217
imp 218 57
imp 215 219
imp 69 220
all 221
= 0 0
imp 223 57
= 0 64
imp 225 57
all 226
imp 227 57
imp 224 228
ind 69
refl 0
law 231
mp 223 80 232
intro 233
dne 234
intro 235
mp 229 230 236
= 64 64
spec 217 1 80
refl 64
law 240
mp 238 239 241
intro 242
intro 243
intro 244
gen 245
mp 222 237 246
mp 70 213 247
intro 248
spec 58 1 80
spec 3 1 80
mp 3 250 251
intro 252
gen 253
mp 61 249 254
intro 255
+ 5 64
* 17 257
+ 49 115
= 258 259
imp 52 260
all 261
* 5 172
* 5 0
+ 39 264
= 263 265
ind 52
* 17 174
= 268 1
= 49 1
+ 39 0
+ 49 0
+ 49 1
= 272 273
* 17 0
= 1 275
refl 264
law 277
subst 276 264 0 89 278
refl 271
law 280
subst 274 0 264 279 281
= 1 272
add0 39
law 284
subst 283 271 39 285 281
subst 270 271 265 282 286
= 268 50
refl 263
law 289
subst 288 172 1 178 290
subst 269 39 265 287 291
mp 266 267 292
+ 17 6
* 94 294
= 295 1
* 17 9
s 18
* 94 298
= 299 1
+ 48 17
* 94 18
+ 302 94
= 303 1
+ 51 17
+ 96 104
+ 306 94
= 307 1
+ 50 17
+ 49 309
+ 104 94
+ 96 311
+ 96 1
= 312 313
mulS 17 1
law 315
subst 117 115 309 316 190
refl 310
law 318
subst 314 309 115 317 319
+ 306 1
+ 104 1
+ 96 322
= 321 323
* 152 94
+ 325 5
+ 326 1
+ 325 8
= 327 328
all 329
spec 23 49 80
spec 330 50 331
spec 324 17 332
subst 308 310 259 320 333
= 303 125
refl 301
law 336
subst 335 48 51 80 337
subst 304 305 259 334 338
mulS 17 8
law 340
subst 300 301 259 339 341
= 295 106
addS 5 1
law 344
refl 258
law 346
subst 343 257 9 345 347
subst 296 297 259 342 348
intro 349
gen 350
mp 262 293 351
gen 352
gen 353
mp 55 256 354
intro 355
* 5 64
* 64 5
= 357 358
imp 45 359
all 360
* 1 0
= 362 31
ind 45
= 264 1
* 0 5
= 1 366
spec 32 1 80
refl 31
law 369
subst 367 31 0 368 370
mul0 1
law 372
subst 365 0 31 371 373
mp 363 364 374
* 17 6
= 376 1
+ 39 5
+ 49 17
= 379 1
+ 44 5
* 6 17
= 1 382
spec 42 1 80
spec 41 5 384
refl 358
law 386
subst 383 358 381 385 387
+ 1 17
= 379 389
refl 378
law 391
subst 390 39 44 80 392
subst 380 381 358 388 393
mulS 5 1
law 395
subst 377 378 358 394 396
intro 397
gen 398
mp 361 375 399
gen 400
mp 47 356 401
intro 402
* 6 64
+ 357 64
= 404 405
imp 41 406
all 407
* 64 0
+ 362 0
= 409 410
ind 41
* 6 0
= 413 1
= 0 1
+ 264 0
= 1 416
add0 362
law 418
refl 410
law 420
subst 417 410 362 419 421
= 1 264
refl 362
law 424
subst 423 362 0 373 425
subst 415 362 410 422 426
mul0 64
law 428
subst 414 0 410 427 429
mp 411 412 430
s 17
* 432 6
= 433 1
+ 38 6
* 432 5
+ 436 432
= 437 1
+ 40 6
+ 49 5
+ 440 432
= 441 1
+ 40 5
s 443
+ 440 17
s 445
= 446 1
+ 378 1
s 448
+ 379 5
s 450
= 451 1
+ 378 64
+ 379 6
+ 1 6
= 454 455
= 1 376
refl 357
law 458
subst 457 357 378 396 459
refl 453
law 461
subst 456 378 357 460 462
= 1 454
addS 378 1
law 465
subst 464 453 449 466 462
subst 452 453 405 463 467
= 446 64
+ 440 1
+ 273 5
= 470 471
+ 96 5
+ 473 1
+ 313 5
= 474 475
all 476
spec 29 39 80
spec 477 1 478
spec 472 5 479
refl 444
law 481
subst 469 443 448 480 482
subst 447 449 405 468 483
addS 40 5
law 485
subst 442 444 405 484 486
+ 1 432
= 437 488
refl 435
law 490
subst 489 38 40 80 491
subst 438 439 405 487 492
mulS 6 1
law 494
subst 434 435 405 493 495
intro 496
gen 497
mp 408 431 498
gen 499
mp 43 403 500
intro 501
* 5 34
= 503 1
+ 362 1
+ 264 5
= 506 1
= 506 13
refl 505
law 509
subst 508 362 0 373 510
subst 507 2 1 251 511
mulS 1 0
law 513
subst 504 505 1 512 514
gen 515
mp 37 502 516
intro 517
* 0 64
= 519 0
imp 32 520
all 521
* 0 0
= 523 0
ind 32
mul0 0
law 526
mp 524 525 527
* 0 6
= 529 1
+ 31 0
+ 366 0
= 532 1
add0 31
law 534
subst 533 31 0 80 535
mulS 0 1
law 537
subst 530 531 0 536 538
intro 539
gen 540
mp 522 528 541
mp 33 518 542
intro 543
+ 94 17
+ 545 5
= 546 1
+ 94 18
= 548 1
+ 17 13
+ 94 5
+ 551 17
= 1 552
+ 551 1
+ 94 8
= 554 555
+ 152 5
+ 557 1
+ 152 8
= 558 559
all 560
spec 23 17 80
spec 561 1 562
spec 556 5 563
refl 26
law 565
subst 553 26 550 564 566
= 548 95
= 25 389
spec 15 5 80
spec 569 1 570
refl 20
law 572
subst 568 8 13 571 573
subst 549 550 26 567 574
+ 545 1
+ 94 25
= 576 577
spec 561 5 562
spec 578 1 579
subst 547 20 26 575 580
gen 581
gen 582
gen 583
mp 30 544 584
intro 585
+ 18 64
+ 17 257
= 587 588
imp 21 589
all 590
+ 8 0
+ 5 172
= 592 593
ind 21
+ 18 0
= 596 1
= 18 25
= 1 174
refl 172
law 600
subst 599 172 1 178 601
refl 8
law 603
subst 598 1 172 602 604
add0 8
law 606
subst 597 8 593 605 607
mp 594 595 608
+ 545 6
= 610 1
s 19
s 546
= 613 1
s 20
s 548
= 616 1
+ 17 9
+ 94 298
= 619 95
= 1 294
refl 257
law 622
subst 621 257 9 345 623
refl 618
law 625
subst 620 9 257 624 626
= 1 619
addS 17 8
law 629
subst 628 618 615 630 626
subst 617 618 588 627 631
= 613 64
refl 612
law 634
subst 633 19 20 80 635
subst 614 615 588 632 636
addS 18 1
law 638
subst 611 612 588 637 639
intro 640
gen 641
mp 591 609 642
gen 643
gen 644
mp 24 586 645
intro 646
+ 64 5
= 257 648
imp 14 649
all 650
= 172 2
ind 14
= 174 1
+ 0 5
= 1 655
refl 2
law 657
subst 656 2 1 251 658
subst 654 1 2 659 178
mp 652 653 660
= 294 1
= 298 1
s 13
+ 6 17
= 1 665
spec 11 1 80
spec 10 5 667
refl 648
law 669
subst 666 648 664 668 670
= 298 64
refl 9
law 673
subst 672 8 13 80 674
subst 663 664 648 671 675
subst 662 9 648 676 345
intro 677
gen 678
mp 651 661 679
gen 680
mp 16 647 681
intro 682
+ 6 64
s 257
= 684 685
imp 10 686
all 687
+ 64 0
= 689 173
ind 10
+ 6 0
= 692 1
subst 216 1 172 602 241
add0 64
law 695
subst 693 64 173 694 696
mp 690 691 697
+ 432 6
= 699 1
s 7
+ 432 5
s 702
= 703 1
s 9
s 298
= 706 64
refl 705
law 708
subst 707 9 257 624 709
= 703 64
refl 701
law 712
subst 711 7 9 80 713
subst 704 705 685 710 714
addS 6 1
law 716
subst 700 701 685 715 717
intro 718
gen 719
mp 688 698 720
gen 721
mp 12 683 722
intro 723
+ 0 64
= 725 64
imp 3 726
all 727
+ 0 0
= 729 0
ind 3
add0 0
law 732
mp 730 731 733
+ 0 6
= 735 1
s 2
s 655
= 738 64
refl 737
law 740
subst 739 2 1 80 741
addS 0 1
law 743
subst 736 737 64 742 744
intro 745
gen 746
mp 728 734 747
mp 4 724 748"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n1) = 0) → False) → ((((∀ n2 : Nat, (((n0 + n2) = (n0 * n1)) → False)) → False) → (((∀ n2 : Nat, (((0 + n2) = (n0 + (n0 * n1))) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n1) = 0) → False) → ((∃ n2 : Nat, ((n0 + n2) = (n0 * n1))) ∧ (∃ n2 : Nat, ((0 + n2) = (n0 + (n0 * n1)))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_absdvd_auto_e9fe5239fd0ed232
