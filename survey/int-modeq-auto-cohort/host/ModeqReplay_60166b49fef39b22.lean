import IntTrancheReplays

namespace Replay_modeq_auto_60166b49fef39b22
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n5
v n2
z
v n1
* 2 3
s 2
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n4
v n3
* 5 3
* 2 6
+ 13 14
+ 12 15
+ 11 16
= 10 17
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
+ 5 25
= 20 26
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
* 17 8
* 17 5
* 17 1
+ 39 40
= 38 41
all 42
all 43
all 44
v n4
+ 5 46
* 0 47
+ 48 35
+ 5 49
+ 46 50
v n3
* 34 47
+ 53 31
+ 17 54
+ 52 55
= 51 56
bot
imp 57 58
all 59
imp 60 58
v n5
* 0 5
+ 63 35
+ 17 64
+ 62 65
* 34 5
+ 67 31
+ 52 68
+ 46 69
= 66 70
imp 71 58
all 72
imp 73 58
imp 74 58
+ 1 52
hyp
spec 75 76 77
* 0 76
* 34 18
+ 79 80
+ 1 81
+ 52 82
* 34 76
* 0 18
+ 84 85
+ 5 86
+ 17 87
= 83 88
spec 59 18 77
+ 52 17
* 34 91
+ 48 92
+ 5 93
+ 46 94
= 95 1
+ 17 52
+ 5 97
+ 1 98
* 0 91
+ 53 100
+ 17 101
+ 52 102
= 1 103
= 103 1
+ 5 52
+ 1 106
+ 17 107
+ 17 46
+ 5 109
+ 52 110
= 111 1
+ 17 106
+ 1 113
+ 52 109
+ 5 115
= 116 8
+ 52 25
+ 52 1
+ 17 119
= 118 120
+ 46 8
+ 46 1
+ 5 123
= 122 124
all 125
spec 29 17 77
spec 126 5 127
spec 121 52 128
refl 114
law 130
subst 117 113 98 129 131
+ 52 8
+ 5 119
= 133 134
spec 126 1 127
spec 135 106 136
subst 112 114 99 132 137
= 103 119
= 102 1
+ 5 76
all 135
spec 29 5 77
spec 142 1 143
spec 27 52 144
= 102 25
= 101 1
+ 76 0
add0 76
law 149
+ 76 85
+ 47 100
+ 47 1
= 152 153
= 100 1
+ 5 17
* 0 156
spec 32 156 77
= 100 31
= 119 76
spec 15 17 77
spec 160 5 161
refl 85
law 163
subst 159 18 156 162 164
subst 155 157 0 158 165
refl 151
law 167
subst 154 85 0 166 168
+ 1 100
= 101 170
= 53 1
* 34 52
+ 35 173
* 34 46
+ 67 175
= 176 1
+ 1 173
+ 5 175
= 179 8
spec 36 52 77
refl 178
law 182
subst 180 173 52 181 183
+ 1 175
= 176 185
spec 36 1 77
refl 174
law 188
subst 186 35 1 187 189
subst 177 178 76 184 190
* 34 8
+ 67 35
= 192 193
all 194
spec 44 34 77
spec 195 1 196
spec 194 52 197
subst 172 174 76 191 198
refl 86
law 200
subst 171 84 76 199 201
subst 147 151 148 169 202
subst 147 148 76 150 203
refl 87
law 205
subst 146 86 76 204 206
subst 140 141 107 145 207
refl 88
law 209
subst 139 87 107 208 210
subst 105 108 99 138 211
subst 104 88 99 212 210
+ 1 156
+ 52 214
+ 46 98
= 216 1
+ 52 156
+ 1 218
+ 46 97
+ 5 220
= 221 8
= 220 1
+ 5 91
+ 46 52
+ 17 225
= 226 25
+ 1 46
= 123 228
spec 15 52 77
spec 229 17 230
refl 224
law 232
subst 227 91 97 231 233
+ 46 25
+ 17 123
= 235 236
+ 62 8
+ 62 1
+ 5 239
= 238 240
all 241
spec 29 52 77
spec 242 5 243
spec 237 17 244
subst 223 224 98 234 245
refl 219
law 247
subst 222 218 98 246 248
spec 242 1 243
spec 125 156 250
subst 217 219 99 249 251
= 95 123
= 94 8
= 93 1
+ 0 156
spec 3 156 77
+ 0 80
+ 0 92
= 259 2
= 92 1
* 34 156
* 34 97
= 263 1
* 34 17
+ 67 265
+ 265 173
= 267 1
+ 5 265
+ 17 173
= 270 25
spec 36 17 77
refl 269
law 273
subst 271 265 17 272 274
= 267 178
spec 36 5 77
refl 266
law 278
subst 276 67 5 277 279
subst 268 269 156 275 280
* 34 25
+ 265 35
= 282 283
spec 195 5 196
spec 284 17 285
subst 264 266 156 281 286
= 92 35
refl 80
law 289
subst 288 18 156 162 290
subst 261 262 156 287 291
refl 258
law 293
subst 260 80 156 292 294
+ 1 92
= 93 296
spec 32 76 77
refl 81
law 299
subst 297 79 0 298 300
subst 255 258 256 295 301
subst 255 256 156 257 302
refl 82
law 304
subst 254 81 156 303 305
refl 83
law 307
subst 253 82 214 306 308
subst 96 215 99 252 309
subst 96 99 88 213 310
mp 89 90 311
intro 312
mp 61 78 313
intro 314
gen 315
gen 316
gen 317
gen 318
intro 319
s 1
+ 5 321
* 17 322
* 17 321
+ 39 324
= 323 325
imp 42 326
all 327
+ 1 0
* 5 329
* 5 1
* 5 0
+ 331 332
= 330 333
ind 42
+ 5 0
* 17 336
= 337 1
= 39 1
+ 331 0
+ 39 0
+ 39 1
= 341 342
* 17 0
= 1 344
mul0 5
law 346
refl 332
law 348
subst 345 332 0 347 349
refl 340
law 351
subst 343 0 332 350 352
= 1 341
add0 331
law 355
subst 354 340 331 356 352
subst 339 340 333 353 357
= 337 40
add0 1
law 360
refl 330
law 362
subst 359 329 1 361 363
subst 338 331 333 358 364
mp 334 335 365
+ 17 6
* 52 367
= 368 1
* 17 9
s 18
* 52 371
= 372 1
+ 38 17
* 52 18
+ 375 52
= 376 1
+ 41 17
* 52 17
* 52 5
+ 379 380
+ 381 52
= 382 1
+ 40 17
+ 39 384
+ 380 52
+ 379 386
+ 379 1
= 387 388
* 52 6
= 1 390
mulS 17 1
law 392
refl 324
law 394
subst 391 324 384 393 395
refl 385
law 397
subst 389 384 324 396 398
+ 381 1
+ 380 1
+ 379 401
= 400 402
* 46 52
+ 404 5
+ 405 1
+ 404 8
= 406 407
all 408
spec 23 39 77
spec 409 40 410
spec 403 17 411
subst 383 385 325 399 412
= 376 76
refl 374
law 415
subst 414 38 41 77 416
subst 377 378 325 413 417
mulS 17 8
law 419
subst 373 374 325 418 420
* 52 1
= 368 422
addS 5 1
law 424
refl 323
law 426
subst 423 322 9 425 427
subst 369 370 325 421 428
intro 429
gen 430
mp 328 366 431
gen 432
gen 433
mp 45 320 434
intro 435
* 34 321
= 437 321
imp 36 438
all 439
* 34 0
= 441 0
ind 36
mul0 34
law 444
mp 442 443 445
* 34 6
= 447 1
+ 35 34
+ 67 34
= 450 1
+ 35 0
s 452
+ 67 0
s 454
= 455 1
s 35
s 67
= 458 321
refl 457
law 460
subst 459 35 1 77 461
= 455 321
add0 35
law 464
refl 453
law 466
subst 463 452 35 465 467
subst 456 457 321 462 468
addS 35 0
law 470
subst 451 453 321 469 471
mulS 34 1
law 473
subst 448 449 321 472 474
intro 475
gen 476
mp 440 446 477
mp 37 436 478
intro 479
* 0 321
= 481 0
imp 32 482
all 483
* 0 0
= 485 0
ind 32
mul0 0
law 488
mp 486 487 489
* 0 6
= 491 1
+ 31 0
+ 63 0
= 494 1
add0 31
law 496
subst 495 31 0 77 497
mulS 0 1
law 499
subst 492 493 0 498 500
intro 501
gen 502
mp 484 490 503
mp 33 480 504
intro 505
+ 52 18
= 507 1
+ 91 5
= 509 1
+ 156 1
+ 97 1
= 512 120
+ 52 5
+ 514 1
= 515 133
all 516
spec 23 5 77
spec 517 17 518
spec 513 1 519
= 509 13
refl 19
law 522
subst 521 18 156 162 523
subst 510 511 26 520 524
= 1 509
+ 91 1
= 527 118
+ 46 5
+ 529 1
= 530 122
all 531
spec 23 17 77
spec 532 5 533
spec 528 1 534
subst 526 19 20 535 523
subst 508 19 26 525 536
gen 537
gen 538
gen 539
mp 30 506 540
intro 541
+ 18 321
+ 17 322
= 543 544
imp 21 545
all 546
+ 8 0
+ 5 329
= 548 549
ind 21
+ 18 0
= 552 1
= 18 25
= 1 336
refl 329
law 556
subst 555 329 1 361 557
refl 8
law 559
subst 554 1 329 558 560
add0 8
law 562
subst 553 8 549 561 563
mp 550 551 564
+ 91 6
= 566 1
s 19
s 509
= 569 1
s 20
s 507
= 572 1
+ 17 9
+ 52 371
= 575 119
= 1 367
refl 322
law 578
subst 577 322 9 425 579
refl 574
law 581
subst 576 9 322 580 582
= 1 575
addS 17 8
law 585
subst 584 574 571 586 582
subst 573 574 544 583 587
= 569 321
refl 568
law 590
subst 589 19 20 77 591
subst 570 571 544 588 592
addS 18 1
law 594
subst 567 568 544 593 595
intro 596
gen 597
mp 547 565 598
gen 599
gen 600
mp 24 542 601
intro 602
+ 321 5
= 322 604
imp 14 605
all 606
= 329 2
ind 14
= 336 1
+ 0 5
= 1 611
spec 3 1 77
refl 2
law 614
subst 612 2 1 613 615
subst 610 1 2 616 361
mp 608 609 617
= 367 1
= 371 1
s 13
+ 6 17
= 1 622
spec 11 1 77
spec 10 5 624
refl 604
law 626
subst 623 604 621 625 627
= 371 321
refl 9
law 630
subst 629 8 13 77 631
subst 620 621 604 628 632
subst 619 9 604 633 425
intro 634
gen 635
mp 607 618 636
gen 637
mp 16 603 638
intro 639
+ 6 321
s 322
= 641 642
imp 10 643
all 644
+ 321 0
s 329
= 646 647
ind 10
+ 6 0
= 650 1
= 6 321
refl 321
law 653
subst 652 1 329 558 654
add0 321
law 656
subst 651 321 647 655 657
mp 648 649 658
s 17
+ 660 6
= 661 1
s 7
+ 660 5
s 664
= 665 1
s 9
s 371
= 668 321
refl 667
law 670
subst 669 9 322 580 671
= 665 321
refl 663
law 674
subst 673 7 9 77 675
subst 666 667 642 672 676
addS 6 1
law 678
subst 662 663 642 677 679
intro 680
gen 681
mp 645 659 682
gen 683
mp 12 640 684
intro 685
+ 0 321
= 687 321
imp 3 688
all 689
+ 0 0
= 691 0
ind 3
add0 0
law 694
mp 692 693 695
+ 0 6
= 697 1
s 2
s 611
= 700 321
refl 699
law 702
subst 701 2 1 77 703
addS 0 1
law 705
subst 698 699 321 704 706
intro 707
gen 708
mp 690 696 709
mp 4 686 710"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n3 + ((0 * n4) + ((Nat.succ 0) * n5)))) = (n1 + (n2 + (((Nat.succ 0) * n4) + (0 * n5))))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n3 + ((0 * n4) + ((Nat.succ 0) * n5)))) = (n1 + (n2 + (((Nat.succ 0) * n4) + (0 * n5))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_modeq_auto_60166b49fef39b22
