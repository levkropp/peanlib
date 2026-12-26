import Replay
import PellGeneratorUniqLinked
import PellGeneratorFundFormal
import PellGeneratorFundOrderLinked
namespace Peanlib.PellGeneratorUniqFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellGeneratorUniqLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n9
v n8
* 0 1
z
= 2 3
v n7
v n6
* 5 6
= 7 3
v n5
v n4
* 9 10
= 11 3
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
v n3
v n2
* 35 36
= 37 3
v n1
v n0
* 39 40
= 41 3
* 35 35
* 36 36
+ 43 44
* 39 39
* 40 40
+ 46 47
* 1 48
* 40 39
+ 50 41
* 0 51
+ 49 52
+ 45 53
+ 54 3
* 36 35
+ 56 37
* 0 48
* 1 51
+ 58 59
+ 57 60
+ 61 32
= 55 62
+ 32 5
s 64
+ 65 40
= 66 1
bot
imp 67 68
all 69
imp 70 68
s 9
+ 72 40
= 73 6
imp 74 68
all 75
imp 76 68
v n12
* 78 48
v n13
* 80 51
+ 79 81
+ 45 82
+ 83 3
* 80 48
* 78 51
+ 85 86
+ 57 87
+ 88 32
= 84 89
= 10 3
+ 32 3
* 92 92
+ 93 32
+ 3 3
* 95 95
+ 96 3
+ 94 97
* 98 98
+ 99 94
s 100
+ 101 40
* 32 39
s 103
= 102 104
imp 105 68
all 106
imp 107 68
* 40 104
+ 109 100
= 36 110
imp 111 68
all 112
imp 113 68
imp 114 68
imp 108 115
imp 116 68
+ 6 9
* 118 118
+ 119 6
+ 10 35
* 121 121
+ 122 10
+ 120 123
* 124 124
+ 125 120
s 126
+ 127 40
s 1
* 129 39
s 130
= 128 131
imp 132 68
all 133
imp 134 68
* 40 131
+ 136 126
= 36 137
imp 138 68
all 139
imp 140 68
imp 141 68
imp 135 142
imp 143 68
s 35
+ 145 40
v n11
= 146 147
imp 148 68
all 149
imp 150 68
s 36
+ 152 40
* 145 10
s 154
= 153 155
imp 156 68
all 157
imp 158 68
* 40 155
+ 160 36
= 9 161
imp 162 68
all 163
imp 164 68
imp 165 68
imp 159 166
imp 167 68
s 39
+ 169 40
s 145
* 171 10
s 172
= 170 173
imp 174 68
all 175
imp 176 68
* 40 173
+ 178 39
= 9 179
imp 180 68
all 181
imp 182 68
imp 183 68
imp 177 184
imp 185 68
+ 5 6
* 187 187
+ 188 5
+ 9 10
* 190 190
+ 191 9
+ 189 192
* 193 193
+ 194 189
= 0 195
+ 35 36
* 197 197
+ 198 35
+ 39 40
* 200 200
+ 201 39
+ 199 202
* 203 203
+ 204 199
= 1 205
v n30
* 5 207
v n29
* 6 209
+ 208 210
v n32
v n28
* 9 213
v n27
* 10 215
+ 214 216
* 212 217
v n31
* 10 213
* 9 215
+ 220 221
* 219 222
+ 218 223
+ 211 224
+ 225 36
* 6 207
* 5 209
+ 227 228
* 219 217
* 212 222
+ 230 231
+ 229 232
+ 233 35
= 226 234
* 5 213
* 6 215
+ 236 237
* 9 207
* 10 209
+ 239 240
+ 238 241
+ 242 40
* 6 213
* 5 215
+ 244 245
* 10 207
* 9 209
+ 247 248
+ 246 249
+ 250 39
= 243 251
imp 252 68
imp 42 253
imp 254 68
imp 255 68
imp 235 256
imp 257 68
imp 258 68
imp 38 259
imp 260 68
imp 261 68
imp 206 262
imp 263 68
imp 264 68
imp 196 265
imp 266 68
imp 267 68
all 268
imp 269 68
imp 270 68
all 271
imp 272 68
imp 273 68
all 274
imp 275 68
imp 276 68
all 277
imp 278 68
imp 279 68
all 280
imp 281 68
imp 282 68
all 283
imp 284 68
imp 285 68
all 286
imp 287 68
imp 288 68
all 289
imp 290 68
imp 186 291
imp 168 292
imp 151 293
all 294
all 295
all 296
imp 297 68
imp 144 298
imp 299 68
imp 300 68
imp 117 301
imp 302 68
imp 303 68
all 304
imp 305 68
imp 306 68
all 307
imp 308 68
imp 91 309
= 9 3
+ 32 40
= 312 9
imp 313 68
all 314
imp 315 68
s 147
* 317 39
s 318
= 128 319
imp 320 68
all 321
imp 322 68
* 40 319
+ 324 126
= 36 325
imp 326 68
all 327
imp 328 68
imp 329 68
imp 323 330
imp 331 68
v n14
= 146 333
imp 334 68
all 335
imp 336 68
v n34
* 5 338
v n33
* 6 340
+ 339 341
v n36
* 9 212
* 10 219
+ 344 345
* 343 346
v n35
* 10 212
* 9 219
+ 349 350
* 348 351
+ 347 352
+ 342 353
+ 354 36
* 6 338
* 5 340
+ 356 357
* 348 346
* 343 351
+ 359 360
+ 358 361
+ 362 35
= 355 363
* 5 212
* 6 219
+ 365 366
* 9 338
* 10 340
+ 368 369
+ 367 370
+ 371 40
* 6 212
* 5 219
+ 373 374
* 10 338
* 9 340
+ 376 377
+ 375 378
+ 379 39
= 372 380
imp 381 68
imp 42 382
imp 383 68
imp 384 68
imp 364 385
imp 386 68
imp 387 68
imp 38 388
imp 389 68
imp 390 68
imp 206 391
imp 392 68
imp 393 68
imp 196 394
imp 395 68
imp 396 68
all 397
imp 398 68
imp 399 68
all 400
imp 401 68
imp 402 68
all 403
imp 404 68
imp 405 68
all 406
imp 407 68
imp 408 68
all 409
imp 410 68
imp 411 68
all 412
imp 413 68
imp 414 68
all 415
imp 416 68
imp 417 68
all 418
imp 419 68
imp 186 420
imp 168 421
imp 337 422
all 423
all 424
all 425
imp 426 68
imp 332 427
imp 428 68
imp 429 68
imp 117 430
imp 431 68
imp 432 68
all 433
imp 434 68
imp 435 68
all 436
imp 437 68
= 5 35
= 6 36
= 9 40
= 10 39
imp 442 68
imp 441 443
imp 444 68
imp 445 68
imp 440 446
imp 447 68
imp 448 68
imp 439 449
imp 450 68
imp 438 451
all 452
all 453
all 454
all 455
imp 316 456
imp 311 457
imp 458 68
imp 310 459
imp 460 68
= 0 35
= 1 36
= 5 39
= 6 40
imp 465 68
imp 464 466
imp 467 68
imp 468 68
imp 463 469
imp 470 68
imp 471 68
imp 462 472
imp 473 68
imp 474 68
= 0 36
= 1 35
= 5 40
= 6 39
imp 479 68
imp 478 480
imp 481 68
imp 482 68
imp 477 483
imp 484 68
imp 485 68
imp 476 486
imp 487 68
imp 475 488
imp 489 68
imp 461 490
imp 491 68
imp 492 68
imp 12 493
imp 494 68
imp 495 68
all 496
imp 497 68
imp 498 68
all 499
imp 500 68
imp 501 68
all 502
imp 503 68
imp 504 68
all 505
imp 506 68
imp 507 68
all 508
imp 509 68
imp 510 68
all 511
imp 512 68
imp 90 513
imp 42 514
imp 38 515
all 516
all 517
all 518
all 519
imp 520 68
imp 77 521
imp 522 68
imp 523 68
imp 71 524
imp 525 68
+ 32 35
s 527
+ 528 40
= 529 10
imp 530 68
all 531
imp 532 68
= 170 36
imp 534 68
all 535
imp 536 68
v n26
* 5 538
v n25
* 6 540
+ 539 541
v n24
* 9 543
v n23
* 10 545
+ 544 546
* 212 547
* 10 543
* 9 545
+ 549 550
* 219 551
+ 548 552
+ 542 553
+ 554 36
* 6 538
* 5 540
+ 556 557
* 219 547
* 212 551
+ 559 560
+ 558 561
+ 562 35
= 555 563
* 5 543
* 6 545
+ 565 566
* 9 538
* 10 540
+ 568 569
+ 567 570
+ 571 40
* 6 543
* 5 545
+ 573 574
* 10 538
* 9 540
+ 576 577
+ 575 578
+ 579 39
= 572 580
imp 581 68
imp 42 582
imp 583 68
imp 584 68
imp 564 585
imp 586 68
imp 587 68
imp 38 588
imp 589 68
imp 590 68
imp 206 591
imp 592 68
imp 593 68
imp 196 594
imp 595 68
imp 596 68
all 597
imp 598 68
imp 599 68
all 600
imp 601 68
imp 602 68
all 603
imp 604 68
imp 605 68
all 606
imp 607 68
imp 608 68
all 609
imp 610 68
imp 611 68
all 612
imp 613 68
imp 614 68
all 615
imp 616 68
imp 617 68
all 618
imp 619 68
imp 186 620
imp 168 621
imp 151 622
all 623
all 624
all 625
imp 626 68
imp 144 627
imp 628 68
imp 629 68
imp 117 630
imp 631 68
imp 632 68
all 633
imp 634 68
imp 635 68
all 636
imp 637 68
imp 91 638
* 343 217
* 348 222
+ 640 641
+ 211 642
+ 643 36
* 348 217
* 343 222
+ 645 646
+ 229 647
+ 648 35
= 644 649
imp 650 256
imp 651 68
imp 652 68
imp 38 653
imp 654 68
imp 655 68
imp 206 656
imp 657 68
imp 658 68
imp 196 659
imp 660 68
imp 661 68
all 662
imp 663 68
imp 664 68
all 665
imp 666 68
imp 667 68
all 668
imp 669 68
imp 670 68
all 671
imp 672 68
imp 673 68
all 674
imp 675 68
imp 676 68
all 677
imp 678 68
imp 679 68
all 680
imp 681 68
imp 682 68
all 683
imp 684 68
imp 186 685
imp 168 686
imp 337 687
all 688
all 689
all 690
imp 691 68
imp 332 692
imp 693 68
imp 694 68
imp 117 695
imp 696 68
imp 697 68
all 698
imp 699 68
imp 700 68
all 701
imp 702 68
imp 703 451
all 704
all 705
all 706
all 707
imp 316 708
imp 311 709
imp 710 68
imp 639 711
imp 712 68
imp 713 490
imp 714 68
imp 715 68
imp 12 716
imp 717 68
imp 718 68
all 719
imp 720 68
imp 721 68
all 722
imp 723 68
imp 724 68
all 725
imp 726 68
imp 727 68
all 728
imp 729 68
imp 730 68
all 731
imp 732 68
imp 733 68
all 734
imp 735 68
imp 90 736
imp 42 737
imp 38 738
all 739
all 740
all 741
all 742
imp 743 68
imp 537 744
imp 745 68
imp 746 68
imp 533 747
imp 748 68
= 9 39
= 10 40
imp 751 68
imp 750 752
imp 753 68
imp 754 68
imp 440 755
imp 756 68
imp 757 68
imp 439 758
imp 759 68
imp 749 760
imp 526 761
imp 63 762
imp 42 763
imp 38 764
imp 34 765
imp 12 766
imp 8 767
imp 4 768
all 769
all 770
all 771
all 772
all 773
all 774
all 775
all 776
all 777
all 778"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellGeneratorUniqLinked.target = (.imp Peanlib.PellGeneratorFundFormal.fullTarget (.imp PellGeneratorFundOrderLinked.target fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellGeneratorFundFormal.fullTarget (.imp PellGeneratorFundOrderLinked.target fullTarget)) := terminalExact ▸ PellGeneratorUniqLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellGeneratorFundFormal.fullTarget)
    Peanlib.PellGeneratorFundFormal.fullPA.2.1 h0 Peanlib.PellGeneratorFundFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := PellGeneratorFundOrderLinked.target)
    PellGeneratorFundOrderLinked.paProof.2.1 h1 PellGeneratorFundOrderLinked.paProof.2.2
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellGeneratorUniqFormal
#print axioms Peanlib.PellGeneratorUniqFormal.fullTargetExact
#print axioms Peanlib.PellGeneratorUniqFormal.fullDerivation
#print axioms Peanlib.PellGeneratorUniqFormal.fullPA
#print axioms Peanlib.PellGeneratorUniqFormal.exportedNegative
