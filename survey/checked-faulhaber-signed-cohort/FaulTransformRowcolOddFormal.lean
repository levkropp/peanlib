import Replay
import FaulTransformRowcolOddLinked
import FaulTransformEvenColsTotalLinked
import FaulTransformOddColsTotalLinked
import FaulTransformEvenFubiniFormal
import FaulTransformColsBalanceOddFormal
import FaulTransformOddFubiniFormal
namespace Peanlib.FaulTransformRowcolOddFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulTransformRowcolOddLinked.target)))))
def expectedFullTarget : Form :=
  peanis_table% "v n4
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
imp 7 4
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 4
all 16
imp 17 4
v n2
* 1 14
+ 20 9
= 19 21
imp 22 4
all 23
imp 24 4
imp 25 4
imp 18 26
imp 27 4
v n5
s 29
+ 30 1
v n6
s 32
* 33 12
s 34
= 31 35
imp 36 4
all 37
imp 38 4
* 1 35
+ 40 29
= 19 41
imp 42 4
all 43
imp 44 4
imp 45 4
imp 39 46
imp 47 4
s 12
+ 49 1
v n7
= 50 51
imp 52 4
all 53
imp 54 4
s 19
+ 56 1
v n3
s 58
* 59 0
s 60
= 57 61
imp 62 4
all 63
imp 64 4
* 1 61
+ 66 19
= 29 67
imp 68 4
all 69
imp 70 4
imp 71 4
imp 65 72
imp 73 4
+ 59 1
v n11
s 76
* 77 12
s 78
= 75 79
imp 80 4
all 81
imp 82 4
* 1 79
+ 84 58
= 19 85
imp 86 4
all 87
imp 88 4
imp 89 4
imp 83 90
imp 91 4
v n12
= 50 93
imp 94 4
all 95
imp 96 4
v n19
s 98
+ 99 1
v n13
= 100 101
imp 102 4
all 103
imp 104 4
= 1 9
imp 105 106
+ 101 1
= 108 98
imp 109 4
all 110
imp 111 4
v n16
+ 113 58
v n22
= 114 115
s 10
+ 117 1
= 118 14
imp 119 4
all 120
imp 121 4
+ 20 10
= 19 123
imp 124 4
all 125
imp 126 4
imp 127 4
imp 122 128
imp 129 4
v n27
= 57 131
imp 132 4
all 133
imp 134 4
* 56 58
s 136
= 50 137
imp 138 4
all 139
imp 140 4
* 1 137
+ 142 12
= 0 143
imp 144 4
all 145
imp 146 4
imp 147 4
imp 141 148
imp 149 4
* 56 12
s 151
+ 152 1
s 56
* 154 58
s 155
= 153 156
imp 157 4
all 158
imp 159 4
* 1 156
+ 161 151
= 0 162
imp 163 4
all 164
imp 165 4
imp 166 4
imp 160 167
imp 168 4
imp 150 169
imp 135 170
all 171
all 172
v n25
s 174
* 175 12
s 176
= 31 177
imp 178 4
all 179
imp 180 4
* 1 177
+ 182 29
= 19 183
imp 184 4
all 185
imp 186 4
imp 187 4
imp 181 188
imp 189 4
imp 190 4
imp 173 191
imp 192 4
imp 193 4
imp 130 194
imp 195 4
imp 196 4
all 197
imp 198 4
imp 199 4
all 200
imp 201 4
v n21
= 57 203
imp 204 4
all 205
imp 206 4
imp 207 170
all 208
all 209
s 0
+ 211 1
* 99 12
s 213
= 212 214
imp 215 4
all 216
imp 217 4
* 1 214
+ 219 0
= 19 220
imp 221 4
all 222
imp 223 4
imp 224 4
imp 218 225
imp 226 4
imp 227 4
imp 210 228
imp 229 4
imp 230 4
imp 130 231
imp 232 4
imp 233 4
all 234
imp 235 4
imp 236 4
all 237
imp 238 4
v n8
= 57 240
imp 241 4
all 242
imp 243 4
imp 244 170
all 245
all 246
= 75 35
imp 248 4
all 249
imp 250 4
+ 40 58
= 19 252
imp 253 4
all 254
imp 255 4
imp 256 4
imp 251 257
imp 258 4
imp 259 4
imp 247 260
imp 261 4
imp 262 4
imp 130 263
imp 264 4
imp 265 4
all 266
imp 267 4
imp 268 4
all 269
imp 270 4
* 12 1
* 272 0
= 273 19
imp 274 4
imp 271 275
imp 276 4
imp 277 4
imp 239 278
imp 279 4
imp 280 4
imp 202 281
imp 282 4
imp 283 4
imp 116 284
imp 285 4
imp 286 4
all 287
imp 288 4
imp 289 4
all 290
imp 291 4
imp 292 4
all 293
imp 294 4
imp 295 4
all 296
imp 297 4
imp 112 298
imp 299 4
imp 107 300
imp 301 4
= 101 2
imp 303 4
all 304
imp 305 4
= 19 1
imp 306 307
imp 306 4
= 19 9
imp 309 310
imp 311 4
imp 308 312
imp 313 4
imp 314 4
imp 302 315
imp 316 4
imp 317 4
all 318
imp 319 4
s 93
+ 321 1
= 322 51
imp 323 4
all 324
imp 325 4
imp 326 106
+ 51 1
= 328 93
imp 329 4
all 330
imp 331 4
v n10
+ 333 58
v n15
= 334 335
v n20
= 57 337
imp 338 4
all 339
imp 340 4
imp 341 170
all 342
all 343
v n18
s 345
* 346 12
s 347
= 31 348
imp 349 4
all 350
imp 351 4
* 1 348
+ 353 29
= 19 354
imp 355 4
all 356
imp 357 4
imp 358 4
imp 352 359
imp 360 4
imp 361 4
imp 344 362
imp 363 4
imp 364 4
imp 130 365
imp 366 4
imp 367 4
all 368
imp 369 4
imp 370 4
all 371
imp 372 4
= 57 335
imp 374 4
all 375
imp 376 4
imp 377 170
all 378
all 379
s 101
* 381 12
s 382
= 212 383
imp 384 4
all 385
imp 386 4
* 1 383
+ 388 0
= 19 389
imp 390 4
all 391
imp 392 4
imp 393 4
imp 387 394
imp 395 4
imp 396 4
imp 380 397
imp 398 4
imp 399 4
imp 130 400
imp 401 4
imp 402 4
all 403
imp 404 4
imp 405 4
all 406
imp 407 4
imp 408 278
imp 409 4
imp 410 4
imp 373 411
imp 412 4
imp 413 4
imp 336 414
imp 415 4
imp 416 4
all 417
imp 418 4
imp 419 4
all 420
imp 421 4
imp 422 4
all 423
imp 424 4
imp 425 4
all 426
imp 427 4
imp 332 428
imp 429 4
imp 327 430
imp 431 4
= 58 272
imp 433 4
imp 432 434
imp 435 4
imp 436 4
imp 320 437
imp 438 4
imp 439 4
all 440
imp 441 4
imp 442 4
all 443
imp 444 4
v n17
* 30 446
s 447
= 50 448
imp 449 4
all 450
imp 451 4
* 1 448
+ 453 12
= 345 454
imp 455 4
all 456
imp 457 4
imp 458 4
imp 452 459
imp 460 4
= 19 272
imp 462 4
imp 461 463
imp 464 4
imp 465 4
imp 445 466
imp 467 4
imp 468 4
all 469
imp 470 4
imp 471 4
all 472
imp 473 4
+ 19 12
s 475
+ 476 1
s 59
* 478 0
s 479
= 477 480
imp 481 4
all 482
imp 483 4
* 1 480
+ 485 475
= 29 486
imp 487 4
all 488
imp 489 4
imp 490 4
imp 484 491
imp 492 4
imp 493 4
imp 474 494
imp 495 4
imp 496 4
imp 74 497
imp 498 4
imp 499 4
all 500
imp 501 4
imp 502 4
all 503
imp 504 4
imp 97 505
all 506
imp 507 4
imp 92 508
imp 509 4
imp 510 4
imp 28 511
imp 512 4
imp 513 4
all 514
imp 515 4
imp 516 4
all 517
imp 518 4
imp 519 494
imp 520 4
imp 521 4
imp 74 522
imp 523 4
imp 524 4
all 525
imp 526 4
imp 527 4
all 528
imp 529 4
imp 55 530
all 531
imp 532 4
imp 48 533
imp 534 4
imp 535 4
imp 28 536
imp 537 4
imp 538 4
all 539
imp 540 4
imp 541 4
all 542
imp 543 4
= 212 35
imp 545 4
all 546
imp 547 4
+ 40 0
= 19 549
imp 550 4
all 551
imp 552 4
imp 553 4
imp 548 554
imp 555 4
imp 309 307
imp 306 310
imp 558 4
imp 557 559
imp 560 4
imp 561 4
imp 302 562
imp 563 4
imp 564 4
all 565
imp 566 4
imp 567 437
imp 568 4
imp 569 4
all 570
imp 571 4
imp 572 4
all 573
imp 574 4
imp 575 466
imp 576 4
imp 577 4
all 578
imp 579 4
imp 580 4
all 581
imp 582 4
imp 583 494
imp 584 4
imp 585 4
imp 74 586
imp 587 4
imp 588 4
all 589
imp 590 4
imp 591 4
all 592
imp 593 4
imp 97 594
all 595
imp 596 4
imp 92 597
imp 598 4
imp 599 4
imp 28 600
imp 601 4
imp 602 4
all 603
imp 604 4
imp 605 4
all 606
imp 607 4
imp 608 494
imp 609 4
imp 610 4
imp 74 611
imp 612 4
imp 613 4
all 614
imp 615 4
imp 616 4
all 617
imp 618 4
imp 55 619
all 620
imp 621 4
imp 556 622
imp 623 4
imp 624 4
imp 28 625
imp 626 4
imp 627 4
all 628
imp 629 4
imp 630 4
all 631
imp 632 4
* 30 93
s 634
= 57 635
imp 636 4
all 637
imp 638 4
* 1 635
+ 640 19
= 101 641
imp 642 4
all 643
imp 644 4
imp 645 4
imp 639 646
imp 647 4
+ 77 1
= 649 29
imp 650 4
all 651
imp 652 4
imp 653 106
+ 29 1
= 655 76
imp 656 4
all 657
imp 658 4
+ 240 58
v n14
= 660 661
= 57 98
imp 663 4
all 664
imp 665 4
imp 666 170
all 667
all 668
s 446
* 670 12
s 671
= 31 672
imp 673 4
all 674
imp 675 4
* 1 672
+ 677 29
= 19 678
imp 679 4
all 680
imp 681 4
imp 682 4
imp 676 683
imp 684 4
imp 685 4
imp 669 686
imp 687 4
imp 688 4
imp 130 689
imp 690 4
imp 691 4
all 692
imp 693 4
imp 694 4
all 695
imp 696 4
= 57 101
imp 698 4
all 699
imp 700 4
imp 701 170
all 702
all 703
= 212 79
imp 705 4
all 706
imp 707 4
+ 84 0
= 19 709
imp 710 4
all 711
imp 712 4
imp 713 4
imp 708 714
imp 715 4
imp 716 4
imp 704 717
imp 718 4
imp 719 4
imp 130 720
imp 721 4
imp 722 4
all 723
imp 724 4
imp 725 4
all 726
imp 727 4
imp 728 278
imp 729 4
imp 730 4
imp 697 731
imp 732 4
imp 733 4
imp 662 734
imp 735 4
imp 736 4
all 737
imp 738 4
imp 739 4
all 740
imp 741 4
imp 742 4
all 743
imp 744 4
imp 745 4
all 746
imp 747 4
imp 659 748
imp 749 4
imp 654 750
imp 751 4
imp 752 463
imp 753 4
imp 754 4
imp 648 755
imp 756 4
imp 757 4
all 758
imp 759 4
imp 760 4
all 761
imp 762 4
imp 763 494
imp 764 4
imp 765 4
imp 74 766
imp 767 4
imp 768 4
all 769
imp 770 4
imp 771 4
all 772
imp 773 4
imp 55 774
all 775
imp 776 4
imp 259 777
imp 778 4
imp 779 4
imp 28 780
imp 781 4
imp 782 4
all 783
imp 784 4
imp 785 4
all 786
imp 787 4
+ 12 1
= 19 789
imp 788 790
imp 633 791
imp 544 792
imp 8 793
all 794
all 795
all 796
all 797
all 798
all 799"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulTransformRowcolOddLinked.target = (.imp FaulTransformEvenColsTotalLinked.target (.imp FaulTransformOddColsTotalLinked.target (.imp Peanlib.FaulTransformEvenFubiniFormal.fullTarget (.imp Peanlib.FaulTransformColsBalanceOddFormal.fullTarget (.imp Peanlib.FaulTransformOddFubiniFormal.fullTarget fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulTransformEvenColsTotalLinked.target (.imp FaulTransformOddColsTotalLinked.target (.imp Peanlib.FaulTransformEvenFubiniFormal.fullTarget (.imp Peanlib.FaulTransformColsBalanceOddFormal.fullTarget (.imp Peanlib.FaulTransformOddFubiniFormal.fullTarget fullTarget))))) := terminalExact ▸ FaulTransformRowcolOddLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulTransformEvenColsTotalLinked.target)
    FaulTransformEvenColsTotalLinked.paProof.2.1 h0 FaulTransformEvenColsTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulTransformOddColsTotalLinked.target)
    FaulTransformOddColsTotalLinked.paProof.2.1 h1 FaulTransformOddColsTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulTransformEvenFubiniFormal.fullTarget)
    Peanlib.FaulTransformEvenFubiniFormal.fullPA.2.1 h2 Peanlib.FaulTransformEvenFubiniFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulTransformColsBalanceOddFormal.fullTarget)
    Peanlib.FaulTransformColsBalanceOddFormal.fullPA.2.1 h3 Peanlib.FaulTransformColsBalanceOddFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := Peanlib.FaulTransformOddFubiniFormal.fullTarget)
    Peanlib.FaulTransformOddFubiniFormal.fullPA.2.1 h4 Peanlib.FaulTransformOddFubiniFormal.fullDerivation
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulTransformRowcolOddFormal
#print axioms Peanlib.FaulTransformRowcolOddFormal.fullTargetExact
#print axioms Peanlib.FaulTransformRowcolOddFormal.fullDerivation
#print axioms Peanlib.FaulTransformRowcolOddFormal.fullPA
#print axioms Peanlib.FaulTransformRowcolOddFormal.exportedNegative
