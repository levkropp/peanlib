import Replay
import FaulTransformColsBalanceOddLinked
import FaulTransformColsFoldOddLinked
import FaulTransformColBalanceOddFormal
namespace Peanlib.FaulTransformColsBalanceOddFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulTransformColsBalanceOddLinked.target))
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
v n8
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
+ 76 58
v n22
= 113 114
s 10
+ 116 1
= 117 14
imp 118 4
all 119
imp 120 4
+ 20 10
= 19 122
imp 123 4
all 124
imp 125 4
imp 126 4
imp 121 127
imp 128 4
v n27
= 57 130
imp 131 4
all 132
imp 133 4
* 56 58
s 135
= 50 136
imp 137 4
all 138
imp 139 4
* 1 136
+ 141 12
= 0 142
imp 143 4
all 144
imp 145 4
imp 146 4
imp 140 147
imp 148 4
* 56 12
s 150
+ 151 1
s 56
* 153 58
s 154
= 152 155
imp 156 4
all 157
imp 158 4
* 1 155
+ 160 150
= 0 161
imp 162 4
all 163
imp 164 4
imp 165 4
imp 159 166
imp 167 4
imp 149 168
imp 134 169
all 170
all 171
v n25
s 173
* 174 12
s 175
= 31 176
imp 177 4
all 178
imp 179 4
* 1 176
+ 181 29
= 19 182
imp 183 4
all 184
imp 185 4
imp 186 4
imp 180 187
imp 188 4
imp 189 4
imp 172 190
imp 191 4
imp 192 4
imp 129 193
imp 194 4
imp 195 4
all 196
imp 197 4
imp 198 4
all 199
imp 200 4
v n16
= 57 202
imp 203 4
all 204
imp 205 4
imp 206 169
all 207
all 208
s 0
+ 210 1
v n14
s 212
* 213 12
s 214
= 211 215
imp 216 4
all 217
imp 218 4
* 1 215
+ 220 0
= 19 221
imp 222 4
all 223
imp 224 4
imp 225 4
imp 219 226
imp 227 4
imp 228 4
imp 209 229
imp 230 4
imp 231 4
imp 129 232
imp 233 4
imp 234 4
all 235
imp 236 4
imp 237 4
all 238
imp 239 4
= 57 101
imp 241 4
all 242
imp 243 4
imp 244 169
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
imp 129 263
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
imp 240 278
imp 279 4
imp 280 4
imp 201 281
imp 282 4
imp 283 4
imp 115 284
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
s 51
+ 321 1
= 322 93
imp 323 4
all 324
imp 325 4
imp 326 106
+ 93 1
= 328 51
imp 329 4
all 330
imp 331 4
v n15
+ 333 58
v n10
= 334 335
= 57 333
imp 337 4
all 338
imp 339 4
imp 340 169
all 341
all 342
v n13
s 344
* 345 12
s 346
= 31 347
imp 348 4
all 349
imp 350 4
* 1 347
+ 352 29
= 19 353
imp 354 4
all 355
imp 356 4
imp 357 4
imp 351 358
imp 359 4
imp 360 4
imp 343 361
imp 362 4
imp 363 4
imp 129 364
imp 365 4
imp 366 4
all 367
imp 368 4
imp 369 4
all 370
imp 371 4
v n20
= 57 373
imp 374 4
all 375
imp 376 4
imp 377 169
all 378
all 379
v n18
s 381
* 382 12
s 383
= 211 384
imp 385 4
all 386
imp 387 4
* 1 384
+ 389 0
= 19 390
imp 391 4
all 392
imp 393 4
imp 394 4
imp 388 395
imp 396 4
imp 397 4
imp 380 398
imp 399 4
imp 400 4
imp 129 401
imp 402 4
imp 403 4
all 404
imp 405 4
imp 406 4
all 407
imp 408 4
imp 409 278
imp 410 4
imp 411 4
imp 372 412
imp 413 4
imp 414 4
imp 336 415
imp 416 4
imp 417 4
all 418
imp 419 4
imp 420 4
all 421
imp 422 4
imp 423 4
all 424
imp 425 4
imp 426 4
all 427
imp 428 4
imp 332 429
imp 430 4
imp 327 431
imp 432 4
= 58 272
imp 434 4
imp 433 435
imp 436 4
imp 437 4
imp 320 438
imp 439 4
imp 440 4
all 441
imp 442 4
imp 443 4
all 444
imp 445 4
s 335
v n17
* 447 448
s 449
= 50 450
imp 451 4
all 452
imp 453 4
* 1 450
+ 455 12
= 381 456
imp 457 4
all 458
imp 459 4
imp 460 4
imp 454 461
imp 462 4
= 19 272
imp 464 4
imp 463 465
imp 466 4
imp 467 4
imp 446 468
imp 469 4
imp 470 4
all 471
imp 472 4
imp 473 4
all 474
imp 475 4
+ 19 12
s 477
+ 478 1
s 59
* 480 0
s 481
= 479 482
imp 483 4
all 484
imp 485 4
* 1 482
+ 487 477
= 29 488
imp 489 4
all 490
imp 491 4
imp 492 4
imp 486 493
imp 494 4
imp 495 4
imp 476 496
imp 497 4
imp 498 4
imp 74 499
imp 500 4
imp 501 4
all 502
imp 503 4
imp 504 4
all 505
imp 506 4
imp 97 507
all 508
imp 509 4
imp 92 510
imp 511 4
imp 512 4
imp 28 513
imp 514 4
imp 515 4
all 516
imp 517 4
imp 518 4
all 519
imp 520 4
imp 521 496
imp 522 4
imp 523 4
imp 74 524
imp 525 4
imp 526 4
all 527
imp 528 4
imp 529 4
all 530
imp 531 4
imp 55 532
all 533
imp 534 4
imp 48 535
imp 536 4
imp 537 4
imp 28 538
imp 539 4
imp 540 4
all 541
imp 542 4
imp 543 4
all 544
imp 545 4
= 211 35
imp 547 4
all 548
imp 549 4
+ 40 0
= 19 551
imp 552 4
all 553
imp 554 4
imp 555 4
imp 550 556
imp 557 4
imp 309 307
imp 306 310
imp 560 4
imp 559 561
imp 562 4
imp 563 4
imp 302 564
imp 565 4
imp 566 4
all 567
imp 568 4
imp 569 438
imp 570 4
imp 571 4
all 572
imp 573 4
imp 574 4
all 575
imp 576 4
imp 577 468
imp 578 4
imp 579 4
all 580
imp 581 4
imp 582 4
all 583
imp 584 4
imp 585 496
imp 586 4
imp 587 4
imp 74 588
imp 589 4
imp 590 4
all 591
imp 592 4
imp 593 4
all 594
imp 595 4
imp 97 596
all 597
imp 598 4
imp 92 599
imp 600 4
imp 601 4
imp 28 602
imp 603 4
imp 604 4
all 605
imp 606 4
imp 607 4
all 608
imp 609 4
imp 610 496
imp 611 4
imp 612 4
imp 74 613
imp 614 4
imp 615 4
all 616
imp 617 4
imp 618 4
all 619
imp 620 4
imp 55 621
all 622
imp 623 4
imp 558 624
imp 625 4
imp 626 4
imp 28 627
imp 628 4
imp 629 4
all 630
imp 631 4
imp 632 4
all 633
imp 634 4
* 30 93
s 636
= 57 637
imp 638 4
all 639
imp 640 4
* 1 637
+ 642 19
= 344 643
imp 644 4
all 645
imp 646 4
imp 647 4
imp 641 648
imp 649 4
+ 77 1
= 651 29
imp 652 4
all 653
imp 654 4
imp 655 106
+ 29 1
= 657 76
imp 658 4
all 659
imp 660 4
+ 101 58
= 662 212
= 57 98
imp 664 4
all 665
imp 666 4
imp 667 169
all 668
all 669
s 448
* 671 12
s 672
= 31 673
imp 674 4
all 675
imp 676 4
* 1 673
+ 678 29
= 19 679
imp 680 4
all 681
imp 682 4
imp 683 4
imp 677 684
imp 685 4
imp 686 4
imp 670 687
imp 688 4
imp 689 4
imp 129 690
imp 691 4
imp 692 4
all 693
imp 694 4
imp 695 4
all 696
imp 697 4
= 57 344
imp 699 4
all 700
imp 701 4
imp 702 169
all 703
all 704
= 211 79
imp 706 4
all 707
imp 708 4
+ 84 0
= 19 710
imp 711 4
all 712
imp 713 4
imp 714 4
imp 709 715
imp 716 4
imp 717 4
imp 705 718
imp 719 4
imp 720 4
imp 129 721
imp 722 4
imp 723 4
all 724
imp 725 4
imp 726 4
all 727
imp 728 4
imp 729 278
imp 730 4
imp 731 4
imp 698 732
imp 733 4
imp 734 4
imp 663 735
imp 736 4
imp 737 4
all 738
imp 739 4
imp 740 4
all 741
imp 742 4
imp 743 4
all 744
imp 745 4
imp 746 4
all 747
imp 748 4
imp 661 749
imp 750 4
imp 656 751
imp 752 4
imp 753 465
imp 754 4
imp 755 4
imp 650 756
imp 757 4
imp 758 4
all 759
imp 760 4
imp 761 4
all 762
imp 763 4
imp 764 496
imp 765 4
imp 766 4
imp 74 767
imp 768 4
imp 769 4
all 770
imp 771 4
imp 772 4
all 773
imp 774 4
imp 55 775
all 776
imp 777 4
imp 259 778
imp 779 4
imp 780 4
imp 28 781
imp 782 4
imp 783 4
all 784
imp 785 4
imp 786 4
all 787
imp 788 4
+ 12 1
= 19 790
imp 789 791
imp 635 792
imp 546 793
imp 8 794
all 795
all 796
all 797
all 798
all 799
all 800"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulTransformColsBalanceOddLinked.target = (.imp FaulTransformColsFoldOddLinked.target (.imp Peanlib.FaulTransformColBalanceOddFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulTransformColsFoldOddLinked.target (.imp Peanlib.FaulTransformColBalanceOddFormal.fullTarget fullTarget)) := terminalExact ▸ FaulTransformColsBalanceOddLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulTransformColsFoldOddLinked.target)
    FaulTransformColsFoldOddLinked.paProof.2.1 h0 FaulTransformColsFoldOddLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulTransformColBalanceOddFormal.fullTarget)
    Peanlib.FaulTransformColBalanceOddFormal.fullPA.2.1 h1 Peanlib.FaulTransformColBalanceOddFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulTransformColsBalanceOddFormal
#print axioms Peanlib.FaulTransformColsBalanceOddFormal.fullTargetExact
#print axioms Peanlib.FaulTransformColsBalanceOddFormal.fullDerivation
#print axioms Peanlib.FaulTransformColsBalanceOddFormal.fullPA
#print axioms Peanlib.FaulTransformColsBalanceOddFormal.exportedNegative
