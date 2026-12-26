import Replay
import FaulTransformEvenFubiniLinked
import FaulTransformEvenRowsZeroLinked
import FaulTransformEvenZeroheightLinked
import FaulTransformEvenRowsPeelLinked
import FaulTransformEvenColsTotalLinked
import FaulTransformEvenExtendLinked
namespace Peanlib.FaulTransformEvenFubiniFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulTransformEvenFubiniLinked.target)))))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n4
s 22
+ 23 2
v n5
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 4
+ 42 2
v n6
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n3
s 51
* 52 22
s 53
= 50 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 25 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
+ 52 2
v n11
s 69
* 70 4
s 71
= 68 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 51
= 12 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
v n12
= 43 86
imp 87 8
all 88
imp 89 8
v n20
s 91
+ 92 2
v n13
= 93 94
imp 95 8
all 96
imp 97 8
= 2 0
imp 98 99
+ 94 2
= 101 91
imp 102 8
all 103
imp 104 8
v n16
+ 106 51
v n23
= 107 108
s 1
+ 110 2
= 111 6
imp 112 8
all 113
imp 114 8
+ 13 1
= 12 116
imp 117 8
all 118
imp 119 8
imp 120 8
imp 115 121
imp 122 8
v n28
= 50 124
imp 125 8
all 126
imp 127 8
* 49 51
s 129
= 43 130
imp 131 8
all 132
imp 133 8
* 2 130
+ 135 4
= 22 136
imp 137 8
all 138
imp 139 8
imp 140 8
imp 134 141
imp 142 8
* 49 4
s 144
+ 145 2
s 49
* 147 51
s 148
= 146 149
imp 150 8
all 151
imp 152 8
* 2 149
+ 154 144
= 22 155
imp 156 8
all 157
imp 158 8
imp 159 8
imp 153 160
imp 161 8
imp 143 162
imp 128 163
all 164
all 165
+ 26 2
v n26
s 168
* 169 4
s 170
= 167 171
imp 172 8
all 173
imp 174 8
* 2 171
+ 176 25
= 12 177
imp 178 8
all 179
imp 180 8
imp 181 8
imp 175 182
imp 183 8
imp 184 8
imp 166 185
imp 186 8
imp 187 8
imp 123 188
imp 189 8
imp 190 8
all 191
imp 192 8
imp 193 8
all 194
imp 195 8
v n21
= 50 197
imp 198 8
all 199
imp 200 8
imp 201 163
all 202
all 203
v n19
s 205
* 206 4
s 207
= 24 208
imp 209 8
all 210
imp 211 8
* 2 208
+ 213 22
= 12 214
imp 215 8
all 216
imp 217 8
imp 218 8
imp 212 219
imp 220 8
imp 221 8
imp 204 222
imp 223 8
imp 224 8
imp 123 225
imp 226 8
imp 227 8
all 228
imp 229 8
imp 230 8
all 231
imp 232 8
v n8
= 50 234
imp 235 8
all 236
imp 237 8
imp 238 163
all 239
all 240
s 44
* 242 4
s 243
= 68 244
imp 245 8
all 246
imp 247 8
* 2 244
+ 249 51
= 12 250
imp 251 8
all 252
imp 253 8
imp 254 8
imp 248 255
imp 256 8
imp 257 8
imp 241 258
imp 259 8
imp 260 8
imp 123 261
imp 262 8
imp 263 8
all 264
imp 265 8
imp 266 8
all 267
imp 268 8
* 4 2
* 270 22
= 271 12
imp 272 8
imp 269 273
imp 274 8
imp 275 8
imp 233 276
imp 277 8
imp 278 8
imp 196 279
imp 280 8
imp 281 8
imp 109 282
imp 283 8
imp 284 8
all 285
imp 286 8
imp 287 8
all 288
imp 289 8
imp 290 8
all 291
imp 292 8
imp 293 8
all 294
imp 295 8
imp 105 296
imp 297 8
imp 100 298
imp 299 8
+ 2 2
= 94 301
imp 302 8
all 303
imp 304 8
= 12 2
imp 305 306
imp 305 8
= 12 0
imp 308 309
imp 310 8
imp 307 311
imp 312 8
imp 313 8
imp 300 314
imp 315 8
imp 316 8
all 317
imp 318 8
s 86
+ 320 2
v n7
= 321 322
imp 323 8
all 324
imp 325 8
imp 326 99
+ 322 2
= 328 86
imp 329 8
all 330
imp 331 8
v n10
+ 333 51
v n15
= 334 335
= 50 91
imp 337 8
all 338
imp 339 8
imp 340 163
all 341
all 342
v n18
s 344
* 345 4
s 346
= 167 347
imp 348 8
all 349
imp 350 8
* 2 347
+ 352 25
= 12 353
imp 354 8
all 355
imp 356 8
imp 357 8
imp 351 358
imp 359 8
imp 360 8
imp 343 361
imp 362 8
imp 363 8
imp 123 364
imp 365 8
imp 366 8
all 367
imp 368 8
imp 369 8
all 370
imp 371 8
= 50 335
imp 373 8
all 374
imp 375 8
imp 376 163
all 377
all 378
s 94
* 380 4
s 381
= 24 382
imp 383 8
all 384
imp 385 8
* 2 382
+ 387 22
= 12 388
imp 389 8
all 390
imp 391 8
imp 392 8
imp 386 393
imp 394 8
imp 395 8
imp 379 396
imp 397 8
imp 398 8
imp 123 399
imp 400 8
imp 401 8
all 402
imp 403 8
imp 404 8
all 405
imp 406 8
imp 407 276
imp 408 8
imp 409 8
imp 372 410
imp 411 8
imp 412 8
imp 336 413
imp 414 8
imp 415 8
all 416
imp 417 8
imp 418 8
all 419
imp 420 8
imp 421 8
all 422
imp 423 8
imp 424 8
all 425
imp 426 8
imp 332 427
imp 428 8
imp 327 429
imp 430 8
= 51 270
imp 432 8
imp 431 433
imp 434 8
imp 435 8
imp 319 436
imp 437 8
imp 438 8
all 439
imp 440 8
imp 441 8
all 442
imp 443 8
* 26 344
s 445
= 43 446
imp 447 8
all 448
imp 449 8
* 2 446
+ 451 4
= 205 452
imp 453 8
all 454
imp 455 8
imp 456 8
imp 450 457
imp 458 8
= 12 270
imp 460 8
imp 459 461
imp 462 8
imp 463 8
imp 444 464
imp 465 8
imp 466 8
all 467
imp 468 8
imp 469 8
all 470
imp 471 8
+ 12 4
s 473
+ 474 2
s 52
* 476 22
s 477
= 475 478
imp 479 8
all 480
imp 481 8
* 2 478
+ 483 473
= 25 484
imp 485 8
all 486
imp 487 8
imp 488 8
imp 482 489
imp 490 8
imp 491 8
imp 472 492
imp 493 8
imp 494 8
imp 67 495
imp 496 8
imp 497 8
all 498
imp 499 8
imp 500 8
all 501
imp 502 8
imp 90 503
all 504
imp 505 8
imp 85 506
imp 507 8
imp 508 8
imp 21 509
imp 510 8
imp 511 8
all 512
imp 513 8
imp 514 8
all 515
imp 516 8
imp 517 492
imp 518 8
imp 519 8
imp 67 520
imp 521 8
imp 522 8
all 523
imp 524 8
imp 525 8
all 526
imp 527 8
imp 48 528
all 529
imp 530 8
imp 41 531
imp 532 8
imp 533 8
imp 21 534
imp 535 8
imp 536 8
all 537
imp 538 8
imp 539 8
all 540
imp 541 8
= 43 322
imp 543 8
all 544
imp 545 8
s 333
* 547 4
s 548
= 68 549
imp 550 8
all 551
imp 552 8
* 2 549
+ 554 51
= 12 555
imp 556 8
all 557
imp 558 8
imp 559 8
imp 553 560
imp 561 8
= 43 69
imp 563 8
all 564
imp 565 8
= 93 234
imp 567 8
all 568
imp 569 8
imp 570 99
+ 234 2
= 572 91
imp 573 8
all 574
imp 575 8
+ 69 51
= 577 108
= 50 106
imp 579 8
all 580
imp 581 8
imp 582 163
all 583
all 584
v n14
s 586
* 587 4
s 588
= 24 589
imp 590 8
all 591
imp 592 8
* 2 589
+ 594 22
= 12 595
imp 596 8
all 597
imp 598 8
imp 599 8
imp 593 600
imp 601 8
imp 602 8
imp 585 603
imp 604 8
imp 605 8
imp 123 606
imp 607 8
imp 608 8
all 609
imp 610 8
imp 611 8
all 612
imp 613 8
imp 614 276
imp 615 8
imp 616 8
imp 196 617
imp 618 8
imp 619 8
imp 578 620
imp 621 8
imp 622 8
all 623
imp 624 8
imp 625 8
all 626
imp 627 8
imp 628 8
all 629
imp 630 8
imp 631 8
all 632
imp 633 8
imp 576 634
imp 635 8
imp 571 636
imp 637 8
= 234 301
imp 639 8
all 640
imp 641 8
imp 642 306
imp 642 8
imp 644 309
imp 645 8
imp 643 646
imp 647 8
imp 648 8
imp 638 649
imp 650 8
imp 651 8
all 652
imp 653 8
s 322
+ 655 2
= 656 86
imp 657 8
all 658
imp 659 8
imp 660 99
+ 86 2
= 662 322
imp 663 8
all 664
imp 665 8
+ 335 51
= 667 333
= 167 382
imp 669 8
all 670
imp 671 8
+ 387 25
= 12 673
imp 674 8
all 675
imp 676 8
imp 677 8
imp 672 678
imp 679 8
imp 680 8
imp 379 681
imp 682 8
imp 683 8
imp 123 684
imp 685 8
imp 686 8
all 687
imp 688 8
imp 689 8
all 690
imp 691 8
= 24 347
imp 693 8
all 694
imp 695 8
+ 352 22
= 12 697
imp 698 8
all 699
imp 700 8
imp 701 8
imp 696 702
imp 703 8
imp 704 8
imp 343 705
imp 706 8
imp 707 8
imp 123 708
imp 709 8
imp 710 8
all 711
imp 712 8
imp 713 8
all 714
imp 715 8
imp 716 276
imp 717 8
imp 718 8
imp 692 719
imp 720 8
imp 721 8
imp 668 722
imp 723 8
imp 724 8
all 725
imp 726 8
imp 727 8
all 728
imp 729 8
imp 730 8
all 731
imp 732 8
imp 733 8
all 734
imp 735 8
imp 666 736
imp 737 8
imp 661 738
imp 739 8
imp 740 433
imp 741 8
imp 742 8
imp 654 743
imp 744 8
imp 745 8
all 746
imp 747 8
imp 748 8
all 749
imp 750 8
* 547 344
s 752
= 43 753
imp 754 8
all 755
imp 756 8
* 2 753
+ 758 4
= 205 759
imp 760 8
all 761
imp 762 8
imp 763 8
imp 757 764
imp 765 8
imp 766 461
imp 767 8
imp 768 8
imp 751 769
imp 770 8
imp 771 8
all 772
imp 773 8
imp 774 8
all 775
imp 776 8
imp 777 492
imp 778 8
imp 779 8
imp 67 780
imp 781 8
imp 782 8
all 783
imp 784 8
imp 785 8
all 786
imp 787 8
imp 566 788
all 789
imp 790 8
imp 562 791
imp 792 8
imp 793 8
imp 21 794
imp 795 8
imp 796 8
all 797
imp 798 8
imp 799 8
all 800
imp 801 8
imp 802 492
imp 803 8
imp 804 8
imp 67 805
imp 806 8
imp 807 8
all 808
imp 809 8
imp 810 8
all 811
imp 812 8
imp 546 813
all 814
imp 815 8
imp 257 816
imp 817 8
imp 818 8
imp 21 819
imp 820 8
imp 821 8
all 822
imp 823 8
imp 824 8
all 825
imp 826 8
= 4 2
imp 827 828
imp 542 829
all 830
all 831
all 832
all 833
all 834
all 835
all 836"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulTransformEvenFubiniLinked.target = (.imp FaulTransformEvenRowsZeroLinked.target (.imp FaulTransformEvenZeroheightLinked.target (.imp FaulTransformEvenRowsPeelLinked.target (.imp FaulTransformEvenColsTotalLinked.target (.imp FaulTransformEvenExtendLinked.target fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulTransformEvenRowsZeroLinked.target (.imp FaulTransformEvenZeroheightLinked.target (.imp FaulTransformEvenRowsPeelLinked.target (.imp FaulTransformEvenColsTotalLinked.target (.imp FaulTransformEvenExtendLinked.target fullTarget))))) := terminalExact ▸ FaulTransformEvenFubiniLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulTransformEvenRowsZeroLinked.target)
    FaulTransformEvenRowsZeroLinked.paProof.2.1 h0 FaulTransformEvenRowsZeroLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulTransformEvenZeroheightLinked.target)
    FaulTransformEvenZeroheightLinked.paProof.2.1 h1 FaulTransformEvenZeroheightLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulTransformEvenRowsPeelLinked.target)
    FaulTransformEvenRowsPeelLinked.paProof.2.1 h2 FaulTransformEvenRowsPeelLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := FaulTransformEvenColsTotalLinked.target)
    FaulTransformEvenColsTotalLinked.paProof.2.1 h3 FaulTransformEvenColsTotalLinked.paProof.2.2
  have h5 := Derives.app (m := .pa) (a := FaulTransformEvenExtendLinked.target)
    FaulTransformEvenExtendLinked.paProof.2.1 h4 FaulTransformEvenExtendLinked.paProof.2.2
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulTransformEvenFubiniFormal
#print axioms Peanlib.FaulTransformEvenFubiniFormal.fullTargetExact
#print axioms Peanlib.FaulTransformEvenFubiniFormal.fullDerivation
#print axioms Peanlib.FaulTransformEvenFubiniFormal.fullPA
#print axioms Peanlib.FaulTransformEvenFubiniFormal.exportedNegative
