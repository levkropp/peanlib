import Replay
import QuadraticFormalLinks
import QRTwoFormalLinks
import QRNegTwoFormalLinks
import JacobiSuppLinked
open Peanis
namespace Peanlib.JacobiSuppLinks
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def universalBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ _ _ _ => .bot) (fun a _ => a) (fun _ _ => .bot)
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p=>p) (fun _ rec p=>rec (implicationBody p)) n
def fullTarget : Form := discharge 3 JacobiSuppLinked.target
def expectedFullTarget : Form := peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
s 83
+ 84 2
= 85 14
imp 86 10
all 87
imp 88 10
* 6 2
= 90 0
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 14
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
= 6 84
imp 104 10
= 6 82
= 2 82
imp 106 107
imp 106 10
* 4 6
+ 82 110
+ 83 14
* 4 2
+ 112 113
= 111 114
imp 115 10
all 116
imp 117 10
imp 118 10
all 119
imp 120 10
* 0 2
= 122 6
imp 123 10
all 124
imp 125 10
imp 126 106
imp 126 10
* 14 14
v n5
* 130 6
+ 129 131
* 130 2
+ 0 133
= 132 134
imp 135 10
all 136
imp 137 10
imp 138 10
all 139
imp 140 10
imp 141 10
all 142
imp 143 10
= 6 83
imp 144 145
imp 144 10
imp 147 104
imp 148 10
imp 146 149
imp 150 10
imp 128 151
imp 152 10
imp 127 153
imp 154 10
imp 155 10
imp 121 156
imp 157 10
imp 158 10
all 159
imp 160 10
imp 109 161
imp 162 10
imp 108 163
imp 164 10
s 84
s 166
s 167
s 168
s 169
s 170
= 171 82
= 83 6
imp 172 173
+ 83 2
= 175 171
imp 176 10
all 177
imp 178 10
= 85 171
imp 180 10
all 181
imp 182 10
* 171 2
+ 184 83
= 185 14
imp 186 10
all 187
imp 188 10
imp 189 10
imp 183 190
imp 191 10
imp 179 192
imp 193 10
imp 174 194
imp 195 10
imp 196 10
= 168 6
imp 172 198
+ 169 2
= 200 171
imp 201 10
all 202
imp 203 10
+ 184 168
= 205 14
imp 206 10
all 207
imp 208 10
imp 209 10
imp 204 210
imp 211 10
imp 179 212
imp 213 10
imp 199 214
imp 215 10
imp 197 216
imp 217 95
imp 217 10
= 2 84
imp 219 220
imp 221 10
imp 218 222
imp 223 10
imp 165 224
imp 105 225
imp 103 226
all 227
all 228
+ 84 110
+ 82 14
+ 231 113
= 230 232
imp 233 10
all 234
imp 235 10
imp 236 10
all 237
imp 238 10
imp 239 156
imp 240 10
imp 241 10
all 242
imp 243 10
imp 109 244
imp 245 10
imp 108 246
imp 247 10
= 170 6
imp 172 249
+ 171 2
= 251 171
imp 252 10
all 253
imp 254 10
+ 184 170
= 256 14
imp 257 10
all 258
imp 259 10
imp 260 10
imp 255 261
imp 262 10
imp 179 263
imp 264 10
imp 250 265
imp 266 10
imp 197 267
imp 268 95
imp 268 10
imp 270 220
imp 271 10
imp 269 272
imp 273 10
imp 248 274
imp 105 275
imp 103 276
all 277
all 278
+ 84 14
+ 280 113
= 111 281
imp 282 10
all 283
imp 284 10
imp 285 10
all 286
imp 287 10
imp 288 156
imp 289 10
imp 290 10
all 291
imp 292 10
imp 109 293
imp 294 10
imp 108 295
imp 296 10
= 166 6
imp 172 298
+ 167 2
= 300 171
imp 301 10
all 302
imp 303 10
+ 184 166
= 305 14
imp 306 10
all 307
imp 308 10
imp 309 10
imp 304 310
imp 311 10
imp 179 312
imp 313 10
imp 299 314
imp 315 10
imp 197 316
imp 317 95
imp 317 10
imp 319 220
imp 320 10
imp 318 321
imp 322 10
imp 297 323
imp 105 324
imp 103 325
all 326
all 327
= 85 6
imp 329 10
all 330
imp 331 10
= 90 14
imp 333 10
all 334
imp 335 10
= 2 6
imp 96 337
imp 336 338
all 339
imp 340 10
imp 332 341
imp 342 10
imp 220 10
imp 344 10
imp 343 345
imp 346 10
imp 49 347
imp 30 348
all 349
all 350
* 83 6
s 352
= 85 353
imp 354 10
all 355
imp 356 10
* 2 353
+ 358 83
= 14 359
imp 360 10
all 361
imp 362 10
imp 363 10
imp 357 364
imp 365 10
s 130
+ 367 2
s 26
* 369 6
s 370
= 368 371
imp 372 10
all 373
imp 374 10
* 2 371
+ 376 130
= 14 377
imp 378 10
all 379
imp 380 10
imp 381 10
imp 375 382
imp 383 10
= 32 33
imp 385 10
all 386
imp 387 10
* 1 4
s 389
= 25 390
imp 391 10
all 392
imp 393 10
* 2 390
+ 395 14
= 130 396
imp 397 10
all 398
imp 399 10
imp 400 10
imp 394 401
imp 402 10
v n10
* 1 404
s 405
= 32 406
imp 407 10
all 408
imp 409 10
v n11
* 2 406
+ 412 6
= 411 413
imp 414 10
all 415
imp 416 10
imp 417 10
imp 410 418
imp 419 10
* 14 6
s 421
+ 422 2
s 1
* 424 4
s 425
= 423 426
imp 427 10
all 428
imp 429 10
* 2 426
+ 431 421
= 130 432
imp 433 10
all 434
imp 435 10
imp 436 10
imp 430 437
imp 438 10
imp 439 10
imp 420 440
imp 441 10
imp 442 10
imp 403 443
imp 444 10
imp 445 10
all 446
imp 447 10
imp 448 10
all 449
imp 450 10
imp 388 451
all 452
imp 453 10
imp 384 454
imp 455 10
imp 456 10
imp 366 457
imp 458 10
imp 459 10
all 460
imp 461 10
imp 462 10
all 463
imp 464 10
+ 5 2
= 466 371
imp 467 10
all 468
imp 469 10
+ 376 4
= 14 471
imp 472 10
all 473
imp 474 10
imp 475 10
imp 470 476
imp 477 10
* 5 411
s 479
= 32 480
imp 481 10
all 482
imp 483 10
v n12
* 2 480
+ 486 6
= 485 487
imp 488 10
all 489
imp 490 10
imp 491 10
imp 484 492
imp 493 10
imp 107 106
imp 107 10
* 0 6
+ 82 497
+ 112 122
= 498 499
imp 500 10
all 501
imp 502 10
imp 503 10
all 504
imp 505 10
* 14 2
= 507 6
imp 508 10
all 509
imp 510 10
= 14 82
imp 511 512
imp 511 10
+ 129 110
+ 0 113
= 515 516
imp 517 10
all 518
imp 519 10
imp 520 10
all 521
imp 522 10
imp 523 10
all 524
imp 525 10
= 14 83
imp 526 527
imp 526 10
= 14 84
imp 529 530
imp 531 10
imp 528 532
imp 533 10
imp 514 534
imp 535 10
imp 513 536
imp 537 10
imp 538 10
imp 506 539
imp 540 10
imp 541 10
all 542
imp 543 10
imp 496 544
imp 545 10
imp 495 546
imp 547 10
imp 548 10
imp 494 549
imp 550 10
imp 551 10
all 552
imp 553 10
imp 554 440
imp 555 10
imp 556 10
imp 403 557
imp 558 10
imp 559 10
all 560
imp 561 10
imp 562 10
all 563
imp 564 10
imp 388 565
all 566
imp 567 10
imp 478 568
imp 569 10
imp 570 10
imp 366 571
imp 572 10
imp 573 10
all 574
imp 575 10
imp 576 10
all 577
imp 578 10
= 83 14
imp 172 580
= 185 0
imp 582 10
all 583
imp 584 10
imp 585 10
imp 183 586
imp 587 10
imp 179 588
imp 589 10
imp 581 590
imp 591 10
imp 592 10
= 168 14
imp 172 594
= 205 0
imp 596 10
all 597
imp 598 10
imp 599 10
imp 204 600
imp 601 10
imp 179 602
imp 603 10
imp 595 604
imp 605 10
imp 593 606
imp 607 95
imp 607 10
imp 609 220
imp 610 10
imp 608 611
imp 612 10
* 166 6
+ 0 614
* 166 2
+ 14 616
= 615 617
imp 618 10
all 619
imp 620 10
imp 621 10
all 622
imp 623 10
imp 613 624
imp 579 625
imp 465 626
imp 351 627
all 628
all 629
all 630
all 631
all 632
all 633
+ 84 497
+ 231 122
= 635 636
imp 637 10
all 638
imp 639 10
imp 640 10
all 641
imp 642 10
imp 643 539
imp 644 10
imp 645 10
all 646
imp 647 10
imp 496 648
imp 649 10
imp 495 650
imp 651 10
imp 652 10
imp 494 653
imp 654 10
imp 655 10
all 656
imp 657 10
imp 658 440
imp 659 10
imp 660 10
imp 403 661
imp 662 10
imp 663 10
all 664
imp 665 10
imp 666 10
all 667
imp 668 10
imp 388 669
all 670
imp 671 10
imp 478 672
imp 673 10
imp 674 10
imp 366 675
imp 676 10
imp 677 10
all 678
imp 679 10
imp 680 10
all 681
imp 682 10
= 170 14
imp 172 684
= 256 0
imp 686 10
all 687
imp 688 10
imp 689 10
imp 255 690
imp 691 10
imp 179 692
imp 693 10
imp 685 694
imp 695 10
imp 593 696
imp 697 95
imp 697 10
imp 699 220
imp 700 10
imp 698 701
imp 702 10
imp 703 624
imp 683 704
imp 465 705
imp 351 706
all 707
all 708
all 709
all 710
all 711
all 712
+ 280 122
= 498 714
imp 715 10
all 716
imp 717 10
imp 718 10
all 719
imp 720 10
imp 721 539
imp 722 10
imp 723 10
all 724
imp 725 10
imp 496 726
imp 727 10
imp 495 728
imp 729 10
imp 730 10
imp 494 731
imp 732 10
imp 733 10
all 734
imp 735 10
imp 736 440
imp 737 10
imp 738 10
imp 403 739
imp 740 10
imp 741 10
all 742
imp 743 10
imp 744 10
all 745
imp 746 10
imp 388 747
all 748
imp 749 10
imp 478 750
imp 751 10
imp 752 10
imp 366 753
imp 754 10
imp 755 10
all 756
imp 757 10
imp 758 10
all 759
imp 760 10
= 166 14
imp 172 762
= 305 0
imp 764 10
all 765
imp 766 10
imp 767 10
imp 304 768
imp 769 10
imp 179 770
imp 771 10
imp 763 772
imp 773 10
imp 593 774
imp 775 95
imp 775 10
imp 777 220
imp 778 10
imp 776 779
imp 780 10
imp 781 624
imp 761 782
imp 465 783
imp 351 784
all 785
all 786
all 787
all 788
all 789
all 790
imp 791 10
imp 713 792
imp 793 10
imp 794 10
imp 634 795
imp 796 10
imp 797 10
imp 328 798
imp 799 10
imp 800 10
imp 279 801
imp 802 10
imp 803 10
imp 229 804
imp 805 10
imp 806 10
imp 81 807
imp 808 10"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl)
    (Derives.app (by rfl) (Derives.app (by rfl) JacobiSuppLinked.paProof.2.2 Peanlib.QRTwoLinks.fullDerivation) Peanlib.QRNegTwoLinks.fullDerivation)
    Peanlib.QuadraticLinks.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.JacobiSuppLinks
#print axioms Peanlib.JacobiSuppLinks.fullTargetExact
#print axioms Peanlib.JacobiSuppLinks.fullDerivation
#print axioms Peanlib.JacobiSuppLinks.fullPA
#print axioms Peanlib.JacobiSuppLinks.exportedNegative
