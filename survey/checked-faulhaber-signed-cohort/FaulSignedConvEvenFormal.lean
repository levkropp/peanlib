import Replay
import FaulSignedConvEvenLinked
import FaulSignedConvPairUOddFormal
import FaulSignedConvPairKEvenFormal
import FaulSignedConvRowEqsEvenFormal
import FaulSignedTransformAlgebraEvenLinked
namespace Peanlib.FaulSignedConvEvenFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulSignedConvEvenLinked.target))))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n6
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 3 3
= 5 11
imp 12 7
all 13
imp 14 7
v n3
+ 16 3
v n9
= 17 18
imp 19 7
all 20
imp 21 7
+ 1 3
v n1
* 1 24
s 25
= 23 26
imp 27 7
all 28
imp 29 7
v n2
* 3 26
+ 32 0
= 31 33
imp 34 7
all 35
imp 36 7
imp 37 7
imp 30 38
imp 39 7
v n4
s 41
+ 42 3
v n5
s 44
* 45 24
s 46
= 43 47
imp 48 7
all 49
imp 50 7
* 3 47
+ 52 41
= 31 53
imp 54 7
all 55
imp 56 7
imp 57 7
imp 51 58
imp 59 7
s 24
+ 61 3
= 62 5
imp 63 7
all 64
imp 65 7
s 31
+ 67 3
s 16
* 69 41
s 70
= 68 71
imp 72 7
all 73
imp 74 7
* 3 71
+ 76 31
= 44 77
imp 78 7
all 79
imp 80 7
imp 81 7
imp 75 82
imp 83 7
v n19
* 45 85
s 86
= 68 87
imp 88 7
all 89
imp 90 7
v n20
* 3 87
+ 93 31
= 92 94
imp 95 7
all 96
imp 97 7
imp 98 7
imp 91 99
imp 100 7
v n10
s 102
+ 103 3
= 104 44
imp 105 7
all 106
imp 107 7
= 3 0
imp 108 109
+ 44 3
= 111 102
imp 112 7
all 113
imp 114 7
v n8
+ 116 16
v n13
= 117 118
= 4 26
imp 120 7
all 121
imp 122 7
+ 32 1
= 31 124
imp 125 7
all 126
imp 127 7
imp 128 7
imp 123 129
imp 130 7
v n18
= 68 132
imp 133 7
all 134
imp 135 7
* 67 16
s 137
= 62 138
imp 139 7
all 140
imp 141 7
* 3 138
+ 143 24
= 41 144
imp 145 7
all 146
imp 147 7
imp 148 7
imp 142 149
imp 150 7
* 67 24
s 152
+ 153 3
s 67
* 155 16
s 156
= 154 157
imp 158 7
all 159
imp 160 7
* 3 157
+ 162 152
= 41 163
imp 164 7
all 165
imp 166 7
imp 167 7
imp 161 168
imp 169 7
imp 151 170
imp 136 171
all 172
all 173
+ 45 3
v n16
s 176
* 177 24
s 178
= 175 179
imp 180 7
all 181
imp 182 7
* 3 179
+ 184 44
= 31 185
imp 186 7
all 187
imp 188 7
imp 189 7
imp 183 190
imp 191 7
imp 192 7
imp 174 193
imp 194 7
imp 195 7
imp 131 196
imp 197 7
imp 198 7
all 199
imp 200 7
imp 201 7
all 202
imp 203 7
= 68 118
imp 205 7
all 206
imp 207 7
imp 208 171
all 209
all 210
v n11
s 212
* 213 24
s 214
= 43 215
imp 216 7
all 217
imp 218 7
* 3 215
+ 220 41
= 31 221
imp 222 7
all 223
imp 224 7
imp 225 7
imp 219 226
imp 227 7
imp 228 7
imp 211 229
imp 230 7
imp 231 7
imp 131 232
imp 233 7
imp 234 7
all 235
imp 236 7
imp 237 7
all 238
imp 239 7
= 68 116
imp 241 7
all 242
imp 243 7
imp 244 171
all 245
all 246
+ 69 3
s 5
* 249 24
s 250
= 248 251
imp 252 7
all 253
imp 254 7
* 3 251
+ 256 16
= 31 257
imp 258 7
all 259
imp 260 7
imp 261 7
imp 255 262
imp 263 7
imp 264 7
imp 247 265
imp 266 7
imp 267 7
imp 131 268
imp 269 7
imp 270 7
all 271
imp 272 7
imp 273 7
all 274
imp 275 7
* 24 3
* 277 41
= 278 31
imp 279 7
imp 276 280
imp 281 7
imp 282 7
imp 240 283
imp 284 7
imp 285 7
imp 204 286
imp 287 7
imp 288 7
imp 119 289
imp 290 7
imp 291 7
all 292
imp 293 7
imp 294 7
all 295
imp 296 7
imp 297 7
all 298
imp 299 7
imp 300 7
all 301
imp 302 7
imp 115 303
imp 304 7
imp 110 305
imp 306 7
= 31 277
imp 308 7
imp 307 309
imp 310 7
imp 311 7
imp 101 312
imp 313 7
imp 314 7
all 315
imp 316 7
imp 317 7
all 318
imp 319 7
+ 31 24
s 321
+ 322 3
s 69
* 324 41
s 325
= 323 326
imp 327 7
all 328
imp 329 7
* 3 326
+ 331 321
= 44 332
imp 333 7
all 334
imp 335 7
imp 336 7
imp 330 337
imp 338 7
imp 339 7
imp 320 340
imp 341 7
imp 342 7
imp 84 343
imp 344 7
imp 345 7
all 346
imp 347 7
imp 348 7
all 349
imp 350 7
imp 66 351
all 352
imp 353 7
imp 60 354
imp 355 7
imp 356 7
imp 40 357
imp 358 7
imp 359 7
all 360
imp 361 7
imp 362 7
all 363
imp 364 7
= 248 47
imp 366 7
all 367
imp 368 7
+ 52 16
= 31 370
imp 371 7
all 372
imp 373 7
imp 374 7
imp 369 375
imp 376 7
v n17
* 45 378
s 379
= 68 380
imp 381 7
all 382
imp 383 7
* 3 380
+ 385 31
= 132 386
imp 387 7
all 388
imp 389 7
imp 390 7
imp 384 391
imp 392 7
imp 393 312
imp 394 7
imp 395 7
all 396
imp 397 7
imp 398 7
all 399
imp 400 7
imp 401 340
imp 402 7
imp 403 7
imp 84 404
imp 405 7
imp 406 7
all 407
imp 408 7
imp 409 7
all 410
imp 411 7
imp 66 412
all 413
imp 414 7
imp 377 415
imp 416 7
imp 417 7
imp 40 418
imp 419 7
imp 420 7
all 421
imp 422 7
imp 423 7
all 424
imp 425 7
v n7
* 31 427
+ 3 428
= 24 429
imp 426 430
imp 365 431
imp 22 432
all 433
all 434
all 435
+ 249 3
s 116
* 438 24
s 439
= 437 440
imp 441 7
all 442
imp 443 7
* 3 440
+ 445 5
= 31 446
imp 447 7
all 448
imp 449 7
imp 450 7
imp 444 451
imp 452 7
= 62 18
imp 454 7
all 455
imp 456 7
v n14
s 458
+ 459 3
= 460 5
imp 461 7
all 462
imp 463 7
imp 464 109
+ 5 3
= 466 458
imp 467 7
all 468
imp 469 7
+ 18 16
= 471 378
v n22
= 68 473
imp 474 7
all 475
imp 476 7
imp 477 171
all 478
all 479
s 92
* 481 24
s 482
= 175 483
imp 484 7
all 485
imp 486 7
* 3 483
+ 488 44
= 31 489
imp 490 7
all 491
imp 492 7
imp 493 7
imp 487 494
imp 495 7
imp 496 7
imp 480 497
imp 498 7
imp 499 7
imp 131 500
imp 501 7
imp 502 7
all 503
imp 504 7
imp 505 7
all 506
imp 507 7
= 68 458
imp 509 7
all 510
imp 511 7
imp 512 171
all 513
all 514
v n12
s 516
* 517 24
s 518
= 43 519
imp 520 7
all 521
imp 522 7
* 3 519
+ 524 41
= 31 525
imp 526 7
all 527
imp 528 7
imp 529 7
imp 523 530
imp 531 7
imp 532 7
imp 515 533
imp 534 7
imp 535 7
imp 131 536
imp 537 7
imp 538 7
all 539
imp 540 7
imp 541 7
all 542
imp 543 7
imp 544 283
imp 545 7
imp 546 7
imp 508 547
imp 548 7
imp 549 7
imp 472 550
imp 551 7
imp 552 7
all 553
imp 554 7
imp 555 7
all 556
imp 557 7
imp 558 7
all 559
imp 560 7
imp 561 7
all 562
imp 563 7
imp 470 564
imp 565 7
imp 465 566
imp 567 7
= 31 3
imp 15 569
imp 15 7
= 31 0
imp 571 572
imp 573 7
imp 570 574
imp 575 7
imp 576 7
imp 568 577
imp 578 7
imp 579 7
all 580
imp 581 7
* 45 176
s 583
= 62 584
imp 585 7
all 586
imp 587 7
* 3 584
+ 589 24
= 378 590
imp 591 7
all 592
imp 593 7
imp 594 7
imp 588 595
imp 596 7
imp 597 309
imp 598 7
imp 599 7
imp 582 600
imp 601 7
imp 602 7
all 603
imp 604 7
imp 605 7
all 606
imp 607 7
imp 608 340
imp 609 7
imp 610 7
imp 84 611
imp 612 7
imp 613 7
all 614
imp 615 7
imp 616 7
all 617
imp 618 7
imp 457 619
all 620
imp 621 7
imp 453 622
imp 623 7
imp 624 7
imp 40 625
imp 626 7
imp 627 7
all 628
imp 629 7
imp 630 7
all 631
imp 632 7
= 175 440
imp 634 7
all 635
imp 636 7
+ 445 44
= 31 638
imp 639 7
all 640
imp 641 7
imp 642 7
imp 637 643
imp 644 7
imp 571 569
imp 15 572
imp 647 7
imp 646 648
imp 649 7
imp 650 7
imp 568 651
imp 652 7
imp 653 7
all 654
imp 655 7
imp 656 600
imp 657 7
imp 658 7
all 659
imp 660 7
imp 661 7
all 662
imp 663 7
imp 664 340
imp 665 7
imp 666 7
imp 84 667
imp 668 7
imp 669 7
all 670
imp 671 7
imp 672 7
all 673
imp 674 7
imp 457 675
all 676
imp 677 7
imp 645 678
imp 679 7
imp 680 7
imp 40 681
imp 682 7
imp 683 7
all 684
imp 685 7
imp 686 7
all 687
imp 688 7
= 43 440
imp 690 7
all 691
imp 692 7
+ 445 41
= 31 694
imp 695 7
all 696
imp 697 7
imp 698 7
imp 693 699
imp 700 7
* 45 458
s 702
= 62 703
imp 704 7
all 705
imp 706 7
v n15
* 3 703
+ 709 24
= 708 710
imp 711 7
all 712
imp 713 7
imp 714 7
imp 707 715
imp 716 7
imp 717 309
imp 718 7
imp 719 7
imp 582 720
imp 721 7
imp 722 7
all 723
imp 724 7
imp 725 7
all 726
imp 727 7
imp 728 340
imp 729 7
imp 730 7
imp 84 731
imp 732 7
imp 733 7
all 734
imp 735 7
imp 736 7
all 737
imp 738 7
imp 457 739
all 740
imp 741 7
imp 701 742
imp 743 7
imp 744 7
imp 40 745
imp 746 7
imp 747 7
all 748
imp 749 7
imp 750 7
all 751
imp 752 7
= 248 440
imp 754 7
all 755
imp 756 7
+ 445 16
= 31 758
imp 759 7
all 760
imp 761 7
imp 762 7
imp 757 763
imp 764 7
imp 656 720
imp 766 7
imp 767 7
all 768
imp 769 7
imp 770 7
all 771
imp 772 7
imp 773 340
imp 774 7
imp 775 7
imp 84 776
imp 777 7
imp 778 7
all 779
imp 780 7
imp 781 7
all 782
imp 783 7
imp 457 784
all 785
imp 786 7
imp 765 787
imp 788 7
imp 789 7
imp 40 790
imp 791 7
imp 792 7
all 793
imp 794 7
imp 795 7
all 796
imp 797 7
+ 24 31
= 17 799
imp 798 800
imp 753 801
imp 689 802
imp 633 803
imp 436 804
imp 15 805
imp 10 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
all 814
all 815
all 816"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulSignedConvEvenLinked.target = (.imp Peanlib.FaulSignedConvPairUOddFormal.fullTarget (.imp Peanlib.FaulSignedConvPairKEvenFormal.fullTarget (.imp Peanlib.FaulSignedConvRowEqsEvenFormal.fullTarget (.imp FaulSignedTransformAlgebraEvenLinked.target fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulSignedConvPairUOddFormal.fullTarget (.imp Peanlib.FaulSignedConvPairKEvenFormal.fullTarget (.imp Peanlib.FaulSignedConvRowEqsEvenFormal.fullTarget (.imp FaulSignedTransformAlgebraEvenLinked.target fullTarget)))) := terminalExact ▸ FaulSignedConvEvenLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulSignedConvPairUOddFormal.fullTarget)
    Peanlib.FaulSignedConvPairUOddFormal.fullPA.2.1 h0 Peanlib.FaulSignedConvPairUOddFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulSignedConvPairKEvenFormal.fullTarget)
    Peanlib.FaulSignedConvPairKEvenFormal.fullPA.2.1 h1 Peanlib.FaulSignedConvPairKEvenFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulSignedConvRowEqsEvenFormal.fullTarget)
    Peanlib.FaulSignedConvRowEqsEvenFormal.fullPA.2.1 h2 Peanlib.FaulSignedConvRowEqsEvenFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := FaulSignedTransformAlgebraEvenLinked.target)
    FaulSignedTransformAlgebraEvenLinked.paProof.2.1 h3 FaulSignedTransformAlgebraEvenLinked.paProof.2.2
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulSignedConvEvenFormal
#print axioms Peanlib.FaulSignedConvEvenFormal.fullTargetExact
#print axioms Peanlib.FaulSignedConvEvenFormal.fullDerivation
#print axioms Peanlib.FaulSignedConvEvenFormal.fullPA
#print axioms Peanlib.FaulSignedConvEvenFormal.exportedNegative
