import Replay
import FaulOddOneCellLinked
import FaulOddHalfFormal
import FaulChooseUniqueLinked
import FaulOddSwapEntry1Linked
import FaulNatChooseOneRightFormal
namespace Peanlib.FaulOddOneCellFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulOddOneCellLinked.target))))
def expectedFullTarget : Form :=
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n8
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n10
= 12 13
imp 14 6
all 15
imp 16 6
v n1
s 18
+ 19 2
v n13
* 11 21
s 22
= 20 23
imp 24 6
all 25
imp 26 6
v n14
* 2 23
+ 29 18
= 28 30
imp 31 6
all 32
imp 33 6
imp 34 6
imp 27 35
imp 36 6
v n4
s 38
v n19
* 39 40
s 41
= 12 42
imp 43 6
all 44
imp 45 6
v n20
* 2 42
+ 48 10
= 47 49
imp 50 6
all 51
imp 52 6
imp 53 6
imp 46 54
imp 55 6
v n17
* 39 57
s 58
= 20 59
imp 60 6
all 61
imp 62 6
v n18
* 2 59
+ 65 18
= 64 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 63 71
imp 72 6
+ 2 2
= 38 74
imp 75 6
all 76
imp 77 6
= 10 18
imp 78 79
imp 78 6
= 10 2
imp 81 82
imp 83 6
imp 80 84
imp 85 6
imp 86 6
imp 73 87
imp 88 6
imp 89 6
imp 56 90
imp 91 6
imp 92 6
all 93
imp 94 6
imp 95 6
all 96
imp 97 6
imp 37 98
imp 17 99
all 100
all 101
v n11
* 11 103
s 104
= 20 105
imp 106 6
all 107
imp 108 6
v n12
* 2 105
+ 111 18
= 110 112
imp 113 6
all 114
imp 115 6
imp 116 6
imp 109 117
imp 118 6
= 12 59
imp 120 6
all 121
imp 122 6
+ 65 10
= 64 124
imp 125 6
all 126
imp 127 6
imp 128 6
imp 123 129
imp 130 6
= 20 42
imp 132 6
all 133
imp 134 6
+ 48 18
= 47 136
imp 137 6
all 138
imp 139 6
imp 140 6
imp 135 141
imp 142 6
imp 143 87
imp 144 6
imp 145 6
imp 131 146
imp 147 6
imp 148 6
all 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 119 154
imp 17 155
all 156
all 157
v n7
s 159
* 160 57
s 161
= 12 162
imp 163 6
all 164
imp 165 6
* 2 162
+ 167 10
= 64 168
imp 169 6
all 170
imp 171 6
imp 172 6
imp 166 173
imp 174 6
s 4
+ 176 2
= 177 159
imp 178 6
all 179
imp 180 6
z
= 2 182
imp 181 183
+ 159 2
= 185 4
imp 186 6
all 187
imp 188 6
v n3
+ 13 190
= 191 103
s 182
s 193
+ 194 2
* 193 18
s 196
= 195 197
imp 198 6
all 199
imp 200 6
* 2 197
+ 202 193
= 10 203
imp 204 6
all 205
imp 206 6
imp 207 6
imp 201 208
imp 209 6
v n16
= 12 211
imp 212 6
all 213
imp 214 6
* 11 190
s 216
= 20 217
imp 218 6
all 219
imp 220 6
* 2 217
+ 222 18
= 38 223
imp 224 6
all 225
imp 226 6
imp 227 6
imp 221 228
imp 229 6
* 11 18
s 231
+ 232 2
s 11
* 234 190
s 235
= 233 236
imp 237 6
all 238
imp 239 6
* 2 236
+ 241 231
= 38 242
imp 243 6
all 244
imp 245 6
imp 246 6
imp 240 247
imp 248 6
imp 230 249
imp 215 250
all 251
all 252
s 28
* 254 18
s 255
= 3 256
imp 257 6
all 258
imp 259 6
* 2 256
+ 261 0
= 10 262
imp 263 6
all 264
imp 265 6
imp 266 6
imp 260 267
imp 268 6
imp 269 6
imp 253 270
imp 271 6
imp 272 6
imp 210 273
imp 274 6
imp 275 6
all 276
imp 277 6
imp 278 6
all 279
imp 280 6
v n15
= 12 282
imp 283 6
all 284
imp 285 6
imp 286 250
all 287
all 288
+ 39 2
s 21
* 291 18
s 292
= 290 293
imp 294 6
all 295
imp 296 6
* 2 293
+ 298 38
= 10 299
imp 300 6
all 301
imp 302 6
imp 303 6
imp 297 304
imp 305 6
imp 306 6
imp 289 307
imp 308 6
imp 309 6
imp 210 310
imp 311 6
imp 312 6
all 313
imp 314 6
imp 315 6
all 316
imp 317 6
= 12 4
imp 319 6
all 320
imp 321 6
imp 322 250
all 323
all 324
s 190
+ 326 2
v n6
s 328
* 329 18
s 330
= 327 331
imp 332 6
all 333
imp 334 6
* 2 331
+ 336 190
= 10 337
imp 338 6
all 339
imp 340 6
imp 341 6
imp 335 342
imp 343 6
imp 344 6
imp 325 345
imp 346 6
imp 347 6
imp 210 348
imp 349 6
imp 350 6
all 351
imp 352 6
imp 353 6
all 354
imp 355 6
* 18 2
* 357 38
= 358 10
imp 359 6
imp 356 360
imp 361 6
imp 362 6
imp 318 363
imp 364 6
imp 365 6
imp 281 366
imp 367 6
imp 368 6
imp 192 369
imp 370 6
imp 371 6
all 372
imp 373 6
imp 374 6
all 375
imp 376 6
imp 377 6
all 378
imp 379 6
imp 380 6
all 381
imp 382 6
imp 189 383
imp 384 6
imp 184 385
imp 386 6
= 0 357
imp 388 6
imp 387 389
imp 390 6
imp 391 6
imp 175 392
imp 393 6
imp 394 6
all 395
imp 396 6
imp 397 6
all 398
imp 399 6
* 160 282
s 401
= 12 402
imp 403 6
all 404
imp 405 6
* 2 402
+ 407 10
= 211 408
imp 409 6
all 410
imp 411 6
imp 412 6
imp 406 413
imp 414 6
= 38 357
imp 416 6
imp 387 417
imp 418 6
imp 419 6
imp 415 420
imp 421 6
imp 422 6
all 423
imp 424 6
imp 425 6
all 426
imp 427 6
* 160 21
s 429
= 12 430
imp 431 6
all 432
imp 433 6
* 2 430
+ 435 10
= 28 436
imp 437 6
all 438
imp 439 6
imp 440 6
imp 434 441
imp 442 6
= 190 357
imp 444 6
imp 387 445
imp 446 6
imp 447 6
imp 443 448
imp 449 6
imp 450 6
all 451
imp 452 6
imp 453 6
all 454
imp 455 6
* 160 103
s 457
= 12 458
imp 459 6
all 460
imp 461 6
* 2 458
+ 463 10
= 110 464
imp 465 6
all 466
imp 467 6
imp 468 6
imp 462 469
imp 470 6
= 10 357
imp 472 6
imp 387 473
imp 474 6
imp 475 6
imp 471 476
imp 477 6
imp 478 6
all 479
imp 480 6
imp 481 6
all 482
imp 483 6
= 38 193
+ 190 2
= 486 103
imp 487 6
all 488
imp 489 6
+ 193 2
= 491 197
imp 492 6
all 493
imp 494 6
+ 202 182
= 10 496
imp 497 6
all 498
imp 499 6
imp 500 6
imp 495 501
imp 502 6
* 1 18
s 504
= 290 505
imp 506 6
all 507
imp 508 6
* 2 505
+ 510 38
= 10 511
imp 512 6
all 513
imp 514 6
imp 515 6
imp 509 516
imp 517 6
= 20 328
imp 519 6
all 520
imp 521 6
* 326 38
s 523
= 12 524
imp 525 6
all 526
imp 527 6
* 2 524
+ 529 10
= 0 530
imp 531 6
all 532
imp 533 6
imp 534 6
imp 528 535
imp 536 6
v n25
* 1 538
s 539
= 12 540
imp 541 6
all 542
imp 543 6
v n26
* 2 540
+ 546 10
= 545 547
imp 548 6
all 549
imp 550 6
imp 551 6
imp 544 552
imp 553 6
s 13
+ 555 2
= 556 0
imp 557 6
all 558
imp 559 6
imp 560 183
+ 0 2
= 562 13
imp 563 6
all 564
imp 565 6
+ 4 190
= 567 21
= 12 64
imp 569 6
all 570
imp 571 6
imp 572 250
all 573
all 574
s 211
* 576 18
s 577
= 3 578
imp 579 6
all 580
imp 581 6
* 2 578
+ 583 0
= 10 584
imp 585 6
all 586
imp 587 6
imp 588 6
imp 582 589
imp 590 6
imp 591 6
imp 575 592
imp 593 6
imp 594 6
imp 210 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 600 6
all 601
imp 602 6
= 12 21
imp 604 6
all 605
imp 606 6
imp 607 250
all 608
all 609
s 103
* 611 18
s 612
= 290 613
imp 614 6
all 615
imp 616 6
* 2 613
+ 618 38
= 10 619
imp 620 6
all 621
imp 622 6
imp 623 6
imp 617 624
imp 625 6
imp 626 6
imp 610 627
imp 628 6
imp 629 6
imp 210 630
imp 631 6
imp 632 6
all 633
imp 634 6
imp 635 6
all 636
imp 637 6
imp 638 363
imp 639 6
imp 640 6
imp 603 641
imp 642 6
imp 643 6
imp 568 644
imp 645 6
imp 646 6
all 647
imp 648 6
imp 649 6
all 650
imp 651 6
imp 652 6
all 653
imp 654 6
imp 655 6
all 656
imp 657 6
imp 566 658
imp 659 6
imp 561 660
imp 661 6
imp 662 473
imp 663 6
imp 664 6
imp 554 665
imp 666 6
imp 667 6
all 668
imp 669 6
imp 670 6
all 671
imp 672 6
+ 10 18
s 674
+ 675 2
s 326
* 677 38
s 678
= 676 679
imp 680 6
all 681
imp 682 6
* 2 679
+ 684 674
= 0 685
imp 686 6
all 687
imp 688 6
imp 689 6
imp 683 690
imp 691 6
imp 692 6
imp 673 693
imp 694 6
imp 695 6
imp 537 696
imp 697 6
imp 698 6
all 699
imp 700 6
imp 701 6
all 702
imp 703 6
imp 522 704
all 705
imp 706 6
imp 518 707
imp 708 6
imp 709 6
imp 503 710
imp 711 6
imp 712 6
all 713
imp 714 6
imp 715 6
all 716
imp 717 6
= 327 505
imp 719 6
all 720
imp 721 6
+ 510 190
= 10 723
imp 724 6
all 725
imp 726 6
imp 727 6
imp 722 728
imp 729 6
v n23
* 1 731
s 732
= 12 733
imp 734 6
all 735
imp 736 6
v n24
* 2 733
+ 739 10
= 738 740
imp 741 6
all 742
imp 743 6
imp 744 6
imp 737 745
imp 746 6
imp 747 665
imp 748 6
imp 749 6
all 750
imp 751 6
imp 752 6
all 753
imp 754 6
imp 755 693
imp 756 6
imp 757 6
imp 537 758
imp 759 6
imp 760 6
all 761
imp 762 6
imp 763 6
all 764
imp 765 6
imp 522 766
all 767
imp 768 6
imp 730 769
imp 770 6
imp 771 6
imp 503 772
imp 773 6
imp 774 6
all 775
imp 776 6
imp 777 6
all 778
imp 779 6
v n9
* 10 781
+ 2 782
= 18 783
imp 780 784
imp 718 785
imp 490 786
all 787
all 788
all 789
= 491 4
imp 791 6
all 792
imp 793 6
= 195 4
imp 795 6
all 796
imp 797 6
* 0 328
+ 674 799
= 486 800
imp 798 801
imp 794 802
imp 790 803
imp 485 804
imp 484 805
imp 456 806
imp 428 807
imp 400 808
imp 158 809
imp 102 810
imp 9 811
all 812
all 813
all 814
all 815
all 816
all 817
all 818
all 819
all 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulOddOneCellLinked.target = (.imp Peanlib.FaulOddHalfFormal.fullTarget (.imp FaulChooseUniqueLinked.target (.imp FaulOddSwapEntry1Linked.target (.imp Peanlib.FaulNatChooseOneRightFormal.fullTarget fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulOddHalfFormal.fullTarget (.imp FaulChooseUniqueLinked.target (.imp FaulOddSwapEntry1Linked.target (.imp Peanlib.FaulNatChooseOneRightFormal.fullTarget fullTarget)))) := terminalExact ▸ FaulOddOneCellLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulOddHalfFormal.fullTarget)
    Peanlib.FaulOddHalfFormal.fullPA.2.1 h0 Peanlib.FaulOddHalfFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := FaulChooseUniqueLinked.target)
    FaulChooseUniqueLinked.paProof.2.1 h1 FaulChooseUniqueLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulOddSwapEntry1Linked.target)
    FaulOddSwapEntry1Linked.paProof.2.1 h2 FaulOddSwapEntry1Linked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulNatChooseOneRightFormal.fullTarget)
    Peanlib.FaulNatChooseOneRightFormal.fullPA.2.1 h3 Peanlib.FaulNatChooseOneRightFormal.fullDerivation
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulOddOneCellFormal
#print axioms Peanlib.FaulOddOneCellFormal.fullTargetExact
#print axioms Peanlib.FaulOddOneCellFormal.fullDerivation
#print axioms Peanlib.FaulOddOneCellFormal.fullPA
#print axioms Peanlib.FaulOddOneCellFormal.exportedNegative
