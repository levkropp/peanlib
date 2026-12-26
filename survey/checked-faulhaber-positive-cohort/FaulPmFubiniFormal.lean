import Replay
import FaulPmFubiniLinked
import FaulPmRowsZeroLinked
import FaulPmZeroheightLinked
import FaulPmRowsPeelLinked
import FaulPmColsTotalLinked
import FaulPmExtendLinked
namespace Peanlib.FaulPmFubiniFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulPmFubiniLinked.target)))))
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
v n8
+ 91 51
s 92
+ 93 2
v n16
= 94 95
imp 96 8
all 97
imp 98 8
v n13
+ 100 2
v n21
= 101 102
imp 103 8
all 104
imp 105 8
+ 86 22
v n20
= 107 108
imp 106 109
+ 102 2
= 111 100
imp 112 8
all 113
imp 114 8
= 22 0
imp 115 116
imp 117 8
imp 110 118
imp 119 8
s 102
+ 121 2
= 122 100
imp 123 8
all 124
imp 125 8
= 51 0
imp 126 127
+ 95 51
v n24
= 129 130
s 1
+ 132 2
= 133 6
imp 134 8
all 135
imp 136 8
+ 13 1
= 12 138
imp 139 8
all 140
imp 141 8
imp 142 8
imp 137 143
imp 144 8
v n29
= 50 146
imp 147 8
all 148
imp 149 8
* 49 51
s 151
= 43 152
imp 153 8
all 154
imp 155 8
* 2 152
+ 157 4
= 22 158
imp 159 8
all 160
imp 161 8
imp 162 8
imp 156 163
imp 164 8
* 49 4
s 166
+ 167 2
s 49
* 169 51
s 170
= 168 171
imp 172 8
all 173
imp 174 8
* 2 171
+ 176 166
= 22 177
imp 178 8
all 179
imp 180 8
imp 181 8
imp 175 182
imp 183 8
imp 165 184
imp 150 185
all 186
all 187
+ 26 2
v n27
s 190
* 191 4
s 192
= 189 193
imp 194 8
all 195
imp 196 8
* 2 193
+ 198 25
= 12 199
imp 200 8
all 201
imp 202 8
imp 203 8
imp 197 204
imp 205 8
imp 206 8
imp 188 207
imp 208 8
imp 209 8
imp 145 210
imp 211 8
imp 212 8
all 213
imp 214 8
imp 215 8
all 216
imp 217 8
= 50 102
imp 219 8
all 220
imp 221 8
imp 222 185
all 223
all 224
v n19
s 226
* 227 4
s 228
= 24 229
imp 230 8
all 231
imp 232 8
* 2 229
+ 234 22
= 12 235
imp 236 8
all 237
imp 238 8
imp 239 8
imp 233 240
imp 241 8
imp 242 8
imp 225 243
imp 244 8
imp 245 8
imp 145 246
imp 247 8
imp 248 8
all 249
imp 250 8
imp 251 8
all 252
imp 253 8
= 50 91
imp 255 8
all 256
imp 257 8
imp 258 185
all 259
all 260
s 44
* 262 4
s 263
= 68 264
imp 265 8
all 266
imp 267 8
* 2 264
+ 269 51
= 12 270
imp 271 8
all 272
imp 273 8
imp 274 8
imp 268 275
imp 276 8
imp 277 8
imp 261 278
imp 279 8
imp 280 8
imp 145 281
imp 282 8
imp 283 8
all 284
imp 285 8
imp 286 8
all 287
imp 288 8
* 4 2
v n7
* 290 291
= 292 12
imp 293 8
imp 289 294
imp 295 8
imp 296 8
imp 254 297
imp 298 8
imp 299 8
imp 218 300
imp 301 8
imp 302 8
imp 131 303
imp 304 8
imp 305 8
all 306
imp 307 8
imp 308 8
all 309
imp 310 8
imp 311 8
all 312
imp 313 8
imp 314 8
all 315
imp 316 8
imp 106 317
imp 318 8
imp 128 319
imp 320 8
= 189 91
imp 322 8
all 323
imp 324 8
= 12 0
imp 325 326
+ 91 2
= 328 25
imp 329 8
all 330
imp 331 8
+ 69 51
= 333 91
= 50 100
imp 335 8
all 336
imp 337 8
imp 338 185
all 339
all 340
= 189 72
imp 342 8
all 343
imp 344 8
+ 77 25
= 12 346
imp 347 8
all 348
imp 349 8
imp 350 8
imp 345 351
imp 352 8
imp 353 8
imp 341 354
imp 355 8
imp 356 8
imp 145 357
imp 358 8
imp 359 8
all 360
imp 361 8
imp 362 8
all 363
imp 364 8
= 50 95
imp 366 8
all 367
imp 368 8
imp 369 185
all 370
all 371
v n14
s 373
* 374 4
s 375
= 24 376
imp 377 8
all 378
imp 379 8
* 2 376
+ 381 22
= 12 382
imp 383 8
all 384
imp 385 8
imp 386 8
imp 380 387
imp 388 8
imp 389 8
imp 372 390
imp 391 8
imp 392 8
imp 145 393
imp 394 8
imp 395 8
all 396
imp 397 8
imp 398 8
all 399
imp 400 8
* 290 44
= 402 12
imp 403 8
imp 289 404
imp 405 8
imp 406 8
imp 401 407
imp 408 8
imp 409 8
imp 365 410
imp 411 8
imp 412 8
imp 334 413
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
= 50 86
imp 432 8
all 433
imp 434 8
* 4 130
s 436
+ 437 2
= 438 171
imp 439 8
all 440
imp 441 8
+ 176 436
= 22 443
imp 444 8
all 445
imp 446 8
imp 447 8
imp 442 448
imp 449 8
imp 165 450
imp 435 451
all 452
all 453
v n10
s 455
* 456 4
s 457
= 24 458
imp 459 8
all 460
imp 461 8
* 2 458
+ 463 22
= 12 464
imp 465 8
all 466
imp 467 8
imp 468 8
imp 462 469
imp 470 8
imp 471 8
imp 454 472
imp 473 8
imp 474 8
imp 145 475
imp 476 8
imp 477 8
all 478
imp 479 8
imp 480 8
all 481
imp 482 8
s 100
v n22
* 484 485
s 486
= 43 487
imp 488 8
all 489
imp 490 8
v n23
* 2 487
+ 493 4
= 492 494
imp 495 8
all 496
imp 497 8
imp 498 8
imp 491 499
imp 500 8
* 51 12
* 502 4
* 503 2
= 25 504
imp 505 8
imp 501 506
imp 507 8
imp 508 8
imp 483 509
imp 510 8
imp 511 8
imp 431 512
imp 513 8
imp 514 8
imp 321 515
imp 516 8
imp 517 8
imp 120 518
imp 519 8
imp 520 8
all 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 526 8
all 527
imp 528 8
imp 529 8
all 530
imp 531 8
imp 532 8
all 533
imp 534 8
imp 99 535
imp 99 8
= 2 0
imp 537 538
imp 539 8
imp 536 540
imp 541 8
+ 12 4
s 543
+ 544 2
s 52
* 546 22
s 547
= 545 548
imp 549 8
all 550
imp 551 8
* 2 548
+ 553 543
= 25 554
imp 555 8
all 556
imp 557 8
imp 558 8
imp 552 559
imp 560 8
imp 561 8
imp 542 562
imp 563 8
imp 564 8
imp 67 565
imp 566 8
imp 567 8
all 568
imp 569 8
imp 570 8
all 571
imp 572 8
imp 90 573
all 574
imp 575 8
imp 85 576
imp 577 8
imp 578 8
imp 21 579
imp 580 8
imp 581 8
all 582
imp 583 8
imp 584 8
all 585
imp 586 8
imp 587 562
imp 588 8
imp 589 8
imp 67 590
imp 591 8
imp 592 8
all 593
imp 594 8
imp 595 8
all 596
imp 597 8
imp 48 598
all 599
imp 600 8
imp 41 601
imp 602 8
imp 603 8
imp 21 604
imp 605 8
imp 606 8
all 607
imp 608 8
imp 609 8
all 610
imp 611 8
= 43 291
imp 613 8
all 614
imp 615 8
= 68 458
imp 617 8
all 618
imp 619 8
+ 463 51
= 12 621
imp 622 8
all 623
imp 624 8
imp 625 8
imp 620 626
imp 627 8
= 43 69
imp 629 8
all 630
imp 631 8
+ 51 91
s 633
+ 634 2
= 635 95
imp 636 8
all 637
imp 638 8
= 328 102
imp 640 8
all 641
imp 642 8
+ 291 22
= 644 108
imp 643 645
= 111 91
imp 647 8
all 648
imp 649 8
imp 650 116
imp 651 8
imp 646 652
imp 653 8
= 122 91
imp 655 8
all 656
imp 657 8
imp 658 127
= 333 130
imp 401 297
imp 661 8
imp 662 8
imp 218 663
imp 664 8
imp 665 8
imp 660 666
imp 667 8
imp 668 8
all 669
imp 670 8
imp 671 8
all 672
imp 673 8
imp 674 8
all 675
imp 676 8
imp 677 8
all 678
imp 679 8
imp 643 680
imp 681 8
imp 659 682
imp 683 8
= 189 100
imp 685 8
all 686
imp 687 8
imp 688 326
= 101 25
imp 690 8
all 691
imp 692 8
= 129 91
imp 254 407
imp 695 8
imp 696 8
imp 365 697
imp 698 8
imp 699 8
imp 694 700
imp 701 8
imp 702 8
all 703
imp 704 8
imp 705 8
all 706
imp 707 8
imp 708 8
all 709
imp 710 8
imp 711 8
all 712
imp 713 8
imp 693 714
imp 715 8
imp 689 716
imp 717 8
v n17
= 50 719
imp 720 8
all 721
imp 722 8
imp 723 451
all 724
all 725
v n15
s 727
* 728 4
s 729
= 24 730
imp 731 8
all 732
imp 733 8
* 2 730
+ 735 22
= 12 736
imp 737 8
all 738
imp 739 8
imp 740 8
imp 734 741
imp 742 8
imp 743 8
imp 726 744
imp 745 8
imp 746 8
imp 145 747
imp 748 8
imp 749 8
all 750
imp 751 8
imp 752 8
all 753
imp 754 8
s 91
* 756 485
s 757
= 43 758
imp 759 8
all 760
imp 761 8
* 2 758
+ 763 4
= 492 764
imp 765 8
all 766
imp 767 8
imp 768 8
imp 762 769
imp 770 8
imp 771 506
imp 772 8
imp 773 8
imp 755 774
imp 775 8
imp 776 8
imp 718 777
imp 778 8
imp 779 8
imp 684 780
imp 781 8
imp 782 8
imp 654 783
imp 784 8
imp 785 8
all 786
imp 787 8
imp 788 8
all 789
imp 790 8
imp 791 8
all 792
imp 793 8
imp 794 8
all 795
imp 796 8
imp 797 8
all 798
imp 799 8
imp 639 800
imp 639 8
imp 802 538
imp 803 8
imp 801 804
imp 805 8
imp 806 562
imp 807 8
imp 808 8
imp 67 809
imp 810 8
imp 811 8
all 812
imp 813 8
imp 814 8
all 815
imp 816 8
imp 632 817
all 818
imp 819 8
imp 628 820
imp 821 8
imp 822 8
imp 21 823
imp 824 8
imp 825 8
all 826
imp 827 8
imp 828 8
all 829
imp 830 8
imp 831 562
imp 832 8
imp 833 8
imp 67 834
imp 835 8
imp 836 8
all 837
imp 838 8
imp 839 8
all 840
imp 841 8
imp 616 842
all 843
imp 844 8
imp 277 845
imp 846 8
imp 847 8
imp 21 848
imp 849 8
imp 850 8
all 851
imp 852 8
imp 853 8
all 854
imp 855 8
= 4 2
imp 856 857
imp 612 858
all 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulPmFubiniLinked.target = (.imp FaulPmRowsZeroLinked.target (.imp FaulPmZeroheightLinked.target (.imp FaulPmRowsPeelLinked.target (.imp FaulPmColsTotalLinked.target (.imp FaulPmExtendLinked.target fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulPmRowsZeroLinked.target (.imp FaulPmZeroheightLinked.target (.imp FaulPmRowsPeelLinked.target (.imp FaulPmColsTotalLinked.target (.imp FaulPmExtendLinked.target fullTarget))))) := terminalExact ▸ FaulPmFubiniLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulPmRowsZeroLinked.target)
    FaulPmRowsZeroLinked.paProof.2.1 h0 FaulPmRowsZeroLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulPmZeroheightLinked.target)
    FaulPmZeroheightLinked.paProof.2.1 h1 FaulPmZeroheightLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulPmRowsPeelLinked.target)
    FaulPmRowsPeelLinked.paProof.2.1 h2 FaulPmRowsPeelLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := FaulPmColsTotalLinked.target)
    FaulPmColsTotalLinked.paProof.2.1 h3 FaulPmColsTotalLinked.paProof.2.2
  have h5 := Derives.app (m := .pa) (a := FaulPmExtendLinked.target)
    FaulPmExtendLinked.paProof.2.1 h4 FaulPmExtendLinked.paProof.2.2
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulPmFubiniFormal
#print axioms Peanlib.FaulPmFubiniFormal.fullTargetExact
#print axioms Peanlib.FaulPmFubiniFormal.fullDerivation
#print axioms Peanlib.FaulPmFubiniFormal.fullPA
#print axioms Peanlib.FaulPmFubiniFormal.exportedNegative
