import Replay
import BernAgreeLinked
import BernRowUniqueFormal
import BernRowFFormal
namespace Peanlib.BernAgreeFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (BernAgreeLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n12
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n13
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n10
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n11
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
s 33
= 12 71
imp 72 6
all 73
imp 74 6
* 11 0
s 76
= 32 77
imp 78 6
all 79
imp 80 6
v n4
* 2 77
+ 83 30
= 82 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 81 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 82 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 75 111
all 112
all 113
s 4
+ 115 2
v n8
s 117
s 118
* 119 30
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 4
= 10 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 114 135
imp 136 6
imp 137 6
imp 70 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 53 2
= 147 57
imp 148 6
all 149
imp 150 6
+ 62 51
= 10 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 158 6
s 82
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 82
= 10 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
v n9
= 32 177
imp 178 6
all 179
imp 180 6
* 1 82
s 182
= 12 183
imp 184 6
all 185
imp 186 6
* 2 183
+ 188 10
= 4 189
imp 190 6
all 191
imp 192 6
imp 193 6
imp 187 194
imp 195 6
v n22
* 115 197
s 198
= 12 199
imp 200 6
all 201
imp 202 6
v n23
* 2 199
+ 205 10
= 204 206
imp 207 6
all 208
imp 209 6
imp 210 6
imp 203 211
imp 212 6
v n21
= 12 214
imp 215 6
all 216
imp 217 6
imp 218 111
all 219
all 220
v n6
s 222
+ 223 2
v n19
s 225
* 226 30
s 227
= 224 228
imp 229 6
all 230
imp 231 6
* 2 228
+ 233 222
= 10 234
imp 235 6
all 236
imp 237 6
imp 238 6
imp 232 239
imp 240 6
imp 241 6
imp 221 242
imp 243 6
imp 244 6
imp 70 245
imp 246 6
imp 247 6
all 248
imp 249 6
imp 250 6
all 251
imp 252 6
s 20
= 12 254
imp 255 6
all 256
imp 257 6
imp 258 111
all 259
all 260
s 40
s 262
* 263 30
s 264
= 116 265
imp 266 6
all 267
imp 268 6
* 2 265
+ 270 4
= 10 271
imp 272 6
all 273
imp 274 6
imp 275 6
imp 269 276
imp 277 6
imp 278 6
imp 261 279
imp 280 6
imp 281 6
imp 70 282
imp 283 6
imp 284 6
all 285
imp 286 6
imp 287 6
all 288
imp 289 6
= 10 51
= 30 51
imp 291 292
= 147 0
imp 294 6
all 295
imp 296 6
= 32 82
imp 298 6
all 299
imp 300 6
* 0 10
+ 302 2
= 303 82
imp 304 6
imp 301 305
imp 306 6
imp 307 6
all 308
imp 309 6
imp 297 310
imp 311 6
imp 293 312
imp 313 6
v n17
s 315
s 316
+ 317 2
= 318 177
imp 319 6
all 320
imp 321 6
= 2 51
imp 322 323
+ 177 2
= 325 316
imp 326 6
all 327
imp 328 6
+ 13 0
v n20
s 331
= 330 332
v n25
s 334
= 12 335
imp 336 6
all 337
imp 338 6
imp 339 111
all 340
all 341
s 204
s 343
* 344 30
s 345
= 116 346
imp 347 6
all 348
imp 349 6
* 2 346
+ 351 4
= 10 352
imp 353 6
all 354
imp 355 6
imp 356 6
imp 350 357
imp 358 6
imp 359 6
imp 342 360
imp 361 6
imp 362 6
imp 70 363
imp 364 6
imp 365 6
all 366
imp 367 6
imp 368 6
all 369
imp 370 6
= 12 315
imp 372 6
all 373
imp 374 6
imp 375 111
all 376
all 377
v n15
s 379
* 380 30
s 381
= 161 382
imp 383 6
all 384
imp 385 6
* 2 382
+ 387 82
= 10 388
imp 389 6
all 390
imp 391 6
imp 392 6
imp 386 393
imp 394 6
imp 395 6
imp 378 396
imp 397 6
imp 398 6
imp 70 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
= 12 117
imp 408 6
all 409
imp 410 6
imp 411 111
all 412
all 413
* 223 30
s 415
= 3 416
imp 417 6
all 418
imp 419 6
* 2 416
+ 421 0
= 10 422
imp 423 6
all 424
imp 425 6
imp 426 6
imp 420 427
imp 428 6
imp 429 6
imp 414 430
imp 431 6
imp 432 6
imp 70 433
imp 434 6
imp 435 6
all 436
imp 437 6
imp 438 6
all 439
imp 440 6
* 50 82
= 442 10
imp 443 6
imp 441 444
imp 445 6
imp 446 6
imp 407 447
imp 448 6
imp 449 6
imp 371 450
imp 451 6
imp 452 6
imp 333 453
imp 454 6
imp 455 6
all 456
imp 457 6
imp 458 6
all 459
imp 460 6
imp 461 6
all 462
imp 463 6
imp 464 6
all 465
imp 466 6
imp 329 467
imp 468 6
imp 324 469
imp 470 6
= 82 50
imp 472 6
imp 471 473
imp 474 6
imp 475 6
imp 314 476
imp 477 6
imp 478 6
imp 290 479
imp 480 6
imp 481 6
imp 253 482
imp 483 6
imp 484 6
all 485
imp 486 6
imp 487 6
all 488
imp 489 6
imp 490 6
all 491
imp 492 6
imp 493 6
all 494
imp 495 6
* 2 30
= 10 497
imp 498 6
imp 496 499
imp 500 6
imp 501 6
imp 213 502
imp 503 6
imp 504 6
all 505
imp 506 6
imp 507 6
all 508
imp 509 6
+ 10 30
s 511
+ 512 2
s 1
* 514 82
s 515
= 513 516
imp 517 6
all 518
imp 519 6
* 2 516
+ 521 511
= 4 522
imp 523 6
all 524
imp 525 6
imp 526 6
imp 520 527
imp 528 6
imp 529 6
imp 510 530
imp 531 6
imp 532 6
imp 196 533
imp 534 6
imp 535 6
all 536
imp 537 6
imp 538 6
all 539
imp 540 6
imp 181 541
all 542
imp 543 6
imp 176 544
imp 545 6
imp 546 6
imp 159 547
imp 548 6
imp 549 6
all 550
imp 551 6
imp 552 6
all 553
imp 554 6
= 3 163
imp 556 6
all 557
imp 558 6
+ 168 0
= 10 560
imp 561 6
all 562
imp 563 6
imp 564 6
imp 559 565
imp 566 6
* 115 331
s 568
= 12 569
imp 570 6
all 571
imp 572 6
* 2 569
+ 574 10
= 214 575
imp 576 6
all 577
imp 578 6
imp 579 6
imp 573 580
imp 581 6
imp 582 502
imp 583 6
imp 584 6
all 585
imp 586 6
imp 587 6
all 588
imp 589 6
imp 590 530
imp 591 6
imp 592 6
imp 196 593
imp 594 6
imp 595 6
all 596
imp 597 6
imp 598 6
all 599
imp 600 6
imp 181 601
all 602
imp 603 6
imp 567 604
imp 605 6
imp 606 6
imp 159 607
imp 608 6
imp 609 6
all 610
imp 611 6
imp 612 6
all 613
imp 614 6
+ 82 30
+ 10 2
+ 0 617
= 616 618
imp 619 6
imp 615 620
imp 621 6
imp 622 6
imp 555 623
imp 624 6
imp 625 6
imp 146 626
imp 627 6
imp 628 6
all 629
imp 630 6
imp 631 6
all 632
imp 633 6
imp 634 6
all 635
imp 636 6
imp 637 6
imp 52 638
imp 639 6
imp 49 640
imp 29 641
imp 9 642
all 643
all 644
all 645
= 3 82
imp 647 6
all 648
imp 649 6
* 1 117
s 651
= 12 652
imp 653 6
all 654
imp 655 6
* 2 652
+ 657 10
= 177 658
imp 659 6
all 660
imp 661 6
imp 662 6
imp 656 663
imp 664 6
* 1 222
s 666
= 32 667
imp 668 6
all 669
imp 670 6
v n7
* 2 667
+ 673 30
= 672 674
imp 675 6
all 676
imp 677 6
imp 678 6
imp 671 679
imp 680 6
v n18
* 115 682
s 683
= 12 684
imp 685 6
all 686
imp 687 6
* 2 684
+ 689 10
= 225 690
imp 691 6
all 692
imp 693 6
imp 694 6
imp 688 695
imp 696 6
imp 697 502
imp 698 6
imp 699 6
all 700
imp 701 6
imp 702 6
all 703
imp 704 6
imp 705 530
imp 706 6
imp 707 6
imp 196 708
imp 709 6
imp 710 6
all 711
imp 712 6
imp 713 6
all 714
imp 715 6
imp 181 716
all 717
imp 718 6
imp 176 719
imp 720 6
imp 721 6
imp 159 722
imp 723 6
imp 724 6
all 725
imp 726 6
imp 727 6
all 728
imp 729 6
v n16
* 115 731
s 732
= 12 733
imp 734 6
all 735
imp 736 6
* 2 733
+ 738 10
= 315 739
imp 740 6
all 741
imp 742 6
imp 743 6
imp 737 744
imp 745 6
imp 746 502
imp 747 6
imp 748 6
all 749
imp 750 6
imp 751 6
all 752
imp 753 6
imp 754 530
imp 755 6
imp 756 6
imp 196 757
imp 758 6
imp 759 6
all 760
imp 761 6
imp 762 6
all 763
imp 764 6
imp 181 765
all 766
imp 767 6
imp 567 768
imp 769 6
imp 770 6
imp 159 771
imp 772 6
imp 773 6
all 774
imp 775 6
imp 776 6
all 777
imp 778 6
imp 779 620
imp 780 6
imp 781 6
imp 730 782
imp 783 6
imp 784 6
imp 146 785
imp 786 6
imp 787 6
all 788
imp 789 6
imp 790 6
all 791
imp 792 6
imp 793 6
all 794
imp 795 6
imp 796 6
imp 52 797
imp 798 6
imp 681 799
imp 665 800
imp 650 801
all 802
all 803
all 804
= 116 672
imp 806 6
all 807
imp 808 6
= 116 222
imp 810 6
all 811
imp 812 6
v n14
* 115 814
s 815
= 161 816
imp 817 6
all 818
imp 819 6
* 2 816
+ 821 82
= 379 822
imp 823 6
all 824
imp 825 6
imp 826 6
imp 820 827
imp 828 6
* 115 13
s 830
= 3 831
imp 832 6
all 833
imp 834 6
* 2 831
+ 836 0
= 20 837
imp 838 6
all 839
imp 840 6
imp 841 6
imp 835 842
imp 843 6
* 115 33
s 845
= 12 846
imp 847 6
all 848
imp 849 6
* 2 846
+ 851 10
= 40 852
imp 853 6
all 854
imp 855 6
imp 856 6
imp 850 857
imp 858 6
* 115 117
s 860
= 32 861
imp 862 6
all 863
imp 864 6
* 2 861
+ 866 30
= 177 867
imp 868 6
all 869
imp 870 6
imp 871 6
imp 865 872
imp 873 6
= 0 30
= 10 2
imp 876 6
imp 875 877
imp 878 6
imp 874 879
imp 859 880
imp 844 881
imp 829 882
imp 813 883
imp 809 884
all 885
all 886
all 887
all 888
all 889
imp 805 890
imp 646 891
all 892
all 893
all 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernAgreeLinked.target = (.imp Peanlib.BernRowUniqueFormal.fullTarget (.imp Peanlib.BernRowFFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.BernRowUniqueFormal.fullTarget (.imp Peanlib.BernRowFFormal.fullTarget fullTarget)) := terminalExact ▸ BernAgreeLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.BernRowUniqueFormal.fullTarget)
    Peanlib.BernRowUniqueFormal.fullPA.2.1 h0 Peanlib.BernRowUniqueFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.BernRowFFormal.fullTarget)
    Peanlib.BernRowFFormal.fullPA.2.1 h1 Peanlib.BernRowFFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernAgreeFormal
#print axioms Peanlib.BernAgreeFormal.fullTargetExact
#print axioms Peanlib.BernAgreeFormal.fullDerivation
#print axioms Peanlib.BernAgreeFormal.fullPA
#print axioms Peanlib.BernAgreeFormal.exportedNegative
