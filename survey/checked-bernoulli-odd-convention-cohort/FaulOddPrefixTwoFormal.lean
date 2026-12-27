import Replay
import FaulOddPrefixTwoLinked
import FaulUniformPeelLinked
import FaulOddPrefixOneFormal
import FaulOddOneCellFormal
namespace Peanlib.FaulOddPrefixTwoFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulOddPrefixTwoLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n7
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
= 11 4
imp 12 6
all 13
imp 14 6
v n3
+ 16 2
v n10
= 17 18
imp 19 6
all 20
imp 21 6
v n1
* 1 23
s 24
= 3 25
imp 26 6
all 27
imp 28 6
v n2
* 2 25
+ 31 0
= 30 32
imp 33 6
all 34
imp 35 6
imp 36 6
imp 29 37
imp 38 6
v n4
s 40
+ 41 2
v n5
s 43
* 44 23
s 45
= 42 46
imp 47 6
all 48
imp 49 6
* 2 46
+ 51 40
= 30 52
imp 53 6
all 54
imp 55 6
imp 56 6
imp 50 57
imp 58 6
s 23
+ 60 2
v n6
= 61 62
imp 63 6
all 64
imp 65 6
s 30
+ 67 2
s 16
* 69 40
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 30
= 43 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
v n24
* 44 85
s 86
= 68 87
imp 88 6
all 89
imp 90 6
v n25
* 2 87
+ 93 30
= 92 94
imp 95 6
all 96
imp 97 6
imp 98 6
imp 91 99
imp 100 6
s 18
+ 102 2
= 103 43
imp 104 6
all 105
imp 106 6
= 2 0
imp 107 108
+ 43 2
= 110 18
imp 111 6
all 112
imp 113 6
v n8
+ 115 16
v n13
= 116 117
= 11 25
imp 119 6
all 120
imp 121 6
+ 31 1
= 30 123
imp 124 6
all 125
imp 126 6
imp 127 6
imp 122 128
imp 129 6
v n18
= 68 131
imp 132 6
all 133
imp 134 6
* 67 16
s 136
= 61 137
imp 138 6
all 139
imp 140 6
* 2 137
+ 142 23
= 40 143
imp 144 6
all 145
imp 146 6
imp 147 6
imp 141 148
imp 149 6
* 67 23
s 151
+ 152 2
s 67
* 154 16
s 155
= 153 156
imp 157 6
all 158
imp 159 6
* 2 156
+ 161 151
= 40 162
imp 163 6
all 164
imp 165 6
imp 166 6
imp 160 167
imp 168 6
imp 150 169
imp 135 170
all 171
all 172
+ 44 2
v n16
s 175
* 176 23
s 177
= 174 178
imp 179 6
all 180
imp 181 6
* 2 178
+ 183 43
= 30 184
imp 185 6
all 186
imp 187 6
imp 188 6
imp 182 189
imp 190 6
imp 191 6
imp 173 192
imp 193 6
imp 194 6
imp 130 195
imp 196 6
imp 197 6
all 198
imp 199 6
imp 200 6
all 201
imp 202 6
= 68 117
imp 204 6
all 205
imp 206 6
imp 207 170
all 208
all 209
v n11
s 211
* 212 23
s 213
= 42 214
imp 215 6
all 216
imp 217 6
* 2 214
+ 219 40
= 30 220
imp 221 6
all 222
imp 223 6
imp 224 6
imp 218 225
imp 226 6
imp 227 6
imp 210 228
imp 229 6
imp 230 6
imp 130 231
imp 232 6
imp 233 6
all 234
imp 235 6
imp 236 6
all 237
imp 238 6
= 68 115
imp 240 6
all 241
imp 242 6
imp 243 170
all 244
all 245
+ 69 2
s 62
* 248 23
s 249
= 247 250
imp 251 6
all 252
imp 253 6
* 2 250
+ 255 16
= 30 256
imp 257 6
all 258
imp 259 6
imp 260 6
imp 254 261
imp 262 6
imp 263 6
imp 246 264
imp 265 6
imp 266 6
imp 130 267
imp 268 6
imp 269 6
all 270
imp 271 6
imp 272 6
all 273
imp 274 6
* 23 2
* 276 40
= 277 30
imp 278 6
imp 275 279
imp 280 6
imp 281 6
imp 239 282
imp 283 6
imp 284 6
imp 203 285
imp 286 6
imp 287 6
imp 118 288
imp 289 6
imp 290 6
all 291
imp 292 6
imp 293 6
all 294
imp 295 6
imp 296 6
all 297
imp 298 6
imp 299 6
all 300
imp 301 6
imp 114 302
imp 303 6
imp 109 304
imp 305 6
= 30 276
imp 307 6
imp 306 308
imp 309 6
imp 310 6
imp 101 311
imp 312 6
imp 313 6
all 314
imp 315 6
imp 316 6
all 317
imp 318 6
+ 30 23
s 320
+ 321 2
s 69
* 323 40
s 324
= 322 325
imp 326 6
all 327
imp 328 6
* 2 325
+ 330 320
= 43 331
imp 332 6
all 333
imp 334 6
imp 335 6
imp 329 336
imp 337 6
imp 338 6
imp 319 339
imp 340 6
imp 341 6
imp 84 342
imp 343 6
imp 344 6
all 345
imp 346 6
imp 347 6
all 348
imp 349 6
imp 66 350
all 351
imp 352 6
imp 59 353
imp 354 6
imp 355 6
imp 39 356
imp 357 6
imp 358 6
all 359
imp 360 6
imp 361 6
all 362
imp 363 6
= 247 46
imp 365 6
all 366
imp 367 6
+ 51 16
= 30 369
imp 370 6
all 371
imp 372 6
imp 373 6
imp 368 374
imp 375 6
v n22
* 44 377
s 378
= 68 379
imp 380 6
all 381
imp 382 6
v n23
* 2 379
+ 385 30
= 384 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 383 391
imp 392 6
imp 393 311
imp 394 6
imp 395 6
all 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 401 339
imp 402 6
imp 403 6
imp 84 404
imp 405 6
imp 406 6
all 407
imp 408 6
imp 409 6
all 410
imp 411 6
imp 66 412
all 413
imp 414 6
imp 376 415
imp 416 6
imp 417 6
imp 39 418
imp 419 6
imp 420 6
all 421
imp 422 6
imp 423 6
all 424
imp 425 6
* 30 115
+ 2 427
= 23 428
imp 426 429
imp 364 430
imp 22 431
all 432
all 433
all 434
v n9
= 68 436
imp 437 6
all 438
imp 439 6
v n12
* 67 441
s 442
= 61 443
imp 444 6
all 445
imp 446 6
* 2 443
+ 448 23
= 117 449
imp 450 6
all 451
imp 452 6
imp 453 6
imp 447 454
imp 455 6
* 41 131
s 457
= 68 458
imp 459 6
all 460
imp 461 6
v n19
* 2 458
+ 464 30
= 463 465
imp 466 6
all 467
imp 468 6
imp 469 6
imp 462 470
imp 471 6
* 41 175
s 473
= 61 474
imp 475 6
all 476
imp 477 6
v n17
* 2 474
+ 480 23
= 479 481
imp 482 6
all 483
imp 484 6
imp 485 6
imp 478 486
imp 487 6
+ 2 2
= 40 489
imp 490 6
all 491
imp 492 6
= 30 23
imp 493 494
imp 493 6
= 30 2
imp 496 497
imp 498 6
imp 495 499
imp 500 6
imp 501 6
imp 488 502
imp 503 6
imp 504 6
imp 472 505
imp 506 6
imp 507 6
all 508
imp 509 6
imp 510 6
all 511
imp 512 6
imp 456 513
imp 440 514
all 515
all 516
* 67 18
s 518
= 61 519
imp 520 6
all 521
imp 522 6
* 2 519
+ 524 23
= 211 525
imp 526 6
all 527
imp 528 6
imp 529 6
imp 523 530
imp 531 6
= 68 474
imp 533 6
all 534
imp 535 6
+ 480 30
= 479 537
imp 538 6
all 539
imp 540 6
imp 541 6
imp 536 542
imp 543 6
= 61 458
imp 545 6
all 546
imp 547 6
+ 464 23
= 463 549
imp 550 6
all 551
imp 552 6
imp 553 6
imp 548 554
imp 555 6
imp 556 502
imp 557 6
imp 558 6
imp 544 559
imp 560 6
imp 561 6
all 562
imp 563 6
imp 564 6
all 565
imp 566 6
imp 532 567
imp 440 568
all 569
all 570
+ 248 2
s 10
* 573 23
s 574
= 572 575
imp 576 6
all 577
imp 578 6
* 2 575
+ 580 62
= 30 581
imp 582 6
all 583
imp 584 6
imp 585 6
imp 579 586
imp 587 6
= 61 10
imp 589 6
all 590
imp 591 6
v n21
* 44 593
s 594
= 68 595
imp 596 6
all 597
imp 598 6
* 2 595
+ 600 30
= 377 601
imp 602 6
all 603
imp 604 6
imp 605 6
imp 599 606
imp 607 6
s 441
+ 609 2
= 610 43
imp 611 6
all 612
imp 613 6
imp 614 108
= 110 441
imp 616 6
all 617
imp 618 6
v n15
= 116 620
v n20
= 68 622
imp 623 6
all 624
imp 625 6
imp 626 170
all 627
all 628
s 131
* 630 23
s 631
= 174 632
imp 633 6
all 634
imp 635 6
* 2 632
+ 637 43
= 30 638
imp 639 6
all 640
imp 641 6
imp 642 6
imp 636 643
imp 644 6
imp 645 6
imp 629 646
imp 647 6
imp 648 6
imp 130 649
imp 650 6
imp 651 6
all 652
imp 653 6
imp 654 6
all 655
imp 656 6
imp 657 285
imp 658 6
imp 659 6
imp 621 660
imp 661 6
imp 662 6
all 663
imp 664 6
imp 665 6
all 666
imp 667 6
imp 668 6
all 669
imp 670 6
imp 671 6
all 672
imp 673 6
imp 619 674
imp 675 6
imp 615 676
imp 677 6
imp 678 308
imp 679 6
imp 680 6
imp 608 681
imp 682 6
imp 683 6
all 684
imp 685 6
imp 686 6
all 687
imp 688 6
imp 689 339
imp 690 6
imp 691 6
imp 84 692
imp 693 6
imp 694 6
all 695
imp 696 6
imp 697 6
all 698
imp 699 6
imp 592 700
all 701
imp 702 6
imp 588 703
imp 704 6
imp 705 6
imp 39 706
imp 707 6
imp 708 6
all 709
imp 710 6
imp 711 6
all 712
imp 713 6
= 174 575
imp 715 6
all 716
imp 717 6
+ 580 43
= 30 719
imp 720 6
all 721
imp 722 6
imp 723 6
imp 718 724
imp 725 6
* 44 463
s 727
= 68 728
imp 729 6
all 730
imp 731 6
* 2 728
+ 733 30
= 622 734
imp 735 6
all 736
imp 737 6
imp 738 6
imp 732 739
imp 740 6
imp 741 681
imp 742 6
imp 743 6
all 744
imp 745 6
imp 746 6
all 747
imp 748 6
imp 749 339
imp 750 6
imp 751 6
imp 84 752
imp 753 6
imp 754 6
all 755
imp 756 6
imp 757 6
all 758
imp 759 6
imp 592 760
all 761
imp 762 6
imp 726 763
imp 764 6
imp 765 6
imp 39 766
imp 767 6
imp 768 6
all 769
imp 770 6
imp 771 6
all 772
imp 773 6
= 42 575
imp 775 6
all 776
imp 777 6
+ 580 40
= 30 779
imp 780 6
all 781
imp 782 6
imp 783 6
imp 778 784
imp 785 6
* 44 479
s 787
= 68 788
imp 789 6
all 790
imp 791 6
* 2 788
+ 793 30
= 131 794
imp 795 6
all 796
imp 797 6
imp 798 6
imp 792 799
imp 800 6
imp 801 681
imp 802 6
imp 803 6
all 804
imp 805 6
imp 806 6
all 807
imp 808 6
imp 809 339
imp 810 6
imp 811 6
imp 84 812
imp 813 6
imp 814 6
all 815
imp 816 6
imp 817 6
all 818
imp 819 6
imp 592 820
all 821
imp 822 6
imp 786 823
imp 824 6
imp 825 6
imp 39 826
imp 827 6
imp 828 6
all 829
imp 830 6
imp 831 6
all 832
imp 833 6
= 247 575
imp 835 6
all 836
imp 837 6
+ 580 16
= 30 839
imp 840 6
all 841
imp 842 6
imp 843 6
imp 838 844
imp 845 6
* 44 620
s 847
= 68 848
imp 849 6
all 850
imp 851 6
* 2 848
+ 853 30
= 175 854
imp 855 6
all 856
imp 857 6
imp 858 6
imp 852 859
imp 860 6
imp 861 681
imp 862 6
imp 863 6
all 864
imp 865 6
imp 866 6
all 867
imp 868 6
imp 869 339
imp 870 6
imp 871 6
imp 84 872
imp 873 6
imp 874 6
all 875
imp 876 6
imp 877 6
all 878
imp 879 6
imp 592 880
all 881
imp 882 6
imp 846 883
imp 884 6
imp 885 6
imp 39 886
imp 887 6
imp 888 6
all 889
imp 890 6
imp 891 6
all 892
imp 893 6
* 40 43
+ 320 895
= 17 896
imp 894 897
imp 834 898
imp 774 899
imp 714 900
imp 571 901
imp 517 902
imp 435 903
imp 15 904
imp 9 905
all 906
all 907
all 908
all 909
all 910
all 911
all 912
all 913
all 914
all 915
all 916
all 917
all 918
all 919
all 920"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulOddPrefixTwoLinked.target = (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulOddPrefixOneFormal.fullTarget (.imp Peanlib.FaulOddOneCellFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulOddPrefixOneFormal.fullTarget (.imp Peanlib.FaulOddOneCellFormal.fullTarget fullTarget))) := terminalExact ▸ FaulOddPrefixTwoLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformPeelLinked.target)
    FaulUniformPeelLinked.paProof.2.1 h0 FaulUniformPeelLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulOddPrefixOneFormal.fullTarget)
    Peanlib.FaulOddPrefixOneFormal.fullPA.2.1 h1 Peanlib.FaulOddPrefixOneFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulOddOneCellFormal.fullTarget)
    Peanlib.FaulOddOneCellFormal.fullPA.2.1 h2 Peanlib.FaulOddOneCellFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulOddPrefixTwoFormal
#print axioms Peanlib.FaulOddPrefixTwoFormal.fullTargetExact
#print axioms Peanlib.FaulOddPrefixTwoFormal.fullDerivation
#print axioms Peanlib.FaulOddPrefixTwoFormal.fullPA
#print axioms Peanlib.FaulOddPrefixTwoFormal.exportedNegative
