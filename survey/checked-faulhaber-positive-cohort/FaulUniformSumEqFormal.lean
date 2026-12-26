import Replay
import FaulUniformSumEqLinked
import FaulUniformCellFormal
import FaulUniformTransportLinked
namespace Peanlib.FaulUniformSumEqFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulUniformSumEqLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n4
v n0
+ 0 1
v n8
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
s 9
+ 10 1
v n10
= 11 12
imp 13 5
all 14
imp 15 5
v n1
s 17
+ 18 1
* 10 3
s 20
= 19 21
imp 22 5
all 23
imp 24 5
v n9
* 1 21
+ 27 17
= 26 28
imp 29 5
all 30
imp 31 5
imp 32 5
imp 25 33
imp 34 5
z
s 36
s 37
+ 38 1
* 37 17
s 40
= 39 41
imp 42 5
all 43
imp 44 5
* 1 41
+ 46 37
= 9 47
imp 48 5
all 49
imp 50 5
imp 51 5
imp 45 52
imp 53 5
v n19
= 11 55
imp 56 5
all 57
imp 58 5
v n3
* 10 60
s 61
= 19 62
imp 63 5
all 64
imp 65 5
* 1 62
+ 67 17
= 0 68
imp 69 5
all 70
imp 71 5
imp 72 5
imp 66 73
imp 74 5
* 10 17
s 76
+ 77 1
s 10
* 79 60
s 80
= 78 81
imp 82 5
all 83
imp 84 5
* 1 81
+ 86 76
= 0 87
imp 88 5
all 89
imp 90 5
imp 91 5
imp 85 92
imp 93 5
imp 75 94
imp 59 95
all 96
all 97
v n7
s 99
+ 100 1
v n17
s 102
* 103 17
s 104
= 101 105
imp 106 5
all 107
imp 108 5
* 1 105
+ 110 99
= 9 111
imp 112 5
all 113
imp 114 5
imp 115 5
imp 109 116
imp 117 5
imp 118 5
imp 98 119
imp 120 5
imp 121 5
imp 54 122
imp 123 5
imp 124 5
all 125
imp 126 5
imp 127 5
all 128
imp 129 5
v n11
s 131
= 11 132
imp 133 5
all 134
imp 135 5
imp 136 95
all 137
all 138
v n6
s 140
+ 141 1
s 26
s 143
* 144 17
s 145
= 142 146
imp 147 5
all 148
imp 149 5
* 1 146
+ 151 140
= 9 152
imp 153 5
all 154
imp 155 5
imp 156 5
imp 150 157
imp 158 5
imp 159 5
imp 139 160
imp 161 5
imp 162 5
imp 54 163
imp 164 5
imp 165 5
all 166
imp 167 5
imp 168 5
all 169
imp 170 5
= 60 36
= 9 36
imp 172 173
+ 37 1
= 175 0
imp 176 5
all 177
imp 178 5
v n5
= 19 180
imp 181 5
all 182
imp 183 5
* 0 60
+ 185 1
= 186 180
imp 187 5
imp 184 188
imp 189 5
imp 190 5
all 191
imp 192 5
imp 179 193
imp 194 5
imp 174 195
imp 196 5
= 101 99
imp 198 5
all 199
imp 200 5
= 17 36
imp 201 202
+ 99 1
= 204 99
imp 205 5
all 206
imp 207 5
+ 12 60
= 209 12
v n15
= 11 211
imp 212 5
all 213
imp 214 5
imp 215 95
all 216
all 217
s 180
+ 219 1
v n13
s 221
* 222 17
s 223
= 220 224
imp 225 5
all 226
imp 227 5
* 1 224
+ 229 180
= 9 230
imp 231 5
all 232
imp 233 5
imp 234 5
imp 228 235
imp 236 5
imp 237 5
imp 218 238
imp 239 5
imp 240 5
imp 54 241
imp 242 5
imp 243 5
all 244
imp 245 5
imp 246 5
all 247
imp 248 5
s 0
+ 250 1
= 251 224
imp 252 5
all 253
imp 254 5
+ 229 0
= 9 256
imp 257 5
all 258
imp 259 5
imp 260 5
imp 255 261
imp 262 5
imp 263 5
imp 218 264
imp 265 5
imp 266 5
imp 54 267
imp 268 5
imp 269 5
all 270
imp 271 5
imp 272 5
all 273
imp 274 5
= 11 3
imp 276 5
all 277
imp 278 5
imp 279 95
all 280
all 281
s 60
+ 283 1
* 141 17
s 285
= 284 286
imp 287 5
all 288
imp 289 5
* 1 286
+ 291 60
= 9 292
imp 293 5
all 294
imp 295 5
imp 296 5
imp 290 297
imp 298 5
imp 299 5
imp 282 300
imp 301 5
imp 302 5
imp 54 303
imp 304 5
imp 305 5
all 306
imp 307 5
imp 308 5
all 309
imp 310 5
* 17 1
* 312 180
= 313 9
imp 314 5
imp 311 315
imp 316 5
imp 317 5
imp 275 318
imp 319 5
imp 320 5
imp 249 321
imp 322 5
imp 323 5
imp 210 324
imp 325 5
imp 326 5
all 327
imp 328 5
imp 329 5
all 330
imp 331 5
imp 332 5
all 333
imp 334 5
imp 335 5
all 336
imp 337 5
imp 208 338
imp 339 5
imp 203 340
imp 341 5
v n16
* 100 343
s 344
= 19 345
imp 346 5
all 347
imp 348 5
* 1 345
+ 350 17
= 102 351
imp 352 5
all 353
imp 354 5
imp 355 5
imp 349 356
imp 357 5
* 9 17
* 359 1
= 180 360
imp 361 5
imp 358 362
imp 363 5
imp 364 5
imp 342 365
imp 366 5
imp 367 5
imp 197 368
imp 369 5
imp 370 5
imp 171 371
imp 372 5
imp 373 5
imp 130 374
imp 375 5
imp 376 5
all 377
imp 378 5
imp 379 5
all 380
imp 381 5
imp 382 5
all 383
imp 384 5
imp 385 5
all 386
imp 387 5
imp 388 5
all 389
imp 390 5
imp 35 391
imp 16 392
all 393
all 394
v n12
= 11 396
imp 397 5
all 398
imp 399 5
imp 400 95
all 401
all 402
s 12
* 404 17
s 405
= 284 406
imp 407 5
all 408
imp 409 5
* 1 406
+ 411 60
= 9 412
imp 413 5
all 414
imp 415 5
imp 416 5
imp 410 417
imp 418 5
imp 419 5
imp 403 420
imp 421 5
imp 422 5
imp 54 423
imp 424 5
imp 425 5
all 426
imp 427 5
imp 428 5
all 429
imp 430 5
= 175 41
imp 432 5
all 433
imp 434 5
+ 46 36
= 9 436
imp 437 5
all 438
imp 439 5
imp 440 5
imp 435 441
imp 442 5
= 220 286
imp 444 5
all 445
imp 446 5
+ 291 180
= 9 448
imp 449 5
all 450
imp 451 5
imp 452 5
imp 447 453
imp 454 5
= 19 99
imp 456 5
all 457
imp 458 5
* 283 0
s 460
= 11 461
imp 462 5
all 463
imp 464 5
* 1 461
+ 466 9
= 180 467
imp 468 5
all 469
imp 470 5
imp 471 5
imp 465 472
imp 473 5
* 219 221
s 475
= 11 476
imp 477 5
all 478
imp 479 5
v n14
* 1 476
+ 482 9
= 481 483
imp 484 5
all 485
imp 486 5
imp 487 5
imp 480 488
imp 489 5
s 396
+ 491 1
= 492 180
imp 493 5
all 494
imp 495 5
= 1 36
imp 496 497
+ 180 1
= 499 396
imp 500 5
all 501
imp 502 5
+ 3 60
= 504 211
v n20
= 11 506
imp 507 5
all 508
imp 509 5
imp 510 95
all 511
all 512
v n18
s 514
* 515 17
s 516
= 220 517
imp 518 5
all 519
imp 520 5
* 1 517
+ 522 180
= 9 523
imp 524 5
all 525
imp 526 5
imp 527 5
imp 521 528
imp 529 5
imp 530 5
imp 513 531
imp 532 5
imp 533 5
imp 54 534
imp 535 5
imp 536 5
all 537
imp 538 5
imp 539 5
all 540
imp 541 5
= 11 221
imp 543 5
all 544
imp 545 5
imp 546 95
all 547
all 548
* 132 17
s 550
= 251 551
imp 552 5
all 553
imp 554 5
* 1 551
+ 556 0
= 9 557
imp 558 5
all 559
imp 560 5
imp 561 5
imp 555 562
imp 563 5
imp 564 5
imp 549 565
imp 566 5
imp 567 5
imp 54 568
imp 569 5
imp 570 5
all 571
imp 572 5
imp 573 5
all 574
imp 575 5
* 312 0
= 577 9
imp 578 5
imp 311 579
imp 580 5
imp 581 5
imp 576 582
imp 583 5
imp 584 5
imp 542 585
imp 586 5
imp 587 5
imp 505 588
imp 589 5
imp 590 5
all 591
imp 592 5
imp 593 5
all 594
imp 595 5
imp 596 5
all 597
imp 598 5
imp 599 5
all 600
imp 601 5
imp 503 602
imp 603 5
imp 498 604
imp 605 5
= 9 312
imp 607 5
imp 606 608
imp 609 5
imp 610 5
imp 490 611
imp 612 5
imp 613 5
all 614
imp 615 5
imp 616 5
all 617
imp 618 5
+ 9 17
s 620
+ 621 1
s 283
* 623 0
s 624
= 622 625
imp 626 5
all 627
imp 628 5
* 1 625
+ 630 620
= 180 631
imp 632 5
all 633
imp 634 5
imp 635 5
imp 629 636
imp 637 5
imp 638 5
imp 619 639
imp 640 5
imp 641 5
imp 474 642
imp 643 5
imp 644 5
all 645
imp 646 5
imp 647 5
all 648
imp 649 5
imp 459 650
all 651
imp 652 5
imp 455 653
imp 654 5
imp 655 5
imp 443 656
imp 657 5
imp 658 5
all 659
imp 660 5
imp 661 5
all 662
imp 663 5
= 251 286
imp 665 5
all 666
imp 667 5
+ 291 0
= 9 669
imp 670 5
all 671
imp 672 5
imp 673 5
imp 668 674
imp 675 5
v n22
= 11 677
imp 678 5
all 679
imp 680 5
imp 681 95
all 682
all 683
s 506
* 685 17
s 686
= 101 687
imp 688 5
all 689
imp 690 5
* 1 687
+ 692 99
= 9 693
imp 694 5
all 695
imp 696 5
imp 697 5
imp 691 698
imp 699 5
imp 700 5
imp 684 701
imp 702 5
imp 703 5
imp 54 704
imp 705 5
imp 706 5
all 707
imp 708 5
imp 709 5
all 710
imp 711 5
= 11 491
imp 713 5
all 714
imp 715 5
imp 716 95
all 717
all 718
s 404
* 720 17
s 721
= 142 722
imp 723 5
all 724
imp 725 5
* 1 722
+ 727 140
= 9 728
imp 729 5
all 730
imp 731 5
imp 732 5
imp 726 733
imp 734 5
imp 735 5
imp 719 736
imp 737 5
imp 738 5
imp 54 739
imp 740 5
imp 741 5
all 742
imp 743 5
imp 744 5
all 745
imp 746 5
s 211
+ 748 1
= 749 3
imp 750 5
all 751
imp 752 5
imp 753 202
+ 3 1
= 755 211
imp 756 5
all 757
imp 758 5
+ 131 60
= 760 514
v n23
= 11 762
imp 763 5
all 764
imp 765 5
imp 766 95
all 767
all 768
v n21
s 770
* 771 17
s 772
= 220 773
imp 774 5
all 775
imp 776 5
* 1 773
+ 778 180
= 9 779
imp 780 5
all 781
imp 782 5
imp 783 5
imp 777 784
imp 785 5
imp 786 5
imp 769 787
imp 788 5
imp 789 5
imp 54 790
imp 791 5
imp 792 5
all 793
imp 794 5
imp 795 5
all 796
imp 797 5
= 11 343
imp 799 5
all 800
imp 801 5
imp 802 95
all 803
all 804
s 481
* 806 17
s 807
= 251 808
imp 809 5
all 810
imp 811 5
* 1 808
+ 813 0
= 9 814
imp 815 5
all 816
imp 817 5
imp 818 5
imp 812 819
imp 820 5
imp 821 5
imp 805 822
imp 823 5
imp 824 5
imp 54 825
imp 826 5
imp 827 5
all 828
imp 829 5
imp 830 5
all 831
imp 832 5
imp 833 318
imp 834 5
imp 835 5
imp 798 836
imp 837 5
imp 838 5
imp 761 839
imp 840 5
imp 841 5
all 842
imp 843 5
imp 844 5
all 845
imp 846 5
imp 847 5
all 848
imp 849 5
imp 850 5
all 851
imp 852 5
imp 759 853
imp 854 5
imp 754 855
imp 856 5
s 3
* 858 55
s 859
= 19 860
imp 861 5
all 862
imp 863 5
* 1 860
+ 865 17
= 506 866
imp 867 5
all 868
imp 869 5
imp 870 5
imp 864 871
imp 872 5
imp 873 362
imp 874 5
imp 875 5
imp 857 876
imp 877 5
imp 878 5
imp 197 879
imp 880 5
imp 881 5
imp 747 882
imp 883 5
imp 884 5
imp 712 885
imp 886 5
imp 887 5
all 888
imp 889 5
imp 890 5
all 891
imp 892 5
imp 893 5
all 894
imp 895 5
imp 896 5
all 897
imp 898 5
imp 899 5
all 900
imp 901 5
imp 902 639
imp 903 5
imp 904 5
imp 474 905
imp 906 5
imp 907 5
all 908
imp 909 5
imp 910 5
all 911
imp 912 5
imp 459 913
all 914
imp 915 5
imp 676 916
imp 917 5
imp 918 5
imp 443 919
imp 920 5
imp 921 5
all 922
imp 923 5
imp 924 5
all 925
imp 926 5
= 9 17
imp 927 928
imp 664 929
imp 431 930
imp 395 931
imp 8 932
all 933
all 934
all 935
all 936
all 937
all 938
all 939
all 940
all 941
all 942"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulUniformSumEqLinked.target = (.imp Peanlib.FaulUniformCellFormal.fullTarget (.imp FaulUniformTransportLinked.target fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulUniformCellFormal.fullTarget (.imp FaulUniformTransportLinked.target fullTarget)) := terminalExact ▸ FaulUniformSumEqLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulUniformCellFormal.fullTarget)
    Peanlib.FaulUniformCellFormal.fullPA.2.1 h0 Peanlib.FaulUniformCellFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := FaulUniformTransportLinked.target)
    FaulUniformTransportLinked.paProof.2.1 h1 FaulUniformTransportLinked.paProof.2.2
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulUniformSumEqFormal
#print axioms Peanlib.FaulUniformSumEqFormal.fullTargetExact
#print axioms Peanlib.FaulUniformSumEqFormal.fullDerivation
#print axioms Peanlib.FaulUniformSumEqFormal.fullPA
#print axioms Peanlib.FaulUniformSumEqFormal.exportedNegative
