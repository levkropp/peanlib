import Replay
import BernCellLinked
import BernRestrictLinked
namespace Peanlib.BernCellFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (BernCellLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n7
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n2
s 11
+ 12 2
v n10
* 1 14
s 15
= 13 16
imp 17 7
all 18
imp 19 7
v n11
* 2 16
+ 22 11
= 21 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 20 28
imp 29 7
v n1
s 31
+ 32 2
v n8
* 1 34
s 35
= 33 36
imp 37 7
all 38
imp 39 7
v n9
* 2 36
+ 42 31
= 41 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 40 48
imp 49 7
* 31 2
z
= 51 52
s 52
s 54
+ 55 2
* 54 31
s 57
= 56 58
imp 59 7
all 60
imp 61 7
* 2 58
+ 63 54
= 11 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
s 14
= 13 72
imp 73 7
all 74
imp 75 7
* 12 0
s 77
= 33 78
imp 79 7
all 80
imp 81 7
v n4
* 2 78
+ 84 31
= 83 85
imp 86 7
all 87
imp 88 7
imp 89 7
imp 82 90
imp 91 7
* 12 31
s 93
+ 94 2
s 12
* 96 0
s 97
= 95 98
imp 99 7
all 100
imp 101 7
* 2 98
+ 103 93
= 83 104
imp 105 7
all 106
imp 107 7
imp 108 7
imp 102 109
imp 110 7
imp 92 111
imp 76 112
all 113
all 114
v n5
s 116
+ 117 2
s 34
s 119
* 120 31
s 121
= 118 122
imp 123 7
all 124
imp 125 7
* 2 122
+ 127 116
= 11 128
imp 129 7
all 130
imp 131 7
imp 132 7
imp 126 133
imp 134 7
imp 135 7
imp 115 136
imp 137 7
imp 138 7
imp 71 139
imp 140 7
imp 141 7
all 142
imp 143 7
imp 144 7
all 145
imp 146 7
+ 54 2
= 148 58
imp 149 7
all 150
imp 151 7
+ 63 52
= 11 153
imp 154 7
all 155
imp 156 7
imp 157 7
imp 152 158
imp 159 7
s 83
+ 161 2
* 119 31
s 163
= 162 164
imp 165 7
all 166
imp 167 7
* 2 164
+ 169 83
= 11 170
imp 171 7
all 172
imp 173 7
imp 174 7
imp 168 175
imp 176 7
= 33 41
imp 178 7
all 179
imp 180 7
* 1 83
s 182
= 13 183
imp 184 7
all 185
imp 186 7
* 2 183
+ 188 11
= 116 189
imp 190 7
all 191
imp 192 7
imp 193 7
imp 187 194
imp 195 7
v n20
* 117 197
s 198
= 13 199
imp 200 7
all 201
imp 202 7
v n21
* 2 199
+ 205 11
= 204 206
imp 207 7
all 208
imp 209 7
imp 210 7
imp 203 211
imp 212 7
= 13 204
imp 214 7
all 215
imp 216 7
imp 217 112
all 218
all 219
v n6
s 221
+ 222 2
v n19
s 224
* 225 31
s 226
= 223 227
imp 228 7
all 229
imp 230 7
* 2 227
+ 232 221
= 11 233
imp 234 7
all 235
imp 236 7
imp 237 7
imp 231 238
imp 239 7
imp 240 7
imp 220 241
imp 242 7
imp 243 7
imp 71 244
imp 245 7
imp 246 7
all 247
imp 248 7
imp 249 7
all 250
imp 251 7
v n13
s 253
= 13 254
imp 255 7
all 256
imp 257 7
imp 258 112
all 259
all 260
s 21
s 262
* 263 31
s 264
= 118 265
imp 266 7
all 267
imp 268 7
* 2 265
+ 270 116
= 11 271
imp 272 7
all 273
imp 274 7
imp 275 7
imp 269 276
imp 277 7
imp 278 7
imp 261 279
imp 280 7
imp 281 7
imp 71 282
imp 283 7
imp 284 7
all 285
imp 286 7
imp 287 7
all 288
imp 289 7
= 11 52
= 31 52
imp 291 292
= 148 0
imp 294 7
all 295
imp 296 7
= 33 83
imp 298 7
all 299
imp 300 7
* 0 11
+ 302 2
= 303 83
imp 304 7
imp 301 305
imp 306 7
imp 307 7
all 308
imp 309 7
imp 297 310
imp 311 7
imp 293 312
imp 313 7
v n17
s 315
s 316
+ 317 2
= 318 41
imp 319 7
all 320
imp 321 7
= 2 52
imp 322 323
+ 41 2
= 325 316
imp 326 7
all 327
imp 328 7
v n12
+ 330 0
s 197
= 331 332
v n25
s 334
= 13 335
imp 336 7
all 337
imp 338 7
imp 339 112
all 340
all 341
v n23
s 343
s 344
* 345 31
s 346
= 118 347
imp 348 7
all 349
imp 350 7
* 2 347
+ 352 116
= 11 353
imp 354 7
all 355
imp 356 7
imp 357 7
imp 351 358
imp 359 7
imp 360 7
imp 342 361
imp 362 7
imp 363 7
imp 71 364
imp 365 7
imp 366 7
all 367
imp 368 7
imp 369 7
all 370
imp 371 7
= 13 315
imp 373 7
all 374
imp 375 7
imp 376 112
all 377
all 378
v n15
s 380
* 381 31
s 382
= 162 383
imp 384 7
all 385
imp 386 7
* 2 383
+ 388 83
= 11 389
imp 390 7
all 391
imp 392 7
imp 393 7
imp 387 394
imp 395 7
imp 396 7
imp 379 397
imp 398 7
imp 399 7
imp 71 400
imp 401 7
imp 402 7
all 403
imp 404 7
imp 405 7
all 406
imp 407 7
= 13 34
imp 409 7
all 410
imp 411 7
imp 412 112
all 413
all 414
* 222 31
s 416
= 3 417
imp 418 7
all 419
imp 420 7
* 2 417
+ 422 0
= 11 423
imp 424 7
all 425
imp 426 7
imp 427 7
imp 421 428
imp 429 7
imp 430 7
imp 415 431
imp 432 7
imp 433 7
imp 71 434
imp 435 7
imp 436 7
all 437
imp 438 7
imp 439 7
all 440
imp 441 7
* 51 83
= 443 11
imp 444 7
imp 442 445
imp 446 7
imp 447 7
imp 408 448
imp 449 7
imp 450 7
imp 372 451
imp 452 7
imp 453 7
imp 333 454
imp 455 7
imp 456 7
all 457
imp 458 7
imp 459 7
all 460
imp 461 7
imp 462 7
all 463
imp 464 7
imp 465 7
all 466
imp 467 7
imp 329 468
imp 469 7
imp 324 470
imp 471 7
= 83 51
imp 473 7
imp 472 474
imp 475 7
imp 476 7
imp 314 477
imp 478 7
imp 479 7
imp 290 480
imp 481 7
imp 482 7
imp 252 483
imp 484 7
imp 485 7
all 486
imp 487 7
imp 488 7
all 489
imp 490 7
imp 491 7
all 492
imp 493 7
imp 494 7
all 495
imp 496 7
* 2 31
= 11 498
imp 499 7
imp 497 500
imp 501 7
imp 502 7
imp 213 503
imp 504 7
imp 505 7
all 506
imp 507 7
imp 508 7
all 509
imp 510 7
+ 11 31
s 512
+ 513 2
s 1
* 515 83
s 516
= 514 517
imp 518 7
all 519
imp 520 7
* 2 517
+ 522 512
= 116 523
imp 524 7
all 525
imp 526 7
imp 527 7
imp 521 528
imp 529 7
imp 530 7
imp 511 531
imp 532 7
imp 533 7
imp 196 534
imp 535 7
imp 536 7
all 537
imp 538 7
imp 539 7
all 540
imp 541 7
imp 181 542
all 543
imp 544 7
imp 177 545
imp 546 7
imp 547 7
imp 160 548
imp 549 7
imp 550 7
all 551
imp 552 7
imp 553 7
all 554
imp 555 7
= 3 164
imp 557 7
all 558
imp 559 7
+ 169 0
= 11 561
imp 562 7
all 563
imp 564 7
imp 565 7
imp 560 566
imp 567 7
v n18
* 117 569
s 570
= 13 571
imp 572 7
all 573
imp 574 7
* 2 571
+ 576 11
= 224 577
imp 578 7
all 579
imp 580 7
imp 581 7
imp 575 582
imp 583 7
imp 584 503
imp 585 7
imp 586 7
all 587
imp 588 7
imp 589 7
all 590
imp 591 7
imp 592 531
imp 593 7
imp 594 7
imp 196 595
imp 596 7
imp 597 7
all 598
imp 599 7
imp 600 7
all 601
imp 602 7
imp 181 603
all 604
imp 605 7
imp 568 606
imp 607 7
imp 608 7
imp 160 609
imp 610 7
imp 611 7
all 612
imp 613 7
imp 614 7
all 615
imp 616 7
+ 83 31
+ 11 2
+ 0 619
= 618 620
imp 621 7
imp 617 622
imp 623 7
imp 624 7
imp 556 625
imp 626 7
imp 627 7
imp 147 628
imp 629 7
imp 630 7
all 631
imp 632 7
imp 633 7
all 634
imp 635 7
imp 636 7
all 637
imp 638 7
imp 639 7
imp 53 640
imp 641 7
imp 50 642
imp 30 643
imp 10 644
all 645
all 646
all 647
+ 0 2
= 649 83
imp 650 7
all 651
imp 652 7
* 1 4
s 654
= 13 655
imp 656 7
all 657
imp 658 7
* 2 655
+ 660 11
= 34 661
imp 662 7
all 663
imp 664 7
imp 665 7
imp 659 666
imp 667 7
* 1 116
s 669
= 33 670
imp 671 7
all 672
imp 673 7
* 2 670
+ 675 31
= 221 676
imp 677 7
all 678
imp 679 7
imp 680 7
imp 674 681
imp 682 7
= 3 72
imp 684 7
all 685
imp 686 7
* 1 221
s 688
= 13 689
imp 690 7
all 691
imp 692 7
* 2 689
+ 694 11
= 4 695
imp 696 7
all 697
imp 698 7
imp 699 7
imp 693 700
imp 701 7
= 33 183
imp 703 7
all 704
imp 705 7
+ 188 31
= 116 707
imp 708 7
all 709
imp 710 7
imp 711 7
imp 706 712
imp 713 7
v n16
* 117 715
s 716
= 13 717
imp 718 7
all 719
imp 720 7
* 2 717
+ 722 11
= 315 723
imp 724 7
all 725
imp 726 7
imp 727 7
imp 721 728
imp 729 7
imp 730 503
imp 731 7
imp 732 7
all 733
imp 734 7
imp 735 7
all 736
imp 737 7
imp 738 531
imp 739 7
imp 740 7
imp 196 741
imp 742 7
imp 743 7
all 744
imp 745 7
imp 746 7
all 747
imp 748 7
imp 181 749
all 750
imp 751 7
imp 177 752
imp 753 7
imp 754 7
imp 160 755
imp 756 7
imp 757 7
all 758
imp 759 7
imp 760 7
all 761
imp 762 7
v n14
* 117 764
s 765
= 13 766
imp 767 7
all 768
imp 769 7
* 2 766
+ 771 11
= 380 772
imp 773 7
all 774
imp 775 7
imp 776 7
imp 770 777
imp 778 7
imp 779 503
imp 780 7
imp 781 7
all 782
imp 783 7
imp 784 7
all 785
imp 786 7
imp 787 531
imp 788 7
imp 789 7
imp 196 790
imp 791 7
imp 792 7
all 793
imp 794 7
imp 795 7
all 796
imp 797 7
imp 181 798
all 799
imp 800 7
imp 568 801
imp 802 7
imp 803 7
imp 160 804
imp 805 7
imp 806 7
all 807
imp 808 7
imp 809 7
all 810
imp 811 7
imp 812 622
imp 813 7
imp 814 7
imp 763 815
imp 816 7
imp 817 7
imp 147 818
imp 819 7
imp 820 7
all 821
imp 822 7
imp 823 7
all 824
imp 825 7
imp 826 7
all 827
imp 828 7
imp 829 7
imp 53 830
imp 831 7
imp 714 832
imp 702 833
imp 687 834
all 835
all 836
all 837
* 5 0
s 839
= 223 840
imp 841 7
all 842
imp 843 7
* 2 840
+ 845 221
= 83 846
imp 847 7
all 848
imp 849 7
imp 850 7
imp 844 851
imp 852 7
* 5 31
s 854
= 118 855
imp 856 7
all 857
imp 858 7
* 2 855
+ 860 116
= 11 861
imp 862 7
all 863
imp 864 7
imp 865 7
imp 859 866
imp 867 7
imp 868 7
imp 853 869
imp 870 7
imp 871 7
imp 838 872
imp 873 7
imp 874 7
all 875
imp 876 7
imp 877 7
all 878
imp 879 7
imp 880 7
all 881
imp 882 7
imp 883 7
all 884
imp 885 7
imp 683 886
imp 668 887
imp 653 888
imp 648 889
all 890
all 891
all 892
all 893
all 894
all 895
all 896
all 897"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernCellLinked.target = (.imp BernRestrictLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp BernRestrictLinked.target fullTarget) := terminalExact ▸ BernCellLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := BernRestrictLinked.target)
    BernRestrictLinked.paProof.2.1 h0 BernRestrictLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernCellFormal
#print axioms Peanlib.BernCellFormal.fullTargetExact
#print axioms Peanlib.BernCellFormal.fullDerivation
#print axioms Peanlib.BernCellFormal.fullPA
#print axioms Peanlib.BernCellFormal.exportedNegative
