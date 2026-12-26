import LLOmegaHalfFullLinked
import LLOmegaNativeGraphLinked
namespace Peanlib.LucasOmegaFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 65536
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def fullTarget : Form := implicationBody (implicationBody Replay.target)
def expectedFullTarget : Form := peanis_table% "z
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
v n1
* 11 3
v n7
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
s 2
+ 27 3
= 28 5
imp 29 7
all 30
imp 31 7
* 5 3
v n5
= 33 34
imp 35 7
all 36
imp 37 7
= 4 34
imp 39 7
all 40
imp 41 7
v n3
+ 2 43
v n4
= 44 45
imp 42 46
+ 34 3
= 48 2
imp 49 7
all 50
imp 51 7
= 43 0
imp 52 53
imp 54 7
imp 47 55
imp 56 7
* 1 11
s 58
= 4 59
imp 60 7
all 61
imp 62 7
v n2
* 3 59
+ 65 1
= 64 66
imp 67 7
all 68
imp 69 7
imp 70 7
imp 63 71
imp 72 7
s 64
+ 74 3
= 75 13
imp 76 7
all 77
imp 78 7
s 11
+ 80 3
* 74 43
s 82
= 81 83
imp 84 7
all 85
imp 86 7
* 3 83
+ 88 11
= 45 89
imp 90 7
all 91
imp 92 7
imp 93 7
imp 87 94
imp 95 7
* 11 2
s 97
+ 98 3
s 74
* 100 43
s 101
= 99 102
imp 103 7
all 104
imp 105 7
* 3 102
+ 107 97
= 45 108
imp 109 7
all 110
imp 111 7
imp 112 7
imp 106 113
imp 114 7
imp 96 115
imp 79 116
all 117
all 118
s 45
+ 120 3
s 34
* 122 11
s 123
= 121 124
imp 125 7
all 126
imp 127 7
* 3 124
+ 129 45
= 64 130
imp 131 7
all 132
imp 133 7
imp 134 7
imp 128 135
imp 136 7
imp 137 7
imp 119 138
imp 139 7
imp 140 7
imp 73 141
imp 142 7
imp 143 7
all 144
imp 145 7
imp 146 7
all 147
imp 148 7
= 13 0
s 27
= 64 151
imp 150 152
+ 1 3
v n8
= 154 155
imp 156 7
all 157
imp 158 7
s 43
+ 160 3
= 161 155
imp 162 7
all 163
imp 164 7
* 155 3
+ 166 43
= 167 151
imp 168 7
all 169
imp 170 7
imp 171 7
imp 165 172
imp 173 7
imp 159 174
imp 175 7
imp 153 176
imp 177 7
= 161 59
imp 179 7
all 180
imp 181 7
+ 65 43
= 64 183
imp 184 7
all 185
imp 186 7
imp 187 7
imp 182 188
imp 189 7
= 75 155
imp 191 7
all 192
imp 193 7
v n10
= 195 0
* 11 11
v n9
+ 197 198
= 3 199
imp 196 200
v n11
= 154 202
imp 203 7
all 204
imp 205 7
= 81 202
imp 207 7
all 208
imp 209 7
* 202 3
+ 211 11
* 64 64
+ 213 195
= 212 214
imp 215 7
all 216
imp 217 7
imp 218 7
imp 210 219
imp 220 7
imp 206 221
imp 222 7
imp 201 223
imp 224 7
s 160
* 226 45
s 227
= 81 228
imp 229 7
all 230
imp 231 7
* 3 228
+ 233 11
= 34 234
imp 235 7
all 236
imp 237 7
imp 238 7
imp 232 239
imp 240 7
imp 241 7
imp 225 242
imp 243 7
imp 244 7
all 245
imp 246 7
imp 96 247
imp 194 248
all 249
all 250
s 5
* 252 11
s 253
= 154 254
imp 255 7
all 256
imp 257 7
* 3 254
+ 259 0
= 64 260
imp 261 7
all 262
imp 263 7
imp 264 7
imp 258 265
imp 266 7
imp 267 7
imp 251 268
imp 269 7
imp 270 7
imp 190 271
imp 272 7
imp 273 7
imp 178 274
imp 275 7
imp 276 7
all 277
imp 278 7
imp 279 7
all 280
imp 281 7
imp 282 7
all 283
imp 284 7
s 3
= 34 286
* 1 43
s 288
= 4 289
imp 290 7
all 291
imp 292 7
* 3 289
+ 294 1
= 45 295
imp 296 7
all 297
imp 298 7
imp 299 7
imp 293 300
imp 301 7
= 154 59
imp 303 7
all 304
imp 305 7
+ 65 0
= 64 307
imp 308 7
all 309
imp 310 7
imp 311 7
imp 306 312
imp 313 7
+ 122 3
* 151 202
= 315 316
imp 317 7
all 318
imp 319 7
* 122 155
s 321
= 121 322
imp 323 7
all 324
imp 325 7
* 3 322
+ 327 45
= 198 328
imp 329 7
all 330
imp 331 7
imp 332 7
imp 326 333
imp 334 7
* 122 5
s 336
= 161 337
imp 338 7
all 339
imp 340 7
* 3 337
+ 342 43
= 13 343
imp 344 7
all 345
imp 346 7
imp 347 7
imp 341 348
imp 349 7
s 122
* 351 155
s 352
= 75 353
imp 354 7
all 355
imp 356 7
* 3 353
+ 358 64
= 198 359
imp 360 7
all 361
imp 362 7
imp 363 7
imp 357 364
imp 365 7
* 351 5
s 367
= 81 368
imp 369 7
all 370
imp 371 7
* 3 368
+ 373 11
= 13 374
imp 375 7
all 376
imp 377 7
imp 378 7
imp 372 379
imp 380 7
v n15
= 75 382
imp 383 7
all 384
imp 385 7
= 81 382
imp 387 7
all 388
imp 389 7
imp 390 7
imp 386 391
imp 392 7
* 2 34
* 27 45
+ 394 395
v n16
* 397 11
+ 396 398
* 397 3
+ 43 400
= 399 401
imp 402 7
all 403
imp 404 7
imp 405 7
all 406
imp 407 7
* 2 45
+ 34 409
+ 410 398
+ 64 400
= 411 412
imp 413 7
all 414
imp 415 7
imp 416 7
all 417
imp 418 7
imp 419 7
imp 408 420
imp 421 7
imp 422 7
imp 393 423
imp 424 7
imp 381 425
imp 366 426
imp 350 427
imp 335 428
imp 320 429
all 430
all 431
all 432
all 433
all 434
* 151 5
s 436
* 437 43
s 438
= 4 439
imp 440 7
all 441
imp 442 7
* 3 439
+ 444 1
= 45 445
imp 446 7
all 447
imp 448 7
imp 449 7
imp 443 450
imp 451 7
* 437 11
s 453
= 154 454
imp 455 7
all 456
imp 457 7
* 3 454
+ 459 0
= 64 460
imp 461 7
all 462
imp 463 7
imp 464 7
imp 458 465
imp 466 7
imp 467 7
imp 452 468
imp 469 7
imp 470 7
imp 435 471
imp 472 7
imp 473 7
imp 314 474
imp 475 7
imp 476 7
imp 302 477
imp 478 7
imp 479 7
all 480
imp 481 7
imp 482 7
all 483
imp 484 7
imp 485 7
all 486
imp 487 7
imp 488 7
all 489
imp 490 7
* 2 202
= 315 492
imp 493 7
all 494
imp 495 7
imp 496 429
all 497
all 498
all 499
all 500
all 501
* 2 5
s 503
* 504 43
s 505
= 315 506
imp 507 7
all 508
imp 509 7
* 3 506
+ 511 34
= 45 512
imp 513 7
all 514
imp 515 7
imp 516 7
imp 510 517
imp 518 7
* 504 11
s 520
= 154 521
imp 522 7
all 523
imp 524 7
* 3 521
+ 526 0
= 64 527
imp 528 7
all 529
imp 530 7
imp 531 7
imp 525 532
imp 533 7
imp 534 7
imp 519 535
imp 536 7
imp 537 7
imp 502 538
imp 539 7
imp 540 7
imp 314 541
imp 542 7
imp 543 7
imp 302 544
imp 545 7
imp 546 7
all 547
imp 548 7
imp 549 7
all 550
imp 551 7
imp 552 7
all 553
imp 554 7
imp 555 7
all 556
imp 557 7
imp 558 7
imp 491 559
imp 560 7
imp 287 561
imp 285 562
imp 149 563
imp 57 564
imp 42 565
imp 38 566
imp 32 567
imp 26 568
all 569
all 570
all 571
all 572
all 573
all 574
v n14
= 315 576
imp 577 7
all 578
imp 579 7
imp 580 429
all 581
all 582
all 583
all 584
all 585
s 155
+ 587 3
s 198
* 589 43
s 590
= 588 591
imp 592 7
all 593
imp 594 7
* 3 591
+ 596 155
= 45 597
imp 598 7
all 599
imp 600 7
imp 601 7
imp 595 602
imp 603 7
s 13
+ 605 3
* 589 11
s 607
= 606 608
imp 609 7
all 610
imp 611 7
* 3 608
+ 613 13
= 64 614
imp 615 7
all 616
imp 617 7
imp 618 7
imp 612 619
imp 620 7
imp 621 7
imp 604 622
imp 623 7
imp 624 7
imp 586 625
imp 626 7
imp 627 7
imp 314 628
imp 629 7
imp 630 7
imp 302 631
imp 632 7
imp 633 7
all 634
imp 635 7
imp 636 7
all 637
imp 638 7
imp 639 7
all 640
imp 641 7
imp 642 7
all 643
imp 644 7
+ 252 3
= 646 591
imp 647 7
all 648
imp 649 7
+ 596 5
= 45 651
imp 652 7
all 653
imp 654 7
imp 655 7
imp 650 656
imp 657 7
= 315 608
imp 659 7
all 660
imp 661 7
+ 613 34
= 64 663
imp 664 7
all 665
imp 666 7
imp 667 7
imp 662 668
imp 669 7
imp 670 7
imp 658 671
imp 672 7
imp 673 7
imp 586 674
imp 675 7
imp 676 7
imp 314 677
imp 678 7
imp 679 7
imp 302 680
imp 681 7
imp 682 7
all 683
imp 684 7
imp 685 7
all 686
imp 687 7
imp 688 7
all 689
imp 690 7
imp 691 7
all 692
imp 693 7
= 43 11
= 64 3
imp 696 7
imp 695 697
imp 698 7
imp 694 699
imp 645 700
all 701
all 702
all 703
all 704
all 705
all 706
v n12
= 708 0
= 198 1
imp 709 710
v n13
= 154 712
imp 713 7
all 714
imp 715 7
s 195
+ 717 3
= 718 712
imp 719 7
all 720
imp 721 7
* 712 3
+ 723 195
= 724 1
imp 725 7
all 726
imp 727 7
imp 728 7
imp 722 729
imp 730 7
imp 716 731
imp 732 7
imp 711 733
imp 734 7
= 155 2
imp 709 736
+ 589 3
= 738 712
imp 739 7
all 740
imp 741 7
+ 723 198
= 743 2
imp 744 7
all 745
imp 746 7
imp 747 7
imp 742 748
imp 749 7
imp 716 750
imp 751 7
imp 737 752
imp 753 7
= 13 27
imp 709 755
= 588 712
imp 757 7
all 758
imp 759 7
+ 723 155
= 761 27
imp 762 7
all 763
imp 764 7
imp 765 7
imp 760 766
imp 767 7
imp 716 768
imp 769 7
imp 756 770
imp 771 7
* 202 155
= 5 773
imp 709 774
= 606 712
imp 776 7
all 777
imp 778 7
+ 723 13
* 708 198
= 780 781
imp 782 7
all 783
imp 784 7
imp 785 7
imp 779 786
imp 787 7
imp 716 788
imp 789 7
imp 775 790
imp 791 7
* 13 195
= 34 793
imp 709 794
= 646 712
imp 796 7
all 797
imp 798 7
+ 723 5
* 155 202
= 800 801
imp 802 7
all 803
imp 804 7
imp 805 7
imp 799 806
imp 807 7
imp 716 808
imp 809 7
imp 795 810
imp 811 7
* 34 198
= 45 813
imp 709 814
= 315 712
imp 816 7
all 817
imp 818 7
+ 723 34
* 5 195
= 820 821
imp 822 7
all 823
imp 824 7
imp 825 7
imp 819 826
imp 827 7
imp 716 828
imp 829 7
imp 815 830
imp 831 7
+ 5 45
= 11 833
imp 709 834
= 75 712
imp 836 7
all 837
imp 838 7
+ 723 64
+ 13 34
= 840 841
imp 842 7
all 843
imp 844 7
imp 845 7
imp 839 846
imp 847 7
imp 716 848
imp 849 7
imp 835 850
imp 851 7
* 202 198
= 43 853
imp 709 854
= 121 712
imp 856 7
all 857
imp 858 7
+ 723 45
* 708 195
= 860 861
imp 862 7
all 863
imp 864 7
imp 865 7
imp 859 866
imp 867 7
imp 716 868
imp 869 7
imp 855 870
imp 871 7
* 195 155
= 64 873
imp 709 874
= 161 712
imp 876 7
all 877
imp 878 7
+ 723 43
= 880 853
imp 881 7
all 882
imp 883 7
imp 884 7
imp 879 885
imp 886 7
imp 716 887
imp 888 7
imp 875 889
imp 890 7
+ 43 64
= 3 892
imp 709 893
= 81 712
imp 895 7
all 896
imp 897 7
+ 723 11
+ 45 43
= 899 900
imp 901 7
all 902
imp 903 7
imp 904 7
imp 898 905
imp 906 7
imp 716 907
imp 908 7
imp 894 909
imp 910 7
* 2 712
* 27 708
+ 912 913
* 576 11
+ 914 915
* 576 3
+ 43 917
= 916 918
imp 919 7
all 920
imp 921 7
imp 922 7
all 923
imp 924 7
* 2 708
+ 712 926
+ 927 915
+ 64 917
= 928 929
imp 930 7
all 931
imp 932 7
imp 933 7
all 934
imp 935 7
imp 936 7
imp 925 937
imp 938 7
imp 911 939
imp 891 940
imp 872 941
imp 852 942
imp 832 943
imp 812 944
imp 792 945
imp 772 946
imp 754 947
imp 735 948
all 949
all 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
all 958
all 959
all 960
all 961
= 154 64
imp 963 7
all 964
imp 965 7
= 11 0
= 3 11
imp 967 968
= 81 64
imp 970 7
all 971
imp 972 7
* 64 3
+ 974 11
= 975 64
imp 976 7
all 977
imp 978 7
imp 979 7
imp 973 980
imp 981 7
imp 966 982
imp 983 7
imp 969 984
imp 985 7
= 3 0
imp 986 987
imp 966 988
all 989
all 990
imp 991 7
imp 962 992
imp 993 7
imp 994 7
imp 707 995
imp 996 7
imp 997 7
imp 575 998
imp 999 7"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl Replay.paProof.2.2 LLOmegaHalfFullLinked.paProof.2.2) LLOmegaNativeGraphLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.LucasOmegaFormal
#print axioms Peanlib.LucasOmegaFormal.fullTargetExact
#print axioms Peanlib.LucasOmegaFormal.fullDerivation
#print axioms Peanlib.LucasOmegaFormal.fullPA
#print axioms Peanlib.LucasOmegaFormal.exportedNegative
