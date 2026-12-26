import Replay
import FaulPolynomialTelescopeLinked
import FaulPolynomialZeroFormal
namespace Peanlib.FaulPolynomialTelescopeFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulPolynomialTelescopeLinked.target)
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
v n7
s 22
+ 23 2
v n10
s 25
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
v n11
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
v n3
s 53
v n4
* 54 55
s 56
= 52 57
imp 58 8
all 59
imp 60 8
v n5
* 2 57
+ 63 12
= 62 64
imp 65 8
all 66
imp 67 8
imp 68 8
imp 61 69
imp 70 8
+ 22 2
v n17
s 73
= 72 74
imp 75 8
all 76
imp 77 8
v n6
+ 79 53
v n16
s 81
= 80 82
imp 78 83
+ 74 2
= 85 22
imp 86 8
all 87
imp 88 8
= 53 0
imp 89 90
imp 91 8
imp 84 92
imp 93 8
+ 54 2
v n20
* 23 96
s 97
= 95 98
imp 99 8
all 100
imp 101 8
v n21
* 2 98
+ 104 53
= 103 105
imp 106 8
all 107
imp 108 8
imp 109 8
imp 102 110
imp 111 8
s 74
+ 113 2
= 114 22
imp 115 8
all 116
imp 117 8
= 4 0
imp 118 119
+ 25 53
s 96
= 121 122
s 1
+ 124 2
= 125 6
imp 126 8
all 127
imp 128 8
+ 13 1
= 12 130
imp 131 8
all 132
imp 133 8
imp 134 8
imp 129 135
imp 136 8
v n25
s 138
= 52 139
imp 140 8
all 141
imp 142 8
* 51 53
s 144
= 44 145
imp 146 8
all 147
imp 148 8
* 2 145
+ 150 4
= 55 151
imp 152 8
all 153
imp 154 8
imp 155 8
imp 149 156
imp 157 8
* 51 4
s 159
+ 160 2
s 51
* 162 53
s 163
= 161 164
imp 165 8
all 166
imp 167 8
* 2 164
+ 169 159
= 55 170
imp 171 8
all 172
imp 173 8
imp 174 8
imp 168 175
imp 176 8
imp 158 177
imp 143 178
all 179
all 180
s 62
+ 182 2
v n23
s 184
s 185
* 186 4
s 187
= 183 188
imp 189 8
all 190
imp 191 8
* 2 188
+ 193 62
= 12 194
imp 195 8
all 196
imp 197 8
imp 198 8
imp 192 199
imp 200 8
imp 201 8
imp 181 202
imp 203 8
imp 204 8
imp 137 205
imp 206 8
imp 207 8
all 208
imp 209 8
imp 210 8
all 211
imp 212 8
v n15
= 52 214
imp 215 8
all 216
imp 217 8
imp 218 178
all 219
all 220
s 55
+ 222 2
v n13
s 224
* 225 4
s 226
= 223 227
imp 228 8
all 229
imp 230 8
* 2 227
+ 232 55
= 12 233
imp 234 8
all 235
imp 236 8
imp 237 8
imp 231 238
imp 239 8
imp 240 8
imp 221 241
imp 242 8
imp 243 8
imp 137 244
imp 245 8
imp 246 8
all 247
imp 248 8
imp 249 8
all 250
imp 251 8
v n8
= 52 253
imp 254 8
all 255
imp 256 8
imp 257 178
all 258
all 259
s 79
* 261 4
s 262
= 95 263
imp 264 8
all 265
imp 266 8
* 2 263
+ 268 53
= 12 269
imp 270 8
all 271
imp 272 8
imp 273 8
imp 267 274
imp 275 8
imp 276 8
imp 260 277
imp 278 8
imp 279 8
imp 137 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 285 8
all 286
imp 287 8
* 4 2
* 289 62
= 290 12
imp 291 8
imp 288 292
imp 293 8
imp 294 8
imp 252 295
imp 296 8
imp 297 8
imp 213 298
imp 299 8
imp 300 8
imp 123 301
imp 302 8
imp 303 8
all 304
imp 305 8
imp 306 8
all 307
imp 308 8
imp 309 8
all 310
imp 311 8
imp 312 8
all 313
imp 314 8
imp 78 315
imp 316 8
imp 120 317
imp 318 8
v n19
* 4 320
s 321
+ 322 2
= 323 164
imp 324 8
all 325
imp 326 8
+ 169 321
= 55 328
imp 329 8
all 330
imp 331 8
imp 332 8
imp 327 333
imp 334 8
imp 158 335
imp 257 336
all 337
all 338
imp 339 277
imp 340 8
imp 341 8
imp 137 342
imp 343 8
imp 344 8
all 345
imp 346 8
imp 347 8
all 348
imp 349 8
* 12 4
* 351 2
= 55 352
imp 353 8
imp 350 354
imp 355 8
imp 356 8
imp 319 357
imp 358 8
imp 359 8
imp 112 360
imp 361 8
imp 362 8
imp 94 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
imp 371 8
all 372
imp 373 8
imp 374 8
all 375
imp 376 8
+ 12 4
s 378
+ 379 2
s 54
* 381 55
s 382
= 380 383
imp 384 8
all 385
imp 386 8
* 2 383
+ 388 378
= 62 389
imp 390 8
all 391
imp 392 8
imp 393 8
imp 387 394
imp 395 8
imp 396 8
imp 377 397
imp 398 8
imp 399 8
imp 71 400
imp 401 8
imp 402 8
all 403
imp 404 8
imp 405 8
all 406
imp 407 8
imp 50 408
all 409
imp 410 8
imp 42 411
imp 412 8
imp 413 8
imp 21 414
imp 415 8
imp 416 8
all 417
imp 418 8
imp 419 8
all 420
imp 421 8
+ 261 2
= 423 29
imp 424 8
all 425
imp 426 8
+ 34 79
= 12 428
imp 429 8
all 430
imp 431 8
imp 432 8
imp 427 433
imp 434 8
v n18
* 23 436
s 437
= 95 438
imp 439 8
all 440
imp 441 8
* 2 438
+ 443 53
= 320 444
imp 445 8
all 446
imp 447 8
imp 448 8
imp 442 449
imp 450 8
imp 451 360
imp 452 8
imp 453 8
imp 94 454
imp 455 8
imp 456 8
all 457
imp 458 8
imp 459 8
all 460
imp 461 8
imp 462 8
all 463
imp 464 8
imp 465 8
all 466
imp 467 8
imp 468 397
imp 469 8
imp 470 8
imp 71 471
imp 472 8
imp 473 8
all 474
imp 475 8
imp 476 8
all 477
imp 478 8
imp 50 479
all 480
imp 481 8
imp 435 482
imp 483 8
imp 484 8
imp 21 485
imp 486 8
imp 487 8
all 488
imp 489 8
imp 490 8
all 491
imp 492 8
= 183 29
imp 494 8
all 495
imp 496 8
+ 34 62
= 12 498
imp 499 8
all 500
imp 501 8
imp 502 8
imp 497 503
imp 504 8
s 320
* 4 506
s 507
+ 508 2
= 509 164
imp 510 8
all 511
imp 512 8
+ 169 507
= 55 514
imp 515 8
all 516
imp 517 8
imp 518 8
imp 513 519
imp 520 8
imp 158 521
imp 257 522
all 523
all 524
imp 525 277
imp 526 8
imp 527 8
imp 137 528
imp 529 8
imp 530 8
all 531
imp 532 8
imp 533 8
all 534
imp 535 8
imp 536 354
imp 537 8
imp 538 8
imp 319 539
imp 540 8
imp 541 8
imp 112 542
imp 543 8
imp 544 8
imp 94 545
imp 546 8
imp 547 8
all 548
imp 549 8
imp 550 8
all 551
imp 552 8
imp 553 8
all 554
imp 555 8
imp 556 8
all 557
imp 558 8
imp 559 397
imp 560 8
imp 561 8
imp 71 562
imp 563 8
imp 564 8
all 565
imp 566 8
imp 567 8
all 568
imp 569 8
imp 50 570
all 571
imp 572 8
imp 505 573
imp 574 8
imp 575 8
imp 21 576
imp 577 8
imp 578 8
all 579
imp 580 8
imp 581 8
all 582
imp 583 8
= 223 29
imp 585 8
all 586
imp 587 8
+ 34 55
= 12 589
imp 590 8
all 591
imp 592 8
imp 593 8
imp 588 594
imp 595 8
imp 451 542
imp 597 8
imp 598 8
imp 94 599
imp 600 8
imp 601 8
all 602
imp 603 8
imp 604 8
all 605
imp 606 8
imp 607 8
all 608
imp 609 8
imp 610 8
all 611
imp 612 8
imp 613 397
imp 614 8
imp 615 8
imp 71 616
imp 617 8
imp 618 8
all 619
imp 620 8
imp 621 8
all 622
imp 623 8
imp 50 624
all 625
imp 626 8
imp 596 627
imp 628 8
imp 629 8
imp 21 630
imp 631 8
imp 632 8
all 633
imp 634 8
imp 635 8
all 636
imp 637 8
v n12
= 52 639
imp 640 8
all 641
imp 642 8
* 4 25
s 644
+ 645 2
= 646 164
imp 647 8
all 648
imp 649 8
+ 169 644
= 55 651
imp 652 8
all 653
imp 654 8
imp 655 8
imp 650 656
imp 657 8
imp 158 658
imp 643 659
all 660
all 661
* 26 4
s 663
= 95 664
imp 665 8
all 666
imp 667 8
* 2 664
+ 669 53
= 12 670
imp 671 8
all 672
imp 673 8
imp 674 8
imp 668 675
imp 676 8
imp 677 8
imp 662 678
imp 679 8
imp 680 8
imp 137 681
imp 682 8
imp 683 8
all 684
imp 685 8
imp 686 8
all 687
imp 688 8
+ 12 53
+ 4 55
* 23 79
* 692 2
+ 691 693
= 690 694
imp 689 695
imp 638 696
imp 584 697
imp 493 698
imp 422 699
all 700
all 701
all 702
all 703
all 704
all 705
s 253
s 707
* 708 4
s 709
= 183 710
imp 711 8
all 712
imp 713 8
* 2 710
+ 715 62
= 12 716
imp 717 8
all 718
imp 719 8
imp 720 8
imp 714 721
imp 722 8
v n9
s 724
= 44 725
imp 726 8
all 727
imp 728 8
s 214
= 72 730
imp 731 8
all 732
imp 733 8
v n14
s 735
= 80 736
imp 734 737
+ 730 2
= 739 22
imp 740 8
all 741
imp 742 8
imp 743 90
imp 744 8
imp 738 745
imp 746 8
s 730
+ 748 2
= 749 22
imp 750 8
all 751
imp 752 8
imp 753 119
s 436
= 121 755
= 52 185
imp 757 8
all 758
imp 759 8
imp 760 178
all 761
all 762
s 103
s 764
* 765 4
s 766
= 183 767
imp 768 8
all 769
imp 770 8
* 2 767
+ 772 62
= 12 773
imp 774 8
all 775
imp 776 8
imp 777 8
imp 771 778
imp 779 8
imp 780 8
imp 763 781
imp 782 8
imp 783 8
imp 137 784
imp 785 8
imp 786 8
all 787
imp 788 8
imp 789 8
all 790
imp 791 8
imp 792 298
imp 793 8
imp 794 8
imp 756 795
imp 796 8
imp 797 8
all 798
imp 799 8
imp 800 8
all 801
imp 802 8
imp 803 8
all 804
imp 805 8
imp 806 8
all 807
imp 808 8
imp 734 809
imp 810 8
imp 754 811
imp 812 8
* 4 73
s 814
+ 815 2
= 816 164
imp 817 8
all 818
imp 819 8
+ 169 814
= 55 821
imp 822 8
all 823
imp 824 8
imp 825 8
imp 820 826
imp 827 8
imp 158 828
imp 257 829
all 830
all 831
imp 832 277
imp 833 8
imp 834 8
imp 137 835
imp 836 8
imp 837 8
all 838
imp 839 8
imp 840 8
all 841
imp 842 8
imp 843 354
imp 844 8
imp 845 8
imp 813 846
imp 847 8
imp 848 8
imp 451 849
imp 850 8
imp 851 8
imp 747 852
imp 853 8
imp 854 8
all 855
imp 856 8
imp 857 8
all 858
imp 859 8
imp 860 8
all 861
imp 862 8
imp 863 8
all 864
imp 865 8
imp 866 397
imp 867 8
imp 868 8
imp 71 869
imp 870 8
imp 871 8
all 872
imp 873 8
imp 874 8
all 875
imp 876 8
imp 729 877
all 878
imp 879 8
imp 723 880
imp 881 8
imp 882 8
imp 21 883
imp 884 8
imp 885 8
all 886
imp 887 8
imp 888 8
all 889
imp 890 8
= 223 710
imp 892 8
all 893
imp 894 8
+ 715 55
= 12 896
imp 897 8
all 898
imp 899 8
imp 900 8
imp 895 901
imp 902 8
* 23 81
s 904
= 95 905
imp 906 8
all 907
imp 908 8
* 2 905
+ 910 53
= 73 911
imp 912 8
all 913
imp 914 8
imp 915 8
imp 909 916
imp 917 8
imp 918 849
imp 919 8
imp 920 8
imp 747 921
imp 922 8
imp 923 8
all 924
imp 925 8
imp 926 8
all 927
imp 928 8
imp 929 8
all 930
imp 931 8
imp 932 8
all 933
imp 934 8
imp 935 397
imp 936 8
imp 937 8
imp 71 938
imp 939 8
imp 940 8
all 941
imp 942 8
imp 943 8
all 944
imp 945 8
imp 729 946
all 947
imp 948 8
imp 903 949
imp 950 8
imp 951 8
imp 21 952
imp 953 8
imp 954 8
all 955
imp 956 8
imp 957 8
all 958
imp 959 8
= 44 22
imp 961 8
all 962
imp 963 8
* 4 22
s 965
+ 966 2
= 967 164
imp 968 8
all 969
imp 970 8
+ 169 965
= 55 972
imp 973 8
all 974
imp 975 8
imp 976 8
imp 971 977
imp 978 8
imp 158 979
imp 218 980
all 981
all 982
= 95 227
imp 984 8
all 985
imp 986 8
+ 232 53
= 12 988
imp 989 8
all 990
imp 991 8
imp 992 8
imp 987 993
imp 994 8
imp 995 8
imp 983 996
imp 997 8
imp 998 8
imp 137 999
imp 1000 8
imp 1001 8
all 1002
imp 1003 8
imp 1004 8
all 1005
imp 1006 8
imp 1007 397
imp 1008 8
imp 1009 8
imp 71 1010
imp 1011 8
imp 1012 8
all 1013
imp 1014 8
imp 1015 8
all 1016
imp 1017 8
imp 964 1018
all 1019
imp 1020 8
imp 276 1021
imp 1022 8
imp 1023 8
imp 21 1024
imp 1025 8
imp 1026 8
all 1027
imp 1028 8
imp 1029 8
all 1030
imp 1031 8
* 182 55
* 1033 2
+ 4 1034
= 12 1035
imp 1032 1036
imp 960 1037
imp 891 1038
all 1039
all 1040
all 1041
all 1042
imp 706 1043
all 1044
all 1045
all 1046
all 1047
all 1048
all 1049"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulPolynomialTelescopeLinked.target = (.imp Peanlib.FaulPolynomialZeroFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulPolynomialZeroFormal.fullTarget fullTarget) := terminalExact ▸ FaulPolynomialTelescopeLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulPolynomialZeroFormal.fullTarget)
    Peanlib.FaulPolynomialZeroFormal.fullPA.2.1 h0 Peanlib.FaulPolynomialZeroFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulPolynomialTelescopeFormal
#print axioms Peanlib.FaulPolynomialTelescopeFormal.fullTargetExact
#print axioms Peanlib.FaulPolynomialTelescopeFormal.fullDerivation
#print axioms Peanlib.FaulPolynomialTelescopeFormal.fullPA
#print axioms Peanlib.FaulPolynomialTelescopeFormal.exportedNegative
