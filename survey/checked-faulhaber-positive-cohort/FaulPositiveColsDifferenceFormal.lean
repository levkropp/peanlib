import Replay
import FaulPositiveColsDifferenceLinked
import FaulBinSumTotalLinked
import FaulPositiveColsFoldLinked
import FaulPositiveColDifferenceFormal
import FaulBinSumPowerLinked
namespace Peanlib.FaulPositiveColsDifferenceFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulPositiveColsDifferenceLinked.target))))
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n0
+ 0 1
v n9
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
+ 11 1
v n1
* 11 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n2
* 1 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n4
s 30
+ 31 1
v n5
s 33
* 34 13
s 35
= 32 36
imp 37 6
all 38
imp 39 6
* 1 36
+ 41 30
= 20 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 40 47
imp 48 6
s 13
+ 50 1
v n6
= 51 52
imp 53 6
all 54
imp 55 6
s 20
+ 57 1
s 0
* 59 30
s 60
= 58 61
imp 62 6
all 63
imp 64 6
* 1 61
+ 66 20
= 33 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
v n19
* 34 75
s 76
= 58 77
imp 78 6
all 79
imp 80 6
v n20
* 1 77
+ 83 20
= 82 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 81 89
imp 90 6
v n10
s 92
+ 93 1
= 94 33
imp 95 6
all 96
imp 97 6
= 1 10
imp 98 99
+ 33 1
= 101 92
imp 102 6
all 103
imp 104 6
v n8
+ 106 0
v n13
= 107 108
s 11
+ 110 1
= 111 15
imp 112 6
all 113
imp 114 6
+ 21 11
= 20 116
imp 117 6
all 118
imp 119 6
imp 120 6
imp 115 121
imp 122 6
v n18
= 58 124
imp 125 6
all 126
imp 127 6
* 57 0
s 129
= 51 130
imp 131 6
all 132
imp 133 6
* 1 130
+ 135 13
= 30 136
imp 137 6
all 138
imp 139 6
imp 140 6
imp 134 141
imp 142 6
* 57 13
s 144
+ 145 1
s 57
* 147 0
s 148
= 146 149
imp 150 6
all 151
imp 152 6
* 1 149
+ 154 144
= 30 155
imp 156 6
all 157
imp 158 6
imp 159 6
imp 153 160
imp 161 6
imp 143 162
imp 128 163
all 164
all 165
+ 34 1
v n16
s 168
* 169 13
s 170
= 167 171
imp 172 6
all 173
imp 174 6
* 1 171
+ 176 33
= 20 177
imp 178 6
all 179
imp 180 6
imp 181 6
imp 175 182
imp 183 6
imp 184 6
imp 166 185
imp 186 6
imp 187 6
imp 123 188
imp 189 6
imp 190 6
all 191
imp 192 6
imp 193 6
all 194
imp 195 6
= 58 108
imp 197 6
all 198
imp 199 6
imp 200 163
all 201
all 202
v n11
s 204
* 205 13
s 206
= 32 207
imp 208 6
all 209
imp 210 6
* 1 207
+ 212 30
= 20 213
imp 214 6
all 215
imp 216 6
imp 217 6
imp 211 218
imp 219 6
imp 220 6
imp 203 221
imp 222 6
imp 223 6
imp 123 224
imp 225 6
imp 226 6
all 227
imp 228 6
imp 229 6
all 230
imp 231 6
= 58 106
imp 233 6
all 234
imp 235 6
imp 236 163
all 237
all 238
+ 59 1
s 52
* 241 13
s 242
= 240 243
imp 244 6
all 245
imp 246 6
* 1 243
+ 248 0
= 20 249
imp 250 6
all 251
imp 252 6
imp 253 6
imp 247 254
imp 255 6
imp 256 6
imp 239 257
imp 258 6
imp 259 6
imp 123 260
imp 261 6
imp 262 6
all 263
imp 264 6
imp 265 6
all 266
imp 267 6
* 13 1
* 269 30
= 270 20
imp 271 6
imp 268 272
imp 273 6
imp 274 6
imp 232 275
imp 276 6
imp 277 6
imp 196 278
imp 279 6
imp 280 6
imp 109 281
imp 282 6
imp 283 6
all 284
imp 285 6
imp 286 6
all 287
imp 288 6
imp 289 6
all 290
imp 291 6
imp 292 6
all 293
imp 294 6
imp 105 295
imp 296 6
imp 100 297
imp 298 6
= 20 269
imp 300 6
imp 299 301
imp 302 6
imp 303 6
imp 91 304
imp 305 6
imp 306 6
all 307
imp 308 6
imp 309 6
all 310
imp 311 6
+ 20 13
s 313
+ 314 1
s 59
* 316 30
s 317
= 315 318
imp 319 6
all 320
imp 321 6
* 1 318
+ 323 313
= 33 324
imp 325 6
all 326
imp 327 6
imp 328 6
imp 322 329
imp 330 6
imp 331 6
imp 312 332
imp 333 6
imp 334 6
imp 74 335
imp 336 6
imp 337 6
all 338
imp 339 6
imp 340 6
all 341
imp 342 6
imp 56 343
all 344
imp 345 6
imp 49 346
imp 347 6
imp 348 6
imp 29 349
imp 350 6
imp 351 6
all 352
imp 353 6
imp 354 6
all 355
imp 356 6
= 240 36
imp 358 6
all 359
imp 360 6
+ 41 0
= 20 362
imp 363 6
all 364
imp 365 6
imp 366 6
imp 361 367
imp 368 6
v n17
* 34 370
s 371
= 58 372
imp 373 6
all 374
imp 375 6
* 1 372
+ 377 20
= 124 378
imp 379 6
all 380
imp 381 6
imp 382 6
imp 376 383
imp 384 6
imp 385 304
imp 386 6
imp 387 6
all 388
imp 389 6
imp 390 6
all 391
imp 392 6
imp 393 332
imp 394 6
imp 395 6
imp 74 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 56 404
all 405
imp 406 6
imp 369 407
imp 408 6
imp 409 6
imp 29 410
imp 411 6
imp 412 6
all 413
imp 414 6
imp 415 6
all 416
imp 417 6
* 20 52
+ 1 419
= 13 420
imp 418 421
imp 357 422
imp 9 423
all 424
all 425
all 426
= 58 92
imp 428 6
all 429
imp 430 6
* 13 4
s 432
+ 433 1
= 434 149
imp 435 6
all 436
imp 437 6
+ 154 432
= 30 439
imp 440 6
all 441
imp 442 6
imp 443 6
imp 438 444
imp 445 6
imp 143 446
imp 431 447
all 448
all 449
s 106
* 451 13
s 452
= 167 453
imp 454 6
all 455
imp 456 6
* 1 453
+ 458 33
= 20 459
imp 460 6
all 461
imp 462 6
imp 463 6
imp 457 464
imp 465 6
imp 466 6
imp 450 467
imp 468 6
imp 469 6
imp 123 470
imp 471 6
imp 472 6
all 473
imp 474 6
imp 475 6
all 476
imp 477 6
s 451
* 479 13
s 480
= 32 481
imp 482 6
all 483
imp 484 6
* 1 481
+ 486 30
= 20 487
imp 488 6
all 489
imp 490 6
imp 491 6
imp 485 492
imp 493 6
= 51 4
imp 495 6
all 496
imp 497 6
s 108
s 499
* 500 13
s 501
= 240 502
imp 503 6
all 504
imp 505 6
* 1 502
+ 507 0
= 20 508
imp 509 6
all 510
imp 511 6
imp 512 6
imp 506 513
imp 514 6
v n14
s 516
= 51 517
imp 518 6
all 519
imp 520 6
+ 0 106
s 522
+ 523 1
= 524 169
imp 525 6
all 526
imp 527 6
+ 106 1
v n21
s 530
= 529 531
imp 532 6
all 533
imp 534 6
v n7
+ 536 30
s 82
= 537 538
imp 535 539
+ 531 1
= 541 106
imp 542 6
all 543
imp 544 6
= 30 10
imp 545 546
imp 547 6
imp 540 548
imp 549 6
s 531
+ 551 1
= 552 106
imp 553 6
all 554
imp 555 6
= 0 10
imp 556 557
+ 204 0
v n24
s 560
= 559 561
v n29
s 563
= 58 564
imp 565 6
all 566
imp 567 6
imp 568 163
all 569
all 570
v n27
s 572
s 573
* 574 13
s 575
= 167 576
imp 577 6
all 578
imp 579 6
* 1 576
+ 581 33
= 20 582
imp 583 6
all 584
imp 585 6
imp 586 6
imp 580 587
imp 588 6
imp 589 6
imp 571 590
imp 591 6
imp 592 6
imp 123 593
imp 594 6
imp 595 6
all 596
imp 597 6
imp 598 6
all 599
imp 600 6
= 58 168
imp 602 6
all 603
imp 604 6
imp 605 163
all 606
all 607
* 517 13
s 609
= 32 610
imp 611 6
all 612
imp 613 6
* 1 610
+ 615 30
= 20 616
imp 617 6
all 618
imp 619 6
imp 620 6
imp 614 621
imp 622 6
imp 623 6
imp 608 624
imp 625 6
imp 626 6
imp 123 627
imp 628 6
imp 629 6
all 630
imp 631 6
imp 632 6
all 633
imp 634 6
* 269 536
= 636 20
imp 637 6
imp 268 638
imp 639 6
imp 640 6
imp 635 641
imp 642 6
imp 643 6
imp 601 644
imp 645 6
imp 646 6
imp 562 647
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
imp 658 6
all 659
imp 660 6
imp 535 661
imp 662 6
imp 558 663
imp 664 6
= 167 108
imp 666 6
all 667
imp 668 6
= 20 10
imp 669 670
+ 108 1
= 672 33
imp 673 6
all 674
imp 675 6
+ 168 0
= 677 106
= 167 207
imp 679 6
all 680
imp 681 6
+ 212 33
= 20 683
imp 684 6
all 685
imp 686 6
imp 687 6
imp 682 688
imp 689 6
imp 690 6
imp 203 691
imp 692 6
imp 693 6
imp 123 694
imp 695 6
imp 696 6
all 697
imp 698 6
imp 699 6
all 700
imp 701 6
= 58 530
imp 703 6
all 704
imp 705 6
imp 706 163
all 707
all 708
s 75
* 710 13
s 711
= 32 712
imp 713 6
all 714
imp 715 6
* 1 712
+ 717 30
= 20 718
imp 719 6
all 720
imp 721 6
imp 722 6
imp 716 723
imp 724 6
imp 725 6
imp 709 726
imp 727 6
imp 728 6
imp 123 729
imp 730 6
imp 731 6
all 732
imp 733 6
imp 734 6
all 735
imp 736 6
* 269 52
= 738 20
imp 739 6
imp 268 740
imp 741 6
imp 742 6
imp 737 743
imp 744 6
imp 745 6
imp 702 746
imp 747 6
imp 748 6
imp 678 749
imp 750 6
imp 751 6
all 752
imp 753 6
imp 754 6
all 755
imp 756 6
imp 757 6
all 758
imp 759 6
imp 760 6
all 761
imp 762 6
imp 676 763
imp 764 6
imp 671 765
imp 766 6
= 58 370
imp 768 6
all 769
imp 770 6
* 13 560
s 772
+ 773 1
= 774 149
imp 775 6
all 776
imp 777 6
+ 154 772
= 30 779
imp 780 6
all 781
imp 782 6
imp 783 6
imp 778 784
imp 785 6
imp 143 786
imp 771 787
all 788
all 789
v n15
s 791
* 792 13
s 793
= 32 794
imp 795 6
all 796
imp 797 6
* 1 794
+ 799 30
= 20 800
imp 801 6
all 802
imp 803 6
imp 804 6
imp 798 805
imp 806 6
imp 807 6
imp 790 808
imp 809 6
imp 810 6
imp 123 811
imp 812 6
imp 813 6
all 814
imp 815 6
imp 816 6
all 817
imp 818 6
* 451 560
s 820
= 51 821
imp 822 6
all 823
imp 824 6
v n25
* 1 821
+ 827 13
= 826 828
imp 829 6
all 830
imp 831 6
imp 832 6
imp 825 833
imp 834 6
* 0 20
* 836 13
* 837 1
= 33 838
imp 839 6
imp 835 840
imp 841 6
imp 842 6
imp 819 843
imp 844 6
imp 845 6
imp 767 846
imp 847 6
imp 848 6
imp 665 849
imp 850 6
imp 851 6
imp 550 852
imp 853 6
imp 854 6
all 855
imp 856 6
imp 857 6
all 858
imp 859 6
imp 860 6
all 861
imp 862 6
imp 863 6
all 864
imp 865 6
imp 866 6
all 867
imp 868 6
imp 528 869
imp 528 6
imp 871 99
imp 872 6
imp 870 873
imp 874 6
imp 875 332
imp 876 6
imp 877 6
imp 74 878
imp 879 6
imp 880 6
all 881
imp 882 6
imp 883 6
all 884
imp 885 6
imp 521 886
all 887
imp 888 6
imp 515 889
imp 890 6
imp 891 6
imp 29 892
imp 893 6
imp 894 6
all 895
imp 896 6
imp 897 6
all 898
imp 899 6
imp 900 332
imp 901 6
imp 902 6
imp 74 903
imp 904 6
imp 905 6
all 906
imp 907 6
imp 908 6
all 909
imp 910 6
imp 498 911
all 912
imp 913 6
imp 494 914
imp 915 6
imp 916 6
imp 29 917
imp 918 6
imp 919 6
all 920
imp 921 6
imp 922 6
all 923
imp 924 6
= 240 481
imp 926 6
all 927
imp 928 6
+ 486 0
= 20 930
imp 931 6
all 932
imp 933 6
imp 934 6
imp 929 935
imp 936 6
v n22
* 451 938
s 939
= 51 940
imp 941 6
all 942
imp 943 6
v n23
* 1 940
+ 946 13
= 945 947
imp 948 6
all 949
imp 950 6
imp 951 6
imp 944 952
imp 953 6
imp 954 840
imp 955 6
imp 956 6
imp 819 957
imp 958 6
imp 959 6
imp 767 960
imp 961 6
imp 962 6
imp 665 963
imp 964 6
imp 965 6
imp 550 966
imp 967 6
imp 968 6
all 969
imp 970 6
imp 971 6
all 972
imp 973 6
imp 974 6
all 975
imp 976 6
imp 977 6
all 978
imp 979 6
imp 980 6
all 981
imp 982 6
imp 528 983
imp 984 873
imp 985 6
imp 986 332
imp 987 6
imp 988 6
imp 74 989
imp 990 6
imp 991 6
all 992
imp 993 6
imp 994 6
all 995
imp 996 6
imp 521 997
all 998
imp 999 6
imp 515 1000
imp 1001 6
imp 1002 6
imp 29 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
all 1009
imp 1010 6
imp 1011 332
imp 1012 6
imp 1013 6
imp 74 1014
imp 1015 6
imp 1016 6
all 1017
imp 1018 6
imp 1019 6
all 1020
imp 1021 6
imp 498 1022
all 1023
imp 1024 6
imp 937 1025
imp 1026 6
imp 1027 6
imp 29 1028
imp 1029 6
imp 1030 6
all 1031
imp 1032 6
imp 1033 6
all 1034
imp 1035 6
* 34 0
* 1037 20
+ 1 1038
= 13 1039
imp 1036 1040
imp 925 1041
imp 478 1042
imp 427 1043
all 1044
all 1045
all 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulPositiveColsDifferenceLinked.target = (.imp FaulBinSumTotalLinked.target (.imp FaulPositiveColsFoldLinked.target (.imp Peanlib.FaulPositiveColDifferenceFormal.fullTarget (.imp FaulBinSumPowerLinked.target fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulBinSumTotalLinked.target (.imp FaulPositiveColsFoldLinked.target (.imp Peanlib.FaulPositiveColDifferenceFormal.fullTarget (.imp FaulBinSumPowerLinked.target fullTarget)))) := terminalExact ▸ FaulPositiveColsDifferenceLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulBinSumTotalLinked.target)
    FaulBinSumTotalLinked.paProof.2.1 h0 FaulBinSumTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulPositiveColsFoldLinked.target)
    FaulPositiveColsFoldLinked.paProof.2.1 h1 FaulPositiveColsFoldLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulPositiveColDifferenceFormal.fullTarget)
    Peanlib.FaulPositiveColDifferenceFormal.fullPA.2.1 h2 Peanlib.FaulPositiveColDifferenceFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := FaulBinSumPowerLinked.target)
    FaulBinSumPowerLinked.paProof.2.1 h3 FaulBinSumPowerLinked.paProof.2.2
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulPositiveColsDifferenceFormal
#print axioms Peanlib.FaulPositiveColsDifferenceFormal.fullTargetExact
#print axioms Peanlib.FaulPositiveColsDifferenceFormal.fullDerivation
#print axioms Peanlib.FaulPositiveColsDifferenceFormal.fullPA
#print axioms Peanlib.FaulPositiveColsDifferenceFormal.exportedNegative
