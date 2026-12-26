import Replay
import FaulPmColsDifferenceLinked
import FaulIndicatorTotalLinked
import FaulPmColsDifferenceFoldLinked
import FaulPmColDifferenceFormal
import FaulIndicatorFullLinked
namespace Peanlib.FaulPmColsDifferenceFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulPmColsDifferenceLinked.target))))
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
= 20 11
+ 1 52
= 13 420
imp 419 421
imp 419 6
= 13 1
imp 423 424
imp 425 6
imp 422 426
imp 427 6
imp 418 428
imp 357 429
imp 9 430
all 431
all 432
all 433
= 58 92
imp 435 6
all 436
imp 437 6
* 13 3
s 439
+ 440 1
= 441 149
imp 442 6
all 443
imp 444 6
+ 154 439
= 30 446
imp 447 6
all 448
imp 449 6
imp 450 6
imp 445 451
imp 452 6
imp 143 453
imp 438 454
all 455
all 456
s 106
* 458 13
s 459
= 167 460
imp 461 6
all 462
imp 463 6
* 1 460
+ 465 33
= 20 466
imp 467 6
all 468
imp 469 6
imp 470 6
imp 464 471
imp 472 6
imp 473 6
imp 457 474
imp 475 6
imp 476 6
imp 123 477
imp 478 6
imp 479 6
all 480
imp 481 6
imp 482 6
all 483
imp 484 6
s 458
* 486 13
s 487
= 32 488
imp 489 6
all 490
imp 491 6
* 1 488
+ 493 30
= 20 494
imp 495 6
all 496
imp 497 6
imp 498 6
imp 492 499
imp 500 6
= 51 4
imp 502 6
all 503
imp 504 6
s 108
s 506
* 507 13
s 508
= 240 509
imp 510 6
all 511
imp 512 6
* 1 509
+ 514 0
= 20 515
imp 516 6
all 517
imp 518 6
imp 519 6
imp 513 520
imp 521 6
v n14
s 523
= 51 524
imp 525 6
all 526
imp 527 6
+ 0 106
s 529
+ 530 1
= 531 169
imp 532 6
all 533
imp 534 6
+ 106 1
v n21
s 537
= 536 538
imp 539 6
all 540
imp 541 6
v n7
+ 543 30
s 82
= 544 545
imp 542 546
+ 538 1
= 548 106
imp 549 6
all 550
imp 551 6
= 30 10
imp 552 553
imp 554 6
imp 547 555
imp 556 6
s 538
+ 558 1
= 559 106
imp 560 6
all 561
imp 562 6
= 0 10
imp 563 564
+ 204 0
v n24
s 567
= 566 568
v n29
s 570
= 58 571
imp 572 6
all 573
imp 574 6
imp 575 163
all 576
all 577
v n27
s 579
s 580
* 581 13
s 582
= 167 583
imp 584 6
all 585
imp 586 6
* 1 583
+ 588 33
= 20 589
imp 590 6
all 591
imp 592 6
imp 593 6
imp 587 594
imp 595 6
imp 596 6
imp 578 597
imp 598 6
imp 599 6
imp 123 600
imp 601 6
imp 602 6
all 603
imp 604 6
imp 605 6
all 606
imp 607 6
= 58 168
imp 609 6
all 610
imp 611 6
imp 612 163
all 613
all 614
* 524 13
s 616
= 32 617
imp 618 6
all 619
imp 620 6
* 1 617
+ 622 30
= 20 623
imp 624 6
all 625
imp 626 6
imp 627 6
imp 621 628
imp 629 6
imp 630 6
imp 615 631
imp 632 6
imp 633 6
imp 123 634
imp 635 6
imp 636 6
all 637
imp 638 6
imp 639 6
all 640
imp 641 6
* 269 543
= 643 20
imp 644 6
imp 268 645
imp 646 6
imp 647 6
imp 642 648
imp 649 6
imp 650 6
imp 608 651
imp 652 6
imp 653 6
imp 569 654
imp 655 6
imp 656 6
all 657
imp 658 6
imp 659 6
all 660
imp 661 6
imp 662 6
all 663
imp 664 6
imp 665 6
all 666
imp 667 6
imp 542 668
imp 669 6
imp 565 670
imp 671 6
= 167 108
imp 673 6
all 674
imp 675 6
= 20 10
imp 676 677
+ 108 1
= 679 33
imp 680 6
all 681
imp 682 6
+ 168 0
= 684 106
= 167 207
imp 686 6
all 687
imp 688 6
+ 212 33
= 20 690
imp 691 6
all 692
imp 693 6
imp 694 6
imp 689 695
imp 696 6
imp 697 6
imp 203 698
imp 699 6
imp 700 6
imp 123 701
imp 702 6
imp 703 6
all 704
imp 705 6
imp 706 6
all 707
imp 708 6
= 58 537
imp 710 6
all 711
imp 712 6
imp 713 163
all 714
all 715
s 75
* 717 13
s 718
= 32 719
imp 720 6
all 721
imp 722 6
* 1 719
+ 724 30
= 20 725
imp 726 6
all 727
imp 728 6
imp 729 6
imp 723 730
imp 731 6
imp 732 6
imp 716 733
imp 734 6
imp 735 6
imp 123 736
imp 737 6
imp 738 6
all 739
imp 740 6
imp 741 6
all 742
imp 743 6
* 269 52
= 745 20
imp 746 6
imp 268 747
imp 748 6
imp 749 6
imp 744 750
imp 751 6
imp 752 6
imp 709 753
imp 754 6
imp 755 6
imp 685 756
imp 757 6
imp 758 6
all 759
imp 760 6
imp 761 6
all 762
imp 763 6
imp 764 6
all 765
imp 766 6
imp 767 6
all 768
imp 769 6
imp 683 770
imp 771 6
imp 678 772
imp 773 6
= 58 370
imp 775 6
all 776
imp 777 6
* 13 567
s 779
+ 780 1
= 781 149
imp 782 6
all 783
imp 784 6
+ 154 779
= 30 786
imp 787 6
all 788
imp 789 6
imp 790 6
imp 785 791
imp 792 6
imp 143 793
imp 778 794
all 795
all 796
v n15
s 798
* 799 13
s 800
= 32 801
imp 802 6
all 803
imp 804 6
* 1 801
+ 806 30
= 20 807
imp 808 6
all 809
imp 810 6
imp 811 6
imp 805 812
imp 813 6
imp 814 6
imp 797 815
imp 816 6
imp 817 6
imp 123 818
imp 819 6
imp 820 6
all 821
imp 822 6
imp 823 6
all 824
imp 825 6
* 458 567
s 827
= 51 828
imp 829 6
all 830
imp 831 6
v n25
* 1 828
+ 834 13
= 833 835
imp 836 6
all 837
imp 838 6
imp 839 6
imp 832 840
imp 841 6
* 0 20
* 843 13
* 844 1
= 33 845
imp 846 6
imp 842 847
imp 848 6
imp 849 6
imp 826 850
imp 851 6
imp 852 6
imp 774 853
imp 854 6
imp 855 6
imp 672 856
imp 857 6
imp 858 6
imp 557 859
imp 860 6
imp 861 6
all 862
imp 863 6
imp 864 6
all 865
imp 866 6
imp 867 6
all 868
imp 869 6
imp 870 6
all 871
imp 872 6
imp 873 6
all 874
imp 875 6
imp 535 876
imp 535 6
imp 878 99
imp 879 6
imp 877 880
imp 881 6
imp 882 332
imp 883 6
imp 884 6
imp 74 885
imp 886 6
imp 887 6
all 888
imp 889 6
imp 890 6
all 891
imp 892 6
imp 528 893
all 894
imp 895 6
imp 522 896
imp 897 6
imp 898 6
imp 29 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 6
all 905
imp 906 6
imp 907 332
imp 908 6
imp 909 6
imp 74 910
imp 911 6
imp 912 6
all 913
imp 914 6
imp 915 6
all 916
imp 917 6
imp 505 918
all 919
imp 920 6
imp 501 921
imp 922 6
imp 923 6
imp 29 924
imp 925 6
imp 926 6
all 927
imp 928 6
imp 929 6
all 930
imp 931 6
= 240 488
imp 933 6
all 934
imp 935 6
+ 493 0
= 20 937
imp 938 6
all 939
imp 940 6
imp 941 6
imp 936 942
imp 943 6
v n22
* 458 945
s 946
= 51 947
imp 948 6
all 949
imp 950 6
v n23
* 1 947
+ 953 13
= 952 954
imp 955 6
all 956
imp 957 6
imp 958 6
imp 951 959
imp 960 6
imp 961 847
imp 962 6
imp 963 6
imp 826 964
imp 965 6
imp 966 6
imp 774 967
imp 968 6
imp 969 6
imp 672 970
imp 971 6
imp 972 6
imp 557 973
imp 974 6
imp 975 6
all 976
imp 977 6
imp 978 6
all 979
imp 980 6
imp 981 6
all 982
imp 983 6
imp 984 6
all 985
imp 986 6
imp 987 6
all 988
imp 989 6
imp 535 990
imp 991 880
imp 992 6
imp 993 332
imp 994 6
imp 995 6
imp 74 996
imp 997 6
imp 998 6
all 999
imp 1000 6
imp 1001 6
all 1002
imp 1003 6
imp 528 1004
all 1005
imp 1006 6
imp 522 1007
imp 1008 6
imp 1009 6
imp 29 1010
imp 1011 6
imp 1012 6
all 1013
imp 1014 6
imp 1015 6
all 1016
imp 1017 6
imp 1018 332
imp 1019 6
imp 1020 6
imp 74 1021
imp 1022 6
imp 1023 6
all 1024
imp 1025 6
imp 1026 6
all 1027
imp 1028 6
imp 505 1029
all 1030
imp 1031 6
imp 944 1032
imp 1033 6
imp 1034 6
imp 29 1035
imp 1036 6
imp 1037 6
all 1038
imp 1039 6
imp 1040 6
all 1041
imp 1042 6
* 34 0
* 1044 20
+ 1 1045
= 13 1046
imp 1043 1047
imp 932 1048
imp 485 1049
imp 434 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
all 1059
all 1060"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulPmColsDifferenceLinked.target = (.imp FaulIndicatorTotalLinked.target (.imp FaulPmColsDifferenceFoldLinked.target (.imp Peanlib.FaulPmColDifferenceFormal.fullTarget (.imp FaulIndicatorFullLinked.target fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulIndicatorTotalLinked.target (.imp FaulPmColsDifferenceFoldLinked.target (.imp Peanlib.FaulPmColDifferenceFormal.fullTarget (.imp FaulIndicatorFullLinked.target fullTarget)))) := terminalExact ▸ FaulPmColsDifferenceLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulIndicatorTotalLinked.target)
    FaulIndicatorTotalLinked.paProof.2.1 h0 FaulIndicatorTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulPmColsDifferenceFoldLinked.target)
    FaulPmColsDifferenceFoldLinked.paProof.2.1 h1 FaulPmColsDifferenceFoldLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulPmColDifferenceFormal.fullTarget)
    Peanlib.FaulPmColDifferenceFormal.fullPA.2.1 h2 Peanlib.FaulPmColDifferenceFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := FaulIndicatorFullLinked.target)
    FaulIndicatorFullLinked.paProof.2.1 h3 FaulIndicatorFullLinked.paProof.2.2
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulPmColsDifferenceFormal
#print axioms Peanlib.FaulPmColsDifferenceFormal.fullTargetExact
#print axioms Peanlib.FaulPmColsDifferenceFormal.fullDerivation
#print axioms Peanlib.FaulPmColsDifferenceFormal.fullPA
#print axioms Peanlib.FaulPmColsDifferenceFormal.exportedNegative
