import Replay
import EisensteinSetupLinked
import EisensteinSignBaseFormal
import EisensteinResidueLinked
import EisensteinLambdaFourLinked
import EisensteinLambdaGraphFormal
import EisensteinRotationSolutionFormal
import EisensteinFactorizationLinked
namespace Peanlib.EisensteinSetupFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (EisensteinSetupLinked.target))))))
def expectedFullTarget : Form :=
  peanis_table% "v n19
z
+ 0 1
v n18
+ 3 1
= 2 4
v n17
+ 6 1
v n16
+ 8 1
= 7 9
bot
imp 10 11
imp 5 12
imp 13 11
imp 14 11
v n3
* 1 16
s 1
v n2
* 18 19
+ 17 20
v n1
* 1 22
v n0
* 18 24
+ 23 25
+ 21 26
v n30
+ 27 28
* 18 16
* 1 19
+ 30 31
* 18 22
* 1 24
+ 33 34
+ 32 35
v n31
+ 36 37
= 29 38
+ 26 32
+ 40 26
v n28
+ 41 42
+ 35 21
+ 44 35
v n29
+ 45 46
= 43 47
imp 48 11
imp 39 49
imp 50 11
imp 51 11
all 52
imp 53 11
imp 54 11
all 55
imp 56 11
imp 57 11
all 58
imp 59 11
imp 60 11
all 61
imp 62 11
imp 63 11
v n26
+ 27 65
v n27
+ 36 67
= 66 68
v n24
+ 41 70
v n25
+ 45 72
= 71 73
imp 74 11
imp 69 75
imp 76 11
imp 77 11
all 78
imp 79 11
imp 80 11
all 81
imp 82 11
imp 83 11
all 84
imp 85 11
imp 86 11
all 87
imp 88 11
imp 89 11
v n22
+ 27 91
v n23
+ 36 93
= 92 94
v n20
+ 41 96
v n21
+ 45 98
= 97 99
imp 100 11
imp 95 101
imp 102 11
imp 103 11
all 104
imp 105 11
imp 106 11
all 107
imp 108 11
imp 109 11
all 110
imp 111 11
imp 112 11
all 113
imp 114 11
v n7
v n35
* 116 117
v n6
v n34
* 119 120
+ 118 121
v n4
v n33
* 123 124
v n5
v n32
* 126 127
+ 125 128
+ 122 129
* 16 37
* 19 28
+ 131 132
* 24 46
* 22 42
+ 134 135
+ 133 136
+ 130 137
+ 138 1
* 119 117
* 116 120
+ 140 141
* 126 124
* 123 127
+ 143 144
+ 142 145
* 19 37
* 16 28
+ 147 148
* 22 46
* 24 42
+ 150 151
+ 149 152
+ 146 153
+ 154 18
= 139 155
* 116 124
* 119 127
+ 157 158
* 126 117
* 123 120
+ 160 161
+ 159 162
+ 163 129
* 16 46
* 19 42
+ 165 166
* 22 37
* 24 28
+ 168 169
+ 167 170
+ 171 136
+ 164 172
+ 173 1
* 119 124
* 116 127
+ 175 176
* 123 117
* 126 120
+ 178 179
+ 177 180
+ 181 145
* 19 46
* 16 42
+ 183 184
* 24 37
* 22 28
+ 186 187
+ 185 188
+ 189 152
+ 182 190
+ 191 1
= 174 192
imp 193 11
imp 156 194
imp 195 11
imp 196 11
all 197
imp 198 11
imp 199 11
all 200
imp 201 11
imp 202 11
all 203
imp 204 11
imp 205 11
all 206
imp 207 11
imp 208 11
all 209
imp 210 11
imp 211 11
all 212
imp 213 11
imp 214 11
all 215
imp 216 11
imp 217 11
all 218
imp 219 11
* 0 16
* 3 19
+ 221 222
* 8 22
* 6 24
+ 224 225
+ 223 226
+ 227 1
* 3 16
* 0 19
+ 229 230
* 6 22
* 8 24
+ 232 233
+ 231 234
+ 235 18
= 228 236
* 0 22
* 3 24
+ 238 239
* 6 16
* 8 19
+ 241 242
+ 240 243
+ 244 226
+ 245 1
* 3 22
* 0 24
+ 247 248
* 8 16
* 6 19
+ 250 251
+ 249 252
+ 253 234
+ 254 1
= 246 255
imp 256 11
imp 237 257
imp 258 11
imp 259 11
all 260
imp 261 11
imp 262 11
all 263
imp 264 11
imp 265 11
all 266
imp 267 11
imp 268 11
all 269
imp 270 11
* 37 37
* 28 28
+ 272 273
* 42 46
* 46 42
+ 275 276
+ 274 277
+ 278 19
* 28 37
* 37 28
+ 280 281
* 46 46
* 42 42
+ 283 284
+ 282 285
+ 286 16
= 279 287
* 37 46
* 28 42
+ 289 290
* 46 37
* 42 28
+ 292 293
+ 291 294
+ 295 277
+ 296 24
* 28 46
* 37 42
+ 298 299
* 42 37
* 46 28
+ 301 302
+ 300 303
+ 304 285
+ 305 22
= 297 306
imp 307 11
imp 288 308
imp 309 11
v n14
+ 137 311
v n15
+ 153 313
= 312 314
v n12
+ 172 316
v n13
+ 190 318
= 317 319
imp 320 11
imp 315 321
imp 322 11
imp 323 11
imp 310 324
imp 325 11
imp 326 11
all 327
imp 328 11
imp 329 11
all 330
imp 331 11
imp 332 11
all 333
imp 334 11
imp 335 11
all 336
imp 337 11
* 67 67
* 65 65
+ 339 340
* 70 72
* 72 70
+ 342 343
+ 341 344
+ 345 19
* 65 67
* 67 65
+ 347 348
* 72 72
* 70 70
+ 350 351
+ 349 352
+ 353 16
= 346 354
* 67 72
* 65 70
+ 356 357
* 72 67
* 70 65
+ 359 360
+ 358 361
+ 362 344
+ 363 24
* 65 72
* 67 70
+ 365 366
* 70 67
* 72 65
+ 368 369
+ 367 370
+ 371 352
+ 372 22
= 364 373
imp 374 11
imp 355 375
imp 376 11
* 16 67
* 19 65
+ 378 379
* 24 72
* 22 70
+ 381 382
+ 380 383
v n10
+ 384 385
* 19 67
* 16 65
+ 387 388
* 22 72
* 24 70
+ 390 391
+ 389 392
v n11
+ 393 394
= 386 395
* 16 72
* 19 70
+ 397 398
* 22 67
* 24 65
+ 400 401
+ 399 402
+ 403 383
v n8
+ 404 405
* 19 72
* 16 70
+ 407 408
* 24 67
* 22 65
+ 410 411
+ 409 412
+ 413 392
v n9
+ 414 415
= 406 416
imp 417 11
imp 396 418
imp 419 11
imp 420 11
imp 377 421
imp 422 11
imp 423 11
all 424
imp 425 11
imp 426 11
all 427
imp 428 11
imp 429 11
all 430
imp 431 11
imp 432 11
all 433
imp 434 11
* 93 93
* 91 91
+ 436 437
* 96 98
* 98 96
+ 439 440
+ 438 441
+ 442 19
* 91 93
* 93 91
+ 444 445
* 98 98
* 96 96
+ 447 448
+ 446 449
+ 450 16
= 443 451
* 93 98
* 91 96
+ 453 454
* 98 93
* 96 91
+ 456 457
+ 455 458
+ 459 441
+ 460 24
* 91 98
* 93 96
+ 462 463
* 96 93
* 98 91
+ 465 466
+ 464 467
+ 468 449
+ 469 22
= 461 470
imp 471 11
imp 452 472
imp 473 11
* 16 93
* 19 91
+ 475 476
* 24 98
* 22 96
+ 478 479
+ 477 480
+ 481 119
* 19 93
* 16 91
+ 483 484
* 22 98
* 24 96
+ 486 487
+ 485 488
+ 489 116
= 482 490
* 16 98
* 19 96
+ 492 493
* 22 93
* 24 91
+ 495 496
+ 494 497
+ 498 480
+ 499 123
* 19 98
* 16 96
+ 501 502
* 24 93
* 22 91
+ 504 505
+ 503 506
+ 507 488
+ 508 126
= 500 509
imp 510 11
imp 491 511
imp 512 11
imp 513 11
imp 474 514
imp 515 11
imp 516 11
all 517
imp 518 11
imp 519 11
all 520
imp 521 11
imp 522 11
all 523
imp 524 11
imp 525 11
all 526
imp 527 11
+ 394 116
* 311 16
* 313 19
+ 530 531
* 318 22
* 316 24
+ 533 534
+ 532 535
+ 529 536
+ 385 119
* 313 16
* 311 19
+ 539 540
* 316 22
* 318 24
+ 542 543
+ 541 544
+ 538 545
= 537 546
+ 415 126
* 311 22
* 313 24
+ 549 550
* 316 16
* 318 19
+ 552 553
+ 551 554
+ 555 535
+ 548 556
+ 405 123
* 313 22
* 311 24
+ 559 560
* 318 16
* 316 19
+ 562 563
+ 561 564
+ 565 544
+ 558 566
= 557 567
imp 568 11
imp 547 569
imp 570 11
imp 571 11
imp 528 572
imp 573 11
imp 574 11
imp 435 575
imp 576 11
imp 577 11
imp 338 578
imp 579 11
imp 580 11
imp 271 581
imp 582 11
imp 583 11
imp 220 584
imp 585 11
imp 586 11
imp 115 587
imp 588 11
imp 589 11
imp 90 590
imp 591 11
imp 592 11
imp 64 593
imp 594 11
imp 595 11
imp 15 596
imp 597 11
+ 17 31
s 18
s 600
* 601 22
+ 602 34
+ 599 603
+ 604 65
* 601 24
+ 23 606
+ 599 607
+ 608 67
= 605 609
+ 23 34
* 601 19
+ 17 612
+ 611 613
+ 614 603
+ 615 70
* 601 16
+ 617 31
+ 611 618
+ 619 607
+ 620 72
= 616 621
imp 622 11
imp 610 623
imp 624 11
imp 625 11
all 626
imp 627 11
imp 628 11
all 629
imp 630 11
imp 631 11
all 632
imp 633 11
imp 634 11
all 635
imp 636 11
* 116 116
* 119 119
+ 638 639
* 123 126
* 126 123
+ 641 642
+ 640 643
+ 644 19
* 119 116
* 116 119
+ 646 647
* 126 126
* 123 123
+ 649 650
+ 648 651
+ 652 16
= 645 653
* 116 126
* 119 123
+ 655 656
* 126 116
* 123 119
+ 658 659
+ 657 660
+ 661 643
+ 662 24
* 119 126
* 116 123
+ 664 665
* 123 116
* 126 119
+ 667 668
+ 666 669
+ 670 651
+ 671 22
= 663 672
imp 673 11
imp 654 674
imp 675 11
* 16 116
* 19 119
+ 677 678
* 24 126
* 22 123
+ 680 681
+ 679 682
+ 683 311
* 19 116
* 16 119
+ 685 686
* 22 126
* 24 123
+ 688 689
+ 687 690
+ 691 313
= 684 692
* 16 126
* 19 123
+ 694 695
* 22 116
* 24 119
+ 697 698
+ 696 699
+ 700 682
+ 701 316
* 19 126
* 16 123
+ 703 704
* 24 116
* 22 119
+ 706 707
+ 705 708
+ 709 690
+ 710 318
= 702 711
imp 712 11
imp 693 713
imp 714 11
imp 715 11
imp 676 716
imp 717 11
imp 718 11
all 719
imp 720 11
imp 721 11
all 722
imp 723 11
imp 724 11
all 725
imp 726 11
imp 727 11
all 728
imp 729 11
v n39
* 116 731
v n38
* 119 733
+ 732 734
v n37
* 123 736
v n36
* 126 738
+ 737 739
+ 735 740
* 16 394
* 19 385
+ 742 743
* 24 415
* 22 405
+ 745 746
+ 744 747
+ 741 748
+ 749 1
* 119 731
* 116 733
+ 751 752
* 126 736
* 123 738
+ 754 755
+ 753 756
* 19 394
* 16 385
+ 758 759
* 22 415
* 24 405
+ 761 762
+ 760 763
+ 757 764
+ 765 18
= 750 766
* 116 736
* 119 738
+ 768 769
* 126 731
* 123 733
+ 771 772
+ 770 773
+ 774 740
* 16 415
* 19 405
+ 776 777
* 22 394
* 24 385
+ 779 780
+ 778 781
+ 782 747
+ 775 783
+ 784 1
* 119 736
* 116 738
+ 786 787
* 123 731
* 126 733
+ 789 790
+ 788 791
+ 792 756
* 19 415
* 16 405
+ 794 795
* 24 394
* 22 385
+ 797 798
+ 796 799
+ 800 763
+ 793 801
+ 802 1
= 785 803
imp 804 11
imp 767 805
imp 806 11
imp 807 11
all 808
imp 809 11
imp 810 11
all 811
imp 812 11
imp 813 11
all 814
imp 815 11
imp 816 11
all 817
imp 818 11
imp 819 11
all 820
imp 821 11
imp 822 11
all 823
imp 824 11
imp 825 11
all 826
imp 827 11
imp 828 11
all 829
imp 830 11
+ 27 119
+ 36 116
= 832 833
+ 41 123
+ 45 126
= 835 836
imp 837 11
imp 834 838
imp 839 11
imp 840 11
all 841
imp 842 11
imp 843 11
all 844
imp 845 11
imp 846 11
all 847
imp 848 11
imp 849 11
all 850
imp 851 11
imp 852 11
* 1 116
* 18 119
+ 854 855
* 1 126
* 1 123
+ 857 858
+ 856 859
+ 120 860
+ 604 861
* 18 116
* 1 119
+ 863 864
+ 865 859
+ 117 866
+ 608 867
= 862 868
* 18 123
+ 857 870
+ 854 864
+ 871 872
+ 873 859
+ 127 874
+ 615 875
* 18 126
+ 877 858
+ 878 872
+ 879 859
+ 124 880
+ 620 881
= 876 882
imp 883 11
imp 869 884
imp 885 11
imp 886 11
all 887
imp 888 11
imp 889 11
all 890
imp 891 11
imp 892 11
all 893
imp 894 11
imp 895 11
all 896
imp 897 11
+ 32 611
+ 37 899
+ 599 26
+ 37 901
+ 21 35
+ 37 903
* 902 904
+ 599 35
+ 28 906
+ 32 26
+ 28 908
* 907 909
+ 905 910
+ 611 21
+ 912 35
+ 42 913
+ 26 21
+ 915 35
+ 46 916
* 914 917
+ 611 32
+ 919 26
+ 46 920
+ 35 32
+ 922 26
+ 42 923
* 921 924
+ 918 925
+ 911 926
* 900 927
+ 21 611
+ 28 929
* 907 904
* 902 909
+ 931 932
* 921 917
* 914 924
+ 934 935
+ 933 936
* 930 937
+ 928 938
+ 26 599
+ 940 611
+ 42 941
* 902 917
* 907 924
+ 943 944
* 921 904
* 914 909
+ 946 947
+ 945 948
+ 949 926
* 942 950
+ 35 599
+ 952 611
+ 46 953
* 907 917
* 902 924
+ 955 956
* 914 904
* 921 909
+ 958 959
+ 957 960
+ 961 936
* 954 962
+ 951 963
+ 939 964
* 3 116
* 0 119
+ 966 967
* 6 126
* 8 123
+ 969 970
+ 968 971
+ 965 972
* 930 927
* 900 937
+ 974 975
* 954 950
* 942 962
+ 977 978
+ 976 979
* 0 116
* 3 119
+ 981 982
* 8 126
* 6 123
+ 984 985
+ 983 986
+ 980 987
= 973 988
* 900 950
* 930 962
+ 990 991
* 954 927
* 942 937
+ 993 994
+ 992 995
+ 996 964
* 3 126
* 0 123
+ 998 999
* 8 116
* 6 119
+ 1001 1002
+ 1000 1003
+ 1004 971
+ 997 1005
* 930 950
* 900 962
+ 1007 1008
* 942 927
* 954 937
+ 1010 1011
+ 1009 1012
+ 1013 979
* 0 126
* 3 123
+ 1015 1016
* 6 116
* 8 119
+ 1018 1019
+ 1017 1020
+ 1021 986
+ 1014 1022
= 1006 1023
imp 1024 11
imp 989 1025
imp 1026 11
imp 1027 11
imp 898 1028
imp 1029 11
imp 1030 11
imp 853 1031
imp 1032 11
imp 1033 11
imp 831 1034
imp 1035 11
imp 1036 11
imp 730 1037
imp 1038 11
imp 1039 11
imp 637 1040
imp 1041 11
imp 1042 11
all 1043
imp 1044 11
imp 1045 11
all 1046
imp 1047 11
imp 1048 11
all 1049
imp 1050 11
imp 1051 11
all 1052
imp 1053 11
imp 598 1054
all 1055
all 1056
all 1057
all 1058
all 1059
all 1060
all 1061
all 1062
all 1063
all 1064
all 1065
all 1066
all 1067
all 1068
all 1069
all 1070
all 1071
all 1072
all 1073
all 1074
all 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinSetupLinked.target = (.imp Peanlib.EisensteinSignBaseFormal.fullTarget (.imp EisensteinResidueLinked.target (.imp EisensteinLambdaFourLinked.target (.imp Peanlib.EisensteinLambdaGraphFormal.fullTarget (.imp Peanlib.EisensteinRotationSolutionFormal.fullTarget (.imp EisensteinFactorizationLinked.target fullTarget)))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.EisensteinSignBaseFormal.fullTarget (.imp EisensteinResidueLinked.target (.imp EisensteinLambdaFourLinked.target (.imp Peanlib.EisensteinLambdaGraphFormal.fullTarget (.imp Peanlib.EisensteinRotationSolutionFormal.fullTarget (.imp EisensteinFactorizationLinked.target fullTarget)))))) := terminalExact ▸ EisensteinSetupLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.EisensteinSignBaseFormal.fullTarget)
    Peanlib.EisensteinSignBaseFormal.fullPA.2.1 h0 Peanlib.EisensteinSignBaseFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := EisensteinResidueLinked.target)
    EisensteinResidueLinked.paProof.2.1 h1 EisensteinResidueLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := EisensteinLambdaFourLinked.target)
    EisensteinLambdaFourLinked.paProof.2.1 h2 EisensteinLambdaFourLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := Peanlib.EisensteinLambdaGraphFormal.fullTarget)
    Peanlib.EisensteinLambdaGraphFormal.fullPA.2.1 h3 Peanlib.EisensteinLambdaGraphFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := Peanlib.EisensteinRotationSolutionFormal.fullTarget)
    Peanlib.EisensteinRotationSolutionFormal.fullPA.2.1 h4 Peanlib.EisensteinRotationSolutionFormal.fullDerivation
  have h6 := Derives.app (m := .pa) (a := EisensteinFactorizationLinked.target)
    EisensteinFactorizationLinked.paProof.2.1 h5 EisensteinFactorizationLinked.paProof.2.2
  exact h6
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinSetupFormal

#print axioms Peanlib.EisensteinSetupFormal.fullTargetExact
#print axioms Peanlib.EisensteinSetupFormal.fullDerivation
#print axioms Peanlib.EisensteinSetupFormal.fullPA
#print axioms Peanlib.EisensteinSetupFormal.exportedNegative
