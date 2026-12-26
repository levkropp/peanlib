import Replay
import PellFullSignedGenerationCompleteLinked
import PellPowerFormal
import PellFullSignedGenerationFormal
namespace Peanlib.PellFullSignedGenerationCompleteFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellFullSignedGenerationCompleteLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
+ 1 0
* 2 2
+ 3 1
+ 0 0
* 5 5
+ 6 0
+ 4 7
* 8 8
+ 9 4
s 10
v n0
+ 11 12
v n1
* 1 14
s 15
= 13 16
bot
imp 17 18
all 19
imp 20 18
v n2
* 12 16
+ 23 10
= 22 24
imp 25 18
all 26
imp 27 18
imp 28 18
imp 21 29
imp 30 18
v n6
v n5
+ 32 33
* 34 34
+ 35 32
v n4
v n3
+ 37 38
* 39 39
+ 40 37
+ 36 41
* 42 42
+ 43 36
s 44
+ 45 12
= 46 16
imp 47 18
all 48
imp 49 18
+ 23 44
= 22 51
imp 52 18
all 53
imp 54 18
imp 55 18
imp 50 56
imp 57 18
s 38
+ 59 12
= 60 0
imp 61 18
all 62
imp 63 18
s 22
+ 65 12
* 59 37
s 67
= 66 68
imp 69 18
all 70
imp 71 18
* 12 68
+ 73 22
= 33 74
imp 75 18
all 76
imp 77 18
imp 78 18
imp 72 79
imp 80 18
s 14
+ 82 12
s 59
* 84 37
s 85
= 83 86
imp 87 18
all 88
imp 89 18
* 12 86
+ 91 14
= 33 92
imp 93 18
all 94
imp 95 18
imp 96 18
imp 90 97
imp 98 18
v n9
v n7
+ 101 32
* 102 102
+ 103 101
+ 33 37
* 105 105
+ 106 33
+ 104 107
* 108 108
+ 109 104
= 100 110
v n8
+ 38 22
* 113 113
+ 114 38
+ 14 12
* 116 116
+ 117 14
+ 115 118
* 119 119
+ 120 115
= 112 121
* 38 22
= 123 0
v n20
* 101 125
v n19
* 32 127
+ 126 128
v n22
v n18
* 33 131
v n17
* 37 133
+ 132 134
* 130 135
v n21
* 37 131
* 33 133
+ 138 139
* 137 140
+ 136 141
+ 129 142
+ 143 22
* 32 125
* 101 127
+ 145 146
* 137 135
* 130 140
+ 148 149
+ 147 150
+ 151 38
= 144 152
* 14 12
= 154 0
* 101 131
* 32 133
+ 156 157
* 33 125
* 37 127
+ 159 160
+ 158 161
+ 162 12
* 32 131
* 101 133
+ 164 165
* 37 125
* 33 127
+ 167 168
+ 166 169
+ 170 14
= 163 171
imp 172 18
imp 155 173
imp 174 18
imp 175 18
imp 153 176
imp 177 18
imp 178 18
imp 124 179
imp 180 18
imp 181 18
imp 122 182
imp 183 18
imp 184 18
imp 111 185
imp 186 18
imp 187 18
all 188
imp 189 18
imp 190 18
all 191
imp 192 18
imp 193 18
all 194
imp 195 18
imp 196 18
all 197
imp 198 18
imp 199 18
all 200
imp 201 18
imp 202 18
all 203
imp 204 18
imp 205 18
all 206
imp 207 18
imp 208 18
all 209
imp 210 18
imp 99 211
imp 81 212
imp 64 213
all 214
all 215
all 216
imp 217 18
imp 58 218
imp 219 18
imp 220 18
imp 31 221
imp 222 18
imp 223 18
all 224
imp 225 18
imp 226 18
all 227
imp 228 18
= 1 38
= 0 22
= 0 14
= 0 12
imp 233 18
imp 232 234
imp 235 18
imp 236 18
imp 231 237
imp 238 18
imp 239 18
imp 230 240
imp 241 18
imp 229 242
all 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
s 101
* 254 14
s 255
= 46 256
imp 257 18
all 258
imp 259 18
* 12 256
+ 261 44
= 22 262
imp 263 18
all 264
imp 265 18
imp 266 18
imp 260 267
imp 268 18
v n10
= 60 270
imp 271 18
all 272
imp 273 18
* 101 137
+ 275 145
v n23
+ 168 138
* 277 278
+ 160 132
* 130 280
+ 279 281
+ 276 282
+ 283 22
* 32 137
+ 285 126
* 130 278
* 277 280
+ 287 288
+ 286 289
+ 290 38
= 284 291
+ 146 164
* 33 137
+ 294 167
+ 293 295
+ 296 12
+ 128 156
* 37 137
+ 299 159
+ 298 300
+ 301 14
= 297 302
imp 303 18
imp 155 304
imp 305 18
imp 306 18
imp 292 307
imp 308 18
imp 309 18
imp 124 310
imp 311 18
imp 312 18
imp 122 313
imp 314 18
imp 315 18
imp 111 316
imp 317 18
imp 318 18
all 319
imp 320 18
imp 321 18
all 322
imp 323 18
imp 324 18
all 325
imp 326 18
imp 327 18
all 328
imp 329 18
imp 330 18
all 331
imp 332 18
imp 333 18
all 334
imp 335 18
imp 336 18
all 337
imp 338 18
imp 339 18
all 340
imp 341 18
imp 99 342
imp 81 343
imp 274 344
all 345
all 346
all 347
imp 348 18
imp 269 349
imp 350 18
imp 351 18
imp 31 352
imp 353 18
imp 354 18
all 355
imp 356 18
imp 357 18
all 358
imp 359 18
imp 360 18
all 361
imp 362 18
imp 363 18
all 364
imp 365 18
imp 366 18
all 367
imp 368 18
imp 369 18
all 370
imp 371 18
all 372
all 373
all 374
all 375
all 376
all 377
all 378
+ 270 100
* 380 380
+ 381 270
+ 112 101
* 383 383
+ 384 112
+ 382 385
* 386 386
+ 387 382
s 388
+ 389 12
v n11
s 391
* 392 14
s 393
= 390 394
imp 395 18
all 396
imp 397 18
* 12 394
+ 399 388
= 22 400
imp 401 18
all 402
imp 403 18
imp 404 18
imp 398 405
imp 406 18
v n14
= 60 408
imp 409 18
all 410
imp 411 18
v n25
* 101 413
v n24
* 32 415
+ 414 416
v n27
* 33 277
* 37 130
+ 419 420
* 418 421
v n26
* 37 277
* 33 130
+ 424 425
* 423 426
+ 422 427
+ 417 428
+ 429 22
* 32 413
* 101 415
+ 431 432
* 423 421
* 418 426
+ 434 435
+ 433 436
+ 437 38
= 430 438
* 101 277
* 32 130
+ 440 441
* 33 413
* 37 415
+ 443 444
+ 442 445
+ 446 12
* 32 277
* 101 130
+ 448 449
* 37 413
* 33 415
+ 451 452
+ 450 453
+ 454 14
= 447 455
imp 456 18
imp 155 457
imp 458 18
imp 459 18
imp 439 460
imp 461 18
imp 462 18
imp 124 463
imp 464 18
imp 465 18
imp 122 466
imp 467 18
imp 468 18
imp 111 469
imp 470 18
imp 471 18
all 472
imp 473 18
imp 474 18
all 475
imp 476 18
imp 477 18
all 478
imp 479 18
imp 480 18
all 481
imp 482 18
imp 483 18
all 484
imp 485 18
imp 486 18
all 487
imp 488 18
imp 489 18
all 490
imp 491 18
imp 492 18
all 493
imp 494 18
imp 99 495
imp 81 496
imp 412 497
all 498
all 499
all 500
imp 501 18
imp 407 502
imp 503 18
imp 504 18
imp 31 505
imp 506 18
imp 507 18
all 508
imp 509 18
imp 510 18
all 511
imp 512 18
= 46 394
imp 514 18
all 515
imp 516 18
+ 399 44
= 22 518
imp 519 18
all 520
imp 521 18
imp 522 18
imp 517 523
imp 524 18
imp 525 502
imp 526 18
imp 527 18
imp 31 528
imp 529 18
imp 530 18
all 531
imp 532 18
imp 533 18
all 534
imp 535 18
= 101 38
= 32 22
= 33 14
= 37 12
imp 540 18
imp 539 541
imp 542 18
imp 543 18
imp 538 544
imp 545 18
imp 546 18
imp 537 547
imp 548 18
imp 536 549
imp 513 550
all 551
all 552
all 553
all 554
all 555
all 556
all 557
all 558
all 559
all 560
all 561
all 562
all 563
all 564
all 565
s 392
* 567 14
s 568
= 46 569
imp 570 18
all 571
imp 572 18
* 12 569
+ 574 44
= 22 575
imp 576 18
all 577
imp 578 18
imp 579 18
imp 573 580
imp 581 18
s 408
= 60 583
imp 584 18
all 585
imp 586 18
imp 587 497
all 588
all 589
all 590
imp 591 18
imp 582 592
imp 593 18
imp 594 18
imp 31 595
imp 596 18
imp 597 18
all 598
imp 599 18
imp 600 18
all 601
imp 602 18
v n12
* 101 604
* 32 391
+ 605 606
* 33 270
* 37 100
+ 608 609
* 408 610
v n13
* 37 270
* 33 100
+ 613 614
* 612 615
+ 611 616
+ 607 617
+ 618 22
* 32 604
* 101 391
+ 620 621
* 612 610
* 408 615
+ 623 624
+ 622 625
+ 626 38
= 619 627
* 101 270
* 32 100
+ 629 630
* 33 604
* 37 391
+ 632 633
+ 631 634
+ 635 12
* 32 270
* 101 100
+ 637 638
* 37 604
* 33 391
+ 640 641
+ 639 642
+ 643 14
= 636 644
imp 645 18
imp 155 646
imp 647 18
imp 648 18
imp 628 649
imp 650 18
imp 651 18
imp 124 652
imp 653 18
imp 603 654
imp 513 655
all 656
all 657
all 658
all 659
all 660
all 661
all 662
all 663
all 664
all 665
all 666
all 667
all 668
all 669
all 670
* 33 37
= 672 0
* 38 38
* 22 22
+ 674 675
* 14 14
* 12 12
+ 677 678
* 37 679
* 12 14
+ 681 154
* 33 682
+ 680 683
+ 676 684
+ 685 0
* 22 38
+ 687 123
* 33 679
* 37 682
+ 689 690
+ 688 691
+ 692 1
= 686 693
* 100 679
* 270 682
+ 695 696
+ 676 697
+ 698 0
* 270 679
* 100 682
+ 700 701
+ 688 702
+ 703 1
= 699 704
imp 705 18
imp 155 706
imp 707 18
imp 708 18
imp 124 709
imp 710 18
imp 360 711
all 712
all 713
all 714
all 715
all 716
imp 694 717
imp 155 718
imp 124 719
imp 673 720
all 721
all 722
all 723
all 724
all 725
all 726
= 60 37
imp 728 18
all 729
imp 730 18
imp 360 731
all 732
all 733
all 734
all 735
all 736
imp 731 737
imp 694 738
imp 155 739
imp 124 740
imp 673 741
all 742
all 743
all 744
all 745
all 746
all 747
= 83 22
imp 749 18
all 750
imp 751 18
s 254
* 753 14
s 754
= 46 755
imp 756 18
all 757
imp 758 18
* 12 755
+ 760 44
= 22 761
imp 762 18
all 763
imp 764 18
imp 765 18
imp 759 766
imp 767 18
s 270
= 60 769
imp 770 18
all 771
imp 772 18
imp 773 344
all 774
all 775
all 776
imp 777 18
imp 768 778
imp 779 18
imp 780 18
imp 31 781
imp 782 18
imp 783 18
all 784
imp 785 18
imp 786 18
all 787
imp 788 18
imp 789 752
all 790
all 791
all 792
all 793
all 794
imp 752 795
imp 731 796
imp 694 797
imp 155 798
imp 124 799
imp 673 800
all 801
all 802
all 803
all 804
all 805
all 806
imp 807 18
imp 748 808
imp 809 18
imp 810 18
imp 727 811
imp 812 18
imp 813 18
imp 671 814
imp 815 18
imp 816 18
imp 566 817
imp 818 18
imp 819 18
imp 379 820
imp 821 18
imp 822 18
imp 253 823
imp 824 18
* 100 112
= 826 0
* 101 32
= 828 0
* 101 101
* 32 32
+ 830 831
* 33 33
* 37 37
+ 833 834
* 112 835
* 37 33
+ 837 672
* 100 838
+ 836 839
+ 832 840
+ 841 0
* 32 101
+ 843 828
* 100 835
* 112 838
+ 845 846
+ 844 847
+ 848 1
= 842 849
+ 1 101
s 851
+ 852 12
= 853 112
imp 854 18
all 855
imp 856 18
s 33
+ 858 12
= 859 32
imp 860 18
all 861
imp 862 18
* 604 679
* 612 682
+ 864 865
+ 676 866
+ 867 0
* 612 679
* 604 682
+ 869 870
+ 688 871
+ 872 1
= 868 873
+ 1 38
s 875
+ 876 12
= 877 37
imp 878 18
all 879
imp 880 18
+ 604 391
+ 882 12
= 883 39
imp 884 18
all 885
imp 886 18
imp 881 887
imp 874 888
imp 155 889
imp 124 890
all 891
all 892
all 893
all 894
imp 895 18
imp 863 896
imp 897 18
imp 898 18
imp 857 899
imp 900 18
* 112 679
+ 902 701
+ 676 903
+ 904 0
* 112 682
+ 695 906
+ 688 907
+ 908 1
= 905 909
= 116 105
imp 911 18
all 912
imp 913 18
+ 102 0
* 915 915
+ 916 102
+ 105 0
* 918 918
+ 919 105
+ 917 920
* 921 921
+ 922 917
s 923
+ 924 12
* 59 14
s 926
= 925 927
imp 928 18
all 929
imp 930 18
* 12 927
+ 932 923
= 22 933
imp 934 18
all 935
imp 936 18
imp 937 18
imp 931 938
imp 939 18
= 60 32
imp 941 18
all 942
imp 943 18
imp 944 344
all 945
all 946
all 947
imp 948 18
imp 940 949
imp 950 18
imp 951 18
imp 31 952
imp 953 18
imp 954 18
all 955
imp 956 18
imp 957 18
all 958
imp 959 18
= 37 39
= 38 0
+ 22 14
= 22 963
= 14 0
imp 965 18
imp 964 966
imp 967 18
imp 968 18
imp 962 969
imp 970 18
imp 971 18
imp 961 972
imp 973 18
imp 974 18
= 22 0
= 14 963
imp 977 18
imp 976 978
imp 979 18
imp 980 18
imp 962 981
imp 982 18
imp 983 18
imp 961 984
imp 985 18
imp 986 18
= 37 0
= 38 39
imp 989 981
imp 990 18
imp 991 18
imp 988 992
imp 993 18
imp 994 18
imp 989 969
imp 996 18
imp 997 18
imp 988 998
imp 999 18
imp 995 1000
imp 987 1001
imp 975 1002
imp 1003 18
imp 960 1004
imp 1005 18
imp 1006 18
imp 914 1007
imp 1008 18
imp 1009 18
all 1010
imp 1011 18
imp 910 1012
imp 155 1013
imp 124 1014
imp 901 1015
imp 850 1016
imp 673 1017
imp 829 1018
imp 827 1019
all 1020
all 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
all 1029
imp 1030 18
imp 825 1031
imp 1032 18"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFullSignedGenerationCompleteLinked.target = (.imp Peanlib.PellPowerFormal.fullTarget (.imp Peanlib.PellFullSignedGenerationFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellPowerFormal.fullTarget (.imp Peanlib.PellFullSignedGenerationFormal.fullTarget fullTarget)) := terminalExact ▸ PellFullSignedGenerationCompleteLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellPowerFormal.fullTarget)
    Peanlib.PellPowerFormal.fullPA.2.1 h0 Peanlib.PellPowerFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellFullSignedGenerationFormal.fullTarget)
    Peanlib.PellFullSignedGenerationFormal.fullPA.2.1 h1 Peanlib.PellFullSignedGenerationFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFullSignedGenerationCompleteFormal
#print axioms Peanlib.PellFullSignedGenerationCompleteFormal.fullTargetExact
#print axioms Peanlib.PellFullSignedGenerationCompleteFormal.fullDerivation
#print axioms Peanlib.PellFullSignedGenerationCompleteFormal.fullPA
#print axioms Peanlib.PellFullSignedGenerationCompleteFormal.exportedNegative
