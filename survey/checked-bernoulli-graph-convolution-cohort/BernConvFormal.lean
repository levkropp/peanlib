import Replay
import BernConvLinked
import BernTraceFormal
namespace Peanlib.BernConvFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (BernConvLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n13
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n2
s 11
+ 12 2
v n11
* 1 14
s 15
= 13 16
imp 17 7
all 18
imp 19 7
v n12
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
v n9
* 1 34
s 35
= 33 36
imp 37 7
all 38
imp 39 7
v n10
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
s 41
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
v n8
s 119
s 120
* 121 31
s 122
= 118 123
imp 124 7
all 125
imp 126 7
* 2 123
+ 128 116
= 11 129
imp 130 7
all 131
imp 132 7
imp 133 7
imp 127 134
imp 135 7
imp 136 7
imp 115 137
imp 138 7
imp 139 7
imp 71 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 145 7
all 146
imp 147 7
+ 54 2
= 149 58
imp 150 7
all 151
imp 152 7
+ 63 52
= 11 154
imp 155 7
all 156
imp 157 7
imp 158 7
imp 153 159
imp 160 7
s 83
+ 162 2
* 120 31
s 164
= 163 165
imp 166 7
all 167
imp 168 7
* 2 165
+ 170 83
= 11 171
imp 172 7
all 173
imp 174 7
imp 175 7
imp 169 176
imp 177 7
= 33 34
imp 179 7
all 180
imp 181 7
* 1 83
s 183
= 13 184
imp 185 7
all 186
imp 187 7
* 2 184
+ 189 11
= 116 190
imp 191 7
all 192
imp 193 7
imp 194 7
imp 188 195
imp 196 7
v n21
* 117 198
s 199
= 13 200
imp 201 7
all 202
imp 203 7
v n22
* 2 200
+ 206 11
= 205 207
imp 208 7
all 209
imp 210 7
imp 211 7
imp 204 212
imp 213 7
= 13 198
imp 215 7
all 216
imp 217 7
imp 218 112
all 219
all 220
v n6
s 222
+ 223 2
v n19
s 225
* 226 31
s 227
= 224 228
imp 229 7
all 230
imp 231 7
* 2 228
+ 233 222
= 11 234
imp 235 7
all 236
imp 237 7
imp 238 7
imp 232 239
imp 240 7
imp 241 7
imp 221 242
imp 243 7
imp 244 7
imp 71 245
imp 246 7
imp 247 7
all 248
imp 249 7
imp 250 7
all 251
imp 252 7
= 13 5
imp 254 7
all 255
imp 256 7
imp 257 112
all 258
all 259
s 14
s 261
* 262 31
s 263
= 118 264
imp 265 7
all 266
imp 267 7
* 2 264
+ 269 116
= 11 270
imp 271 7
all 272
imp 273 7
imp 274 7
imp 268 275
imp 276 7
imp 277 7
imp 260 278
imp 279 7
imp 280 7
imp 71 281
imp 282 7
imp 283 7
all 284
imp 285 7
imp 286 7
all 287
imp 288 7
= 11 52
= 31 52
imp 290 291
= 149 0
imp 293 7
all 294
imp 295 7
= 33 83
imp 297 7
all 298
imp 299 7
* 0 11
+ 301 2
= 302 83
imp 303 7
imp 300 304
imp 305 7
imp 306 7
all 307
imp 308 7
imp 296 309
imp 310 7
imp 292 311
imp 312 7
v n17
s 314
s 315
+ 316 2
= 317 34
imp 318 7
all 319
imp 320 7
= 2 52
imp 321 322
+ 34 2
= 324 315
imp 325 7
all 326
imp 327 7
+ 21 0
v n20
s 330
= 329 331
v n25
s 333
= 13 334
imp 335 7
all 336
imp 337 7
imp 338 112
all 339
all 340
v n23
s 342
s 343
* 344 31
s 345
= 118 346
imp 347 7
all 348
imp 349 7
* 2 346
+ 351 116
= 11 352
imp 353 7
all 354
imp 355 7
imp 356 7
imp 350 357
imp 358 7
imp 359 7
imp 341 360
imp 361 7
imp 362 7
imp 71 363
imp 364 7
imp 365 7
all 366
imp 367 7
imp 368 7
all 369
imp 370 7
= 13 314
imp 372 7
all 373
imp 374 7
imp 375 112
all 376
all 377
v n15
s 379
* 380 31
s 381
= 163 382
imp 383 7
all 384
imp 385 7
* 2 382
+ 387 83
= 11 388
imp 389 7
all 390
imp 391 7
imp 392 7
imp 386 393
imp 394 7
imp 395 7
imp 378 396
imp 397 7
imp 398 7
imp 71 399
imp 400 7
imp 401 7
all 402
imp 403 7
imp 404 7
all 405
imp 406 7
= 13 119
imp 408 7
all 409
imp 410 7
imp 411 112
all 412
all 413
* 223 31
s 415
= 3 416
imp 417 7
all 418
imp 419 7
* 2 416
+ 421 0
= 11 422
imp 423 7
all 424
imp 425 7
imp 426 7
imp 420 427
imp 428 7
imp 429 7
imp 414 430
imp 431 7
imp 432 7
imp 71 433
imp 434 7
imp 435 7
all 436
imp 437 7
imp 438 7
all 439
imp 440 7
* 51 83
= 442 11
imp 443 7
imp 441 444
imp 445 7
imp 446 7
imp 407 447
imp 448 7
imp 449 7
imp 371 450
imp 451 7
imp 452 7
imp 332 453
imp 454 7
imp 455 7
all 456
imp 457 7
imp 458 7
all 459
imp 460 7
imp 461 7
all 462
imp 463 7
imp 464 7
all 465
imp 466 7
imp 328 467
imp 468 7
imp 323 469
imp 470 7
= 83 51
imp 472 7
imp 471 473
imp 474 7
imp 475 7
imp 313 476
imp 477 7
imp 478 7
imp 289 479
imp 480 7
imp 481 7
imp 253 482
imp 483 7
imp 484 7
all 485
imp 486 7
imp 487 7
all 488
imp 489 7
imp 490 7
all 491
imp 492 7
imp 493 7
all 494
imp 495 7
* 2 31
= 11 497
imp 498 7
imp 496 499
imp 500 7
imp 501 7
imp 214 502
imp 503 7
imp 504 7
all 505
imp 506 7
imp 507 7
all 508
imp 509 7
+ 11 31
s 511
+ 512 2
s 1
* 514 83
s 515
= 513 516
imp 517 7
all 518
imp 519 7
* 2 516
+ 521 511
= 116 522
imp 523 7
all 524
imp 525 7
imp 526 7
imp 520 527
imp 528 7
imp 529 7
imp 510 530
imp 531 7
imp 532 7
imp 197 533
imp 534 7
imp 535 7
all 536
imp 537 7
imp 538 7
all 539
imp 540 7
imp 182 541
all 542
imp 543 7
imp 178 544
imp 545 7
imp 546 7
imp 161 547
imp 548 7
imp 549 7
all 550
imp 551 7
imp 552 7
all 553
imp 554 7
= 3 165
imp 556 7
all 557
imp 558 7
+ 170 0
= 11 560
imp 561 7
all 562
imp 563 7
imp 564 7
imp 559 565
imp 566 7
* 117 225
s 568
= 13 569
imp 570 7
all 571
imp 572 7
* 2 569
+ 574 11
= 330 575
imp 576 7
all 577
imp 578 7
imp 579 7
imp 573 580
imp 581 7
imp 582 502
imp 583 7
imp 584 7
all 585
imp 586 7
imp 587 7
all 588
imp 589 7
imp 590 530
imp 591 7
imp 592 7
imp 197 593
imp 594 7
imp 595 7
all 596
imp 597 7
imp 598 7
all 599
imp 600 7
imp 182 601
all 602
imp 603 7
imp 567 604
imp 605 7
imp 606 7
imp 161 607
imp 608 7
imp 609 7
all 610
imp 611 7
imp 612 7
all 613
imp 614 7
+ 83 31
+ 11 2
+ 0 617
= 616 618
imp 619 7
imp 615 620
imp 621 7
imp 622 7
imp 555 623
imp 624 7
imp 625 7
imp 148 626
imp 627 7
imp 628 7
all 629
imp 630 7
imp 631 7
all 632
imp 633 7
imp 634 7
all 635
imp 636 7
imp 637 7
imp 53 638
imp 639 7
imp 50 640
imp 30 641
imp 10 642
all 643
all 644
all 645
* 72 119
s 647
= 118 648
imp 649 7
all 650
imp 651 7
* 2 648
+ 653 116
= 34 654
imp 655 7
all 656
imp 657 7
imp 658 7
imp 652 659
imp 660 7
* 72 222
s 662
= 163 663
imp 664 7
all 665
imp 666 7
v n7
* 2 663
+ 669 83
= 668 670
imp 671 7
all 672
imp 673 7
imp 674 7
imp 667 675
imp 676 7
v n14
s 678
= 13 679
imp 680 7
all 681
imp 682 7
imp 683 112
all 684
all 685
s 21
s 687
* 688 31
s 689
= 118 690
imp 691 7
all 692
imp 693 7
* 2 690
+ 695 116
= 11 696
imp 697 7
all 698
imp 699 7
imp 700 7
imp 694 701
imp 702 7
imp 703 7
imp 686 704
imp 705 7
imp 706 7
imp 71 707
imp 708 7
imp 709 7
all 710
imp 711 7
imp 712 7
all 713
imp 714 7
* 687 31
s 716
= 163 717
imp 718 7
all 719
imp 720 7
* 2 717
+ 722 83
= 11 723
imp 724 7
all 725
imp 726 7
imp 727 7
imp 721 728
imp 729 7
= 33 4
imp 731 7
all 732
imp 733 7
* 117 379
s 735
= 13 736
imp 737 7
all 738
imp 739 7
v n16
* 2 736
+ 742 11
= 741 743
imp 744 7
all 745
imp 746 7
imp 747 7
imp 740 748
imp 749 7
= 13 333
imp 751 7
all 752
imp 753 7
imp 754 112
all 755
all 756
* 343 31
s 758
= 224 759
imp 760 7
all 761
imp 762 7
* 2 759
+ 764 222
= 11 765
imp 766 7
all 767
imp 768 7
imp 769 7
imp 763 770
imp 771 7
imp 772 7
imp 757 773
imp 774 7
imp 775 7
imp 71 776
imp 777 7
imp 778 7
all 779
imp 780 7
imp 781 7
all 782
imp 783 7
s 198
s 785
+ 786 2
= 787 34
imp 788 7
all 789
imp 790 7
imp 791 322
= 324 785
imp 793 7
all 794
imp 795 7
v n24
s 797
= 329 798
v n29
s 800
= 13 801
imp 802 7
all 803
imp 804 7
imp 805 112
all 806
all 807
v n27
s 809
s 810
* 811 31
s 812
= 118 813
imp 814 7
all 815
imp 816 7
* 2 813
+ 818 116
= 11 819
imp 820 7
all 821
imp 822 7
imp 823 7
imp 817 824
imp 825 7
imp 826 7
imp 808 827
imp 828 7
imp 829 7
imp 71 830
imp 831 7
imp 832 7
all 833
imp 834 7
imp 835 7
all 836
imp 837 7
imp 838 450
imp 839 7
imp 840 7
imp 799 841
imp 842 7
imp 843 7
all 844
imp 845 7
imp 846 7
all 847
imp 848 7
imp 849 7
all 850
imp 851 7
imp 852 7
all 853
imp 854 7
imp 796 855
imp 856 7
imp 792 857
imp 858 7
imp 859 473
imp 860 7
imp 861 7
imp 313 862
imp 863 7
imp 864 7
imp 289 865
imp 866 7
imp 867 7
imp 784 868
imp 869 7
imp 870 7
all 871
imp 872 7
imp 873 7
all 874
imp 875 7
imp 876 7
all 877
imp 878 7
imp 879 7
all 880
imp 881 7
imp 882 499
imp 883 7
imp 884 7
imp 750 885
imp 886 7
imp 887 7
all 888
imp 889 7
imp 890 7
all 891
imp 892 7
imp 893 530
imp 894 7
imp 895 7
imp 197 896
imp 897 7
imp 898 7
all 899
imp 900 7
imp 901 7
all 902
imp 903 7
imp 734 904
all 905
imp 906 7
imp 730 907
imp 908 7
imp 909 7
imp 161 910
imp 911 7
imp 912 7
all 913
imp 914 7
imp 915 7
all 916
imp 917 7
= 3 717
imp 919 7
all 920
imp 921 7
+ 722 0
= 11 923
imp 924 7
all 925
imp 926 7
imp 927 7
imp 922 928
imp 929 7
* 117 4
s 931
= 13 932
imp 933 7
all 934
imp 935 7
* 2 932
+ 937 11
= 678 938
imp 939 7
all 940
imp 941 7
imp 942 7
imp 936 943
imp 944 7
imp 945 885
imp 946 7
imp 947 7
all 948
imp 949 7
imp 950 7
all 951
imp 952 7
imp 953 530
imp 954 7
imp 955 7
imp 197 956
imp 957 7
imp 958 7
all 959
imp 960 7
imp 961 7
all 962
imp 963 7
imp 734 964
all 965
imp 966 7
imp 930 967
imp 968 7
imp 969 7
imp 161 970
imp 971 7
imp 972 7
all 973
imp 974 7
imp 975 7
all 976
imp 977 7
s 34
* 979 31
* 979 83
+ 980 981
* 979 2
* 979 0
+ 983 984
* 979 11
+ 985 986
= 982 987
imp 988 7
imp 978 989
imp 990 7
imp 991 7
imp 918 992
imp 993 7
imp 994 7
imp 715 995
imp 996 7
imp 997 7
imp 677 998
imp 999 7
imp 1000 7
imp 661 1001
imp 1002 7
imp 1003 7
imp 646 1004
imp 1005 7
imp 1006 7
all 1007
imp 1008 7
imp 1009 7
all 1010
imp 1011 7
imp 1012 7
all 1013
imp 1014 7
imp 1015 7
all 1016
imp 1017 7
imp 1018 7
all 1019
imp 1020 7
imp 1021 7
all 1022
imp 1023 7
imp 1024 7
all 1025
imp 1026 7
imp 1027 7
all 1028
imp 1029 7
imp 1030 7
all 1031
imp 1032 7
all 1033"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernConvLinked.target = (.imp Peanlib.BernTraceFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.BernTraceFormal.fullTarget fullTarget) := terminalExact ▸ BernConvLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.BernTraceFormal.fullTarget)
    Peanlib.BernTraceFormal.fullPA.2.1 h0 Peanlib.BernTraceFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernConvFormal
#print axioms Peanlib.BernConvFormal.fullTargetExact
#print axioms Peanlib.BernConvFormal.fullDerivation
#print axioms Peanlib.BernConvFormal.fullPA
#print axioms Peanlib.BernConvFormal.exportedNegative
