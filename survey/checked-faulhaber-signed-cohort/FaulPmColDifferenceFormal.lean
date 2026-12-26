import Replay
import FaulPmColDifferenceLinked
import FaulUniformTotalLinked
import FaulPmColTotalLinked
import FaulPmColTailLinked
import FaulPmColValueLinked
namespace Peanlib.FaulPmColDifferenceFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulPmColDifferenceLinked.target))))
def expectedFullTarget : Form :=
  peanis_table% "v n6
s 0
v n0
+ 1 2
v n8
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n3
+ 11 2
v n11
s 13
= 12 14
imp 15 7
all 16
imp 17 7
z
s 19
+ 20 2
v n1
* 20 22
s 23
= 21 24
imp 25 7
all 26
imp 27 7
v n2
* 2 24
+ 30 19
= 29 31
imp 32 7
all 33
imp 34 7
imp 35 7
imp 28 36
imp 37 7
v n4
s 39
+ 40 2
v n5
s 42
* 43 22
s 44
= 41 45
imp 46 7
all 47
imp 48 7
* 2 45
+ 50 39
= 29 51
imp 52 7
all 53
imp 54 7
imp 55 7
imp 49 56
imp 57 7
s 22
+ 59 2
= 60 0
imp 61 7
all 62
imp 63 7
s 29
+ 65 2
s 11
* 67 39
s 68
= 66 69
imp 70 7
all 71
imp 72 7
* 2 69
+ 74 29
= 42 75
imp 76 7
all 77
imp 78 7
imp 79 7
imp 73 80
imp 81 7
v n21
* 43 83
s 84
= 66 85
imp 86 7
all 87
imp 88 7
v n22
* 2 85
+ 91 29
= 90 92
imp 93 7
all 94
imp 95 7
imp 96 7
imp 89 97
imp 98 7
v n10
s 100
+ 101 2
= 102 42
imp 103 7
all 104
imp 105 7
= 2 19
imp 106 107
+ 42 2
= 109 100
imp 110 7
all 111
imp 112 7
+ 4 11
v n13
= 114 115
s 20
+ 117 2
= 118 24
imp 119 7
all 120
imp 121 7
+ 30 20
= 29 123
imp 124 7
all 125
imp 126 7
imp 127 7
imp 122 128
imp 129 7
v n18
= 66 131
imp 132 7
all 133
imp 134 7
* 65 11
s 136
= 60 137
imp 138 7
all 139
imp 140 7
* 2 137
+ 142 22
= 39 143
imp 144 7
all 145
imp 146 7
imp 147 7
imp 141 148
imp 149 7
* 65 22
s 151
+ 152 2
s 65
* 154 11
s 155
= 153 156
imp 157 7
all 158
imp 159 7
* 2 156
+ 161 151
= 39 162
imp 163 7
all 164
imp 165 7
imp 166 7
imp 160 167
imp 168 7
imp 150 169
imp 135 170
all 171
all 172
+ 43 2
v n16
s 175
* 176 22
s 177
= 174 178
imp 179 7
all 180
imp 181 7
* 2 178
+ 183 42
= 29 184
imp 185 7
all 186
imp 187 7
imp 188 7
imp 182 189
imp 190 7
imp 191 7
imp 173 192
imp 193 7
imp 194 7
imp 130 195
imp 196 7
imp 197 7
all 198
imp 199 7
imp 200 7
all 201
imp 202 7
= 66 115
imp 204 7
all 205
imp 206 7
imp 207 170
all 208
all 209
* 14 22
s 211
= 41 212
imp 213 7
all 214
imp 215 7
* 2 212
+ 217 39
= 29 218
imp 219 7
all 220
imp 221 7
imp 222 7
imp 216 223
imp 224 7
imp 225 7
imp 210 226
imp 227 7
imp 228 7
imp 130 229
imp 230 7
imp 231 7
all 232
imp 233 7
imp 234 7
all 235
imp 236 7
= 66 4
imp 238 7
all 239
imp 240 7
imp 241 170
all 242
all 243
+ 67 2
* 1 22
s 246
= 245 247
imp 248 7
all 249
imp 250 7
* 2 247
+ 252 11
= 29 253
imp 254 7
all 255
imp 256 7
imp 257 7
imp 251 258
imp 259 7
imp 260 7
imp 244 261
imp 262 7
imp 263 7
imp 130 264
imp 265 7
imp 266 7
all 267
imp 268 7
imp 269 7
all 270
imp 271 7
* 22 2
* 273 39
= 274 29
imp 275 7
imp 272 276
imp 277 7
imp 278 7
imp 237 279
imp 280 7
imp 281 7
imp 203 282
imp 283 7
imp 284 7
imp 116 285
imp 286 7
imp 287 7
all 288
imp 289 7
imp 290 7
all 291
imp 292 7
imp 293 7
all 294
imp 295 7
imp 296 7
all 297
imp 298 7
imp 113 299
imp 300 7
imp 108 301
imp 302 7
= 29 273
imp 304 7
imp 303 305
imp 306 7
imp 307 7
imp 99 308
imp 309 7
imp 310 7
all 311
imp 312 7
imp 313 7
all 314
imp 315 7
+ 29 22
s 317
+ 318 2
s 67
* 320 39
s 321
= 319 322
imp 323 7
all 324
imp 325 7
* 2 322
+ 327 317
= 42 328
imp 329 7
all 330
imp 331 7
imp 332 7
imp 326 333
imp 334 7
imp 335 7
imp 316 336
imp 337 7
imp 338 7
imp 82 339
imp 340 7
imp 341 7
all 342
imp 343 7
imp 344 7
all 345
imp 346 7
imp 64 347
all 348
imp 349 7
imp 58 350
imp 351 7
imp 352 7
imp 38 353
imp 354 7
imp 355 7
all 356
imp 357 7
imp 358 7
all 359
imp 360 7
= 245 45
imp 362 7
all 363
imp 364 7
+ 50 11
= 29 366
imp 367 7
all 368
imp 369 7
imp 370 7
imp 365 371
imp 372 7
v n19
* 43 374
s 375
= 66 376
imp 377 7
all 378
imp 379 7
v n20
* 2 376
+ 382 29
= 381 383
imp 384 7
all 385
imp 386 7
imp 387 7
imp 380 388
imp 389 7
imp 390 308
imp 391 7
imp 392 7
all 393
imp 394 7
imp 395 7
all 396
imp 397 7
imp 398 336
imp 399 7
imp 400 7
imp 82 401
imp 402 7
imp 403 7
all 404
imp 405 7
imp 406 7
all 407
imp 408 7
imp 64 409
all 410
imp 411 7
imp 373 412
imp 413 7
imp 414 7
imp 38 415
imp 416 7
imp 417 7
all 418
imp 419 7
imp 420 7
all 421
imp 422 7
= 29 20
v n7
+ 2 425
= 22 426
imp 424 427
imp 424 7
= 22 2
imp 429 430
imp 431 7
imp 428 432
imp 433 7
imp 423 434
imp 361 435
imp 18 436
all 437
all 438
all 439
v n12
= 66 441
imp 442 7
all 443
imp 444 7
* 22 13
s 446
+ 447 2
= 448 156
imp 449 7
all 450
imp 451 7
+ 161 446
= 39 453
imp 454 7
all 455
imp 456 7
imp 457 7
imp 452 458
imp 459 7
imp 150 460
imp 445 461
all 462
all 463
* 101 22
s 465
= 3 466
imp 467 7
all 468
imp 469 7
* 2 466
+ 471 0
= 29 472
imp 473 7
all 474
imp 475 7
imp 476 7
imp 470 477
imp 478 7
imp 479 7
imp 464 480
imp 481 7
imp 482 7
imp 130 483
imp 484 7
imp 485 7
all 486
imp 487 7
imp 488 7
all 489
imp 490 7
= 42 425
s 425
* 493 39
* 494 11
= 2 495
imp 492 496
imp 492 7
imp 498 107
imp 499 7
imp 497 500
imp 501 7
s 101
* 503 22
s 504
= 174 505
imp 506 7
all 507
imp 508 7
* 2 505
+ 510 42
= 29 511
imp 512 7
all 513
imp 514 7
imp 515 7
imp 509 516
imp 517 7
= 60 14
imp 519 7
all 520
imp 521 7
+ 11 13
s 523
+ 524 2
s 115
= 525 526
imp 527 7
all 528
imp 529 7
+ 4 2
s 131
= 531 532
imp 533 7
all 534
imp 535 7
+ 425 39
v n17
s 538
= 537 539
imp 536 540
+ 532 2
= 542 4
imp 543 7
all 544
imp 545 7
= 39 19
imp 546 547
imp 548 7
imp 541 549
imp 550 7
s 532
+ 552 2
= 553 4
imp 554 7
all 555
imp 556 7
= 11 19
imp 557 558
+ 13 11
s 83
= 560 561
v n26
s 563
= 66 564
imp 565 7
all 566
imp 567 7
imp 568 170
all 569
all 570
v n24
s 572
s 573
* 574 22
s 575
= 174 576
imp 577 7
all 578
imp 579 7
* 2 576
+ 581 42
= 29 582
imp 583 7
all 584
imp 585 7
imp 586 7
imp 580 587
imp 588 7
imp 589 7
imp 571 590
imp 591 7
imp 592 7
imp 130 593
imp 594 7
imp 595 7
all 596
imp 597 7
imp 598 7
all 599
imp 600 7
= 66 175
imp 602 7
all 603
imp 604 7
imp 605 170
all 606
all 607
v n14
s 609
* 610 22
s 611
= 41 612
imp 613 7
all 614
imp 615 7
* 2 612
+ 617 39
= 29 618
imp 619 7
all 620
imp 621 7
imp 622 7
imp 616 623
imp 624 7
imp 625 7
imp 608 626
imp 627 7
imp 628 7
imp 130 629
imp 630 7
imp 631 7
all 632
imp 633 7
imp 634 7
all 635
imp 636 7
* 273 425
= 638 29
imp 639 7
imp 272 640
imp 641 7
imp 642 7
imp 637 643
imp 644 7
imp 645 7
imp 601 646
imp 647 7
imp 648 7
imp 562 649
imp 650 7
imp 651 7
all 652
imp 653 7
imp 654 7
all 655
imp 656 7
imp 657 7
all 658
imp 659 7
imp 660 7
all 661
imp 662 7
imp 536 663
imp 664 7
imp 559 665
imp 666 7
= 174 175
imp 668 7
all 669
imp 670 7
= 29 19
imp 671 672
+ 175 2
= 674 42
imp 675 7
all 676
imp 677 7
+ 374 11
= 679 4
= 174 212
imp 681 7
all 682
imp 683 7
+ 217 42
= 29 685
imp 686 7
all 687
imp 688 7
imp 689 7
imp 684 690
imp 691 7
imp 692 7
imp 210 693
imp 694 7
imp 695 7
imp 130 696
imp 697 7
imp 698 7
all 699
imp 700 7
imp 701 7
all 702
imp 703 7
= 66 572
imp 705 7
all 706
imp 707 7
imp 708 170
all 709
all 710
s 90
* 712 22
s 713
= 41 714
imp 715 7
all 716
imp 717 7
* 2 714
+ 719 39
= 29 720
imp 721 7
all 722
imp 723 7
imp 724 7
imp 718 725
imp 726 7
imp 727 7
imp 711 728
imp 729 7
imp 730 7
imp 130 731
imp 732 7
imp 733 7
all 734
imp 735 7
imp 736 7
all 737
imp 738 7
* 273 0
= 740 29
imp 741 7
imp 272 742
imp 743 7
imp 744 7
imp 739 745
imp 746 7
imp 747 7
imp 704 748
imp 749 7
imp 750 7
imp 680 751
imp 752 7
imp 753 7
all 754
imp 755 7
imp 756 7
all 757
imp 758 7
imp 759 7
all 760
imp 761 7
imp 762 7
all 763
imp 764 7
imp 678 765
imp 766 7
imp 673 767
imp 768 7
= 66 381
imp 770 7
all 771
imp 772 7
* 22 83
s 774
+ 775 2
= 776 156
imp 777 7
all 778
imp 779 7
+ 161 774
= 39 781
imp 782 7
all 783
imp 784 7
imp 785 7
imp 780 786
imp 787 7
imp 150 788
imp 773 789
all 790
all 791
* 532 22
s 793
= 41 794
imp 795 7
all 796
imp 797 7
* 2 794
+ 799 39
= 29 800
imp 801 7
all 802
imp 803 7
imp 804 7
imp 798 805
imp 806 7
imp 807 7
imp 792 808
imp 809 7
imp 810 7
imp 130 811
imp 812 7
imp 813 7
all 814
imp 815 7
imp 816 7
all 817
imp 818 7
* 5 83
s 820
= 60 821
imp 822 7
all 823
imp 824 7
* 2 821
+ 826 22
= 90 827
imp 828 7
all 829
imp 830 7
imp 831 7
imp 825 832
imp 833 7
* 11 29
* 835 22
* 836 2
= 42 837
imp 838 7
imp 834 839
imp 840 7
imp 841 7
imp 819 842
imp 843 7
imp 844 7
imp 769 845
imp 846 7
imp 847 7
imp 667 848
imp 849 7
imp 850 7
imp 551 851
imp 852 7
imp 853 7
all 854
imp 855 7
imp 856 7
all 857
imp 858 7
imp 859 7
all 860
imp 861 7
imp 862 7
all 863
imp 864 7
imp 865 7
all 866
imp 867 7
imp 530 868
imp 530 7
imp 870 107
imp 871 7
imp 869 872
imp 873 7
imp 874 336
imp 875 7
imp 876 7
imp 82 877
imp 878 7
imp 879 7
all 880
imp 881 7
imp 882 7
all 883
imp 884 7
imp 522 885
all 886
imp 887 7
imp 518 888
imp 889 7
imp 890 7
imp 38 891
imp 892 7
imp 893 7
all 894
imp 895 7
imp 896 7
all 897
imp 898 7
= 41 505
imp 900 7
all 901
imp 902 7
+ 510 39
= 29 904
imp 905 7
all 906
imp 907 7
imp 908 7
imp 903 909
imp 910 7
* 5 374
s 912
= 60 913
imp 914 7
all 915
imp 916 7
* 2 913
+ 918 22
= 381 919
imp 920 7
all 921
imp 922 7
imp 923 7
imp 917 924
imp 925 7
imp 926 839
imp 927 7
imp 928 7
imp 819 929
imp 930 7
imp 931 7
imp 769 932
imp 933 7
imp 934 7
imp 667 935
imp 936 7
imp 937 7
imp 551 938
imp 939 7
imp 940 7
all 941
imp 942 7
imp 943 7
all 944
imp 945 7
imp 946 7
all 947
imp 948 7
imp 949 7
all 950
imp 951 7
imp 952 7
all 953
imp 954 7
imp 530 955
imp 956 872
imp 957 7
imp 958 336
imp 959 7
imp 960 7
imp 82 961
imp 962 7
imp 963 7
all 964
imp 965 7
imp 966 7
all 967
imp 968 7
imp 522 969
all 970
imp 971 7
imp 911 972
imp 973 7
imp 974 7
imp 38 975
imp 976 7
imp 977 7
all 978
imp 979 7
imp 980 7
all 981
imp 982 7
+ 22 2
= 29 984
imp 983 985
imp 899 986
imp 502 987
imp 491 988
imp 440 989
imp 10 990
all 991
all 992
all 993
all 994
all 995
all 996
all 997
all 998
all 999
all 1000
all 1001
all 1002"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulPmColDifferenceLinked.target = (.imp FaulUniformTotalLinked.target (.imp FaulPmColTotalLinked.target (.imp FaulPmColTailLinked.target (.imp FaulPmColValueLinked.target fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformTotalLinked.target (.imp FaulPmColTotalLinked.target (.imp FaulPmColTailLinked.target (.imp FaulPmColValueLinked.target fullTarget)))) := terminalExact ▸ FaulPmColDifferenceLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformTotalLinked.target)
    FaulUniformTotalLinked.paProof.2.1 h0 FaulUniformTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulPmColTotalLinked.target)
    FaulPmColTotalLinked.paProof.2.1 h1 FaulPmColTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulPmColTailLinked.target)
    FaulPmColTailLinked.paProof.2.1 h2 FaulPmColTailLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := FaulPmColValueLinked.target)
    FaulPmColValueLinked.paProof.2.1 h3 FaulPmColValueLinked.paProof.2.2
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulPmColDifferenceFormal
#print axioms Peanlib.FaulPmColDifferenceFormal.fullTargetExact
#print axioms Peanlib.FaulPmColDifferenceFormal.fullDerivation
#print axioms Peanlib.FaulPmColDifferenceFormal.fullPA
#print axioms Peanlib.FaulPmColDifferenceFormal.exportedNegative
