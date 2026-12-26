import Replay
import FaulDiscreteDifferenceLinked
import FaulPmRowsTotalLinked
import FaulPmColsTotalLinked
import FaulPmRowsDifferenceFormal
import FaulPmFubiniFormal
import FaulPmColsDifferenceFormal
namespace Peanlib.FaulDiscreteDifferenceFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulDiscreteDifferenceLinked.target)))))
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n0
+ 0 1
v n5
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
* 4 13
s 33
= 32 34
imp 35 6
all 36
imp 37 6
* 1 34
+ 39 30
= 20 40
imp 41 6
all 42
imp 43 6
imp 44 6
imp 38 45
imp 46 6
s 13
+ 48 1
v n6
= 49 50
imp 51 6
all 52
imp 53 6
s 20
+ 55 1
s 0
* 57 30
s 58
= 56 59
imp 60 6
all 61
imp 62 6
* 1 59
+ 64 20
= 3 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 63 70
imp 71 6
v n15
* 4 73
s 74
= 56 75
imp 76 6
all 77
imp 78 6
v n16
* 1 75
+ 81 20
= 80 82
imp 83 6
all 84
imp 85 6
imp 86 6
imp 79 87
imp 88 6
v n10
s 90
+ 91 1
= 92 3
imp 93 6
all 94
imp 95 6
= 1 10
imp 96 97
+ 3 1
= 99 90
imp 100 6
all 101
imp 102 6
v n8
+ 104 0
v n13
= 105 106
s 11
+ 108 1
= 109 15
imp 110 6
all 111
imp 112 6
+ 21 11
= 20 114
imp 115 6
all 116
imp 117 6
imp 118 6
imp 113 119
imp 120 6
v n18
= 56 122
imp 123 6
all 124
imp 125 6
* 55 0
s 127
= 49 128
imp 129 6
all 130
imp 131 6
* 1 128
+ 133 13
= 30 134
imp 135 6
all 136
imp 137 6
imp 138 6
imp 132 139
imp 140 6
* 55 13
s 142
+ 143 1
s 55
* 145 0
s 146
= 144 147
imp 148 6
all 149
imp 150 6
* 1 147
+ 152 142
= 30 153
imp 154 6
all 155
imp 156 6
imp 157 6
imp 151 158
imp 159 6
imp 141 160
imp 126 161
all 162
all 163
+ 4 1
s 80
* 166 13
s 167
= 165 168
imp 169 6
all 170
imp 171 6
* 1 168
+ 173 3
= 20 174
imp 175 6
all 176
imp 177 6
imp 178 6
imp 172 179
imp 180 6
imp 181 6
imp 164 182
imp 183 6
imp 184 6
imp 121 185
imp 186 6
imp 187 6
all 188
imp 189 6
imp 190 6
all 191
imp 192 6
= 56 106
imp 194 6
all 195
imp 196 6
imp 197 161
all 198
all 199
v n11
s 201
* 202 13
s 203
= 32 204
imp 205 6
all 206
imp 207 6
* 1 204
+ 209 30
= 20 210
imp 211 6
all 212
imp 213 6
imp 214 6
imp 208 215
imp 216 6
imp 217 6
imp 200 218
imp 219 6
imp 220 6
imp 121 221
imp 222 6
imp 223 6
all 224
imp 225 6
imp 226 6
all 227
imp 228 6
= 56 104
imp 230 6
all 231
imp 232 6
imp 233 161
all 234
all 235
+ 57 1
s 50
* 238 13
s 239
= 237 240
imp 241 6
all 242
imp 243 6
* 1 240
+ 245 0
= 20 246
imp 247 6
all 248
imp 249 6
imp 250 6
imp 244 251
imp 252 6
imp 253 6
imp 236 254
imp 255 6
imp 256 6
imp 121 257
imp 258 6
imp 259 6
all 260
imp 261 6
imp 262 6
all 263
imp 264 6
* 13 1
* 266 30
= 267 20
imp 268 6
imp 265 269
imp 270 6
imp 271 6
imp 229 272
imp 273 6
imp 274 6
imp 193 275
imp 276 6
imp 277 6
imp 107 278
imp 279 6
imp 280 6
all 281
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
imp 103 292
imp 293 6
imp 98 294
imp 295 6
= 20 266
imp 297 6
imp 296 298
imp 299 6
imp 300 6
imp 89 301
imp 302 6
imp 303 6
all 304
imp 305 6
imp 306 6
all 307
imp 308 6
+ 20 13
s 310
+ 311 1
s 57
* 313 30
s 314
= 312 315
imp 316 6
all 317
imp 318 6
* 1 315
+ 320 310
= 3 321
imp 322 6
all 323
imp 324 6
imp 325 6
imp 319 326
imp 327 6
imp 328 6
imp 309 329
imp 330 6
imp 331 6
imp 72 332
imp 333 6
imp 334 6
all 335
imp 336 6
imp 337 6
all 338
imp 339 6
imp 54 340
all 341
imp 342 6
imp 47 343
imp 344 6
imp 345 6
imp 29 346
imp 347 6
imp 348 6
all 349
imp 350 6
imp 351 6
all 352
imp 353 6
= 237 34
imp 355 6
all 356
imp 357 6
+ 39 0
= 20 359
imp 360 6
all 361
imp 362 6
imp 363 6
imp 358 364
imp 365 6
* 4 106
s 367
= 56 368
imp 369 6
all 370
imp 371 6
v n14
* 1 368
+ 374 20
= 373 375
imp 376 6
all 377
imp 378 6
imp 379 6
imp 372 380
imp 381 6
imp 382 301
imp 383 6
imp 384 6
all 385
imp 386 6
imp 387 6
all 388
imp 389 6
imp 390 329
imp 391 6
imp 392 6
imp 72 393
imp 394 6
imp 395 6
all 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 54 401
all 402
imp 403 6
imp 366 404
imp 405 6
imp 406 6
imp 29 407
imp 408 6
imp 409 6
all 410
imp 411 6
imp 412 6
all 413
imp 414 6
= 20 11
+ 1 0
= 13 417
imp 416 418
imp 416 6
= 13 1
imp 420 421
imp 422 6
imp 419 423
imp 424 6
imp 415 425
imp 354 426
imp 9 427
all 428
all 429
all 430
v n7
s 432
+ 433 1
s 91
* 435 13
s 436
= 434 437
imp 438 6
all 439
imp 440 6
* 1 437
+ 442 432
= 20 443
imp 444 6
all 445
imp 446 6
imp 447 6
imp 441 448
imp 449 6
= 49 202
imp 451 6
all 452
imp 453 6
+ 432 1
v n17
s 456
= 455 457
imp 458 6
all 459
imp 460 6
+ 50 0
= 462 166
imp 461 463
+ 457 1
= 465 432
imp 466 6
all 467
imp 468 6
= 0 10
imp 469 470
imp 471 6
imp 464 472
imp 473 6
v n20
* 433 475
s 476
= 237 477
imp 478 6
all 479
imp 480 6
v n21
* 1 477
+ 483 0
= 482 484
imp 485 6
all 486
imp 487 6
imp 488 6
imp 481 489
imp 490 6
s 457
+ 492 1
= 493 432
imp 494 6
all 495
imp 496 6
= 13 10
imp 497 498
+ 90 0
s 475
= 500 501
v n25
s 503
= 56 504
imp 505 6
all 506
imp 507 6
imp 508 161
all 509
all 510
v n23
s 512
s 513
* 514 13
s 515
= 165 516
imp 517 6
all 518
imp 519 6
* 1 516
+ 521 3
= 20 522
imp 523 6
all 524
imp 525 6
imp 526 6
imp 520 527
imp 528 6
imp 529 6
imp 511 530
imp 531 6
imp 532 6
imp 121 533
imp 534 6
imp 535 6
all 536
imp 537 6
imp 538 6
all 539
imp 540 6
= 56 73
imp 542 6
all 543
imp 544 6
imp 545 161
all 546
all 547
s 106
* 549 13
s 550
= 32 551
imp 552 6
all 553
imp 554 6
* 1 551
+ 556 30
= 20 557
imp 558 6
all 559
imp 560 6
imp 561 6
imp 555 562
imp 563 6
imp 564 6
imp 548 565
imp 566 6
imp 567 6
imp 121 568
imp 569 6
imp 570 6
all 571
imp 572 6
imp 573 6
all 574
imp 575 6
* 266 3
= 577 20
imp 578 6
imp 265 579
imp 580 6
imp 581 6
imp 576 582
imp 583 6
imp 584 6
imp 541 585
imp 586 6
imp 587 6
imp 502 588
imp 589 6
imp 590 6
all 591
imp 592 6
imp 593 6
all 594
imp 595 6
imp 596 6
all 597
imp 598 6
imp 599 6
all 600
imp 601 6
imp 461 602
imp 603 6
imp 499 604
imp 605 6
v n19
* 13 607
s 608
+ 609 1
= 610 147
imp 611 6
all 612
imp 613 6
+ 152 608
= 30 615
imp 616 6
all 617
imp 618 6
imp 619 6
imp 614 620
imp 621 6
imp 141 622
imp 233 623
all 624
all 625
imp 626 254
imp 627 6
imp 628 6
imp 121 629
imp 630 6
imp 631 6
all 632
imp 633 6
imp 634 6
all 635
imp 636 6
* 20 13
* 638 1
= 30 639
imp 640 6
imp 637 641
imp 642 6
imp 643 6
imp 606 644
imp 645 6
imp 646 6
imp 491 647
imp 648 6
imp 649 6
imp 474 650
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
imp 661 6
all 662
imp 663 6
imp 664 329
imp 665 6
imp 666 6
imp 72 667
imp 668 6
imp 669 6
all 670
imp 671 6
imp 672 6
all 673
imp 674 6
imp 454 675
all 676
imp 677 6
imp 450 678
imp 679 6
imp 680 6
imp 29 681
imp 682 6
imp 683 6
all 684
imp 685 6
imp 686 6
all 687
imp 688 6
+ 238 1
= 690 437
imp 691 6
all 692
imp 693 6
+ 442 50
= 20 695
imp 696 6
all 697
imp 698 6
imp 699 6
imp 694 700
imp 701 6
* 433 122
s 703
= 237 704
imp 705 6
all 706
imp 707 6
* 1 704
+ 709 0
= 607 710
imp 711 6
all 712
imp 713 6
imp 714 6
imp 708 715
imp 716 6
imp 717 647
imp 718 6
imp 719 6
imp 474 720
imp 721 6
imp 722 6
all 723
imp 724 6
imp 725 6
all 726
imp 727 6
imp 728 6
all 729
imp 730 6
imp 731 6
all 732
imp 733 6
imp 734 329
imp 735 6
imp 736 6
imp 72 737
imp 738 6
imp 739 6
all 740
imp 741 6
imp 742 6
all 743
imp 744 6
imp 454 745
all 746
imp 747 6
imp 702 748
imp 749 6
imp 750 6
imp 29 751
imp 752 6
imp 753 6
all 754
imp 755 6
imp 756 6
all 757
imp 758 6
= 165 437
imp 760 6
all 761
imp 762 6
+ 442 3
= 20 764
imp 765 6
all 766
imp 767 6
imp 768 6
imp 763 769
imp 770 6
s 607
* 13 772
s 773
+ 774 1
= 775 147
imp 776 6
all 777
imp 778 6
+ 152 773
= 30 780
imp 781 6
all 782
imp 783 6
imp 784 6
imp 779 785
imp 786 6
imp 141 787
imp 233 788
all 789
all 790
imp 791 254
imp 792 6
imp 793 6
imp 121 794
imp 795 6
imp 796 6
all 797
imp 798 6
imp 799 6
all 800
imp 801 6
imp 802 641
imp 803 6
imp 804 6
imp 606 805
imp 806 6
imp 807 6
imp 491 808
imp 809 6
imp 810 6
imp 474 811
imp 812 6
imp 813 6
all 814
imp 815 6
imp 816 6
all 817
imp 818 6
imp 819 6
all 820
imp 821 6
imp 822 6
all 823
imp 824 6
imp 825 329
imp 826 6
imp 827 6
imp 72 828
imp 829 6
imp 830 6
all 831
imp 832 6
imp 833 6
all 834
imp 835 6
imp 454 836
all 837
imp 838 6
imp 771 839
imp 840 6
imp 841 6
imp 29 842
imp 843 6
imp 844 6
all 845
imp 846 6
imp 847 6
all 848
imp 849 6
= 32 437
imp 851 6
all 852
imp 853 6
+ 442 30
= 20 855
imp 856 6
all 857
imp 858 6
imp 859 6
imp 854 860
imp 861 6
imp 717 808
imp 863 6
imp 864 6
imp 474 865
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
imp 876 6
all 877
imp 878 6
imp 879 329
imp 880 6
imp 881 6
imp 72 882
imp 883 6
imp 884 6
all 885
imp 886 6
imp 887 6
all 888
imp 889 6
imp 454 890
all 891
imp 892 6
imp 862 893
imp 894 6
imp 895 6
imp 29 896
imp 897 6
imp 898 6
all 899
imp 900 6
imp 901 6
all 902
imp 903 6
v n12
= 56 905
imp 906 6
all 907
imp 908 6
* 13 90
s 910
+ 911 1
= 912 147
imp 913 6
all 914
imp 915 6
+ 152 910
= 30 917
imp 918 6
all 919
imp 920 6
imp 921 6
imp 916 922
imp 923 6
imp 141 924
imp 909 925
all 926
all 927
* 91 13
s 929
= 237 930
imp 931 6
all 932
imp 933 6
* 1 930
+ 935 0
= 20 936
imp 937 6
all 938
imp 939 6
imp 940 6
imp 934 941
imp 942 6
imp 943 6
imp 928 944
imp 945 6
imp 946 6
imp 121 947
imp 948 6
imp 949 6
all 950
imp 951 6
imp 952 6
all 953
imp 954 6
+ 20 0
+ 13 30
* 433 50
* 958 1
+ 957 959
= 956 960
imp 955 961
imp 904 962
imp 850 963
imp 759 964
imp 689 965
all 966
all 967
all 968
all 969
all 970
all 971
imp 431 972
all 973
all 974
all 975
all 976
all 977
all 978"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulDiscreteDifferenceLinked.target = (.imp FaulPmRowsTotalLinked.target (.imp FaulPmColsTotalLinked.target (.imp Peanlib.FaulPmRowsDifferenceFormal.fullTarget (.imp Peanlib.FaulPmFubiniFormal.fullTarget (.imp Peanlib.FaulPmColsDifferenceFormal.fullTarget fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulPmRowsTotalLinked.target (.imp FaulPmColsTotalLinked.target (.imp Peanlib.FaulPmRowsDifferenceFormal.fullTarget (.imp Peanlib.FaulPmFubiniFormal.fullTarget (.imp Peanlib.FaulPmColsDifferenceFormal.fullTarget fullTarget))))) := terminalExact ▸ FaulDiscreteDifferenceLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulPmRowsTotalLinked.target)
    FaulPmRowsTotalLinked.paProof.2.1 h0 FaulPmRowsTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulPmColsTotalLinked.target)
    FaulPmColsTotalLinked.paProof.2.1 h1 FaulPmColsTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulPmRowsDifferenceFormal.fullTarget)
    Peanlib.FaulPmRowsDifferenceFormal.fullPA.2.1 h2 Peanlib.FaulPmRowsDifferenceFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulPmFubiniFormal.fullTarget)
    Peanlib.FaulPmFubiniFormal.fullPA.2.1 h3 Peanlib.FaulPmFubiniFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := Peanlib.FaulPmColsDifferenceFormal.fullTarget)
    Peanlib.FaulPmColsDifferenceFormal.fullPA.2.1 h4 Peanlib.FaulPmColsDifferenceFormal.fullDerivation
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulDiscreteDifferenceFormal
#print axioms Peanlib.FaulDiscreteDifferenceFormal.fullTargetExact
#print axioms Peanlib.FaulDiscreteDifferenceFormal.fullDerivation
#print axioms Peanlib.FaulDiscreteDifferenceFormal.fullPA
#print axioms Peanlib.FaulDiscreteDifferenceFormal.exportedNegative
