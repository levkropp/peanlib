import Replay
import FaulPositiveDiscreteDifferenceLinked
import FaulPmRowsTotalLinked
import FaulPmColsTotalLinked
import FaulPmRowsDifferenceFormal
import FaulPmFubiniFormal
import FaulPositiveColsDifferenceFormal
namespace Peanlib.FaulPositiveDiscreteDifferenceFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulPositiveDiscreteDifferenceLinked.target)))))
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
* 20 0
+ 1 416
= 13 417
imp 415 418
imp 354 419
imp 9 420
all 421
all 422
all 423
v n7
s 425
+ 426 1
s 91
* 428 13
s 429
= 427 430
imp 431 6
all 432
imp 433 6
* 1 430
+ 435 425
= 20 436
imp 437 6
all 438
imp 439 6
imp 440 6
imp 434 441
imp 442 6
= 49 202
imp 444 6
all 445
imp 446 6
+ 425 1
v n17
s 449
= 448 450
imp 451 6
all 452
imp 453 6
+ 50 0
= 455 166
imp 454 456
+ 450 1
= 458 425
imp 459 6
all 460
imp 461 6
= 0 10
imp 462 463
imp 464 6
imp 457 465
imp 466 6
v n20
* 426 468
s 469
= 237 470
imp 471 6
all 472
imp 473 6
v n21
* 1 470
+ 476 0
= 475 477
imp 478 6
all 479
imp 480 6
imp 481 6
imp 474 482
imp 483 6
s 450
+ 485 1
= 486 425
imp 487 6
all 488
imp 489 6
= 13 10
imp 490 491
+ 90 0
s 468
= 493 494
v n25
s 496
= 56 497
imp 498 6
all 499
imp 500 6
imp 501 161
all 502
all 503
v n23
s 505
s 506
* 507 13
s 508
= 165 509
imp 510 6
all 511
imp 512 6
* 1 509
+ 514 3
= 20 515
imp 516 6
all 517
imp 518 6
imp 519 6
imp 513 520
imp 521 6
imp 522 6
imp 504 523
imp 524 6
imp 525 6
imp 121 526
imp 527 6
imp 528 6
all 529
imp 530 6
imp 531 6
all 532
imp 533 6
= 56 73
imp 535 6
all 536
imp 537 6
imp 538 161
all 539
all 540
s 106
* 542 13
s 543
= 32 544
imp 545 6
all 546
imp 547 6
* 1 544
+ 549 30
= 20 550
imp 551 6
all 552
imp 553 6
imp 554 6
imp 548 555
imp 556 6
imp 557 6
imp 541 558
imp 559 6
imp 560 6
imp 121 561
imp 562 6
imp 563 6
all 564
imp 565 6
imp 566 6
all 567
imp 568 6
* 266 3
= 570 20
imp 571 6
imp 265 572
imp 573 6
imp 574 6
imp 569 575
imp 576 6
imp 577 6
imp 534 578
imp 579 6
imp 580 6
imp 495 581
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 6
all 590
imp 591 6
imp 592 6
all 593
imp 594 6
imp 454 595
imp 596 6
imp 492 597
imp 598 6
v n19
* 13 600
s 601
+ 602 1
= 603 147
imp 604 6
all 605
imp 606 6
+ 152 601
= 30 608
imp 609 6
all 610
imp 611 6
imp 612 6
imp 607 613
imp 614 6
imp 141 615
imp 233 616
all 617
all 618
imp 619 254
imp 620 6
imp 621 6
imp 121 622
imp 623 6
imp 624 6
all 625
imp 626 6
imp 627 6
all 628
imp 629 6
* 20 13
* 631 1
= 30 632
imp 633 6
imp 630 634
imp 635 6
imp 636 6
imp 599 637
imp 638 6
imp 639 6
imp 484 640
imp 641 6
imp 642 6
imp 467 643
imp 644 6
imp 645 6
all 646
imp 647 6
imp 648 6
all 649
imp 650 6
imp 651 6
all 652
imp 653 6
imp 654 6
all 655
imp 656 6
imp 657 329
imp 658 6
imp 659 6
imp 72 660
imp 661 6
imp 662 6
all 663
imp 664 6
imp 665 6
all 666
imp 667 6
imp 447 668
all 669
imp 670 6
imp 443 671
imp 672 6
imp 673 6
imp 29 674
imp 675 6
imp 676 6
all 677
imp 678 6
imp 679 6
all 680
imp 681 6
+ 238 1
= 683 430
imp 684 6
all 685
imp 686 6
+ 435 50
= 20 688
imp 689 6
all 690
imp 691 6
imp 692 6
imp 687 693
imp 694 6
* 426 122
s 696
= 237 697
imp 698 6
all 699
imp 700 6
* 1 697
+ 702 0
= 600 703
imp 704 6
all 705
imp 706 6
imp 707 6
imp 701 708
imp 709 6
imp 710 640
imp 711 6
imp 712 6
imp 467 713
imp 714 6
imp 715 6
all 716
imp 717 6
imp 718 6
all 719
imp 720 6
imp 721 6
all 722
imp 723 6
imp 724 6
all 725
imp 726 6
imp 727 329
imp 728 6
imp 729 6
imp 72 730
imp 731 6
imp 732 6
all 733
imp 734 6
imp 735 6
all 736
imp 737 6
imp 447 738
all 739
imp 740 6
imp 695 741
imp 742 6
imp 743 6
imp 29 744
imp 745 6
imp 746 6
all 747
imp 748 6
imp 749 6
all 750
imp 751 6
= 165 430
imp 753 6
all 754
imp 755 6
+ 435 3
= 20 757
imp 758 6
all 759
imp 760 6
imp 761 6
imp 756 762
imp 763 6
s 600
* 13 765
s 766
+ 767 1
= 768 147
imp 769 6
all 770
imp 771 6
+ 152 766
= 30 773
imp 774 6
all 775
imp 776 6
imp 777 6
imp 772 778
imp 779 6
imp 141 780
imp 233 781
all 782
all 783
imp 784 254
imp 785 6
imp 786 6
imp 121 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
imp 795 634
imp 796 6
imp 797 6
imp 599 798
imp 799 6
imp 800 6
imp 484 801
imp 802 6
imp 803 6
imp 467 804
imp 805 6
imp 806 6
all 807
imp 808 6
imp 809 6
all 810
imp 811 6
imp 812 6
all 813
imp 814 6
imp 815 6
all 816
imp 817 6
imp 818 329
imp 819 6
imp 820 6
imp 72 821
imp 822 6
imp 823 6
all 824
imp 825 6
imp 826 6
all 827
imp 828 6
imp 447 829
all 830
imp 831 6
imp 764 832
imp 833 6
imp 834 6
imp 29 835
imp 836 6
imp 837 6
all 838
imp 839 6
imp 840 6
all 841
imp 842 6
= 32 430
imp 844 6
all 845
imp 846 6
+ 435 30
= 20 848
imp 849 6
all 850
imp 851 6
imp 852 6
imp 847 853
imp 854 6
imp 710 801
imp 856 6
imp 857 6
imp 467 858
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
imp 869 6
all 870
imp 871 6
imp 872 329
imp 873 6
imp 874 6
imp 72 875
imp 876 6
imp 877 6
all 878
imp 879 6
imp 880 6
all 881
imp 882 6
imp 447 883
all 884
imp 885 6
imp 855 886
imp 887 6
imp 888 6
imp 29 889
imp 890 6
imp 891 6
all 892
imp 893 6
imp 894 6
all 895
imp 896 6
v n12
= 56 898
imp 899 6
all 900
imp 901 6
* 13 91
s 903
+ 904 1
= 905 147
imp 906 6
all 907
imp 908 6
+ 152 903
= 30 910
imp 911 6
all 912
imp 913 6
imp 914 6
imp 909 915
imp 916 6
imp 141 917
imp 902 918
all 919
all 920
* 91 13
s 922
= 237 923
imp 924 6
all 925
imp 926 6
* 1 923
+ 928 0
= 20 929
imp 930 6
all 931
imp 932 6
imp 933 6
imp 927 934
imp 935 6
imp 936 6
imp 921 937
imp 938 6
imp 939 6
imp 121 940
imp 941 6
imp 942 6
all 943
imp 944 6
imp 945 6
all 946
imp 947 6
+ 20 0
+ 13 30
* 426 50
* 951 1
+ 950 952
= 949 953
imp 948 954
imp 897 955
imp 843 956
imp 752 957
imp 682 958
all 959
all 960
all 961
all 962
all 963
all 964
imp 424 965
all 966
all 967
all 968
all 969
all 970
all 971"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulPositiveDiscreteDifferenceLinked.target = (.imp FaulPmRowsTotalLinked.target (.imp FaulPmColsTotalLinked.target (.imp Peanlib.FaulPmRowsDifferenceFormal.fullTarget (.imp Peanlib.FaulPmFubiniFormal.fullTarget (.imp Peanlib.FaulPositiveColsDifferenceFormal.fullTarget fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulPmRowsTotalLinked.target (.imp FaulPmColsTotalLinked.target (.imp Peanlib.FaulPmRowsDifferenceFormal.fullTarget (.imp Peanlib.FaulPmFubiniFormal.fullTarget (.imp Peanlib.FaulPositiveColsDifferenceFormal.fullTarget fullTarget))))) := terminalExact ▸ FaulPositiveDiscreteDifferenceLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulPmRowsTotalLinked.target)
    FaulPmRowsTotalLinked.paProof.2.1 h0 FaulPmRowsTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulPmColsTotalLinked.target)
    FaulPmColsTotalLinked.paProof.2.1 h1 FaulPmColsTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulPmRowsDifferenceFormal.fullTarget)
    Peanlib.FaulPmRowsDifferenceFormal.fullPA.2.1 h2 Peanlib.FaulPmRowsDifferenceFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulPmFubiniFormal.fullTarget)
    Peanlib.FaulPmFubiniFormal.fullPA.2.1 h3 Peanlib.FaulPmFubiniFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := Peanlib.FaulPositiveColsDifferenceFormal.fullTarget)
    Peanlib.FaulPositiveColsDifferenceFormal.fullPA.2.1 h4 Peanlib.FaulPositiveColsDifferenceFormal.fullDerivation
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulPositiveDiscreteDifferenceFormal
#print axioms Peanlib.FaulPositiveDiscreteDifferenceFormal.fullTargetExact
#print axioms Peanlib.FaulPositiveDiscreteDifferenceFormal.fullDerivation
#print axioms Peanlib.FaulPositiveDiscreteDifferenceFormal.fullPA
#print axioms Peanlib.FaulPositiveDiscreteDifferenceFormal.exportedNegative
