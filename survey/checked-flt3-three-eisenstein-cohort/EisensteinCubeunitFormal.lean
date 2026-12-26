import Replay
import EisensteinCubeunitLinked
import EisensteinCubeMainFormal
import EisensteinGcdAppsFormal
import EisensteinCoprimeLinked
namespace Peanlib.EisensteinCubeunitFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (EisensteinCubeunitLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n7
v n3
* 0 1
v n6
v n2
* 3 4
+ 2 5
v n4
v n1
* 7 8
v n5
v n0
* 10 11
+ 9 12
+ 6 13
z
+ 14 15
* 3 1
* 0 4
+ 17 18
* 10 8
* 7 11
+ 20 21
+ 19 22
s 15
+ 23 24
= 16 25
* 0 8
* 3 11
+ 27 28
* 10 1
* 7 4
+ 30 31
+ 29 32
+ 33 13
+ 34 15
* 3 8
* 0 11
+ 36 37
* 7 1
* 10 4
+ 39 40
+ 38 41
+ 42 22
+ 43 15
= 35 44
bot
imp 45 46
imp 26 47
imp 48 46
imp 49 46
all 50
imp 51 46
imp 52 46
all 53
imp 54 46
imp 55 46
all 56
imp 57 46
imp 58 46
all 59
imp 60 46
imp 49 61
all 62
all 63
all 64
all 65
all 66
all 67
all 68
all 69
v n11
* 71 1
v n10
* 73 4
+ 72 74
v n8
* 76 8
v n9
* 78 11
+ 77 79
+ 75 80
+ 81 15
* 73 1
* 71 4
+ 83 84
* 78 8
* 76 11
+ 86 87
+ 85 88
+ 89 24
= 82 90
* 71 8
* 73 11
+ 92 93
* 78 1
* 76 4
+ 95 96
+ 94 97
+ 98 80
+ 99 15
* 73 8
* 71 11
+ 101 102
* 76 1
* 78 4
+ 104 105
+ 103 106
+ 107 88
+ 108 15
= 100 109
imp 110 46
imp 91 111
imp 112 46
imp 113 46
all 114
imp 115 46
imp 116 46
all 117
imp 118 46
imp 119 46
all 120
imp 121 46
imp 122 46
all 123
imp 124 46
* 71 0
* 73 3
+ 126 127
* 76 10
* 78 7
+ 129 130
+ 128 131
* 132 1
* 73 0
* 71 3
+ 134 135
* 78 10
* 76 7
+ 137 138
+ 136 139
* 140 4
+ 133 141
* 73 10
* 71 7
+ 143 144
* 76 0
* 78 3
+ 146 147
+ 145 148
+ 149 139
* 150 8
* 71 10
* 73 7
+ 152 153
* 78 0
* 76 3
+ 155 156
+ 154 157
+ 158 131
* 159 11
+ 151 160
+ 142 161
+ 162 15
* 140 1
* 132 4
+ 164 165
* 159 8
* 150 11
+ 167 168
+ 166 169
+ 170 24
= 163 171
* 132 8
* 140 11
+ 173 174
* 159 1
* 150 4
+ 176 177
+ 175 178
+ 179 161
+ 180 15
* 140 8
* 132 11
+ 182 183
* 150 1
* 159 4
+ 185 186
+ 184 187
+ 188 169
+ 189 15
= 181 190
imp 191 46
imp 172 192
imp 193 46
imp 194 46
all 195
imp 196 46
imp 197 46
all 198
imp 199 46
imp 200 46
all 201
imp 202 46
imp 203 46
all 204
imp 205 46
imp 61 206
imp 125 207
all 208
all 209
all 210
all 211
all 212
all 213
all 214
all 215
v n15
* 0 217
v n14
* 3 219
+ 218 220
v n13
* 7 222
v n12
* 10 224
+ 223 225
+ 221 226
* 1 71
* 4 73
+ 228 229
* 11 78
* 8 76
+ 231 232
+ 230 233
+ 227 234
+ 235 15
* 3 217
* 0 219
+ 237 238
* 10 222
* 7 224
+ 240 241
+ 239 242
* 4 71
* 1 73
+ 244 245
* 8 78
* 11 76
+ 247 248
+ 246 249
+ 243 250
+ 251 24
= 236 252
* 0 222
* 3 224
+ 254 255
* 10 217
* 7 219
+ 257 258
+ 256 259
+ 260 226
* 1 78
* 4 76
+ 262 263
* 8 71
* 11 73
+ 265 266
+ 264 267
+ 268 233
+ 261 269
+ 270 15
* 3 222
* 0 224
+ 272 273
* 7 217
* 10 219
+ 275 276
+ 274 277
+ 278 242
* 4 78
* 1 76
+ 280 281
* 11 71
* 8 73
+ 283 284
+ 282 285
+ 286 249
+ 279 287
+ 288 15
= 271 289
imp 290 46
imp 253 291
imp 292 46
imp 293 46
all 294
imp 295 46
imp 296 46
all 297
imp 298 46
imp 299 46
all 300
imp 301 46
imp 302 46
all 303
imp 304 46
imp 305 46
all 306
imp 307 46
imp 308 46
all 309
imp 310 46
imp 311 46
all 312
imp 313 46
imp 314 46
all 315
imp 316 46
imp 61 317
all 318
all 319
all 320
all 321
all 322
all 323
all 324
all 325
v n19
+ 327 15
v n18
+ 329 15
= 328 330
v n17
+ 332 15
v n16
+ 334 15
= 333 335
imp 336 46
imp 331 337
imp 338 46
imp 339 46
v n27
* 0 341
v n26
* 3 343
+ 342 344
v n25
* 7 346
v n24
* 10 348
+ 347 349
+ 345 350
v n23
* 1 352
v n22
* 4 354
+ 353 355
v n21
* 11 357
v n20
* 8 359
+ 358 360
+ 356 361
+ 351 362
+ 363 15
* 3 341
* 0 343
+ 365 366
* 10 346
* 7 348
+ 368 369
+ 367 370
* 4 352
* 1 354
+ 372 373
* 8 357
* 11 359
+ 375 376
+ 374 377
+ 371 378
+ 379 24
= 364 380
* 0 346
* 3 348
+ 382 383
* 10 341
* 7 343
+ 385 386
+ 384 387
+ 388 350
* 1 357
* 4 359
+ 390 391
* 8 352
* 11 354
+ 393 394
+ 392 395
+ 396 361
+ 389 397
+ 398 15
* 3 346
* 0 348
+ 400 401
* 7 341
* 10 343
+ 403 404
+ 402 405
+ 406 370
* 4 357
* 1 359
+ 408 409
* 11 352
* 8 354
+ 411 412
+ 410 413
+ 414 377
+ 407 415
+ 416 15
= 399 417
imp 418 46
imp 381 419
imp 420 46
imp 421 46
all 422
imp 423 46
imp 424 46
all 425
imp 426 46
imp 427 46
all 428
imp 429 46
imp 430 46
all 431
imp 432 46
imp 433 46
all 434
imp 435 46
imp 436 46
all 437
imp 438 46
imp 439 46
all 440
imp 441 46
imp 442 46
all 443
imp 444 46
* 217 217
* 219 219
+ 446 447
* 224 222
* 222 224
+ 449 450
+ 448 451
+ 452 4
* 219 217
* 217 219
+ 454 455
* 222 222
* 224 224
+ 457 458
+ 456 459
+ 460 1
= 453 461
* 217 222
* 219 224
+ 463 464
* 222 217
* 224 219
+ 466 467
+ 465 468
+ 469 451
+ 470 11
* 219 222
* 217 224
+ 472 473
* 224 217
* 222 219
+ 475 476
+ 474 477
+ 478 459
+ 479 8
= 471 480
imp 481 46
imp 462 482
imp 483 46
* 1 217
* 4 219
+ 485 486
* 11 222
* 8 224
+ 488 489
+ 487 490
+ 491 3
* 4 217
* 1 219
+ 493 494
* 8 222
* 11 224
+ 496 497
+ 495 498
+ 499 0
= 492 500
* 1 222
* 4 224
+ 502 503
* 8 217
* 11 219
+ 505 506
+ 504 507
+ 508 490
+ 509 7
* 4 222
* 1 224
+ 511 512
* 11 217
* 8 219
+ 514 515
+ 513 516
+ 517 498
+ 518 10
= 510 519
imp 520 46
imp 501 521
imp 522 46
imp 523 46
imp 484 524
imp 525 46
imp 526 46
all 527
imp 528 46
imp 529 46
all 530
imp 531 46
imp 532 46
all 533
imp 534 46
imp 535 46
all 536
imp 537 46
* 327 217
* 329 219
+ 539 540
* 334 222
* 332 224
+ 542 543
+ 541 544
+ 545 23
* 329 217
* 327 219
+ 547 548
* 332 222
* 334 224
+ 550 551
+ 549 552
+ 553 14
= 546 554
* 327 222
* 329 224
+ 556 557
* 332 217
* 334 219
+ 559 560
+ 558 561
+ 562 544
+ 563 43
* 329 222
* 327 224
+ 565 566
* 334 217
* 332 219
+ 568 569
+ 567 570
+ 571 552
+ 572 34
= 564 573
imp 574 46
imp 555 575
imp 576 46
+ 491 73
+ 499 71
= 578 579
+ 509 76
+ 518 78
= 581 582
imp 583 46
imp 580 584
imp 585 46
imp 586 46
imp 484 587
imp 588 46
imp 589 46
all 590
imp 591 46
imp 592 46
all 593
imp 594 46
imp 595 46
all 596
imp 597 46
imp 598 46
all 599
imp 600 46
v n30
+ 14 602
v n31
+ 23 604
= 603 605
v n28
+ 34 607
v n29
+ 43 609
= 608 610
imp 611 46
imp 606 612
imp 613 46
imp 614 46
imp 61 615
imp 616 46
imp 617 46
imp 601 618
imp 619 46
imp 620 46
all 621
imp 622 46
imp 623 46
all 624
imp 625 46
imp 626 46
all 627
imp 628 46
imp 629 46
all 630
imp 631 46
imp 632 46
all 633
imp 634 46
imp 635 46
all 636
imp 637 46
imp 638 46
all 639
imp 640 46
imp 641 46
all 642
imp 643 46
imp 644 46
all 645
imp 646 46
imp 647 46
all 648
imp 649 46
imp 650 46
all 651
imp 652 46
imp 653 46
all 654
imp 655 46
imp 577 656
imp 125 657
imp 538 658
imp 445 659
imp 340 660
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
all 671
all 672
all 673
all 674
all 675
all 676
all 677
all 678
all 679
all 680
+ 352 15
+ 354 15
= 682 683
+ 357 15
+ 359 15
= 685 686
imp 687 46
imp 684 688
imp 689 46
imp 690 46
+ 217 15
+ 219 15
= 692 693
+ 222 15
+ 224 15
= 695 696
imp 697 46
imp 694 698
imp 699 46
imp 700 46
* 0 604
* 3 602
+ 702 703
* 7 609
* 10 607
+ 705 706
+ 704 707
* 1 341
* 4 343
+ 709 710
* 11 346
* 8 348
+ 712 713
+ 711 714
+ 708 715
+ 716 15
* 3 604
* 0 602
+ 718 719
* 10 609
* 7 607
+ 721 722
+ 720 723
* 4 341
* 1 343
+ 725 726
* 8 346
* 11 348
+ 728 729
+ 727 730
+ 724 731
+ 732 24
= 717 733
* 0 609
* 3 607
+ 735 736
* 10 604
* 7 602
+ 738 739
+ 737 740
+ 741 707
* 1 346
* 4 348
+ 743 744
* 8 341
* 11 343
+ 746 747
+ 745 748
+ 749 714
+ 742 750
+ 751 15
* 3 609
* 0 607
+ 753 754
* 7 604
* 10 602
+ 756 757
+ 755 758
+ 759 723
* 4 346
* 1 348
+ 761 762
* 11 341
* 8 343
+ 764 765
+ 763 766
+ 767 730
+ 760 768
+ 769 15
= 752 770
imp 771 46
imp 734 772
imp 773 46
imp 774 46
all 775
imp 776 46
imp 777 46
all 778
imp 779 46
imp 780 46
all 781
imp 782 46
imp 783 46
all 784
imp 785 46
imp 786 46
all 787
imp 788 46
imp 789 46
all 790
imp 791 46
imp 792 46
all 793
imp 794 46
imp 795 46
all 796
imp 797 46
+ 708 362
+ 799 15
+ 724 378
+ 801 24
= 800 802
+ 742 397
+ 804 15
+ 760 415
+ 806 15
= 805 807
imp 808 46
imp 803 809
imp 810 46
imp 811 46
all 812
imp 813 46
imp 814 46
all 815
imp 816 46
imp 817 46
all 818
imp 819 46
imp 820 46
all 821
imp 822 46
imp 823 46
all 824
imp 825 46
imp 826 46
all 827
imp 828 46
imp 829 46
all 830
imp 831 46
imp 832 46
all 833
imp 834 46
* 352 545
* 354 553
+ 836 837
* 359 563
* 357 572
+ 839 840
+ 838 841
+ 842 23
* 354 545
* 352 553
+ 844 845
* 357 563
* 359 572
+ 847 848
+ 846 849
+ 850 14
= 843 851
* 352 563
* 354 572
+ 853 854
* 357 545
* 359 553
+ 856 857
+ 855 858
+ 859 841
+ 860 43
* 354 563
* 352 572
+ 862 863
* 359 545
* 357 553
+ 865 866
+ 864 867
+ 868 849
+ 869 34
= 861 870
imp 871 46
imp 852 872
imp 873 46
v n34
+ 14 875
v n35
+ 23 877
= 876 878
v n32
+ 34 880
v n33
+ 43 882
= 881 883
imp 884 46
imp 879 885
imp 886 46
imp 887 46
imp 61 888
imp 889 46
imp 890 46
imp 601 891
imp 892 46
imp 893 46
all 894
imp 895 46
imp 896 46
all 897
imp 898 46
imp 899 46
all 900
imp 901 46
imp 902 46
all 903
imp 904 46
imp 905 46
all 906
imp 907 46
imp 908 46
all 909
imp 910 46
imp 911 46
all 912
imp 913 46
imp 914 46
all 915
imp 916 46
imp 917 46
all 918
imp 919 46
imp 920 46
all 921
imp 922 46
imp 923 46
all 924
imp 925 46
imp 926 46
all 927
imp 928 46
+ 14 343
+ 23 341
= 930 931
+ 34 348
+ 43 346
= 933 934
imp 935 46
imp 932 936
imp 937 46
imp 938 46
imp 61 939
imp 940 46
imp 941 46
imp 601 942
imp 943 46
imp 944 46
all 945
imp 946 46
imp 947 46
all 948
imp 949 46
imp 950 46
all 951
imp 952 46
imp 953 46
all 954
imp 955 46
imp 956 46
all 957
imp 958 46
imp 959 46
all 960
imp 961 46
imp 962 46
all 963
imp 964 46
imp 965 46
all 966
imp 967 46
imp 968 46
all 969
imp 970 46
imp 971 46
all 972
imp 973 46
imp 974 46
all 975
imp 976 46
imp 977 46
all 978
imp 979 46
imp 980 46
imp 656 981
imp 982 46
imp 983 46
imp 929 984
imp 985 46
imp 874 986
imp 125 987
imp 538 988
imp 445 989
imp 835 990
imp 798 991
imp 701 992
imp 340 993
imp 691 994
all 995
all 996
all 997
all 998
all 999
all 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
imp 1019 46
imp 681 1020
imp 1021 46
imp 1022 46
imp 326 1023
imp 1024 46
imp 1025 46
imp 216 1026
imp 1027 46
imp 1028 46
imp 70 1029
imp 1030 46"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinCubeunitLinked.target = (.imp Peanlib.EisensteinCubeMainFormal.fullTarget (.imp Peanlib.EisensteinGcdAppsFormal.fullTarget (.imp EisensteinCoprimeLinked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.EisensteinCubeMainFormal.fullTarget (.imp Peanlib.EisensteinGcdAppsFormal.fullTarget (.imp EisensteinCoprimeLinked.target fullTarget))) := terminalExact ▸ EisensteinCubeunitLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.EisensteinCubeMainFormal.fullTarget)
    Peanlib.EisensteinCubeMainFormal.fullPA.2.1 h0 Peanlib.EisensteinCubeMainFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.EisensteinGcdAppsFormal.fullTarget)
    Peanlib.EisensteinGcdAppsFormal.fullPA.2.1 h1 Peanlib.EisensteinGcdAppsFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := EisensteinCoprimeLinked.target)
    EisensteinCoprimeLinked.paProof.2.1 h2 EisensteinCoprimeLinked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinCubeunitFormal

#print axioms Peanlib.EisensteinCubeunitFormal.fullTargetExact
#print axioms Peanlib.EisensteinCubeunitFormal.fullDerivation
#print axioms Peanlib.EisensteinCubeunitFormal.fullPA
#print axioms Peanlib.EisensteinCubeunitFormal.exportedNegative
