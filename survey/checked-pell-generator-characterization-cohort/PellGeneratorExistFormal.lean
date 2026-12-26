import Replay
import PellGeneratorExistLinked
import PellApproxMfinalFormal
import PellGeneratorNatfundFormal
import PellGeneratorGenFormal
import PellGeneratorUniqFormal
namespace Peanlib.PellGeneratorExistFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (PellGeneratorExistLinked.target))))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 2 2
= 4 10
imp 11 6
all 12
s 1
+ 14 2
v n1
* 1 16
s 17
= 15 18
imp 19 6
all 20
imp 21 6
* 2 18
+ 23 1
= 4 24
imp 25 6
all 26
imp 27 6
imp 28 6
imp 22 29
imp 30 6
s 4
+ 32 2
s 14
s 34
v n7
* 35 36
+ 37 14
* 38 38
* 38 39
* 38 40
s 41
= 33 42
imp 43 6
all 44
imp 45 6
s 16
+ 47 2
v n3
* 32 49
s 50
= 48 51
imp 52 6
all 53
imp 54 6
v n4
* 2 51
+ 57 16
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
* 16 34
s 66
+ 67 2
s 32
* 69 49
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 56 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 46 85
all 86
all 87
s 49
+ 89 2
v n5
* 35 91
+ 92 14
* 93 93
* 93 94
* 93 95
s 96
s 97
* 98 16
s 99
= 90 100
imp 101 6
all 102
imp 103 6
* 2 100
+ 105 49
= 4 106
imp 107 6
all 108
imp 109 6
imp 110 6
imp 104 111
imp 112 6
imp 113 6
imp 88 114
imp 115 6
imp 116 6
imp 31 117
imp 118 6
imp 119 6
all 120
imp 121 6
imp 122 6
all 123
imp 124 6
= 33 91
imp 126 6
all 127
imp 128 6
s 35
+ 37 130
* 16 131
s 132
+ 133 2
= 134 71
imp 135 6
all 136
imp 137 6
+ 76 132
= 56 139
imp 140 6
all 141
imp 142 6
imp 143 6
imp 138 144
imp 145 6
imp 65 146
imp 129 147
all 148
all 149
s 56
+ 151 2
* 89 16
s 153
= 152 154
imp 155 6
all 156
imp 157 6
* 2 154
+ 159 56
= 4 160
imp 161 6
all 162
imp 163 6
imp 164 6
imp 158 165
imp 166 6
imp 167 6
imp 150 168
imp 169 6
imp 170 6
imp 31 171
imp 172 6
imp 173 6
all 174
imp 175 6
imp 176 6
all 177
imp 178 6
imp 179 6
imp 125 180
imp 181 6
imp 182 6
all 183
imp 184 6
+ 4 2
* 56 56
* 14 56
+ 187 188
+ 189 14
* 49 49
* 190 191
= 186 192
imp 193 6
all 194
imp 195 6
+ 16 2
= 197 192
imp 198 6
all 199
imp 200 6
* 16 0
= 202 0
* 2 0
= 204 0
* 16 16
* 0 0
+ 206 207
+ 10 207
* 0 209
* 0 2
+ 211 204
* 49 212
+ 210 213
+ 208 214
+ 215 0
* 0 16
+ 217 202
* 49 209
* 0 212
+ 219 220
+ 218 221
+ 222 1
= 216 223
+ 1 0
s 225
+ 226 2
= 227 4
imp 228 6
all 229
imp 230 6
= 3 16
imp 232 6
all 233
imp 234 6
* 49 4
= 236 0
* 16 2
= 238 0
* 4 4
+ 191 240
+ 206 10
* 0 242
* 2 16
+ 244 238
* 36 245
+ 243 246
+ 241 247
+ 248 0
* 4 49
+ 250 236
* 36 242
* 0 245
+ 252 253
+ 251 254
+ 255 1
= 249 256
* 91 56
= 258 0
= 56 0
* 225 225
+ 261 1
+ 0 0
* 263 263
+ 264 0
+ 262 265
* 266 266
+ 267 262
s 268
+ 269 2
= 270 18
imp 271 6
all 272
imp 273 6
+ 23 268
= 4 275
imp 276 6
all 277
imp 278 6
imp 279 6
imp 274 280
imp 281 6
v n6
+ 283 91
* 284 284
+ 285 283
+ 56 49
* 287 287
+ 288 56
+ 286 289
* 290 290
+ 291 286
s 292
+ 293 2
v n8
s 295
* 296 16
s 297
= 294 298
imp 299 6
all 300
imp 301 6
* 2 298
+ 303 292
= 4 304
imp 305 6
all 306
imp 307 6
imp 308 6
imp 302 309
imp 310 6
v n11
= 90 312
imp 313 6
all 314
imp 315 6
* 89 56
s 317
= 33 318
imp 319 6
all 320
imp 321 6
* 2 318
+ 323 4
= 91 324
imp 325 6
all 326
imp 327 6
imp 328 6
imp 322 329
imp 330 6
s 89
* 332 56
s 333
= 48 334
imp 335 6
all 336
imp 337 6
* 2 334
+ 339 16
= 91 340
imp 341 6
all 342
imp 343 6
imp 344 6
imp 338 345
imp 346 6
v n9
+ 36 283
* 349 349
+ 350 36
+ 91 56
* 352 352
+ 353 91
+ 351 354
* 355 355
+ 356 351
= 348 357
+ 49 4
* 359 359
+ 360 49
* 197 197
+ 362 16
+ 361 363
* 364 364
+ 365 361
= 295 366
v n24
* 36 368
* 283 0
+ 369 370
v n26
v n23
* 91 373
* 56 0
+ 374 375
* 372 376
* 56 373
* 91 0
+ 378 379
* 0 380
+ 377 381
+ 371 382
+ 383 4
* 283 368
* 36 0
+ 385 386
* 0 376
* 372 380
+ 388 389
+ 387 390
+ 391 49
= 384 392
* 36 373
+ 394 370
* 91 368
+ 396 375
+ 395 397
+ 398 2
* 283 373
+ 400 386
* 56 368
+ 402 379
+ 401 403
+ 404 16
= 399 405
imp 406 6
imp 239 407
imp 408 6
imp 409 6
imp 393 410
imp 411 6
imp 412 6
imp 237 413
imp 414 6
imp 415 6
imp 367 416
imp 417 6
imp 418 6
imp 358 419
imp 420 6
imp 421 6
all 422
imp 423 6
imp 424 6
all 425
imp 426 6
imp 427 6
all 428
imp 429 6
imp 430 6
all 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
imp 439 6
all 440
imp 441 6
imp 442 6
all 443
imp 444 6
imp 347 445
imp 331 446
imp 316 447
all 448
all 449
all 450
imp 451 6
imp 311 452
imp 453 6
imp 454 6
imp 282 455
imp 456 6
imp 457 6
all 458
imp 459 6
imp 460 6
all 461
imp 462 6
imp 260 463
= 91 0
= 3 91
imp 466 6
all 467
imp 468 6
s 312
* 470 16
s 471
= 294 472
imp 473 6
all 474
imp 475 6
* 2 472
+ 477 292
= 4 478
imp 479 6
all 480
imp 481 6
imp 482 6
imp 476 483
imp 484 6
v n14
= 90 486
imp 487 6
all 488
imp 489 6
v n28
* 36 491
+ 492 370
v n30
v n27
* 91 495
+ 496 375
* 494 497
* 56 495
+ 499 379
* 0 500
+ 498 501
+ 493 502
+ 503 4
* 283 491
+ 505 386
* 0 497
* 494 500
+ 507 508
+ 506 509
+ 510 49
= 504 511
* 36 495
+ 513 370
* 91 491
+ 515 375
+ 514 516
+ 517 2
* 283 495
+ 519 386
* 56 491
+ 521 379
+ 520 522
+ 523 16
= 518 524
imp 525 6
imp 239 526
imp 527 6
imp 528 6
imp 512 529
imp 530 6
imp 531 6
imp 237 532
imp 533 6
imp 534 6
imp 367 535
imp 536 6
imp 537 6
imp 358 538
imp 539 6
imp 540 6
all 541
imp 542 6
imp 543 6
all 544
imp 545 6
imp 546 6
all 547
imp 548 6
imp 549 6
all 550
imp 551 6
imp 552 6
all 553
imp 554 6
imp 555 6
all 556
imp 557 6
imp 558 6
all 559
imp 560 6
imp 561 6
all 562
imp 563 6
imp 347 564
imp 331 565
imp 490 566
all 567
all 568
all 569
imp 570 6
imp 485 571
imp 572 6
imp 573 6
imp 282 574
imp 575 6
imp 576 6
all 577
imp 578 6
imp 579 6
all 580
imp 581 6
= 36 49
= 283 4
= 91 2
= 56 16
imp 586 6
imp 585 587
imp 588 6
imp 589 6
imp 584 590
imp 591 6
imp 592 6
imp 583 593
imp 594 6
imp 582 595
all 596
all 597
all 598
all 599
imp 469 600
imp 465 601
imp 602 6
imp 464 603
imp 604 6
= 348 49
= 295 4
= 36 16
= 283 2
imp 609 6
imp 608 610
imp 611 6
imp 612 6
imp 607 613
imp 614 6
imp 615 6
imp 606 616
imp 617 6
imp 618 6
= 348 4
= 295 49
= 36 2
= 283 16
imp 623 6
imp 622 624
imp 625 6
imp 626 6
imp 621 627
imp 628 6
imp 629 6
imp 620 630
imp 631 6
imp 619 632
imp 633 6
imp 605 634
imp 635 6
imp 636 6
imp 259 637
imp 638 6
imp 639 6
all 640
imp 641 6
imp 642 6
all 643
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
imp 257 657
imp 239 658
imp 237 659
all 660
all 661
all 662
all 663
imp 664 6
imp 235 665
imp 666 6
imp 667 6
imp 231 668
imp 669 6
imp 670 6
imp 224 671
imp 672 6
imp 673 6
imp 205 674
imp 675 6
imp 676 6
imp 203 677
imp 678 6
+ 1 49
s 680
+ 681 2
= 682 56
imp 683 6
all 684
imp 685 6
= 48 4
imp 687 6
all 688
imp 689 6
* 312 245
+ 243 691
+ 241 692
+ 693 0
* 312 242
+ 695 253
+ 251 696
+ 697 1
= 694 698
* 36 372
v n25
* 283 701
+ 700 702
+ 396 378
* 494 704
+ 402 374
* 0 706
+ 705 707
+ 703 708
+ 709 4
* 283 372
* 36 701
+ 711 712
* 0 704
* 494 706
+ 714 715
+ 713 716
+ 717 49
= 710 718
+ 369 400
* 91 372
* 56 701
+ 721 722
+ 720 723
+ 724 2
+ 385 394
* 56 372
* 91 701
+ 727 728
+ 726 729
+ 730 16
= 725 731
imp 732 6
imp 239 733
imp 734 6
imp 735 6
imp 719 736
imp 737 6
imp 738 6
imp 237 739
imp 740 6
imp 741 6
imp 367 742
imp 743 6
imp 744 6
imp 358 745
imp 746 6
imp 747 6
all 748
imp 749 6
imp 750 6
all 751
imp 752 6
imp 753 6
all 754
imp 755 6
imp 756 6
all 757
imp 758 6
imp 759 6
all 760
imp 761 6
imp 762 6
all 763
imp 764 6
imp 765 6
all 766
imp 767 6
imp 768 6
all 769
imp 770 6
imp 347 771
imp 331 772
imp 316 773
all 774
all 775
all 776
imp 777 6
imp 311 778
imp 779 6
imp 780 6
imp 282 781
imp 782 6
imp 783 6
all 784
imp 785 6
imp 786 6
all 787
imp 788 6
imp 260 789
* 36 494
v n29
* 283 792
+ 791 793
v n34
+ 515 499
* 795 796
+ 521 496
* 0 798
+ 797 799
+ 794 800
+ 801 4
* 283 494
* 36 792
+ 803 804
* 0 796
* 795 798
+ 806 807
+ 805 808
+ 809 49
= 802 810
+ 492 519
* 91 494
* 56 792
+ 813 814
+ 812 815
+ 816 2
+ 505 513
* 56 494
* 91 792
+ 819 820
+ 818 821
+ 822 16
= 817 823
imp 824 6
imp 239 825
imp 826 6
imp 827 6
imp 811 828
imp 829 6
imp 830 6
imp 237 831
imp 832 6
imp 833 6
imp 367 834
imp 835 6
imp 836 6
imp 358 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
imp 845 6
all 846
imp 847 6
imp 848 6
all 849
imp 850 6
imp 851 6
all 852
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
imp 347 863
imp 331 864
imp 490 865
all 866
all 867
all 868
imp 869 6
imp 485 870
imp 871 6
imp 872 6
imp 282 873
imp 874 6
imp 875 6
all 876
imp 877 6
imp 878 6
all 879
imp 880 6
imp 881 595
all 882
all 883
all 884
all 885
imp 469 886
imp 465 887
imp 888 6
imp 790 889
imp 890 6
imp 891 634
imp 892 6
imp 893 6
imp 259 894
imp 895 6
imp 896 6
all 897
imp 898 6
imp 899 6
all 900
imp 901 6
imp 902 6
all 903
imp 904 6
imp 905 6
all 906
imp 907 6
imp 908 6
all 909
imp 910 6
imp 911 6
all 912
imp 913 6
imp 699 914
imp 239 915
imp 237 916
all 917
all 918
all 919
all 920
imp 921 6
imp 690 922
imp 923 6
imp 924 6
imp 686 925
imp 926 6
= 91 49
= 0 4
= 0 2
imp 930 6
imp 586 931
imp 932 6
imp 933 6
imp 929 934
imp 935 6
imp 936 6
imp 928 937
imp 938 6
imp 927 939
imp 257 940
imp 239 941
imp 237 942
all 943
all 944
all 945
all 946
imp 947 6
imp 679 948
imp 949 6
imp 950 6
imp 201 951
imp 952 6
imp 953 6
imp 196 954
imp 955 6
imp 956 6
all 957
imp 958 6
imp 959 6
all 960
imp 961 6
imp 185 962
imp 13 963
imp 9 964
all 965
all 966"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellGeneratorExistLinked.target = (.imp Peanlib.PellApproxMfinalFormal.fullTarget (.imp Peanlib.PellGeneratorNatfundFormal.fullTarget (.imp Peanlib.PellGeneratorGenFormal.fullTarget (.imp Peanlib.PellGeneratorUniqFormal.fullTarget fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellApproxMfinalFormal.fullTarget (.imp Peanlib.PellGeneratorNatfundFormal.fullTarget (.imp Peanlib.PellGeneratorGenFormal.fullTarget (.imp Peanlib.PellGeneratorUniqFormal.fullTarget fullTarget)))) := terminalExact ▸ PellGeneratorExistLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellApproxMfinalFormal.fullTarget)
    Peanlib.PellApproxMfinalFormal.fullPA.2.1 h0 Peanlib.PellApproxMfinalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellGeneratorNatfundFormal.fullTarget)
    Peanlib.PellGeneratorNatfundFormal.fullPA.2.1 h1 Peanlib.PellGeneratorNatfundFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.PellGeneratorGenFormal.fullTarget)
    Peanlib.PellGeneratorGenFormal.fullPA.2.1 h2 Peanlib.PellGeneratorGenFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.PellGeneratorUniqFormal.fullTarget)
    Peanlib.PellGeneratorUniqFormal.fullPA.2.1 h3 Peanlib.PellGeneratorUniqFormal.fullDerivation
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellGeneratorExistFormal
#print axioms Peanlib.PellGeneratorExistFormal.fullTargetExact
#print axioms Peanlib.PellGeneratorExistFormal.fullDerivation
#print axioms Peanlib.PellGeneratorExistFormal.fullPA
#print axioms Peanlib.PellGeneratorExistFormal.exportedNegative
