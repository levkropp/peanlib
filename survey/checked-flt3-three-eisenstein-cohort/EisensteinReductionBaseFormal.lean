import Replay
import EisensteinReductionBaseLinked
import EisensteinLambdaGraphFormal
import EisensteinCubeGraphLinked
import EisensteinDomainLinked
namespace Peanlib.EisensteinReductionBaseFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (EisensteinReductionBaseLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "z
+ 0 0
= 1 1
s 0
s 3
s 4
+ 5 0
= 1 6
bot
imp 7 8
imp 2 9
imp 10 8
imp 11 8
s 5
s 13
s 14
s 15
s 16
s 17
+ 18 0
= 1 19
imp 20 8
imp 20 21
imp 22 8
imp 23 8
v n15
* 0 25
v n14
* 3 27
+ 26 28
v n13
* 0 30
v n12
* 3 32
+ 31 33
+ 29 34
v n34
v n31
* 0 37
v n30
* 0 39
+ 38 40
v n29
* 3 42
v n28
* 0 44
+ 43 45
+ 41 46
+ 36 47
+ 35 48
* 3 25
* 0 27
+ 50 51
* 3 30
* 0 32
+ 53 54
+ 52 55
v n35
* 0 42
* 3 44
+ 58 59
+ 41 60
+ 57 61
+ 56 62
= 49 63
+ 34 52
+ 65 34
v n32
+ 58 45
* 3 39
+ 38 69
+ 68 70
+ 71 46
+ 67 72
+ 66 73
+ 55 29
+ 75 55
v n33
* 3 37
+ 78 40
+ 68 79
+ 80 60
+ 77 81
+ 76 82
= 74 83
imp 84 8
imp 64 85
imp 86 8
v n11
* 0 88
v n10
* 3 90
+ 89 91
v n9
* 0 93
v n8
* 3 95
+ 94 96
+ 92 97
+ 79 60
+ 36 99
+ 98 100
* 3 88
* 0 90
+ 102 103
* 3 93
* 0 95
+ 105 106
+ 104 107
+ 70 46
+ 57 109
+ 108 110
= 101 111
+ 97 104
+ 113 97
+ 46 79
+ 115 60
+ 67 116
+ 114 117
+ 107 92
+ 119 107
+ 60 70
+ 121 46
+ 77 122
+ 120 123
= 118 124
imp 125 8
imp 112 126
imp 127 8
v n7
* 0 129
v n6
* 0 131
+ 130 132
v n5
* 5 134
v n4
* 0 136
+ 135 137
+ 133 138
v n26
+ 139 140
* 0 134
* 5 136
+ 142 143
+ 133 144
v n27
+ 145 146
= 141 147
+ 142 137
* 5 131
+ 130 150
+ 149 151
+ 152 138
v n24
+ 153 154
* 5 129
+ 156 132
+ 149 157
+ 158 144
v n25
+ 159 160
= 155 161
imp 162 8
imp 148 163
imp 164 8
* 37 37
* 39 39
+ 166 167
* 44 42
* 42 44
+ 169 170
+ 168 171
v n2
+ 172 173
* 39 37
* 37 39
+ 175 176
* 42 42
* 44 44
+ 178 179
+ 177 180
v n3
+ 181 182
= 174 183
* 37 42
* 39 44
+ 185 186
* 42 37
* 44 39
+ 188 189
+ 187 190
+ 191 171
v n0
+ 192 193
* 39 42
* 37 44
+ 195 196
* 44 37
* 42 39
+ 198 199
+ 197 200
+ 201 180
v n1
+ 202 203
= 194 204
imp 205 8
imp 184 206
imp 207 8
* 182 37
* 173 39
+ 209 210
* 193 42
* 203 44
+ 212 213
+ 211 214
v n22
+ 215 216
* 173 37
* 182 39
+ 218 219
* 203 42
* 193 44
+ 221 222
+ 220 223
v n23
+ 224 225
= 217 226
* 182 42
* 173 44
+ 228 229
* 203 37
* 193 39
+ 231 232
+ 230 233
+ 234 214
v n20
+ 235 236
* 173 42
* 182 44
+ 238 239
* 193 37
* 203 39
+ 241 242
+ 240 243
+ 244 223
v n21
+ 245 246
= 237 247
imp 248 8
imp 227 249
imp 250 8
imp 251 8
imp 208 252
imp 253 8
imp 254 8
all 255
imp 256 8
imp 257 8
all 258
imp 259 8
imp 260 8
all 261
imp 262 8
imp 263 8
all 264
imp 265 8
* 88 88
* 90 90
+ 267 268
* 95 93
* 93 95
+ 270 271
+ 269 272
+ 273 173
* 90 88
* 88 90
+ 275 276
* 93 93
* 95 95
+ 278 279
+ 277 280
+ 281 182
= 274 282
* 88 93
* 90 95
+ 284 285
* 93 88
* 95 90
+ 287 288
+ 286 289
+ 290 272
+ 291 193
* 90 93
* 88 95
+ 293 294
* 95 88
* 93 90
+ 296 297
+ 295 298
+ 299 280
+ 300 203
= 292 301
imp 302 8
imp 283 303
imp 304 8
* 182 88
* 173 90
+ 306 307
* 193 93
* 203 95
+ 309 310
+ 308 311
+ 312 131
* 173 88
* 182 90
+ 314 315
* 203 93
* 193 95
+ 317 318
+ 316 319
+ 320 129
= 313 321
* 182 93
* 173 95
+ 323 324
* 203 88
* 193 90
+ 326 327
+ 325 328
+ 329 311
+ 330 136
* 173 93
* 182 95
+ 332 333
* 193 88
* 203 90
+ 335 336
+ 334 337
+ 338 319
+ 339 134
= 331 340
imp 341 8
imp 322 342
imp 343 8
imp 344 8
imp 305 345
imp 346 8
imp 347 8
all 348
imp 349 8
imp 350 8
all 351
imp 352 8
imp 353 8
all 354
imp 355 8
imp 356 8
all 357
imp 358 8
+ 79 68
+ 57 360
* 62 110
* 48 100
+ 362 363
* 73 123
* 82 117
+ 365 366
+ 364 367
* 361 368
+ 70 68
+ 36 370
* 48 110
* 62 100
+ 372 373
* 82 123
* 73 117
+ 375 376
+ 374 377
* 371 378
+ 369 379
+ 60 41
+ 381 68
+ 67 382
* 62 123
* 48 117
+ 384 385
* 82 110
* 73 100
+ 387 388
+ 386 389
+ 390 367
* 383 391
+ 46 41
+ 393 68
+ 77 394
* 48 123
* 62 117
+ 396 397
* 73 110
* 82 100
+ 399 400
+ 398 401
+ 402 377
* 395 403
+ 392 404
+ 380 405
v n19
* 216 407
v n18
* 225 409
+ 408 410
v n17
* 246 412
v n16
* 236 414
+ 413 415
+ 411 416
+ 406 417
* 371 368
* 361 378
+ 419 420
* 395 391
* 383 403
+ 422 423
+ 421 424
* 225 407
* 216 409
+ 426 427
* 236 412
* 246 414
+ 429 430
+ 428 431
+ 425 432
= 418 433
* 361 391
* 371 403
+ 435 436
* 395 368
* 383 378
+ 438 439
+ 437 440
+ 441 405
* 216 412
* 225 414
+ 443 444
* 236 407
* 246 409
+ 446 447
+ 445 448
+ 449 416
+ 442 450
* 371 391
* 361 403
+ 452 453
* 383 368
* 395 378
+ 455 456
+ 454 457
+ 458 424
* 225 412
* 216 414
+ 460 461
* 246 407
* 236 409
+ 463 464
+ 462 465
+ 466 431
+ 459 467
= 451 468
imp 469 8
imp 434 470
imp 471 8
* 25 88
* 27 90
+ 473 474
* 32 93
* 30 95
+ 476 477
+ 475 478
* 361 479
* 27 88
* 25 90
+ 481 482
* 30 93
* 32 95
+ 484 485
+ 483 486
* 371 487
+ 480 488
* 25 93
* 27 95
+ 490 491
* 30 88
* 32 90
+ 493 494
+ 492 495
+ 496 478
* 383 497
* 27 93
* 25 95
+ 499 500
* 32 88
* 30 90
+ 502 503
+ 501 504
+ 505 486
* 395 506
+ 498 507
+ 489 508
* 225 182
* 216 173
+ 510 511
* 236 203
* 246 193
+ 513 514
+ 512 515
* 18 516
* 216 182
* 225 173
+ 518 519
* 246 203
* 236 193
+ 521 522
+ 520 523
* 0 524
+ 517 525
* 225 203
* 216 193
+ 527 528
* 246 182
* 236 173
+ 530 531
+ 529 532
+ 533 515
* 0 534
* 216 203
* 225 193
+ 536 537
* 236 182
* 246 173
+ 539 540
+ 538 541
+ 542 523
* 18 543
+ 535 544
+ 526 545
+ 509 546
* 371 479
* 361 487
+ 548 549
* 395 497
* 383 506
+ 551 552
+ 550 553
* 0 516
* 18 524
+ 555 556
* 18 534
* 0 543
+ 558 559
+ 557 560
+ 554 561
= 547 562
* 361 497
* 371 506
+ 564 565
* 395 479
* 383 487
+ 567 568
+ 566 569
+ 570 508
+ 560 526
+ 572 545
+ 571 573
* 371 497
* 361 506
+ 575 576
* 383 479
* 395 487
+ 578 579
+ 577 580
+ 581 553
+ 545 557
+ 583 560
+ 582 584
= 574 585
imp 586 8
imp 563 587
imp 588 8
imp 472 589
imp 359 590
imp 266 591
imp 165 592
imp 128 593
imp 87 594
all 595
all 596
all 597
all 598
all 599
all 600
all 601
all 602
all 603
all 604
all 605
all 606
all 607
all 608
all 609
all 610
all 611
all 612
all 613
all 614
all 615
all 616
all 617
all 618
all 619
all 620
all 621
all 622
all 623
all 624
all 625
all 626
all 627
all 628
all 629
all 630
* 18 27
+ 26 632
* 18 30
+ 634 54
+ 633 635
* 0 225
* 3 216
+ 637 638
* 0 246
* 0 236
+ 640 641
+ 639 642
+ 140 643
+ 636 644
* 18 25
+ 646 51
* 18 32
+ 31 648
+ 647 649
* 3 225
* 0 216
+ 651 652
+ 653 642
+ 146 654
+ 650 655
= 645 656
+ 649 633
+ 658 635
* 3 236
+ 640 660
+ 637 652
+ 661 662
+ 663 642
+ 154 664
+ 659 665
+ 635 647
+ 667 649
* 3 246
+ 669 641
+ 670 662
+ 671 642
+ 160 672
+ 668 673
= 666 674
imp 675 8
imp 657 676
imp 677 8
* 88 129
* 90 131
+ 679 680
* 95 134
* 93 136
+ 682 683
+ 681 684
* 655 685
* 90 129
* 88 131
+ 687 688
* 93 134
* 95 136
+ 690 691
+ 689 692
* 644 693
+ 686 694
* 88 134
* 90 136
+ 696 697
* 93 129
* 95 131
+ 699 700
+ 698 701
+ 702 684
* 665 703
* 90 134
* 88 136
+ 705 706
* 95 129
* 93 131
+ 708 709
+ 707 710
+ 711 692
* 673 712
+ 704 713
+ 695 714
* 407 182
* 409 173
+ 716 717
* 414 203
* 412 193
+ 719 720
+ 718 721
* 18 722
* 409 182
* 407 173
+ 724 725
* 412 203
* 414 193
+ 727 728
+ 726 729
* 0 730
+ 723 731
* 407 203
* 409 193
+ 733 734
* 412 182
* 414 173
+ 736 737
+ 735 738
+ 739 721
* 0 740
* 409 203
* 407 193
+ 742 743
* 414 182
* 412 173
+ 745 746
+ 744 747
+ 748 729
* 18 749
+ 741 750
+ 732 751
+ 715 752
* 644 685
* 655 693
+ 754 755
* 673 703
* 665 712
+ 757 758
+ 756 759
* 0 722
* 18 730
+ 761 762
* 18 740
* 0 749
+ 764 765
+ 763 766
+ 760 767
= 753 768
* 655 703
* 644 712
+ 770 771
* 673 685
* 665 693
+ 773 774
+ 772 775
+ 776 714
+ 766 732
+ 778 751
+ 777 779
* 644 703
* 655 712
+ 781 782
* 665 685
* 673 693
+ 784 785
+ 783 786
+ 787 759
+ 751 763
+ 789 766
+ 788 790
= 780 791
imp 792 8
imp 769 793
imp 794 8
* 25 685
* 27 693
+ 796 797
* 32 703
* 30 712
+ 799 800
+ 798 801
+ 802 730
* 27 685
* 25 693
+ 804 805
* 30 703
* 32 712
+ 807 808
+ 806 809
+ 810 722
= 803 811
* 25 703
* 27 712
+ 813 814
* 30 685
* 32 693
+ 816 817
+ 815 818
+ 819 801
+ 820 749
* 27 703
* 25 712
+ 822 823
* 32 685
* 30 693
+ 825 826
+ 824 827
+ 828 809
+ 829 740
= 821 830
imp 831 8
imp 812 832
imp 833 8
imp 795 834
imp 678 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
all 852
all 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
all 861
all 862
all 863
imp 864 8
imp 631 865
imp 866 8
imp 867 8
imp 24 868
imp 869 8
imp 870 8
imp 12 871
imp 872 8"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinReductionBaseLinked.target = (.imp Peanlib.EisensteinLambdaGraphFormal.fullTarget (.imp EisensteinCubeGraphLinked.target (.imp EisensteinDomainLinked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.EisensteinLambdaGraphFormal.fullTarget (.imp EisensteinCubeGraphLinked.target (.imp EisensteinDomainLinked.target fullTarget))) := terminalExact ▸ EisensteinReductionBaseLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.EisensteinLambdaGraphFormal.fullTarget)
    Peanlib.EisensteinLambdaGraphFormal.fullPA.2.1 h0 Peanlib.EisensteinLambdaGraphFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := EisensteinCubeGraphLinked.target)
    EisensteinCubeGraphLinked.paProof.2.1 h1 EisensteinCubeGraphLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := EisensteinDomainLinked.target)
    EisensteinDomainLinked.paProof.2.1 h2 EisensteinDomainLinked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinReductionBaseFormal

#print axioms Peanlib.EisensteinReductionBaseFormal.fullTargetExact
#print axioms Peanlib.EisensteinReductionBaseFormal.fullDerivation
#print axioms Peanlib.EisensteinReductionBaseFormal.fullPA
#print axioms Peanlib.EisensteinReductionBaseFormal.exportedNegative
