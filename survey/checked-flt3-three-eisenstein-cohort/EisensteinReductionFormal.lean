import Replay
import EisensteinReductionLinked
import EisensteinReductionBaseFormal
import EisensteinCubeGraphLinked
import EisensteinLambdaFactorLinked
namespace Peanlib.EisensteinReductionFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (EisensteinReductionLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "z
v n3
* 0 1
v n2
* 0 3
+ 2 4
s 0
s 6
s 7
v n1
* 8 9
v n0
* 0 11
+ 10 12
+ 5 13
v n22
v n19
* 0 16
v n18
* 6 18
+ 17 19
v n17
* 0 21
v n16
* 0 23
+ 22 24
+ 20 25
+ 15 26
+ 14 27
* 0 9
* 8 11
+ 29 30
+ 5 31
v n23
* 6 16
* 0 18
+ 34 35
+ 36 25
+ 33 37
+ 32 38
= 28 39
+ 29 12
* 8 3
+ 2 42
+ 41 43
+ 44 13
v n20
* 6 23
+ 22 47
+ 17 35
+ 48 49
+ 50 25
+ 46 51
+ 45 52
* 8 1
+ 54 4
+ 41 55
+ 56 31
v n21
* 6 21
+ 59 24
+ 60 49
+ 61 25
+ 58 62
+ 57 63
= 53 64
bot
imp 65 66
imp 40 67
imp 68 66
imp 69 66
all 70
imp 71 66
imp 72 66
all 73
imp 74 66
imp 75 66
all 76
imp 77 66
imp 78 66
all 79
imp 80 66
* 6 3
+ 2 82
* 6 11
+ 29 84
+ 83 85
+ 86 18
* 6 1
+ 88 4
* 6 9
+ 90 12
+ 89 91
+ 92 16
= 87 93
+ 85 89
+ 95 85
+ 96 23
+ 91 83
+ 98 91
+ 99 21
= 97 100
imp 101 66
imp 94 102
imp 103 66
imp 104 66
all 105
imp 106 66
imp 107 66
all 108
imp 109 66
imp 110 66
all 111
imp 112 66
imp 113 66
all 114
imp 115 66
imp 116 66
v n14
+ 14 118
v n15
+ 32 120
= 119 121
v n12
+ 45 123
v n13
+ 57 125
= 124 126
imp 127 66
imp 122 128
imp 129 66
imp 130 66
all 131
imp 132 66
imp 133 66
all 134
imp 135 66
imp 136 66
all 137
imp 138 66
imp 139 66
all 140
imp 141 66
* 120 120
* 118 118
+ 143 144
* 123 125
* 125 123
+ 146 147
+ 145 148
+ 149 3
* 118 120
* 120 118
+ 151 152
* 125 125
* 123 123
+ 154 155
+ 153 156
+ 157 1
= 150 158
* 120 125
* 118 123
+ 160 161
* 125 120
* 123 118
+ 163 164
+ 162 165
+ 166 148
+ 167 11
* 118 125
* 120 123
+ 169 170
* 123 120
* 125 118
+ 172 173
+ 171 174
+ 175 156
+ 176 9
= 168 177
imp 178 66
imp 159 179
imp 180 66
* 1 120
* 3 118
+ 182 183
* 11 125
* 9 123
+ 185 186
+ 184 187
v n6
+ 188 189
* 3 120
* 1 118
+ 191 192
* 9 125
* 11 123
+ 194 195
+ 193 196
v n7
+ 197 198
= 190 199
* 1 125
* 3 123
+ 201 202
* 9 120
* 11 118
+ 204 205
+ 203 206
+ 207 187
v n4
+ 208 209
* 3 125
* 1 123
+ 211 212
* 11 120
* 9 118
+ 214 215
+ 213 216
+ 217 196
v n5
+ 218 219
= 210 220
imp 221 66
imp 200 222
imp 223 66
imp 224 66
imp 181 225
imp 226 66
imp 227 66
all 228
imp 229 66
imp 230 66
all 231
imp 232 66
imp 233 66
all 234
imp 235 66
imp 236 66
all 237
imp 238 66
* 6 120
* 0 118
+ 240 241
* 0 125
* 0 123
+ 243 244
+ 242 245
+ 16 246
* 0 120
+ 248 241
* 6 123
+ 243 250
+ 249 251
+ 16 252
* 6 118
+ 248 254
* 6 125
+ 256 244
+ 255 257
+ 16 258
* 253 259
+ 249 257
+ 18 261
+ 242 251
+ 18 263
* 262 264
+ 260 265
+ 245 255
+ 267 257
+ 23 268
+ 251 255
+ 270 257
+ 21 271
* 269 272
+ 245 242
+ 274 251
+ 21 275
+ 257 242
+ 277 251
+ 23 278
* 276 279
+ 273 280
+ 266 281
* 247 282
+ 255 245
+ 18 284
* 262 259
* 253 264
+ 286 287
* 276 272
* 269 279
+ 289 290
+ 288 291
* 285 292
+ 283 293
+ 251 249
+ 295 245
+ 23 296
* 253 272
* 262 279
+ 298 299
* 276 259
* 269 264
+ 301 302
+ 300 303
+ 304 281
* 297 305
+ 257 249
+ 307 245
+ 21 308
* 262 272
* 253 279
+ 310 311
* 269 259
* 276 264
+ 313 314
+ 312 315
+ 316 291
* 309 317
+ 306 318
+ 294 319
* 189 1
* 198 3
+ 321 322
* 219 9
* 209 11
+ 324 325
+ 323 326
+ 320 327
* 285 282
* 247 292
+ 329 330
* 309 305
* 297 317
+ 332 333
+ 331 334
* 198 1
* 189 3
+ 336 337
* 209 9
* 219 11
+ 339 340
+ 338 341
+ 335 342
= 328 343
* 247 305
* 285 317
+ 345 346
* 309 282
* 297 292
+ 348 349
+ 347 350
+ 351 319
* 189 9
* 198 11
+ 353 354
* 209 1
* 219 3
+ 356 357
+ 355 358
+ 359 326
+ 352 360
* 285 305
* 247 317
+ 362 363
* 297 282
* 309 292
+ 365 366
+ 364 367
+ 368 334
* 198 9
* 189 11
+ 370 371
* 219 1
* 209 3
+ 373 374
+ 372 375
+ 376 341
+ 369 377
= 361 378
imp 379 66
imp 344 380
imp 381 66
s 8
s 383
s 384
s 385
s 386
s 387
* 388 18
+ 17 389
* 388 21
+ 391 24
+ 390 392
v n38
v n35
* 0 395
v n34
* 6 397
+ 396 398
v n33
* 0 400
v n32
* 0 402
+ 401 403
+ 399 404
+ 394 405
+ 393 406
* 388 16
+ 408 35
* 388 23
+ 22 410
+ 409 411
v n39
* 6 395
* 0 397
+ 414 415
+ 416 404
+ 413 417
+ 412 418
= 407 419
+ 411 390
+ 421 392
v n36
* 6 402
+ 401 424
+ 396 415
+ 425 426
+ 427 404
+ 423 428
+ 422 429
+ 392 409
+ 431 411
v n37
* 6 400
+ 434 403
+ 435 426
+ 436 404
+ 433 437
+ 432 438
= 430 439
imp 440 66
imp 420 441
imp 442 66
+ 255 251
+ 426 435
+ 394 445
+ 444 446
+ 242 257
+ 426 425
+ 413 449
+ 448 450
= 447 451
+ 251 242
+ 453 251
+ 404 399
+ 455 435
+ 423 456
+ 454 457
+ 257 255
+ 459 257
+ 404 416
+ 461 425
+ 433 462
+ 460 463
= 458 464
imp 465 66
imp 452 466
imp 467 66
v n11
* 0 469
v n10
* 6 471
+ 470 472
v n9
* 0 474
v n8
* 6 476
+ 475 477
+ 473 478
+ 416 425
+ 394 480
+ 479 481
* 6 469
* 0 471
+ 483 484
* 6 474
* 0 476
+ 486 487
+ 485 488
+ 399 435
+ 413 490
+ 489 491
= 482 492
+ 478 485
+ 494 478
+ 435 416
+ 496 425
+ 423 497
+ 495 498
+ 488 473
+ 500 488
+ 425 399
+ 502 435
+ 433 503
+ 501 504
= 499 505
imp 506 66
imp 493 507
imp 508 66
* 0 198
* 0 189
+ 510 511
* 8 219
* 0 209
+ 513 514
+ 512 515
v n30
+ 516 517
* 0 219
* 8 209
+ 519 520
+ 512 521
v n31
+ 522 523
= 518 524
+ 519 514
* 8 189
+ 510 527
+ 526 528
+ 529 515
v n28
+ 530 531
* 8 198
+ 533 511
+ 526 534
+ 535 521
v n29
+ 536 537
= 532 538
imp 539 66
imp 525 540
imp 541 66
* 469 469
* 471 471
+ 543 544
* 476 474
* 474 476
+ 546 547
+ 545 548
+ 549 3
* 471 469
* 469 471
+ 551 552
* 474 474
* 476 476
+ 554 555
+ 553 556
+ 557 1
= 550 558
* 469 474
* 471 476
+ 560 561
* 474 469
* 476 471
+ 563 564
+ 562 565
+ 566 548
+ 567 11
* 471 474
* 469 476
+ 569 570
* 476 469
* 474 471
+ 572 573
+ 571 574
+ 575 556
+ 576 9
= 568 577
imp 578 66
imp 559 579
imp 580 66
* 1 469
* 3 471
+ 582 583
* 11 474
* 9 476
+ 585 586
+ 584 587
+ 588 189
* 3 469
* 1 471
+ 590 591
* 9 474
* 11 476
+ 593 594
+ 592 595
+ 596 198
= 589 597
* 1 474
* 3 476
+ 599 600
* 9 469
* 11 471
+ 602 603
+ 601 604
+ 605 587
+ 606 209
* 3 474
* 1 476
+ 608 609
* 11 469
* 9 471
+ 611 612
+ 610 613
+ 614 595
+ 615 219
= 607 616
imp 617 66
imp 598 618
imp 619 66
imp 620 66
imp 581 621
imp 622 66
imp 623 66
all 624
imp 625 66
imp 626 66
all 627
imp 628 66
imp 629 66
all 630
imp 631 66
imp 632 66
all 633
imp 634 66
* 120 469
* 118 471
+ 636 637
* 123 474
* 125 476
+ 639 640
+ 638 641
* 16 642
* 118 469
* 120 471
+ 644 645
* 125 474
* 123 476
+ 647 648
+ 646 649
* 18 650
+ 643 651
* 120 474
* 118 476
+ 653 654
* 125 469
* 123 471
+ 656 657
+ 655 658
+ 659 641
* 23 660
* 118 474
* 120 476
+ 662 663
* 123 469
* 125 471
+ 665 666
+ 664 667
+ 668 649
* 21 669
+ 661 670
+ 652 671
v n26
* 673 1
v n27
* 675 3
+ 674 676
v n25
* 678 9
v n24
* 680 11
+ 679 681
+ 677 682
+ 672 683
* 18 642
* 16 650
+ 685 686
* 21 660
* 23 669
+ 688 689
+ 687 690
* 675 1
* 673 3
+ 692 693
* 680 9
* 678 11
+ 695 696
+ 694 697
+ 691 698
= 684 699
* 16 660
* 18 669
+ 701 702
* 21 642
* 23 650
+ 704 705
+ 703 706
+ 707 671
* 673 9
* 675 11
+ 709 710
* 680 1
* 678 3
+ 712 713
+ 711 714
+ 715 682
+ 708 716
* 18 660
* 16 669
+ 718 719
* 23 642
* 21 650
+ 721 722
+ 720 723
+ 724 690
* 675 9
* 673 11
+ 726 727
* 678 1
* 680 3
+ 729 730
+ 728 731
+ 732 697
+ 725 733
= 717 734
imp 735 66
imp 700 736
imp 737 66
+ 86 118
+ 92 120
= 739 740
+ 96 123
+ 99 125
= 742 743
imp 744 66
imp 741 745
imp 746 66
imp 747 66
all 748
imp 749 66
imp 750 66
all 751
imp 752 66
imp 753 66
all 754
imp 755 66
imp 756 66
all 757
imp 758 66
imp 759 66
imp 760 66
imp 117 761
imp 762 66
imp 763 66
imp 738 764
imp 765 66
imp 766 66
imp 635 767
imp 768 66
imp 769 66
imp 542 770
imp 771 66
imp 772 66
imp 509 773
imp 774 66
imp 775 66
imp 468 776
imp 777 66
imp 778 66
imp 443 779
imp 780 66
imp 781 66
all 782
imp 783 66
imp 784 66
all 785
imp 786 66
imp 787 66
all 788
imp 789 66
imp 790 66
all 791
imp 792 66
imp 793 66
all 794
imp 795 66
imp 796 66
all 797
imp 798 66
imp 799 66
all 800
imp 801 66
imp 802 66
all 803
imp 804 66
imp 805 66
all 806
imp 807 66
imp 808 66
all 809
imp 810 66
imp 811 66
all 812
imp 813 66
imp 814 66
all 815
imp 816 66
imp 817 66
all 818
imp 819 66
imp 820 66
all 821
imp 822 66
imp 823 66
all 824
imp 825 66
imp 826 66
all 827
imp 828 66
imp 829 66
all 830
imp 831 66
imp 832 66
all 833
imp 834 66
imp 835 66
all 836
imp 837 66
imp 838 66
all 839
imp 840 66
imp 382 841
imp 239 842
imp 142 843
imp 117 844
imp 81 845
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
all 864
all 865"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinReductionLinked.target = (.imp Peanlib.EisensteinReductionBaseFormal.fullTarget (.imp EisensteinCubeGraphLinked.target (.imp EisensteinLambdaFactorLinked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.EisensteinReductionBaseFormal.fullTarget (.imp EisensteinCubeGraphLinked.target (.imp EisensteinLambdaFactorLinked.target fullTarget))) := terminalExact ▸ EisensteinReductionLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.EisensteinReductionBaseFormal.fullTarget)
    Peanlib.EisensteinReductionBaseFormal.fullPA.2.1 h0 Peanlib.EisensteinReductionBaseFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := EisensteinCubeGraphLinked.target)
    EisensteinCubeGraphLinked.paProof.2.1 h1 EisensteinCubeGraphLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := EisensteinLambdaFactorLinked.target)
    EisensteinLambdaFactorLinked.paProof.2.1 h2 EisensteinLambdaFactorLinked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinReductionFormal

#print axioms Peanlib.EisensteinReductionFormal.fullTargetExact
#print axioms Peanlib.EisensteinReductionFormal.fullDerivation
#print axioms Peanlib.EisensteinReductionFormal.fullPA
#print axioms Peanlib.EisensteinReductionFormal.exportedNegative
