import LucasDigitLinked
namespace Peanlib.LucasDigitFormal
open Peanis
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
noncomputable def implicationBody : Form → Form := Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
noncomputable def fullTarget : Form := implicationBody LucasDigitLinked.target
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 1 11
s 27
= 4 28
imp 29 7
all 30
imp 31 7
v n2
* 3 28
+ 34 1
= 33 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 32 40
imp 41 7
s 33
+ 43 3
v n11
= 44 45
imp 46 7
all 47
imp 48 7
s 11
+ 50 3
* 43 5
s 52
= 51 53
imp 54 7
all 55
imp 56 7
* 3 53
+ 58 11
= 13 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 57 64
imp 65 7
v n14
* 11 67
s 68
+ 69 3
s 43
* 71 5
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 13 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
imp 66 86
imp 49 87
all 88
all 89
v n8
s 91
+ 92 3
v n9
s 94
* 95 11
s 96
= 93 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 91
= 33 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 110 7
imp 90 111
imp 112 7
imp 113 7
imp 42 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
v n5
= 123 0
= 13 0
imp 124 125
+ 1 3
v n6
= 127 128
imp 129 7
all 130
imp 131 7
v n7
= 51 133
imp 134 7
all 135
imp 136 7
* 128 123
+ 138 3
= 139 94
imp 140 7
imp 137 141
imp 142 7
imp 143 7
all 144
imp 145 7
imp 132 146
imp 147 7
imp 126 148
imp 149 7
= 5 0
imp 124 151
* 128 13
+ 153 3
= 154 91
imp 155 7
imp 137 156
imp 157 7
imp 158 7
all 159
imp 160 7
imp 132 161
imp 162 7
imp 152 163
imp 164 7
+ 95 3
= 166 91
imp 167 7
all 168
imp 169 7
= 33 0
imp 170 171
+ 91 3
= 173 94
imp 174 7
all 175
imp 176 7
+ 45 5
v n12
= 178 179
v n17
= 44 181
imp 182 7
all 183
imp 184 7
* 43 11
s 186
+ 187 3
= 188 73
imp 189 7
all 190
imp 191 7
+ 78 186
= 13 193
imp 194 7
all 195
imp 196 7
imp 197 7
imp 192 198
imp 199 7
imp 66 200
imp 185 201
all 202
all 203
s 123
+ 205 3
v n15
s 207
* 208 11
s 209
= 206 210
imp 211 7
all 212
imp 213 7
* 3 210
+ 215 123
= 33 216
imp 217 7
all 218
imp 219 7
imp 220 7
imp 214 221
imp 222 7
imp 223 7
imp 204 224
imp 225 7
imp 226 7
imp 42 227
imp 228 7
imp 229 7
all 230
imp 231 7
imp 232 7
all 233
imp 234 7
v n16
= 44 236
imp 237 7
all 238
imp 239 7
imp 240 201
all 241
all 242
s 13
+ 244 3
s 67
* 246 11
s 247
= 245 248
imp 249 7
all 250
imp 251 7
* 3 248
+ 253 13
= 33 254
imp 255 7
all 256
imp 257 7
imp 258 7
imp 252 259
imp 260 7
imp 261 7
imp 243 262
imp 263 7
imp 264 7
imp 42 265
imp 266 7
imp 267 7
all 268
imp 269 7
imp 270 7
all 271
imp 272 7
= 44 91
imp 274 7
all 275
imp 276 7
imp 277 201
all 278
all 279
s 5
+ 281 3
s 128
* 283 11
s 284
= 282 285
imp 286 7
all 287
imp 288 7
* 3 285
+ 290 5
= 33 291
imp 292 7
all 293
imp 294 7
imp 295 7
imp 289 296
imp 297 7
imp 298 7
imp 280 299
imp 300 7
imp 301 7
imp 42 302
imp 303 7
imp 304 7
all 305
imp 306 7
imp 307 7
all 308
imp 309 7
* 12 128
= 311 33
imp 312 7
imp 310 313
imp 314 7
imp 315 7
imp 273 316
imp 317 7
imp 318 7
imp 235 319
imp 320 7
imp 321 7
imp 180 322
imp 323 7
imp 324 7
all 325
imp 326 7
imp 327 7
all 328
imp 329 7
imp 330 7
all 331
imp 332 7
imp 333 7
all 334
imp 335 7
imp 177 336
imp 337 7
imp 172 338
imp 339 7
= 206 13
imp 341 7
all 342
imp 343 7
= 11 0
imp 344 345
+ 13 3
= 347 123
imp 348 7
all 349
imp 350 7
+ 133 5
= 352 91
v n13
= 44 354
imp 355 7
all 356
imp 357 7
imp 358 201
all 359
all 360
s 45
* 362 11
s 363
= 206 364
imp 365 7
all 366
imp 367 7
* 3 364
+ 369 123
= 33 370
imp 371 7
all 372
imp 373 7
imp 374 7
imp 368 375
imp 376 7
imp 377 7
imp 361 378
imp 379 7
imp 380 7
imp 42 381
imp 382 7
imp 383 7
all 384
imp 385 7
imp 386 7
all 387
imp 388 7
= 44 179
imp 390 7
all 391
imp 392 7
imp 393 201
all 394
all 395
v n10
s 397
* 398 11
s 399
= 245 400
imp 401 7
all 402
imp 403 7
* 3 400
+ 405 13
= 33 406
imp 407 7
all 408
imp 409 7
imp 410 7
imp 404 411
imp 412 7
imp 413 7
imp 396 414
imp 415 7
imp 416 7
imp 42 417
imp 418 7
imp 419 7
all 420
imp 421 7
imp 422 7
all 423
imp 424 7
* 12 123
= 426 33
imp 427 7
imp 310 428
imp 429 7
imp 430 7
imp 425 431
imp 432 7
imp 433 7
imp 389 434
imp 435 7
imp 436 7
imp 353 437
imp 438 7
imp 439 7
all 440
imp 441 7
imp 442 7
all 443
imp 444 7
imp 445 7
all 446
imp 447 7
imp 448 7
all 449
imp 450 7
imp 351 451
imp 452 7
imp 346 453
imp 454 7
= 282 97
imp 456 7
all 457
imp 458 7
+ 102 5
= 33 460
imp 461 7
all 462
imp 463 7
imp 464 7
imp 459 465
imp 466 7
= 51 397
imp 468 7
all 469
imp 470 7
* 281 13
s 472
= 44 473
imp 474 7
all 475
imp 476 7
* 3 473
+ 478 33
= 123 479
imp 480 7
all 481
imp 482 7
imp 483 7
imp 477 484
imp 485 7
v n24
* 11 487
s 488
+ 489 3
= 490 73
imp 491 7
all 492
imp 493 7
+ 78 488
= 13 495
imp 496 7
all 497
imp 498 7
imp 499 7
imp 494 500
imp 501 7
imp 66 502
imp 393 503
all 504
all 505
s 133
+ 507 3
= 508 400
imp 509 7
all 510
imp 511 7
+ 405 133
= 33 513
imp 514 7
all 515
imp 516 7
imp 517 7
imp 512 518
imp 519 7
imp 520 7
imp 506 521
imp 522 7
imp 523 7
imp 42 524
imp 525 7
imp 526 7
all 527
imp 528 7
imp 529 7
all 530
imp 531 7
imp 125 151
= 127 123
imp 534 7
all 535
imp 536 7
= 51 128
imp 538 7
all 539
imp 540 7
* 123 13
+ 542 3
v n19
= 543 544
imp 545 7
imp 541 546
imp 547 7
imp 548 7
all 549
imp 550 7
imp 537 551
imp 552 7
imp 533 553
imp 554 7
imp 125 171
* 123 5
+ 557 3
v n18
= 558 559
imp 560 7
imp 541 561
imp 562 7
imp 563 7
all 564
imp 565 7
imp 537 566
imp 567 7
imp 556 568
imp 569 7
= 544 0
= 11 5
imp 571 572
v n20
= 127 574
imp 575 7
all 576
imp 577 7
= 44 574
imp 579 7
all 580
imp 581 7
* 574 3
+ 583 33
= 584 13
imp 585 7
all 586
imp 587 7
imp 588 7
imp 582 589
imp 590 7
imp 578 591
imp 592 7
imp 573 593
imp 594 7
= 3 33
imp 571 596
= 51 574
imp 598 7
all 599
imp 600 7
+ 583 11
= 602 5
imp 603 7
all 604
imp 605 7
imp 606 7
imp 601 607
imp 608 7
imp 578 609
imp 610 7
imp 597 611
imp 612 7
= 44 11
imp 614 7
all 615
imp 616 7
imp 617 124
+ 11 3
= 619 33
imp 620 7
all 621
imp 622 7
+ 13 5
= 624 123
= 44 397
imp 626 7
all 627
imp 628 7
imp 629 201
all 630
all 631
* 92 11
s 633
= 206 634
imp 635 7
all 636
imp 637 7
* 3 634
+ 639 123
= 33 640
imp 641 7
all 642
imp 643 7
imp 644 7
imp 638 645
imp 646 7
imp 647 7
imp 632 648
imp 649 7
imp 650 7
imp 42 651
imp 652 7
imp 653 7
all 654
imp 655 7
imp 656 7
all 657
imp 658 7
= 44 94
imp 660 7
all 661
imp 662 7
imp 663 201
all 664
all 665
* 507 11
s 667
= 245 668
imp 669 7
all 670
imp 671 7
* 3 668
+ 673 13
= 33 674
imp 675 7
all 676
imp 677 7
imp 678 7
imp 672 679
imp 680 7
imp 681 7
imp 666 682
imp 683 7
imp 684 7
imp 42 685
imp 686 7
imp 687 7
all 688
imp 689 7
imp 690 7
all 691
imp 692 7
* 12 94
= 694 33
imp 695 7
imp 310 696
imp 697 7
imp 698 7
imp 693 699
imp 700 7
imp 701 7
imp 659 702
imp 703 7
imp 704 7
imp 625 705
imp 706 7
imp 707 7
all 708
imp 709 7
imp 710 7
all 711
imp 712 7
imp 713 7
all 714
imp 715 7
imp 716 7
all 717
imp 718 7
imp 623 719
imp 720 7
imp 618 721
imp 722 7
imp 723 7
imp 613 724
imp 725 7
imp 726 7
imp 595 727
imp 728 7
imp 729 7
imp 570 730
imp 731 7
imp 732 7
imp 555 733
imp 734 7
imp 735 7
imp 532 736
imp 737 7
imp 738 7
all 739
imp 740 7
imp 741 7
all 742
imp 743 7
imp 744 7
all 745
imp 746 7
imp 747 7
all 748
imp 749 7
imp 750 7
all 751
imp 752 7
* 33 11
s 754
+ 755 3
s 281
* 757 13
s 758
= 756 759
imp 760 7
all 761
imp 762 7
* 3 759
+ 764 754
= 123 765
imp 766 7
all 767
imp 768 7
imp 769 7
imp 763 770
imp 771 7
imp 772 7
imp 753 773
imp 774 7
imp 775 7
imp 486 776
imp 777 7
imp 778 7
all 779
imp 780 7
imp 781 7
all 782
imp 783 7
imp 471 784
all 785
imp 786 7
imp 467 787
imp 788 7
imp 789 7
imp 42 790
imp 791 7
imp 792 7
all 793
imp 794 7
imp 795 7
all 796
imp 797 7
* 45 11
+ 13 799
* 5 33
* 45 3
+ 801 802
= 800 803
imp 804 7
all 805
imp 806 7
imp 807 7
all 808
imp 809 7
imp 798 810
imp 455 811
imp 340 812
imp 165 813
imp 150 814
imp 122 815
all 816
all 817
all 818
all 819
all 820
all 821
all 822
imp 26 823
all 824
all 825
all 826"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl LucasDigitLinked.paProof.2.2 Replay.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end Peanlib.LucasDigitFormal
#print axioms Peanlib.LucasDigitFormal.fullTargetExact
#print axioms Peanlib.LucasDigitFormal.fullDerivation
#print axioms Peanlib.LucasDigitFormal.fullPA
#print axioms Peanlib.LucasDigitFormal.exportedNegative
