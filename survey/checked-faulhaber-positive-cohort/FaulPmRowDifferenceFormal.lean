import Replay
import FaulPmRowDifferenceLinked
import FaulBinSumTotalLinked
import FaulPmRowTotalLinked
import FaulPolytermValueLinked
import FaulBinPrefixPowerLinked
import FaulPmRowValueLinked
import FaulPmRowTailLinked
namespace Peanlib.FaulPmRowDifferenceFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulPmRowDifferenceLinked.target))))))
def expectedFullTarget : Form :=
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n8
+ 10 2
v n10
= 11 12
imp 13 6
all 14
imp 15 6
v n7
v n3
+ 17 18
v n9
= 19 20
imp 16 21
+ 12 2
= 23 10
imp 24 6
all 25
imp 26 6
z
= 18 28
imp 27 29
imp 30 6
imp 22 31
imp 32 6
s 18
+ 34 2
s 10
v n11
* 36 37
s 38
= 35 39
imp 40 6
all 41
imp 42 6
v n12
* 2 39
+ 45 18
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
s 12
+ 54 2
= 55 10
imp 56 6
all 57
imp 58 6
v n1
= 60 28
imp 59 61
+ 37 18
v n13
= 63 64
s 28
s 66
+ 67 2
* 66 60
s 69
= 68 70
imp 71 6
all 72
imp 73 6
v n2
* 2 70
+ 76 66
= 75 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 74 82
imp 83 6
s 75
+ 85 2
v n18
= 86 87
imp 88 6
all 89
imp 90 6
s 60
+ 92 2
* 85 18
s 94
= 93 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 60
= 0 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
* 85 60
s 109
+ 110 2
s 85
* 112 18
s 113
= 111 114
imp 115 6
all 116
imp 117 6
* 2 114
+ 119 109
= 0 120
imp 121 6
all 122
imp 123 6
imp 124 6
imp 118 125
imp 126 6
imp 108 127
imp 91 128
all 129
all 130
v n5
s 132
+ 133 2
v n16
s 135
* 136 60
s 137
= 134 138
imp 139 6
all 140
imp 141 6
* 2 138
+ 143 132
= 75 144
imp 145 6
all 146
imp 147 6
imp 148 6
imp 142 149
imp 150 6
imp 151 6
imp 131 152
imp 153 6
imp 154 6
imp 84 155
imp 156 6
imp 157 6
all 158
imp 159 6
imp 160 6
all 161
imp 162 6
= 86 135
imp 164 6
all 165
imp 166 6
imp 167 128
all 168
all 169
v n14
s 171
* 172 60
s 173
= 3 174
imp 175 6
all 176
imp 177 6
* 2 174
+ 179 0
= 75 180
imp 181 6
all 182
imp 183 6
imp 184 6
imp 178 185
imp 186 6
imp 187 6
imp 170 188
imp 189 6
imp 190 6
imp 84 191
imp 192 6
imp 193 6
all 194
imp 195 6
imp 196 6
all 197
imp 198 6
= 86 10
imp 200 6
all 201
imp 202 6
imp 203 128
all 204
all 205
s 4
* 207 60
s 208
= 35 209
imp 210 6
all 211
imp 212 6
* 2 209
+ 214 18
= 75 215
imp 216 6
all 217
imp 218 6
imp 219 6
imp 213 220
imp 221 6
imp 222 6
imp 206 223
imp 224 6
imp 225 6
imp 84 226
imp 227 6
imp 228 6
all 229
imp 230 6
imp 231 6
all 232
imp 233 6
* 60 2
* 235 132
= 236 75
imp 237 6
imp 234 238
imp 239 6
imp 240 6
imp 199 241
imp 242 6
imp 243 6
imp 163 244
imp 245 6
imp 246 6
imp 65 247
imp 248 6
imp 249 6
all 250
imp 251 6
imp 252 6
all 253
imp 254 6
imp 255 6
all 256
imp 257 6
imp 258 6
all 259
imp 260 6
imp 16 261
imp 262 6
imp 62 263
imp 264 6
* 60 64
s 266
+ 267 2
= 268 114
imp 269 6
all 270
imp 271 6
+ 119 266
= 0 273
imp 274 6
all 275
imp 276 6
imp 277 6
imp 272 278
imp 279 6
imp 108 280
imp 203 281
all 282
all 283
imp 284 223
imp 285 6
imp 286 6
imp 84 287
imp 288 6
imp 289 6
all 290
imp 291 6
imp 292 6
all 293
imp 294 6
* 75 60
* 296 2
= 4 297
imp 298 6
imp 295 299
imp 300 6
imp 301 6
imp 265 302
imp 303 6
imp 304 6
imp 53 305
imp 306 6
imp 307 6
imp 33 308
imp 309 6
imp 310 6
all 311
imp 312 6
imp 313 6
all 314
imp 315 6
imp 316 6
all 317
imp 318 6
imp 319 6
all 320
imp 321 6
s 64
* 60 323
s 324
+ 325 2
= 326 114
imp 327 6
all 328
imp 329 6
+ 119 324
= 0 331
imp 332 6
all 333
imp 334 6
imp 335 6
imp 330 336
imp 337 6
imp 108 338
imp 203 339
all 340
all 341
imp 342 223
imp 343 6
imp 344 6
imp 84 345
imp 346 6
imp 347 6
all 348
imp 349 6
imp 350 6
all 351
imp 352 6
= 132 297
imp 354 6
imp 353 355
imp 356 6
imp 357 6
imp 265 358
imp 359 6
imp 360 6
imp 53 361
imp 362 6
imp 363 6
imp 33 364
imp 365 6
imp 366 6
all 367
imp 368 6
imp 369 6
all 370
imp 371 6
imp 372 6
all 373
imp 374 6
imp 375 6
all 376
imp 377 6
+ 66 2
= 379 70
imp 380 6
all 381
imp 382 6
+ 76 28
= 75 384
imp 385 6
all 386
imp 387 6
imp 388 6
imp 383 389
imp 390 6
* 36 60
s 392
= 35 393
imp 394 6
all 395
imp 396 6
* 2 393
+ 398 18
= 75 399
imp 400 6
all 401
imp 402 6
imp 403 6
imp 397 404
imp 405 6
= 93 20
imp 407 6
all 408
imp 409 6
* 34 0
s 411
= 86 412
imp 413 6
all 414
imp 415 6
* 2 412
+ 417 75
= 132 418
imp 419 6
all 420
imp 421 6
imp 422 6
imp 416 423
imp 424 6
+ 20 18
s 426
+ 427 2
= 428 37
imp 429 6
all 430
imp 431 6
+ 171 2
= 433 135
imp 434 6
all 435
imp 436 6
+ 64 0
v n15
= 438 439
imp 437 440
+ 135 2
= 442 171
imp 443 6
all 444
imp 445 6
= 0 28
imp 446 447
imp 448 6
imp 441 449
imp 450 6
+ 136 2
= 452 171
imp 453 6
all 454
imp 455 6
imp 456 29
v n17
+ 458 18
v n19
= 459 460
v n24
= 86 462
imp 463 6
all 464
imp 465 6
imp 466 128
all 467
all 468
v n22
s 470
* 471 60
s 472
= 134 473
imp 474 6
all 475
imp 476 6
* 2 473
+ 478 132
= 75 479
imp 480 6
all 481
imp 482 6
imp 483 6
imp 477 484
imp 485 6
imp 486 6
imp 469 487
imp 488 6
imp 489 6
imp 84 490
imp 491 6
imp 492 6
all 493
imp 494 6
imp 495 6
all 496
imp 497 6
= 86 470
imp 499 6
all 500
imp 501 6
imp 502 128
all 503
all 504
v n20
s 506
* 507 60
s 508
= 3 509
imp 510 6
all 511
imp 512 6
* 2 509
+ 514 0
= 75 515
imp 516 6
all 517
imp 518 6
imp 519 6
imp 513 520
imp 521 6
imp 522 6
imp 505 523
imp 524 6
imp 525 6
imp 84 526
imp 527 6
imp 528 6
all 529
imp 530 6
imp 531 6
all 532
imp 533 6
* 235 17
= 535 75
imp 536 6
imp 234 537
imp 538 6
imp 539 6
imp 534 540
imp 541 6
imp 542 6
imp 498 543
imp 544 6
imp 545 6
imp 461 546
imp 547 6
imp 548 6
all 549
imp 550 6
imp 551 6
all 552
imp 553 6
imp 554 6
all 555
imp 556 6
imp 557 6
all 558
imp 559 6
imp 437 560
imp 561 6
imp 457 562
imp 563 6
= 134 10
imp 565 6
all 566
imp 567 6
= 75 28
imp 568 569
= 11 132
imp 571 6
all 572
imp 573 6
= 63 10
= 86 64
imp 576 6
all 577
imp 578 6
imp 579 128
all 580
all 581
s 37
* 583 60
s 584
= 134 585
imp 586 6
all 587
imp 588 6
* 2 585
+ 590 132
= 75 591
imp 592 6
all 593
imp 594 6
imp 595 6
imp 589 596
imp 597 6
imp 598 6
imp 582 599
imp 600 6
imp 601 6
imp 84 602
imp 603 6
imp 604 6
all 605
imp 606 6
imp 607 6
all 608
imp 609 6
* 235 4
= 611 75
imp 612 6
imp 234 613
imp 614 6
imp 615 6
imp 199 616
imp 617 6
imp 618 6
imp 610 619
imp 620 6
imp 621 6
imp 575 622
imp 623 6
imp 624 6
all 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
imp 574 636
imp 637 6
imp 570 638
imp 639 6
= 86 44
imp 641 6
all 642
imp 643 6
* 60 460
s 645
+ 646 2
= 647 114
imp 648 6
all 649
imp 650 6
+ 119 645
= 0 652
imp 653 6
all 654
imp 655 6
imp 656 6
imp 651 657
imp 658 6
imp 108 659
imp 644 660
all 661
all 662
* 54 60
s 664
= 3 665
imp 666 6
all 667
imp 668 6
* 2 665
+ 670 0
= 75 671
imp 672 6
all 673
imp 674 6
imp 675 6
imp 669 676
imp 677 6
imp 678 6
imp 663 679
imp 680 6
imp 681 6
imp 84 682
imp 683 6
imp 684 6
all 685
imp 686 6
imp 687 6
all 688
imp 689 6
* 172 458
s 691
= 93 692
imp 693 6
all 694
imp 695 6
* 2 692
+ 697 60
= 87 698
imp 699 6
all 700
imp 701 6
imp 702 6
imp 696 703
imp 704 6
* 18 75
* 706 60
* 707 2
= 132 708
imp 709 6
imp 705 710
imp 711 6
imp 712 6
imp 690 713
imp 714 6
imp 715 6
imp 640 716
imp 717 6
imp 718 6
imp 564 719
imp 720 6
imp 721 6
imp 451 722
imp 723 6
imp 724 6
all 725
imp 726 6
imp 727 6
all 728
imp 729 6
imp 730 6
all 731
imp 732 6
imp 733 6
all 734
imp 735 6
imp 736 6
all 737
imp 738 6
imp 432 739
imp 432 6
= 2 28
imp 741 742
imp 743 6
imp 740 744
imp 745 6
+ 75 60
s 747
+ 748 2
s 34
* 750 0
s 751
= 749 752
imp 753 6
all 754
imp 755 6
* 2 752
+ 757 747
= 132 758
imp 759 6
all 760
imp 761 6
imp 762 6
imp 756 763
imp 764 6
imp 765 6
imp 746 766
imp 767 6
imp 768 6
imp 425 769
imp 770 6
imp 771 6
all 772
imp 773 6
imp 774 6
all 775
imp 776 6
imp 410 777
all 778
imp 779 6
imp 406 780
imp 781 6
imp 782 6
imp 391 783
imp 784 6
imp 785 6
all 786
imp 787 6
imp 788 6
all 789
imp 790 6
+ 75 2
= 60 792
imp 791 793
imp 378 794
imp 322 795
imp 9 796
all 797
all 798
all 799
all 800
all 801
all 802
all 803
all 804"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulPmRowDifferenceLinked.target = (.imp FaulBinSumTotalLinked.target (.imp FaulPmRowTotalLinked.target (.imp FaulPolytermValueLinked.target (.imp FaulBinPrefixPowerLinked.target (.imp FaulPmRowValueLinked.target (.imp FaulPmRowTailLinked.target fullTarget)))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulBinSumTotalLinked.target (.imp FaulPmRowTotalLinked.target (.imp FaulPolytermValueLinked.target (.imp FaulBinPrefixPowerLinked.target (.imp FaulPmRowValueLinked.target (.imp FaulPmRowTailLinked.target fullTarget)))))) := terminalExact ▸ FaulPmRowDifferenceLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulBinSumTotalLinked.target)
    FaulBinSumTotalLinked.paProof.2.1 h0 FaulBinSumTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulPmRowTotalLinked.target)
    FaulPmRowTotalLinked.paProof.2.1 h1 FaulPmRowTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulPolytermValueLinked.target)
    FaulPolytermValueLinked.paProof.2.1 h2 FaulPolytermValueLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := FaulBinPrefixPowerLinked.target)
    FaulBinPrefixPowerLinked.paProof.2.1 h3 FaulBinPrefixPowerLinked.paProof.2.2
  have h5 := Derives.app (m := .pa) (a := FaulPmRowValueLinked.target)
    FaulPmRowValueLinked.paProof.2.1 h4 FaulPmRowValueLinked.paProof.2.2
  have h6 := Derives.app (m := .pa) (a := FaulPmRowTailLinked.target)
    FaulPmRowTailLinked.paProof.2.1 h5 FaulPmRowTailLinked.paProof.2.2
  exact h6
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulPmRowDifferenceFormal
#print axioms Peanlib.FaulPmRowDifferenceFormal.fullTargetExact
#print axioms Peanlib.FaulPmRowDifferenceFormal.fullDerivation
#print axioms Peanlib.FaulPmRowDifferenceFormal.fullPA
#print axioms Peanlib.FaulPmRowDifferenceFormal.exportedNegative
