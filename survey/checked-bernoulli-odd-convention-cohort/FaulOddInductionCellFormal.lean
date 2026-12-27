import Replay
import FaulOddInductionCellLinked
import FaulUniformTotalLinked
import FaulUniformPeelLinked
import FaulOddPrefixGeneralFormal
import FaulOddCancelCellFormal
namespace Peanlib.FaulOddInductionCellFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulOddInductionCellLinked.target))))
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n0
+ 0 1
v n8
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 5
all 16
imp 17 5
v n2
* 1 14
+ 20 9
= 19 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 18 26
imp 27 5
v n4
s 29
+ 30 1
v n5
s 32
* 33 12
s 34
= 31 35
imp 36 5
all 37
imp 38 5
* 1 35
+ 40 29
= 19 41
imp 42 5
all 43
imp 44 5
imp 45 5
imp 39 46
imp 47 5
s 12
+ 49 1
v n6
= 50 51
imp 52 5
all 53
imp 54 5
s 19
+ 56 1
s 0
* 58 29
s 59
= 57 60
imp 61 5
all 62
imp 63 5
* 1 60
+ 65 19
= 32 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 64 71
imp 72 5
v n22
* 33 74
s 75
= 57 76
imp 77 5
all 78
imp 79 5
v n23
* 1 76
+ 82 19
= 81 83
imp 84 5
all 85
imp 86 5
imp 87 5
imp 80 88
imp 89 5
v n10
s 91
+ 92 1
= 93 32
imp 94 5
all 95
imp 96 5
= 1 9
imp 97 98
+ 32 1
= 100 91
imp 101 5
all 102
imp 103 5
+ 3 0
v n13
= 105 106
s 10
+ 108 1
= 109 14
imp 110 5
all 111
imp 112 5
+ 20 10
= 19 114
imp 115 5
all 116
imp 117 5
imp 118 5
imp 113 119
imp 120 5
v n18
= 57 122
imp 123 5
all 124
imp 125 5
* 56 0
s 127
= 50 128
imp 129 5
all 130
imp 131 5
* 1 128
+ 133 12
= 29 134
imp 135 5
all 136
imp 137 5
imp 138 5
imp 132 139
imp 140 5
* 56 12
s 142
+ 143 1
s 56
* 145 0
s 146
= 144 147
imp 148 5
all 149
imp 150 5
* 1 147
+ 152 142
= 29 153
imp 154 5
all 155
imp 156 5
imp 157 5
imp 151 158
imp 159 5
imp 141 160
imp 126 161
all 162
all 163
+ 33 1
v n16
s 166
* 167 12
s 168
= 165 169
imp 170 5
all 171
imp 172 5
* 1 169
+ 174 32
= 19 175
imp 176 5
all 177
imp 178 5
imp 179 5
imp 173 180
imp 181 5
imp 182 5
imp 164 183
imp 184 5
imp 185 5
imp 121 186
imp 187 5
imp 188 5
all 189
imp 190 5
imp 191 5
all 192
imp 193 5
= 57 106
imp 195 5
all 196
imp 197 5
imp 198 161
all 199
all 200
v n11
s 202
* 203 12
s 204
= 31 205
imp 206 5
all 207
imp 208 5
* 1 205
+ 210 29
= 19 211
imp 212 5
all 213
imp 214 5
imp 215 5
imp 209 216
imp 217 5
imp 218 5
imp 201 219
imp 220 5
imp 221 5
imp 121 222
imp 223 5
imp 224 5
all 225
imp 226 5
imp 227 5
all 228
imp 229 5
= 57 3
imp 231 5
all 232
imp 233 5
imp 234 161
all 235
all 236
+ 58 1
s 51
* 239 12
s 240
= 238 241
imp 242 5
all 243
imp 244 5
* 1 241
+ 246 0
= 19 247
imp 248 5
all 249
imp 250 5
imp 251 5
imp 245 252
imp 253 5
imp 254 5
imp 237 255
imp 256 5
imp 257 5
imp 121 258
imp 259 5
imp 260 5
all 261
imp 262 5
imp 263 5
all 264
imp 265 5
* 12 1
* 267 29
= 268 19
imp 269 5
imp 266 270
imp 271 5
imp 272 5
imp 230 273
imp 274 5
imp 275 5
imp 194 276
imp 277 5
imp 278 5
imp 107 279
imp 280 5
imp 281 5
all 282
imp 283 5
imp 284 5
all 285
imp 286 5
imp 287 5
all 288
imp 289 5
imp 290 5
all 291
imp 292 5
imp 104 293
imp 294 5
imp 99 295
imp 296 5
= 19 267
imp 298 5
imp 297 299
imp 300 5
imp 301 5
imp 90 302
imp 303 5
imp 304 5
all 305
imp 306 5
imp 307 5
all 308
imp 309 5
+ 19 12
s 311
+ 312 1
s 58
* 314 29
s 315
= 313 316
imp 317 5
all 318
imp 319 5
* 1 316
+ 321 311
= 32 322
imp 323 5
all 324
imp 325 5
imp 326 5
imp 320 327
imp 328 5
imp 329 5
imp 310 330
imp 331 5
imp 332 5
imp 73 333
imp 334 5
imp 335 5
all 336
imp 337 5
imp 338 5
all 339
imp 340 5
imp 55 341
all 342
imp 343 5
imp 48 344
imp 345 5
imp 346 5
imp 28 347
imp 348 5
imp 349 5
all 350
imp 351 5
imp 352 5
all 353
imp 354 5
= 238 35
imp 356 5
all 357
imp 358 5
+ 40 0
= 19 360
imp 361 5
all 362
imp 363 5
imp 364 5
imp 359 365
imp 366 5
v n20
* 33 368
s 369
= 57 370
imp 371 5
all 372
imp 373 5
v n21
* 1 370
+ 376 19
= 375 377
imp 378 5
all 379
imp 380 5
imp 381 5
imp 374 382
imp 383 5
imp 384 302
imp 385 5
imp 386 5
all 387
imp 388 5
imp 389 5
all 390
imp 391 5
imp 392 330
imp 393 5
imp 394 5
imp 73 395
imp 396 5
imp 397 5
all 398
imp 399 5
imp 400 5
all 401
imp 402 5
imp 55 403
all 404
imp 405 5
imp 367 406
imp 407 5
imp 408 5
imp 28 409
imp 410 5
imp 411 5
all 412
imp 413 5
imp 414 5
all 415
imp 416 5
* 19 51
+ 1 418
= 12 419
imp 417 420
imp 355 421
imp 8 422
all 423
all 424
all 425
* 33 122
s 427
= 57 428
imp 429 5
all 430
imp 431 5
v n19
* 1 428
+ 434 19
= 433 435
imp 436 5
all 437
imp 438 5
imp 439 5
imp 432 440
imp 441 5
imp 442 302
imp 443 5
imp 444 5
all 445
imp 446 5
imp 447 5
all 448
imp 449 5
imp 450 330
imp 451 5
imp 452 5
imp 73 453
imp 454 5
imp 455 5
all 456
imp 457 5
imp 458 5
all 459
imp 460 5
imp 55 461
all 462
imp 463 5
imp 48 464
imp 465 5
imp 466 5
imp 28 467
imp 468 5
imp 469 5
all 470
imp 471 5
imp 472 5
all 473
imp 474 5
* 33 166
s 476
= 57 477
imp 478 5
all 479
imp 480 5
v n17
* 1 477
+ 483 19
= 482 484
imp 485 5
all 486
imp 487 5
imp 488 5
imp 481 489
imp 490 5
imp 491 302
imp 492 5
imp 493 5
all 494
imp 495 5
imp 496 5
all 497
imp 498 5
imp 499 330
imp 500 5
imp 501 5
imp 73 502
imp 503 5
imp 504 5
all 505
imp 506 5
imp 507 5
all 508
imp 509 5
imp 55 510
all 511
imp 512 5
imp 367 513
imp 514 5
imp 515 5
imp 28 516
imp 517 5
imp 518 5
all 519
imp 520 5
imp 521 5
all 522
imp 523 5
= 19 10
+ 1 51
= 12 526
imp 525 527
imp 525 5
= 12 1
imp 529 530
imp 531 5
imp 528 532
imp 533 5
imp 524 534
imp 475 535
imp 8 536
all 537
all 538
all 539
v n7
= 57 541
imp 542 5
all 543
imp 544 5
* 56 91
s 546
= 50 547
imp 548 5
all 549
imp 550 5
* 1 547
+ 552 12
= 202 553
imp 554 5
all 555
imp 556 5
imp 557 5
imp 551 558
imp 559 5
* 30 166
s 561
= 57 562
imp 563 5
all 564
imp 565 5
* 1 562
+ 567 19
= 482 568
imp 569 5
all 570
imp 571 5
imp 572 5
imp 566 573
imp 574 5
v n14
* 30 576
s 577
= 50 578
imp 579 5
all 580
imp 581 5
v n15
* 1 578
+ 584 12
= 583 585
imp 586 5
all 587
imp 588 5
imp 589 5
imp 582 590
imp 591 5
+ 1 1
= 29 593
imp 594 5
all 595
imp 596 5
= 19 12
imp 597 598
imp 597 5
= 19 1
imp 600 601
imp 602 5
imp 599 603
imp 604 5
imp 605 5
imp 592 606
imp 607 5
imp 608 5
imp 575 609
imp 610 5
imp 611 5
all 612
imp 613 5
imp 614 5
all 615
imp 616 5
imp 560 617
imp 545 618
all 619
all 620
* 56 3
s 622
= 50 623
imp 624 5
all 625
imp 626 5
v n9
* 1 623
+ 629 12
= 628 630
imp 631 5
all 632
imp 633 5
imp 634 5
imp 627 635
imp 636 5
= 57 578
imp 638 5
all 639
imp 640 5
+ 584 19
= 583 642
imp 643 5
all 644
imp 645 5
imp 646 5
imp 641 647
imp 648 5
= 50 562
imp 650 5
all 651
imp 652 5
+ 567 12
= 482 654
imp 655 5
all 656
imp 657 5
imp 658 5
imp 653 659
imp 660 5
imp 661 606
imp 662 5
imp 663 5
imp 649 664
imp 665 5
imp 666 5
all 667
imp 668 5
imp 669 5
all 670
imp 671 5
imp 637 672
imp 545 673
all 674
all 675
= 238 32
imp 677 5
all 678
imp 679 5
= 2 32
imp 681 5
all 682
imp 683 5
= 11 32
imp 685 5
all 686
imp 687 5
= 109 32
imp 689 5
all 690
imp 691 5
= 109 0
imp 693 5
all 694
imp 695 5
= 0 593
imp 697 5
all 698
imp 699 5
imp 700 5
= 238 51
imp 702 5
all 703
imp 704 5
* 58 583
s 706
= 57 707
imp 708 5
all 709
imp 710 5
* 1 707
+ 712 19
= 166 713
imp 714 5
all 715
imp 716 5
imp 717 5
imp 711 718
imp 719 5
* 58 106
s 721
= 50 722
imp 723 5
all 724
imp 725 5
* 1 722
+ 727 12
= 576 728
imp 729 5
all 730
imp 731 5
imp 732 5
imp 726 733
imp 734 5
imp 735 530
imp 720 736
imp 701 737
imp 696 738
imp 705 739
all 740
all 741
all 742
v n12
* 58 744
s 745
= 57 746
imp 747 5
all 748
imp 749 5
* 1 746
+ 751 19
= 106 752
imp 753 5
all 754
imp 755 5
imp 756 5
imp 750 757
imp 758 5
* 58 91
s 760
= 50 761
imp 762 5
all 763
imp 764 5
* 1 761
+ 766 12
= 202 767
imp 768 5
all 769
imp 770 5
imp 771 5
imp 765 772
imp 773 5
imp 774 530
imp 759 775
imp 743 776
imp 701 777
imp 696 778
imp 692 779
imp 688 780
imp 684 781
imp 680 782
imp 676 783
imp 621 784
imp 540 785
imp 426 786
all 787
all 788
all 789
all 790
all 791
all 792
all 793
all 794
all 795
all 796
all 797
all 798
all 799"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulOddInductionCellLinked.target = (.imp FaulUniformTotalLinked.target (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulOddPrefixGeneralFormal.fullTarget (.imp Peanlib.FaulOddCancelCellFormal.fullTarget fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformTotalLinked.target (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulOddPrefixGeneralFormal.fullTarget (.imp Peanlib.FaulOddCancelCellFormal.fullTarget fullTarget)))) := terminalExact ▸ FaulOddInductionCellLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformTotalLinked.target)
    FaulUniformTotalLinked.paProof.2.1 h0 FaulUniformTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulUniformPeelLinked.target)
    FaulUniformPeelLinked.paProof.2.1 h1 FaulUniformPeelLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulOddPrefixGeneralFormal.fullTarget)
    Peanlib.FaulOddPrefixGeneralFormal.fullPA.2.1 h2 Peanlib.FaulOddPrefixGeneralFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulOddCancelCellFormal.fullTarget)
    Peanlib.FaulOddCancelCellFormal.fullPA.2.1 h3 Peanlib.FaulOddCancelCellFormal.fullDerivation
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulOddInductionCellFormal
#print axioms Peanlib.FaulOddInductionCellFormal.fullTargetExact
#print axioms Peanlib.FaulOddInductionCellFormal.fullDerivation
#print axioms Peanlib.FaulOddInductionCellFormal.fullPA
#print axioms Peanlib.FaulOddInductionCellFormal.exportedNegative
