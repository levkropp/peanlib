import Replay
import FaulTransformColsBalanceEvenLinked
import FaulTransformColsFoldEvenLinked
import FaulTransformColBalanceEvenFormal
namespace Peanlib.FaulTransformColsBalanceEvenFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulTransformColsBalanceEvenLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n4
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
z
s 8
+ 9 1
v n1
* 9 11
s 12
= 10 13
imp 14 4
all 15
imp 16 4
v n2
* 1 13
+ 19 8
= 18 20
imp 21 4
all 22
imp 23 4
imp 24 4
imp 17 25
imp 26 4
v n5
s 28
+ 29 1
v n6
s 31
* 32 11
s 33
= 30 34
imp 35 4
all 36
imp 37 4
* 1 34
+ 39 28
= 18 40
imp 41 4
all 42
imp 43 4
imp 44 4
imp 38 45
imp 46 4
s 11
+ 48 1
v n7
= 49 50
imp 51 4
all 52
imp 53 4
s 18
+ 55 1
v n3
s 57
* 58 0
s 59
= 56 60
imp 61 4
all 62
imp 63 4
* 1 60
+ 65 18
= 28 66
imp 67 4
all 68
imp 69 4
imp 70 4
imp 64 71
imp 72 4
+ 58 1
v n11
s 75
* 76 11
s 77
= 74 78
imp 79 4
all 80
imp 81 4
* 1 78
+ 83 57
= 18 84
imp 85 4
all 86
imp 87 4
imp 88 4
imp 82 89
imp 90 4
v n12
= 49 92
imp 93 4
all 94
imp 95 4
v n19
s 97
+ 98 1
v n8
= 99 100
imp 101 4
all 102
imp 103 4
= 1 8
imp 104 105
+ 100 1
= 107 97
imp 108 4
all 109
imp 110 4
+ 75 57
v n22
= 112 113
s 9
+ 115 1
= 116 13
imp 117 4
all 118
imp 119 4
+ 19 9
= 18 121
imp 122 4
all 123
imp 124 4
imp 125 4
imp 120 126
imp 127 4
v n27
= 56 129
imp 130 4
all 131
imp 132 4
* 55 57
s 134
= 49 135
imp 136 4
all 137
imp 138 4
* 1 135
+ 140 11
= 0 141
imp 142 4
all 143
imp 144 4
imp 145 4
imp 139 146
imp 147 4
* 55 11
s 149
+ 150 1
s 55
* 152 57
s 153
= 151 154
imp 155 4
all 156
imp 157 4
* 1 154
+ 159 149
= 0 160
imp 161 4
all 162
imp 163 4
imp 164 4
imp 158 165
imp 166 4
imp 148 167
imp 133 168
all 169
all 170
v n25
s 172
* 173 11
s 174
= 30 175
imp 176 4
all 177
imp 178 4
* 1 175
+ 180 28
= 18 181
imp 182 4
all 183
imp 184 4
imp 185 4
imp 179 186
imp 187 4
imp 188 4
imp 171 189
imp 190 4
imp 191 4
imp 128 192
imp 193 4
imp 194 4
all 195
imp 196 4
imp 197 4
all 198
imp 199 4
v n16
= 56 201
imp 202 4
all 203
imp 204 4
imp 205 168
all 206
all 207
s 0
+ 209 1
v n14
s 211
* 212 11
s 213
= 210 214
imp 215 4
all 216
imp 217 4
* 1 214
+ 219 0
= 18 220
imp 221 4
all 222
imp 223 4
imp 224 4
imp 218 225
imp 226 4
imp 227 4
imp 208 228
imp 229 4
imp 230 4
imp 128 231
imp 232 4
imp 233 4
all 234
imp 235 4
imp 236 4
all 237
imp 238 4
= 56 100
imp 240 4
all 241
imp 242 4
imp 243 168
all 244
all 245
= 74 34
imp 247 4
all 248
imp 249 4
+ 39 57
= 18 251
imp 252 4
all 253
imp 254 4
imp 255 4
imp 250 256
imp 257 4
imp 258 4
imp 246 259
imp 260 4
imp 261 4
imp 128 262
imp 263 4
imp 264 4
all 265
imp 266 4
imp 267 4
all 268
imp 269 4
* 11 1
* 271 0
= 272 18
imp 273 4
imp 270 274
imp 275 4
imp 276 4
imp 239 277
imp 278 4
imp 279 4
imp 200 280
imp 281 4
imp 282 4
imp 114 283
imp 284 4
imp 285 4
all 286
imp 287 4
imp 288 4
all 289
imp 290 4
imp 291 4
all 292
imp 293 4
imp 294 4
all 295
imp 296 4
imp 111 297
imp 298 4
imp 106 299
imp 300 4
= 100 2
imp 302 4
all 303
imp 304 4
= 18 1
imp 305 306
imp 305 4
= 18 8
imp 308 309
imp 310 4
imp 307 311
imp 312 4
imp 313 4
imp 301 314
imp 315 4
imp 316 4
all 317
imp 318 4
s 50
+ 320 1
= 321 92
imp 322 4
all 323
imp 324 4
imp 325 105
+ 92 1
= 327 50
imp 328 4
all 329
imp 330 4
v n15
+ 332 57
v n10
= 333 334
= 56 332
imp 336 4
all 337
imp 338 4
imp 339 168
all 340
all 341
v n13
s 343
* 344 11
s 345
= 30 346
imp 347 4
all 348
imp 349 4
* 1 346
+ 351 28
= 18 352
imp 353 4
all 354
imp 355 4
imp 356 4
imp 350 357
imp 358 4
imp 359 4
imp 342 360
imp 361 4
imp 362 4
imp 128 363
imp 364 4
imp 365 4
all 366
imp 367 4
imp 368 4
all 369
imp 370 4
v n20
= 56 372
imp 373 4
all 374
imp 375 4
imp 376 168
all 377
all 378
v n18
s 380
* 381 11
s 382
= 210 383
imp 384 4
all 385
imp 386 4
* 1 383
+ 388 0
= 18 389
imp 390 4
all 391
imp 392 4
imp 393 4
imp 387 394
imp 395 4
imp 396 4
imp 379 397
imp 398 4
imp 399 4
imp 128 400
imp 401 4
imp 402 4
all 403
imp 404 4
imp 405 4
all 406
imp 407 4
imp 408 277
imp 409 4
imp 410 4
imp 371 411
imp 412 4
imp 413 4
imp 335 414
imp 415 4
imp 416 4
all 417
imp 418 4
imp 419 4
all 420
imp 421 4
imp 422 4
all 423
imp 424 4
imp 425 4
all 426
imp 427 4
imp 331 428
imp 429 4
imp 326 430
imp 431 4
= 57 271
imp 433 4
imp 432 434
imp 435 4
imp 436 4
imp 319 437
imp 438 4
imp 439 4
all 440
imp 441 4
imp 442 4
all 443
imp 444 4
s 334
v n17
* 446 447
s 448
= 49 449
imp 450 4
all 451
imp 452 4
* 1 449
+ 454 11
= 380 455
imp 456 4
all 457
imp 458 4
imp 459 4
imp 453 460
imp 461 4
= 18 271
imp 463 4
imp 462 464
imp 465 4
imp 466 4
imp 445 467
imp 468 4
imp 469 4
all 470
imp 471 4
imp 472 4
all 473
imp 474 4
+ 18 11
s 476
+ 477 1
s 58
* 479 0
s 480
= 478 481
imp 482 4
all 483
imp 484 4
* 1 481
+ 486 476
= 28 487
imp 488 4
all 489
imp 490 4
imp 491 4
imp 485 492
imp 493 4
imp 494 4
imp 475 495
imp 496 4
imp 497 4
imp 73 498
imp 499 4
imp 500 4
all 501
imp 502 4
imp 503 4
all 504
imp 505 4
imp 96 506
all 507
imp 508 4
imp 91 509
imp 510 4
imp 511 4
imp 27 512
imp 513 4
imp 514 4
all 515
imp 516 4
imp 517 4
all 518
imp 519 4
imp 520 495
imp 521 4
imp 522 4
imp 73 523
imp 524 4
imp 525 4
all 526
imp 527 4
imp 528 4
all 529
imp 530 4
imp 54 531
all 532
imp 533 4
imp 47 534
imp 535 4
imp 536 4
imp 27 537
imp 538 4
imp 539 4
all 540
imp 541 4
imp 542 4
all 543
imp 544 4
= 210 34
imp 546 4
all 547
imp 548 4
+ 39 0
= 18 550
imp 551 4
all 552
imp 553 4
imp 554 4
imp 549 555
imp 556 4
imp 308 306
imp 305 309
imp 559 4
imp 558 560
imp 561 4
imp 562 4
imp 301 563
imp 564 4
imp 565 4
all 566
imp 567 4
imp 568 437
imp 569 4
imp 570 4
all 571
imp 572 4
imp 573 4
all 574
imp 575 4
imp 576 467
imp 577 4
imp 578 4
all 579
imp 580 4
imp 581 4
all 582
imp 583 4
imp 584 495
imp 585 4
imp 586 4
imp 73 587
imp 588 4
imp 589 4
all 590
imp 591 4
imp 592 4
all 593
imp 594 4
imp 96 595
all 596
imp 597 4
imp 91 598
imp 599 4
imp 600 4
imp 27 601
imp 602 4
imp 603 4
all 604
imp 605 4
imp 606 4
all 607
imp 608 4
imp 609 495
imp 610 4
imp 611 4
imp 73 612
imp 613 4
imp 614 4
all 615
imp 616 4
imp 617 4
all 618
imp 619 4
imp 54 620
all 621
imp 622 4
imp 557 623
imp 624 4
imp 625 4
imp 27 626
imp 627 4
imp 628 4
all 629
imp 630 4
imp 631 4
all 632
imp 633 4
* 29 92
s 635
= 56 636
imp 637 4
all 638
imp 639 4
* 1 636
+ 641 18
= 343 642
imp 643 4
all 644
imp 645 4
imp 646 4
imp 640 647
imp 648 4
+ 76 1
= 650 28
imp 651 4
all 652
imp 653 4
imp 654 105
+ 28 1
= 656 75
imp 657 4
all 658
imp 659 4
+ 100 57
= 661 211
= 56 97
imp 663 4
all 664
imp 665 4
imp 666 168
all 667
all 668
s 447
* 670 11
s 671
= 30 672
imp 673 4
all 674
imp 675 4
* 1 672
+ 677 28
= 18 678
imp 679 4
all 680
imp 681 4
imp 682 4
imp 676 683
imp 684 4
imp 685 4
imp 669 686
imp 687 4
imp 688 4
imp 128 689
imp 690 4
imp 691 4
all 692
imp 693 4
imp 694 4
all 695
imp 696 4
= 56 343
imp 698 4
all 699
imp 700 4
imp 701 168
all 702
all 703
= 210 78
imp 705 4
all 706
imp 707 4
+ 83 0
= 18 709
imp 710 4
all 711
imp 712 4
imp 713 4
imp 708 714
imp 715 4
imp 716 4
imp 704 717
imp 718 4
imp 719 4
imp 128 720
imp 721 4
imp 722 4
all 723
imp 724 4
imp 725 4
all 726
imp 727 4
imp 728 277
imp 729 4
imp 730 4
imp 697 731
imp 732 4
imp 733 4
imp 662 734
imp 735 4
imp 736 4
all 737
imp 738 4
imp 739 4
all 740
imp 741 4
imp 742 4
all 743
imp 744 4
imp 745 4
all 746
imp 747 4
imp 660 748
imp 749 4
imp 655 750
imp 751 4
imp 752 464
imp 753 4
imp 754 4
imp 649 755
imp 756 4
imp 757 4
all 758
imp 759 4
imp 760 4
all 761
imp 762 4
imp 763 495
imp 764 4
imp 765 4
imp 73 766
imp 767 4
imp 768 4
all 769
imp 770 4
imp 771 4
all 772
imp 773 4
imp 54 774
all 775
imp 776 4
imp 258 777
imp 778 4
imp 779 4
imp 27 780
imp 781 4
imp 782 4
all 783
imp 784 4
imp 785 4
all 786
imp 787 4
+ 18 1
= 789 11
imp 788 790
imp 634 791
imp 545 792
imp 7 793
all 794
all 795
all 796
all 797
all 798
all 799"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulTransformColsBalanceEvenLinked.target = (.imp FaulTransformColsFoldEvenLinked.target (.imp Peanlib.FaulTransformColBalanceEvenFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulTransformColsFoldEvenLinked.target (.imp Peanlib.FaulTransformColBalanceEvenFormal.fullTarget fullTarget)) := terminalExact ▸ FaulTransformColsBalanceEvenLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulTransformColsFoldEvenLinked.target)
    FaulTransformColsFoldEvenLinked.paProof.2.1 h0 FaulTransformColsFoldEvenLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulTransformColBalanceEvenFormal.fullTarget)
    Peanlib.FaulTransformColBalanceEvenFormal.fullPA.2.1 h1 Peanlib.FaulTransformColBalanceEvenFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulTransformColsBalanceEvenFormal
#print axioms Peanlib.FaulTransformColsBalanceEvenFormal.fullTargetExact
#print axioms Peanlib.FaulTransformColsBalanceEvenFormal.fullDerivation
#print axioms Peanlib.FaulTransformColsBalanceEvenFormal.fullPA
#print axioms Peanlib.FaulTransformColsBalanceEvenFormal.exportedNegative
