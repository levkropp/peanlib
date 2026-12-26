import Replay
import FaulSignedConvPairROddLinked
import FaulTransformEvenRowsTotalLinked
import FaulTransformOddRowsTotalLinked
import FaulTransformRowcolOddFormal
namespace Peanlib.FaulSignedConvPairROddFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulSignedConvPairROddLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n2
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
imp 7 4
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 4
all 16
imp 17 4
* 1 14
+ 19 9
= 0 20
imp 21 4
all 22
imp 23 4
imp 24 4
imp 18 25
imp 26 4
v n3
s 28
+ 29 1
v n4
s 31
* 32 12
s 33
= 30 34
imp 35 4
all 36
imp 37 4
* 1 34
+ 39 28
= 0 40
imp 41 4
all 42
imp 43 4
imp 44 4
imp 38 45
imp 46 4
s 12
+ 48 1
v n5
= 49 50
imp 51 4
all 52
imp 53 4
s 0
+ 55 1
* 29 31
s 57
= 56 58
imp 59 4
all 60
imp 61 4
* 1 58
+ 63 0
= 50 64
imp 65 4
all 66
imp 67 4
imp 68 4
imp 62 69
imp 70 4
s 50
v n10
* 72 73
s 74
= 56 75
imp 76 4
all 77
imp 78 4
v n11
* 1 75
+ 81 0
= 80 82
imp 83 4
all 84
imp 85 4
imp 86 4
imp 79 87
imp 88 4
v n9
s 90
+ 91 1
= 92 50
imp 93 4
all 94
imp 95 4
= 1 9
imp 96 97
+ 50 1
= 99 90
imp 100 4
all 101
imp 102 4
v n8
+ 104 28
v n12
= 105 106
s 10
+ 108 1
= 109 14
imp 110 4
all 111
imp 112 4
+ 19 10
= 0 114
imp 115 4
all 116
imp 117 4
imp 118 4
imp 113 119
imp 120 4
v n17
= 56 122
imp 123 4
all 124
imp 125 4
* 55 28
s 127
= 49 128
imp 129 4
all 130
imp 131 4
* 1 128
+ 133 12
= 31 134
imp 135 4
all 136
imp 137 4
imp 138 4
imp 132 139
imp 140 4
* 55 12
s 142
+ 143 1
s 55
* 145 28
s 146
= 144 147
imp 148 4
all 149
imp 150 4
* 1 147
+ 152 142
= 31 153
imp 154 4
all 155
imp 156 4
imp 157 4
imp 151 158
imp 159 4
imp 141 160
imp 126 161
all 162
all 163
+ 72 1
v n15
s 166
* 167 12
s 168
= 165 169
imp 170 4
all 171
imp 172 4
* 1 169
+ 174 50
= 0 175
imp 176 4
all 177
imp 178 4
imp 179 4
imp 173 180
imp 181 4
imp 182 4
imp 164 183
imp 184 4
imp 185 4
imp 121 186
imp 187 4
imp 188 4
all 189
imp 190 4
imp 191 4
all 192
imp 193 4
v n13
= 56 195
imp 196 4
all 197
imp 198 4
imp 199 161
all 200
all 201
+ 32 1
s 80
* 204 12
s 205
= 203 206
imp 207 4
all 208
imp 209 4
* 1 206
+ 211 31
= 0 212
imp 213 4
all 214
imp 215 4
imp 216 4
imp 210 217
imp 218 4
imp 219 4
imp 202 220
imp 221 4
imp 222 4
imp 121 223
imp 224 4
imp 225 4
all 226
imp 227 4
imp 228 4
all 229
imp 230 4
= 56 104
imp 232 4
all 233
imp 234 4
imp 235 161
all 236
all 237
v n6
s 239
* 240 12
s 241
= 30 242
imp 243 4
all 244
imp 245 4
* 1 242
+ 247 28
= 0 248
imp 249 4
all 250
imp 251 4
imp 252 4
imp 246 253
imp 254 4
imp 255 4
imp 238 256
imp 257 4
imp 258 4
imp 121 259
imp 260 4
imp 261 4
all 262
imp 263 4
imp 264 4
all 265
imp 266 4
* 12 1
* 268 31
= 269 0
imp 270 4
imp 267 271
imp 272 4
imp 273 4
imp 231 274
imp 275 4
imp 276 4
imp 194 277
imp 278 4
imp 279 4
imp 107 280
imp 281 4
imp 282 4
all 283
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
imp 103 294
imp 295 4
imp 98 296
imp 297 4
= 0 268
imp 299 4
imp 298 300
imp 301 4
imp 302 4
imp 89 303
imp 304 4
imp 305 4
all 306
imp 307 4
imp 308 4
all 309
imp 310 4
+ 0 12
s 312
+ 313 1
s 29
* 315 31
s 316
= 314 317
imp 318 4
all 319
imp 320 4
* 1 317
+ 322 312
= 50 323
imp 324 4
all 325
imp 326 4
imp 327 4
imp 321 328
imp 329 4
imp 330 4
imp 311 331
imp 332 4
imp 333 4
imp 71 334
imp 335 4
imp 336 4
all 337
imp 338 4
imp 339 4
all 340
imp 341 4
imp 54 342
all 343
imp 344 4
imp 47 345
imp 346 4
imp 347 4
imp 27 348
imp 349 4
imp 350 4
all 351
imp 352 4
imp 353 4
all 354
imp 355 4
= 203 242
imp 357 4
all 358
imp 359 4
+ 247 31
= 0 361
imp 362 4
all 363
imp 364 4
imp 365 4
imp 360 366
imp 367 4
v n7
= 49 369
imp 370 4
all 371
imp 372 4
= 30 206
imp 374 4
all 375
imp 376 4
+ 211 28
= 0 378
imp 379 4
all 380
imp 381 4
imp 382 4
imp 377 383
imp 384 4
= 49 106
imp 386 4
all 387
imp 388 4
v n19
s 390
+ 391 1
= 392 195
imp 393 4
all 394
imp 395 4
imp 396 97
+ 195 1
= 398 390
imp 399 4
all 400
imp 401 4
v n16
+ 403 28
v n22
= 404 405
v n27
= 56 407
imp 408 4
all 409
imp 410 4
imp 411 161
all 412
all 413
v n25
s 415
* 416 12
s 417
= 165 418
imp 419 4
all 420
imp 421 4
* 1 418
+ 423 50
= 0 424
imp 425 4
all 426
imp 427 4
imp 428 4
imp 422 429
imp 430 4
imp 431 4
imp 414 432
imp 433 4
imp 434 4
imp 121 435
imp 436 4
imp 437 4
all 438
imp 439 4
imp 440 4
all 441
imp 442 4
v n21
= 56 444
imp 445 4
all 446
imp 447 4
imp 448 161
all 449
all 450
* 391 12
s 452
= 203 453
imp 454 4
all 455
imp 456 4
* 1 453
+ 458 31
= 0 459
imp 460 4
all 461
imp 462 4
imp 463 4
imp 457 464
imp 465 4
imp 466 4
imp 451 467
imp 468 4
imp 469 4
imp 121 470
imp 471 4
imp 472 4
all 473
imp 474 4
imp 475 4
all 476
imp 477 4
imp 478 274
imp 479 4
imp 480 4
imp 443 481
imp 482 4
imp 483 4
imp 406 484
imp 485 4
imp 486 4
all 487
imp 488 4
imp 489 4
all 490
imp 491 4
imp 492 4
all 493
imp 494 4
imp 495 4
all 496
imp 497 4
imp 402 498
imp 499 4
imp 397 500
imp 501 4
= 195 2
imp 503 4
all 504
imp 505 4
= 0 1
imp 506 507
imp 506 4
= 0 9
imp 509 510
imp 511 4
imp 508 512
imp 513 4
imp 514 4
imp 502 515
imp 516 4
imp 517 4
all 518
imp 519 4
s 106
+ 521 1
= 522 369
imp 523 4
all 524
imp 525 4
imp 526 97
+ 369 1
= 528 106
imp 529 4
all 530
imp 531 4
+ 73 28
= 533 166
v n20
= 56 535
imp 536 4
all 537
imp 538 4
imp 539 161
all 540
all 541
v n18
s 543
* 544 12
s 545
= 165 546
imp 547 4
all 548
imp 549 4
* 1 546
+ 551 50
= 0 552
imp 553 4
all 554
imp 555 4
imp 556 4
imp 550 557
imp 558 4
imp 559 4
imp 542 560
imp 561 4
imp 562 4
imp 121 563
imp 564 4
imp 565 4
all 566
imp 567 4
imp 568 4
all 569
imp 570 4
= 56 166
imp 572 4
all 573
imp 574 4
imp 575 161
all 576
all 577
s 195
* 579 12
s 580
= 203 581
imp 582 4
all 583
imp 584 4
* 1 581
+ 586 31
= 0 587
imp 588 4
all 589
imp 590 4
imp 591 4
imp 585 592
imp 593 4
imp 594 4
imp 578 595
imp 596 4
imp 597 4
imp 121 598
imp 599 4
imp 600 4
all 601
imp 602 4
imp 603 4
all 604
imp 605 4
imp 606 274
imp 607 4
imp 608 4
imp 571 609
imp 610 4
imp 611 4
imp 534 612
imp 613 4
imp 614 4
all 615
imp 616 4
imp 617 4
all 618
imp 619 4
imp 620 4
all 621
imp 622 4
imp 623 4
all 624
imp 625 4
imp 532 626
imp 627 4
imp 527 628
imp 629 4
= 28 268
imp 631 4
imp 630 632
imp 633 4
imp 634 4
imp 520 635
imp 636 4
imp 637 4
all 638
imp 639 4
imp 640 4
all 641
imp 642 4
* 72 122
s 644
= 49 645
imp 646 4
all 647
imp 648 4
* 1 645
+ 650 12
= 543 651
imp 652 4
all 653
imp 654 4
imp 655 4
imp 649 656
imp 657 4
imp 658 300
imp 659 4
imp 660 4
imp 643 661
imp 662 4
imp 663 4
all 664
imp 665 4
imp 666 4
all 667
imp 668 4
imp 669 331
imp 670 4
imp 671 4
imp 71 672
imp 673 4
imp 674 4
all 675
imp 676 4
imp 677 4
all 678
imp 679 4
imp 389 680
all 681
imp 682 4
imp 385 683
imp 684 4
imp 685 4
imp 27 686
imp 687 4
imp 688 4
all 689
imp 690 4
imp 691 4
all 692
imp 693 4
imp 694 331
imp 695 4
imp 696 4
imp 71 697
imp 698 4
imp 699 4
all 700
imp 701 4
imp 702 4
all 703
imp 704 4
imp 373 705
all 706
imp 707 4
imp 368 708
imp 709 4
imp 710 4
imp 27 711
imp 712 4
imp 713 4
all 714
imp 715 4
imp 716 4
all 717
imp 718 4
imp 509 507
imp 506 510
imp 721 4
imp 720 722
imp 723 4
imp 724 4
imp 502 725
imp 726 4
imp 727 4
all 728
imp 729 4
imp 730 635
imp 731 4
imp 732 4
all 733
imp 734 4
imp 735 4
all 736
imp 737 4
imp 738 661
imp 739 4
imp 740 4
all 741
imp 742 4
imp 743 4
all 744
imp 745 4
imp 746 331
imp 747 4
imp 748 4
imp 71 749
imp 750 4
imp 751 4
all 752
imp 753 4
imp 754 4
all 755
imp 756 4
imp 389 757
all 758
imp 759 4
imp 385 760
imp 761 4
imp 762 4
imp 27 763
imp 764 4
imp 765 4
all 766
imp 767 4
imp 768 4
all 769
imp 770 4
imp 771 331
imp 772 4
imp 773 4
imp 71 774
imp 775 4
imp 776 4
all 777
imp 778 4
imp 779 4
all 780
imp 781 4
imp 373 782
all 783
imp 784 4
imp 255 785
imp 786 4
imp 787 4
imp 27 788
imp 789 4
imp 790 4
all 791
imp 792 4
imp 793 4
all 794
imp 795 4
+ 1 0
= 12 797
imp 798 4
imp 796 799
imp 800 4
imp 801 4
imp 719 802
imp 803 4
imp 804 4
all 805
imp 806 4
imp 807 4
all 808
imp 809 4
imp 356 810
imp 8 811
all 812
all 813
all 814
all 815"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulSignedConvPairROddLinked.target = (.imp FaulTransformEvenRowsTotalLinked.target (.imp FaulTransformOddRowsTotalLinked.target (.imp Peanlib.FaulTransformRowcolOddFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulTransformEvenRowsTotalLinked.target (.imp FaulTransformOddRowsTotalLinked.target (.imp Peanlib.FaulTransformRowcolOddFormal.fullTarget fullTarget))) := terminalExact ▸ FaulSignedConvPairROddLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulTransformEvenRowsTotalLinked.target)
    FaulTransformEvenRowsTotalLinked.paProof.2.1 h0 FaulTransformEvenRowsTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulTransformOddRowsTotalLinked.target)
    FaulTransformOddRowsTotalLinked.paProof.2.1 h1 FaulTransformOddRowsTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulTransformRowcolOddFormal.fullTarget)
    Peanlib.FaulTransformRowcolOddFormal.fullPA.2.1 h2 Peanlib.FaulTransformRowcolOddFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulSignedConvPairROddFormal
#print axioms Peanlib.FaulSignedConvPairROddFormal.fullTargetExact
#print axioms Peanlib.FaulSignedConvPairROddFormal.fullDerivation
#print axioms Peanlib.FaulSignedConvPairROddFormal.fullPA
#print axioms Peanlib.FaulSignedConvPairROddFormal.exportedNegative
