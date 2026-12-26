import Replay
import FaulKernelEvenPrefixShiftOddLinked
import FaulKernelEvenShiftOddLinked
import FaulKernelEvenPrefixBeforeLinked
namespace Peanlib.FaulKernelEvenPrefixShiftOddFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulKernelEvenPrefixShiftOddLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
imp 7 4
+ 0 1
v n4
= 9 10
imp 11 4
all 12
imp 13 4
v n2
v n1
+ 15 16
= 17 0
imp 14 18
+ 10 1
= 20 0
imp 21 4
all 22
imp 23 4
z
= 16 25
imp 24 26
imp 27 4
imp 19 28
imp 29 4
s 10
+ 31 1
= 32 0
imp 33 4
all 34
imp 35 4
= 1 25
imp 36 37
v n6
+ 39 0
v n7
= 40 41
s 25
s 43
+ 44 1
* 43 16
s 46
= 45 47
imp 48 4
all 49
imp 50 4
* 1 47
+ 52 43
= 15 53
imp 54 4
all 55
imp 56 4
imp 57 4
imp 51 58
imp 59 4
s 15
+ 61 1
v n12
= 62 63
imp 64 4
all 65
imp 66 4
s 16
+ 68 1
* 61 0
s 70
= 69 71
imp 72 4
all 73
imp 74 4
* 1 71
+ 76 16
= 10 77
imp 78 4
all 79
imp 80 4
imp 81 4
imp 75 82
imp 83 4
* 61 16
s 85
+ 86 1
s 61
* 88 0
s 89
= 87 90
imp 91 4
all 92
imp 93 4
* 1 90
+ 95 85
= 10 96
imp 97 4
all 98
imp 99 4
imp 100 4
imp 94 101
imp 102 4
imp 84 103
imp 67 104
all 105
all 106
v n5
s 108
+ 109 1
v n10
s 111
* 112 16
s 113
= 110 114
imp 115 4
all 116
imp 117 4
* 1 114
+ 119 108
= 15 120
imp 121 4
all 122
imp 123 4
imp 124 4
imp 118 125
imp 126 4
imp 127 4
imp 107 128
imp 129 4
imp 130 4
imp 60 131
imp 132 4
imp 133 4
all 134
imp 135 4
imp 136 4
all 137
imp 138 4
v n11
= 62 140
imp 141 4
all 142
imp 143 4
imp 144 104
all 145
all 146
v n9
s 148
* 149 16
s 150
= 32 151
imp 152 4
all 153
imp 154 4
* 1 151
+ 156 10
= 15 157
imp 158 4
all 159
imp 160 4
imp 161 4
imp 155 162
imp 163 4
imp 164 4
imp 147 165
imp 166 4
imp 167 4
imp 60 168
imp 169 4
imp 170 4
all 171
imp 172 4
imp 173 4
all 174
imp 175 4
v n8
= 62 177
imp 178 4
all 179
imp 180 4
imp 181 104
all 182
all 183
s 0
+ 185 1
s 39
* 187 16
s 188
= 186 189
imp 190 4
all 191
imp 192 4
* 1 189
+ 194 0
= 15 195
imp 196 4
all 197
imp 198 4
imp 199 4
imp 193 200
imp 201 4
imp 202 4
imp 184 203
imp 204 4
imp 205 4
imp 60 206
imp 207 4
imp 208 4
all 209
imp 210 4
imp 211 4
all 212
imp 213 4
* 16 1
* 215 10
= 216 15
imp 217 4
imp 214 218
imp 219 4
imp 220 4
imp 176 221
imp 222 4
imp 223 4
imp 139 224
imp 225 4
imp 226 4
imp 42 227
imp 228 4
imp 229 4
all 230
imp 231 4
imp 232 4
all 233
imp 234 4
imp 235 4
all 236
imp 237 4
imp 238 4
all 239
imp 240 4
imp 14 241
imp 242 4
imp 38 243
imp 244 4
+ 43 1
= 246 47
imp 247 4
all 248
imp 249 4
+ 52 25
= 15 251
imp 252 4
all 253
imp 254 4
imp 255 4
imp 250 256
imp 257 4
+ 177 108
s 259
* 260 16
s 261
= 32 262
imp 263 4
all 264
imp 265 4
* 1 262
+ 267 10
= 15 268
imp 269 4
all 270
imp 271 4
imp 272 4
imp 266 273
imp 274 4
+ 148 39
= 69 276
imp 277 4
all 278
imp 279 4
* 185 10
s 281
= 62 282
imp 283 4
all 284
imp 285 4
* 1 282
+ 287 15
= 108 288
imp 289 4
all 290
imp 291 4
imp 292 4
imp 286 293
imp 294 4
v n15
s 296
+ 297 1
= 298 39
imp 299 4
all 300
imp 301 4
imp 302 37
+ 39 1
= 304 296
imp 305 4
all 306
imp 307 4
+ 148 0
v n18
= 309 310
v n23
= 62 312
imp 313 4
all 314
imp 315 4
imp 316 104
all 317
all 318
v n21
s 320
* 321 16
s 322
= 110 323
imp 324 4
all 325
imp 326 4
* 1 323
+ 328 108
= 15 329
imp 330 4
all 331
imp 332 4
imp 333 4
imp 327 334
imp 335 4
imp 336 4
imp 319 337
imp 338 4
imp 339 4
imp 60 340
imp 341 4
imp 342 4
all 343
imp 344 4
imp 345 4
all 346
imp 347 4
v n14
= 62 349
imp 350 4
all 351
imp 352 4
imp 353 104
all 354
all 355
s 63
* 357 16
s 358
= 32 359
imp 360 4
all 361
imp 362 4
* 1 359
+ 364 10
= 15 365
imp 366 4
all 367
imp 368 4
imp 369 4
imp 363 370
imp 371 4
imp 372 4
imp 356 373
imp 374 4
imp 375 4
imp 60 376
imp 377 4
imp 378 4
all 379
imp 380 4
imp 381 4
all 382
imp 383 4
imp 384 221
imp 385 4
imp 386 4
imp 348 387
imp 388 4
imp 389 4
imp 311 390
imp 391 4
imp 392 4
all 393
imp 394 4
imp 395 4
all 396
imp 397 4
imp 398 4
all 399
imp 400 4
imp 401 4
all 402
imp 403 4
imp 308 404
imp 405 4
imp 303 406
imp 407 4
= 39 2
imp 409 4
all 410
imp 411 4
= 15 1
imp 412 413
imp 412 4
= 15 25
imp 415 416
imp 417 4
imp 414 418
imp 419 4
imp 420 4
imp 408 421
imp 422 4
imp 423 4
all 424
imp 425 4
v n13
= 110 427
imp 428 4
all 429
imp 430 4
imp 431 37
+ 427 1
= 433 108
imp 434 4
all 435
imp 436 4
v n16
+ 438 0
= 439 177
= 62 427
imp 441 4
all 442
imp 443 4
imp 444 104
all 445
all 446
s 140
* 448 16
s 449
= 110 450
imp 451 4
all 452
imp 453 4
* 1 450
+ 455 108
= 15 456
imp 457 4
all 458
imp 459 4
imp 460 4
imp 454 461
imp 462 4
imp 463 4
imp 447 464
imp 465 4
imp 466 4
imp 60 467
imp 468 4
imp 469 4
all 470
imp 471 4
imp 472 4
all 473
imp 474 4
= 62 320
imp 476 4
all 477
imp 478 4
imp 479 104
all 480
all 481
v n19
s 483
* 484 16
s 485
= 32 486
imp 487 4
all 488
imp 489 4
* 1 486
+ 491 10
= 15 492
imp 493 4
all 494
imp 495 4
imp 496 4
imp 490 497
imp 498 4
imp 499 4
imp 482 500
imp 501 4
imp 502 4
imp 60 503
imp 504 4
imp 505 4
all 506
imp 507 4
imp 508 4
all 509
imp 510 4
imp 511 221
imp 512 4
imp 513 4
imp 475 514
imp 515 4
imp 516 4
imp 440 517
imp 518 4
imp 519 4
all 520
imp 521 4
imp 522 4
all 523
imp 524 4
imp 525 4
all 526
imp 527 4
imp 528 4
all 529
imp 530 4
imp 437 531
imp 532 4
imp 432 533
imp 534 4
= 15 215
imp 536 4
imp 535 537
imp 538 4
imp 539 4
imp 426 540
imp 541 4
imp 542 4
all 543
imp 544 4
imp 545 4
all 546
imp 547 4
s 17
+ 549 1
s 185
* 551 10
s 552
= 550 553
imp 554 4
all 555
imp 556 4
* 1 553
+ 558 17
= 108 559
imp 560 4
all 561
imp 562 4
imp 563 4
imp 557 564
imp 565 4
imp 566 4
imp 548 567
imp 568 4
imp 569 4
imp 295 570
imp 571 4
imp 572 4
all 573
imp 574 4
imp 575 4
all 576
imp 577 4
imp 280 578
all 579
imp 580 4
imp 275 581
imp 582 4
imp 583 4
imp 258 584
imp 585 4
imp 586 4
all 587
imp 588 4
imp 589 4
all 590
imp 591 4
* 109 16
s 593
= 186 594
imp 595 4
all 596
imp 597 4
* 1 594
+ 599 0
= 15 600
imp 601 4
all 602
imp 603 4
imp 604 4
imp 598 605
imp 606 4
= 69 39
imp 608 4
all 609
imp 610 4
+ 448 1
= 612 10
imp 613 4
all 614
imp 615 4
imp 616 37
= 20 140
imp 618 4
all 619
imp 620 4
+ 41 0
= 622 349
= 62 483
imp 624 4
all 625
imp 626 4
imp 627 104
all 628
all 629
v n17
s 631
* 632 16
s 633
= 110 634
imp 635 4
all 636
imp 637 4
* 1 634
+ 639 108
= 15 640
imp 641 4
all 642
imp 643 4
imp 644 4
imp 638 645
imp 646 4
imp 647 4
imp 630 648
imp 649 4
imp 650 4
imp 60 651
imp 652 4
imp 653 4
all 654
imp 655 4
imp 656 4
all 657
imp 658 4
= 32 114
imp 660 4
all 661
imp 662 4
+ 119 10
= 15 664
imp 665 4
all 666
imp 667 4
imp 668 4
imp 663 669
imp 670 4
imp 671 4
imp 107 672
imp 673 4
imp 674 4
imp 60 675
imp 676 4
imp 677 4
all 678
imp 679 4
imp 680 4
all 681
imp 682 4
imp 683 221
imp 684 4
imp 685 4
imp 659 686
imp 687 4
imp 688 4
imp 623 689
imp 690 4
imp 691 4
all 692
imp 693 4
imp 694 4
all 695
imp 696 4
imp 697 4
all 698
imp 699 4
imp 700 4
all 701
imp 702 4
imp 621 703
imp 704 4
imp 617 705
imp 706 4
= 10 2
imp 708 4
all 709
imp 710 4
imp 711 4
= 16 1
imp 712 713
imp 711 26
imp 715 4
imp 714 716
imp 717 4
imp 718 4
imp 707 719
imp 720 4
imp 721 4
all 722
imp 723 4
imp 724 567
imp 725 4
imp 726 4
imp 295 727
imp 728 4
imp 729 4
all 730
imp 731 4
imp 732 4
all 733
imp 734 4
imp 611 735
all 736
imp 737 4
imp 607 738
imp 739 4
imp 740 4
imp 258 741
imp 742 4
imp 743 4
all 744
imp 745 4
imp 746 4
all 747
imp 748 4
* 0 1
= 16 750
imp 749 751
imp 592 752
all 753
all 754
all 755
imp 245 756
imp 30 757
imp 8 758
all 759
all 760
all 761
all 762"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulKernelEvenPrefixShiftOddLinked.target = (.imp FaulKernelEvenShiftOddLinked.target (.imp FaulKernelEvenPrefixBeforeLinked.target fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulKernelEvenShiftOddLinked.target (.imp FaulKernelEvenPrefixBeforeLinked.target fullTarget)) := terminalExact ▸ FaulKernelEvenPrefixShiftOddLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulKernelEvenShiftOddLinked.target)
    FaulKernelEvenShiftOddLinked.paProof.2.1 h0 FaulKernelEvenShiftOddLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulKernelEvenPrefixBeforeLinked.target)
    FaulKernelEvenPrefixBeforeLinked.paProof.2.1 h1 FaulKernelEvenPrefixBeforeLinked.paProof.2.2
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulKernelEvenPrefixShiftOddFormal
#print axioms Peanlib.FaulKernelEvenPrefixShiftOddFormal.fullTargetExact
#print axioms Peanlib.FaulKernelEvenPrefixShiftOddFormal.fullDerivation
#print axioms Peanlib.FaulKernelEvenPrefixShiftOddFormal.fullPA
#print axioms Peanlib.FaulKernelEvenPrefixShiftOddFormal.exportedNegative
