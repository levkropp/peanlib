import Replay
import FaulUniformCellLinked
import FaulWtermValueFormal
namespace Peanlib.FaulUniformCellFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulUniformCellLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n8
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n10
= 12 13
imp 14 6
all 15
imp 16 6
v n1
s 18
+ 19 2
* 11 4
s 21
= 20 22
imp 23 6
all 24
imp 25 6
v n9
* 2 22
+ 28 18
= 27 29
imp 30 6
all 31
imp 32 6
imp 33 6
imp 26 34
imp 35 6
z
s 37
s 38
+ 39 2
* 38 18
s 41
= 40 42
imp 43 6
all 44
imp 45 6
* 2 42
+ 47 38
= 10 48
imp 49 6
all 50
imp 51 6
imp 52 6
imp 46 53
imp 54 6
v n19
= 12 56
imp 57 6
all 58
imp 59 6
v n3
* 11 61
s 62
= 20 63
imp 64 6
all 65
imp 66 6
* 2 63
+ 68 18
= 0 69
imp 70 6
all 71
imp 72 6
imp 73 6
imp 67 74
imp 75 6
* 11 18
s 77
+ 78 2
s 11
* 80 61
s 81
= 79 82
imp 83 6
all 84
imp 85 6
* 2 82
+ 87 77
= 0 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 76 95
imp 60 96
all 97
all 98
v n7
s 100
+ 101 2
v n17
s 103
* 104 18
s 105
= 102 106
imp 107 6
all 108
imp 109 6
* 2 106
+ 111 100
= 10 112
imp 113 6
all 114
imp 115 6
imp 116 6
imp 110 117
imp 118 6
imp 119 6
imp 99 120
imp 121 6
imp 122 6
imp 55 123
imp 124 6
imp 125 6
all 126
imp 127 6
imp 128 6
all 129
imp 130 6
v n11
s 132
= 12 133
imp 134 6
all 135
imp 136 6
imp 137 96
all 138
all 139
v n6
s 141
+ 142 2
s 27
s 144
* 145 18
s 146
= 143 147
imp 148 6
all 149
imp 150 6
* 2 147
+ 152 141
= 10 153
imp 154 6
all 155
imp 156 6
imp 157 6
imp 151 158
imp 159 6
imp 160 6
imp 140 161
imp 162 6
imp 163 6
imp 55 164
imp 165 6
imp 166 6
all 167
imp 168 6
imp 169 6
all 170
imp 171 6
= 61 37
= 10 37
imp 173 174
+ 38 2
= 176 0
imp 177 6
all 178
imp 179 6
v n5
= 20 181
imp 182 6
all 183
imp 184 6
* 0 61
+ 186 2
= 187 181
imp 188 6
imp 185 189
imp 190 6
imp 191 6
all 192
imp 193 6
imp 180 194
imp 195 6
imp 175 196
imp 197 6
= 102 100
imp 199 6
all 200
imp 201 6
= 18 37
imp 202 203
+ 100 2
= 205 100
imp 206 6
all 207
imp 208 6
+ 13 61
= 210 13
v n15
= 12 212
imp 213 6
all 214
imp 215 6
imp 216 96
all 217
all 218
s 181
+ 220 2
v n13
s 222
* 223 18
s 224
= 221 225
imp 226 6
all 227
imp 228 6
* 2 225
+ 230 181
= 10 231
imp 232 6
all 233
imp 234 6
imp 235 6
imp 229 236
imp 237 6
imp 238 6
imp 219 239
imp 240 6
imp 241 6
imp 55 242
imp 243 6
imp 244 6
all 245
imp 246 6
imp 247 6
all 248
imp 249 6
= 3 225
imp 251 6
all 252
imp 253 6
+ 230 0
= 10 255
imp 256 6
all 257
imp 258 6
imp 259 6
imp 254 260
imp 261 6
imp 262 6
imp 219 263
imp 264 6
imp 265 6
imp 55 266
imp 267 6
imp 268 6
all 269
imp 270 6
imp 271 6
all 272
imp 273 6
= 12 4
imp 275 6
all 276
imp 277 6
imp 278 96
all 279
all 280
s 61
+ 282 2
* 142 18
s 284
= 283 285
imp 286 6
all 287
imp 288 6
* 2 285
+ 290 61
= 10 291
imp 292 6
all 293
imp 294 6
imp 295 6
imp 289 296
imp 297 6
imp 298 6
imp 281 299
imp 300 6
imp 301 6
imp 55 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 307 6
all 308
imp 309 6
* 18 2
* 311 181
= 312 10
imp 313 6
imp 310 314
imp 315 6
imp 316 6
imp 274 317
imp 318 6
imp 319 6
imp 250 320
imp 321 6
imp 322 6
imp 211 323
imp 324 6
imp 325 6
all 326
imp 327 6
imp 328 6
all 329
imp 330 6
imp 331 6
all 332
imp 333 6
imp 334 6
all 335
imp 336 6
imp 209 337
imp 338 6
imp 204 339
imp 340 6
v n16
* 101 342
s 343
= 20 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 18
= 103 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
* 10 18
* 358 2
= 181 359
imp 360 6
imp 357 361
imp 362 6
imp 363 6
imp 341 364
imp 365 6
imp 366 6
imp 198 367
imp 368 6
imp 369 6
imp 172 370
imp 371 6
imp 372 6
imp 131 373
imp 374 6
imp 375 6
all 376
imp 377 6
imp 378 6
all 379
imp 380 6
imp 381 6
all 382
imp 383 6
imp 384 6
all 385
imp 386 6
imp 387 6
all 388
imp 389 6
imp 36 390
imp 17 391
all 392
all 393
v n12
= 12 395
imp 396 6
all 397
imp 398 6
imp 399 96
all 400
all 401
s 13
* 403 18
s 404
= 283 405
imp 406 6
all 407
imp 408 6
* 2 405
+ 410 61
= 10 411
imp 412 6
all 413
imp 414 6
imp 415 6
imp 409 416
imp 417 6
imp 418 6
imp 402 419
imp 420 6
imp 421 6
imp 55 422
imp 423 6
imp 424 6
all 425
imp 426 6
imp 427 6
all 428
imp 429 6
* 142 4
s 431
= 12 432
imp 433 6
all 434
imp 435 6
* 2 432
+ 437 10
= 27 438
imp 439 6
all 440
imp 441 6
imp 442 6
imp 436 443
imp 444 6
= 102 141
imp 446 6
all 447
imp 448 6
= 2 37
imp 449 450
+ 141 2
= 452 100
imp 453 6
all 454
imp 455 6
+ 27 61
= 457 13
v n14
= 12 459
imp 460 6
all 461
imp 462 6
imp 463 96
all 464
all 465
s 395
* 467 18
s 468
= 3 469
imp 470 6
all 471
imp 472 6
* 2 469
+ 474 0
= 10 475
imp 476 6
all 477
imp 478 6
imp 479 6
imp 473 480
imp 481 6
imp 482 6
imp 466 483
imp 484 6
imp 485 6
imp 55 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 311 0
= 495 10
imp 496 6
imp 310 497
imp 498 6
imp 499 6
imp 494 500
imp 501 6
imp 502 6
imp 250 503
imp 504 6
imp 505 6
imp 458 506
imp 507 6
imp 508 6
all 509
imp 510 6
imp 511 6
all 512
imp 513 6
imp 514 6
all 515
imp 516 6
imp 517 6
all 518
imp 519 6
imp 456 520
imp 521 6
imp 451 522
imp 523 6
= 0 311
imp 525 6
imp 524 526
imp 527 6
imp 528 6
imp 445 529
imp 530 6
imp 531 6
all 532
imp 533 6
imp 534 6
all 535
imp 536 6
= 12 103
imp 538 6
all 539
imp 540 6
imp 541 96
all 542
all 543
s 212
* 545 18
s 546
= 102 547
imp 548 6
all 549
imp 550 6
* 2 547
+ 552 100
= 10 553
imp 554 6
all 555
imp 556 6
imp 557 6
imp 551 558
imp 559 6
imp 560 6
imp 544 561
imp 562 6
imp 563 6
imp 55 564
imp 565 6
imp 566 6
all 567
imp 568 6
imp 569 6
all 570
imp 571 6
= 12 223
imp 573 6
all 574
imp 575 6
imp 576 96
all 577
all 578
s 133
* 580 18
s 581
= 143 582
imp 583 6
all 584
imp 585 6
* 2 582
+ 587 141
= 10 588
imp 589 6
all 590
imp 591 6
imp 592 6
imp 586 593
imp 594 6
imp 595 6
imp 579 596
imp 597 6
imp 598 6
imp 55 599
imp 600 6
imp 601 6
all 602
imp 603 6
imp 604 6
all 605
imp 606 6
+ 403 2
= 608 27
imp 609 6
all 610
imp 611 6
imp 612 203
+ 27 2
= 614 13
imp 615 6
all 616
imp 617 6
+ 395 61
= 619 222
v n18
= 12 621
imp 622 6
all 623
imp 624 6
imp 625 96
all 626
all 627
s 342
* 629 18
s 630
= 221 631
imp 632 6
all 633
imp 634 6
* 2 631
+ 636 181
= 10 637
imp 638 6
all 639
imp 640 6
imp 641 6
imp 635 642
imp 643 6
imp 644 6
imp 628 645
imp 646 6
imp 647 6
imp 55 648
imp 649 6
imp 650 6
all 651
imp 652 6
imp 653 6
all 654
imp 655 6
= 3 547
imp 657 6
all 658
imp 659 6
+ 552 0
= 10 661
imp 662 6
all 663
imp 664 6
imp 665 6
imp 660 666
imp 667 6
imp 668 6
imp 544 669
imp 670 6
imp 671 6
imp 55 672
imp 673 6
imp 674 6
all 675
imp 676 6
imp 677 6
all 678
imp 679 6
imp 680 317
imp 681 6
imp 682 6
imp 656 683
imp 684 6
imp 685 6
imp 620 686
imp 687 6
imp 688 6
all 689
imp 690 6
imp 691 6
all 692
imp 693 6
imp 694 6
all 695
imp 696 6
imp 697 6
all 698
imp 699 6
imp 618 700
imp 701 6
imp 613 702
imp 703 6
* 144 459
s 705
= 20 706
imp 707 6
all 708
imp 709 6
* 2 706
+ 711 18
= 212 712
imp 713 6
all 714
imp 715 6
imp 716 6
imp 710 717
imp 718 6
= 141 359
imp 720 6
imp 719 721
imp 722 6
imp 723 6
imp 704 724
imp 725 6
imp 726 6
imp 198 727
imp 728 6
imp 729 6
imp 607 730
imp 731 6
imp 732 6
imp 572 733
imp 734 6
imp 735 6
all 736
imp 737 6
imp 738 6
all 739
imp 740 6
imp 741 6
all 742
imp 743 6
imp 744 6
all 745
imp 746 6
imp 747 6
all 748
imp 749 6
= 10 18
imp 750 751
imp 537 752
imp 430 753
imp 394 754
imp 9 755
all 756
all 757
all 758
all 759
all 760
all 761
all 762
all 763
all 764
all 765"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulUniformCellLinked.target = (.imp Peanlib.FaulWtermValueFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulWtermValueFormal.fullTarget fullTarget) := terminalExact ▸ FaulUniformCellLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulWtermValueFormal.fullTarget)
    Peanlib.FaulWtermValueFormal.fullPA.2.1 h0 Peanlib.FaulWtermValueFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulUniformCellFormal
#print axioms Peanlib.FaulUniformCellFormal.fullTargetExact
#print axioms Peanlib.FaulUniformCellFormal.fullDerivation
#print axioms Peanlib.FaulUniformCellFormal.fullPA
#print axioms Peanlib.FaulUniformCellFormal.exportedNegative
