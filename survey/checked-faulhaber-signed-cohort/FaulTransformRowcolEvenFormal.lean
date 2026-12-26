import Replay
import FaulTransformRowcolEvenLinked
import FaulTransformEvenColsTotalLinked
import FaulTransformOddColsTotalLinked
import FaulTransformEvenFubiniFormal
import FaulTransformColsBalanceEvenFormal
import FaulTransformOddFubiniFormal
namespace Peanlib.FaulTransformRowcolEvenFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulTransformRowcolEvenLinked.target)))))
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
v n13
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
v n16
+ 112 57
v n22
= 113 114
s 9
+ 116 1
= 117 13
imp 118 4
all 119
imp 120 4
+ 19 9
= 18 122
imp 123 4
all 124
imp 125 4
imp 126 4
imp 121 127
imp 128 4
v n27
= 56 130
imp 131 4
all 132
imp 133 4
* 55 57
s 135
= 49 136
imp 137 4
all 138
imp 139 4
* 1 136
+ 141 11
= 0 142
imp 143 4
all 144
imp 145 4
imp 146 4
imp 140 147
imp 148 4
* 55 11
s 150
+ 151 1
s 55
* 153 57
s 154
= 152 155
imp 156 4
all 157
imp 158 4
* 1 155
+ 160 150
= 0 161
imp 162 4
all 163
imp 164 4
imp 165 4
imp 159 166
imp 167 4
imp 149 168
imp 134 169
all 170
all 171
v n25
s 173
* 174 11
s 175
= 30 176
imp 177 4
all 178
imp 179 4
* 1 176
+ 181 28
= 18 182
imp 183 4
all 184
imp 185 4
imp 186 4
imp 180 187
imp 188 4
imp 189 4
imp 172 190
imp 191 4
imp 192 4
imp 129 193
imp 194 4
imp 195 4
all 196
imp 197 4
imp 198 4
all 199
imp 200 4
v n21
= 56 202
imp 203 4
all 204
imp 205 4
imp 206 169
all 207
all 208
s 0
+ 210 1
* 98 11
s 212
= 211 213
imp 214 4
all 215
imp 216 4
* 1 213
+ 218 0
= 18 219
imp 220 4
all 221
imp 222 4
imp 223 4
imp 217 224
imp 225 4
imp 226 4
imp 209 227
imp 228 4
imp 229 4
imp 129 230
imp 231 4
imp 232 4
all 233
imp 234 4
imp 235 4
all 236
imp 237 4
v n8
= 56 239
imp 240 4
all 241
imp 242 4
imp 243 169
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
imp 129 262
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
imp 238 277
imp 278 4
imp 279 4
imp 201 280
imp 281 4
imp 282 4
imp 115 283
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
s 92
+ 320 1
= 321 50
imp 322 4
all 323
imp 324 4
imp 325 105
+ 50 1
= 327 92
imp 328 4
all 329
imp 330 4
v n10
+ 332 57
v n15
= 333 334
v n20
= 56 336
imp 337 4
all 338
imp 339 4
imp 340 169
all 341
all 342
v n18
s 344
* 345 11
s 346
= 30 347
imp 348 4
all 349
imp 350 4
* 1 347
+ 352 28
= 18 353
imp 354 4
all 355
imp 356 4
imp 357 4
imp 351 358
imp 359 4
imp 360 4
imp 343 361
imp 362 4
imp 363 4
imp 129 364
imp 365 4
imp 366 4
all 367
imp 368 4
imp 369 4
all 370
imp 371 4
= 56 334
imp 373 4
all 374
imp 375 4
imp 376 169
all 377
all 378
s 100
* 380 11
s 381
= 211 382
imp 383 4
all 384
imp 385 4
* 1 382
+ 387 0
= 18 388
imp 389 4
all 390
imp 391 4
imp 392 4
imp 386 393
imp 394 4
imp 395 4
imp 379 396
imp 397 4
imp 398 4
imp 129 399
imp 400 4
imp 401 4
all 402
imp 403 4
imp 404 4
all 405
imp 406 4
imp 407 277
imp 408 4
imp 409 4
imp 372 410
imp 411 4
imp 412 4
imp 335 413
imp 414 4
imp 415 4
all 416
imp 417 4
imp 418 4
all 419
imp 420 4
imp 421 4
all 422
imp 423 4
imp 424 4
all 425
imp 426 4
imp 331 427
imp 428 4
imp 326 429
imp 430 4
= 57 271
imp 432 4
imp 431 433
imp 434 4
imp 435 4
imp 319 436
imp 437 4
imp 438 4
all 439
imp 440 4
imp 441 4
all 442
imp 443 4
v n17
* 29 445
s 446
= 49 447
imp 448 4
all 449
imp 450 4
* 1 447
+ 452 11
= 344 453
imp 454 4
all 455
imp 456 4
imp 457 4
imp 451 458
imp 459 4
= 18 271
imp 461 4
imp 460 462
imp 463 4
imp 464 4
imp 444 465
imp 466 4
imp 467 4
all 468
imp 469 4
imp 470 4
all 471
imp 472 4
+ 18 11
s 474
+ 475 1
s 58
* 477 0
s 478
= 476 479
imp 480 4
all 481
imp 482 4
* 1 479
+ 484 474
= 28 485
imp 486 4
all 487
imp 488 4
imp 489 4
imp 483 490
imp 491 4
imp 492 4
imp 473 493
imp 494 4
imp 495 4
imp 73 496
imp 497 4
imp 498 4
all 499
imp 500 4
imp 501 4
all 502
imp 503 4
imp 96 504
all 505
imp 506 4
imp 91 507
imp 508 4
imp 509 4
imp 27 510
imp 511 4
imp 512 4
all 513
imp 514 4
imp 515 4
all 516
imp 517 4
imp 518 493
imp 519 4
imp 520 4
imp 73 521
imp 522 4
imp 523 4
all 524
imp 525 4
imp 526 4
all 527
imp 528 4
imp 54 529
all 530
imp 531 4
imp 47 532
imp 533 4
imp 534 4
imp 27 535
imp 536 4
imp 537 4
all 538
imp 539 4
imp 540 4
all 541
imp 542 4
= 211 34
imp 544 4
all 545
imp 546 4
+ 39 0
= 18 548
imp 549 4
all 550
imp 551 4
imp 552 4
imp 547 553
imp 554 4
imp 308 306
imp 305 309
imp 557 4
imp 556 558
imp 559 4
imp 560 4
imp 301 561
imp 562 4
imp 563 4
all 564
imp 565 4
imp 566 436
imp 567 4
imp 568 4
all 569
imp 570 4
imp 571 4
all 572
imp 573 4
imp 574 465
imp 575 4
imp 576 4
all 577
imp 578 4
imp 579 4
all 580
imp 581 4
imp 582 493
imp 583 4
imp 584 4
imp 73 585
imp 586 4
imp 587 4
all 588
imp 589 4
imp 590 4
all 591
imp 592 4
imp 96 593
all 594
imp 595 4
imp 91 596
imp 597 4
imp 598 4
imp 27 599
imp 600 4
imp 601 4
all 602
imp 603 4
imp 604 4
all 605
imp 606 4
imp 607 493
imp 608 4
imp 609 4
imp 73 610
imp 611 4
imp 612 4
all 613
imp 614 4
imp 615 4
all 616
imp 617 4
imp 54 618
all 619
imp 620 4
imp 555 621
imp 622 4
imp 623 4
imp 27 624
imp 625 4
imp 626 4
all 627
imp 628 4
imp 629 4
all 630
imp 631 4
* 29 92
s 633
= 56 634
imp 635 4
all 636
imp 637 4
* 1 634
+ 639 18
= 100 640
imp 641 4
all 642
imp 643 4
imp 644 4
imp 638 645
imp 646 4
+ 76 1
= 648 28
imp 649 4
all 650
imp 651 4
imp 652 105
+ 28 1
= 654 75
imp 655 4
all 656
imp 657 4
+ 239 57
v n14
= 659 660
= 56 97
imp 662 4
all 663
imp 664 4
imp 665 169
all 666
all 667
s 445
* 669 11
s 670
= 30 671
imp 672 4
all 673
imp 674 4
* 1 671
+ 676 28
= 18 677
imp 678 4
all 679
imp 680 4
imp 681 4
imp 675 682
imp 683 4
imp 684 4
imp 668 685
imp 686 4
imp 687 4
imp 129 688
imp 689 4
imp 690 4
all 691
imp 692 4
imp 693 4
all 694
imp 695 4
= 56 100
imp 697 4
all 698
imp 699 4
imp 700 169
all 701
all 702
= 211 78
imp 704 4
all 705
imp 706 4
+ 83 0
= 18 708
imp 709 4
all 710
imp 711 4
imp 712 4
imp 707 713
imp 714 4
imp 715 4
imp 703 716
imp 717 4
imp 718 4
imp 129 719
imp 720 4
imp 721 4
all 722
imp 723 4
imp 724 4
all 725
imp 726 4
imp 727 277
imp 728 4
imp 729 4
imp 696 730
imp 731 4
imp 732 4
imp 661 733
imp 734 4
imp 735 4
all 736
imp 737 4
imp 738 4
all 739
imp 740 4
imp 741 4
all 742
imp 743 4
imp 744 4
all 745
imp 746 4
imp 658 747
imp 748 4
imp 653 749
imp 750 4
imp 751 462
imp 752 4
imp 753 4
imp 647 754
imp 755 4
imp 756 4
all 757
imp 758 4
imp 759 4
all 760
imp 761 4
imp 762 493
imp 763 4
imp 764 4
imp 73 765
imp 766 4
imp 767 4
all 768
imp 769 4
imp 770 4
all 771
imp 772 4
imp 54 773
all 774
imp 775 4
imp 258 776
imp 777 4
imp 778 4
imp 27 779
imp 780 4
imp 781 4
all 782
imp 783 4
imp 784 4
all 785
imp 786 4
+ 18 1
= 788 11
imp 787 789
imp 632 790
imp 543 791
imp 7 792
all 793
all 794
all 795
all 796
all 797
all 798"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulTransformRowcolEvenLinked.target = (.imp FaulTransformEvenColsTotalLinked.target (.imp FaulTransformOddColsTotalLinked.target (.imp Peanlib.FaulTransformEvenFubiniFormal.fullTarget (.imp Peanlib.FaulTransformColsBalanceEvenFormal.fullTarget (.imp Peanlib.FaulTransformOddFubiniFormal.fullTarget fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulTransformEvenColsTotalLinked.target (.imp FaulTransformOddColsTotalLinked.target (.imp Peanlib.FaulTransformEvenFubiniFormal.fullTarget (.imp Peanlib.FaulTransformColsBalanceEvenFormal.fullTarget (.imp Peanlib.FaulTransformOddFubiniFormal.fullTarget fullTarget))))) := terminalExact ▸ FaulTransformRowcolEvenLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulTransformEvenColsTotalLinked.target)
    FaulTransformEvenColsTotalLinked.paProof.2.1 h0 FaulTransformEvenColsTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulTransformOddColsTotalLinked.target)
    FaulTransformOddColsTotalLinked.paProof.2.1 h1 FaulTransformOddColsTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulTransformEvenFubiniFormal.fullTarget)
    Peanlib.FaulTransformEvenFubiniFormal.fullPA.2.1 h2 Peanlib.FaulTransformEvenFubiniFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulTransformColsBalanceEvenFormal.fullTarget)
    Peanlib.FaulTransformColsBalanceEvenFormal.fullPA.2.1 h3 Peanlib.FaulTransformColsBalanceEvenFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := Peanlib.FaulTransformOddFubiniFormal.fullTarget)
    Peanlib.FaulTransformOddFubiniFormal.fullPA.2.1 h4 Peanlib.FaulTransformOddFubiniFormal.fullDerivation
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulTransformRowcolEvenFormal
#print axioms Peanlib.FaulTransformRowcolEvenFormal.fullTargetExact
#print axioms Peanlib.FaulTransformRowcolEvenFormal.fullDerivation
#print axioms Peanlib.FaulTransformRowcolEvenFormal.fullPA
#print axioms Peanlib.FaulTransformRowcolEvenFormal.exportedNegative
