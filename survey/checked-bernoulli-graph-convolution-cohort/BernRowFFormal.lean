import Replay
import BernRowFLinked
import BernSumFFormal
namespace Peanlib.BernRowFFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (BernRowFLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n13
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n14
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n9
* 1 30
s 31
= 12 32
imp 33 6
all 34
imp 35 6
v n10
* 2 32
+ 38 10
= 37 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 36 44
imp 45 6
imp 29 46
imp 9 47
all 48
all 49
v n11
* 1 51
s 52
= 12 53
imp 54 6
all 55
imp 56 6
v n12
* 2 53
+ 59 10
= 58 60
imp 61 6
all 62
imp 63 6
imp 64 6
imp 57 65
imp 66 6
v n7
* 1 68
s 69
= 12 70
imp 71 6
all 72
imp 73 6
v n8
* 2 70
+ 76 10
= 75 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 74 82
imp 83 6
imp 67 84
imp 9 85
all 86
all 87
v n3
+ 89 2
v n4
= 90 91
imp 92 6
all 93
imp 94 6
* 10 2
z
= 96 97
s 97
s 99
+ 100 2
* 99 10
s 102
= 101 103
imp 104 6
all 105
imp 106 6
* 2 103
+ 108 99
= 0 109
imp 110 6
all 111
imp 112 6
imp 113 6
imp 107 114
imp 115 6
s 37
= 3 117
imp 118 6
all 119
imp 120 6
* 1 89
s 122
= 12 123
imp 124 6
all 125
imp 126 6
* 2 123
+ 128 10
= 91 129
imp 130 6
all 131
imp 132 6
imp 133 6
imp 127 134
imp 135 6
* 1 10
s 137
+ 138 2
s 1
* 140 89
s 141
= 139 142
imp 143 6
all 144
imp 145 6
* 2 142
+ 147 137
= 91 148
imp 149 6
all 150
imp 151 6
imp 152 6
imp 146 153
imp 154 6
imp 136 155
imp 121 156
all 157
all 158
v n5
s 160
+ 161 2
s 75
s 163
* 164 10
s 165
= 162 166
imp 167 6
all 168
imp 169 6
* 2 166
+ 171 160
= 0 172
imp 173 6
all 174
imp 175 6
imp 176 6
imp 170 177
imp 178 6
imp 179 6
imp 159 180
imp 181 6
imp 182 6
imp 116 183
imp 184 6
imp 185 6
all 186
imp 187 6
imp 188 6
all 189
imp 190 6
+ 99 2
= 192 103
imp 193 6
all 194
imp 195 6
+ 108 97
= 0 197
imp 198 6
all 199
imp 200 6
imp 201 6
imp 196 202
imp 203 6
s 91
+ 205 2
* 163 10
s 207
= 206 208
imp 209 6
all 210
imp 211 6
* 2 208
+ 213 91
= 0 214
imp 215 6
all 216
imp 217 6
imp 218 6
imp 212 219
imp 220 6
= 12 30
imp 222 6
all 223
imp 224 6
s 89
* 226 91
s 227
= 3 228
imp 229 6
all 230
imp 231 6
* 2 228
+ 233 0
= 160 234
imp 235 6
all 236
imp 237 6
imp 238 6
imp 232 239
imp 240 6
v n21
* 161 242
s 243
= 3 244
imp 245 6
all 246
imp 247 6
v n22
* 2 244
+ 250 0
= 249 251
imp 252 6
all 253
imp 254 6
imp 255 6
imp 248 256
imp 257 6
= 3 242
imp 259 6
all 260
imp 261 6
imp 262 156
all 263
all 264
s 4
+ 266 2
v n19
s 268
* 269 10
s 270
= 267 271
imp 272 6
all 273
imp 274 6
* 2 271
+ 276 4
= 0 277
imp 278 6
all 279
imp 280 6
imp 281 6
imp 275 282
imp 283 6
imp 284 6
imp 265 285
imp 286 6
imp 287 6
imp 116 288
imp 289 6
imp 290 6
all 291
imp 292 6
imp 293 6
all 294
imp 295 6
s 13
= 3 297
imp 298 6
all 299
imp 300 6
imp 301 156
all 302
all 303
s 51
s 305
* 306 10
s 307
= 162 308
imp 309 6
all 310
imp 311 6
* 2 308
+ 313 160
= 0 314
imp 315 6
all 316
imp 317 6
imp 318 6
imp 312 319
imp 320 6
imp 321 6
imp 304 322
imp 323 6
imp 324 6
imp 116 325
imp 326 6
imp 327 6
all 328
imp 329 6
imp 330 6
all 331
imp 332 6
= 0 97
= 10 97
imp 334 335
= 192 89
imp 337 6
all 338
imp 339 6
= 12 91
imp 341 6
all 342
imp 343 6
* 89 0
+ 345 2
= 346 91
imp 347 6
imp 344 348
imp 349 6
imp 350 6
all 351
imp 352 6
imp 340 353
imp 354 6
imp 336 355
imp 356 6
v n17
s 358
s 359
+ 360 2
= 361 30
imp 362 6
all 363
imp 364 6
= 2 97
imp 365 366
+ 30 2
= 368 359
imp 369 6
all 370
imp 371 6
+ 58 89
v n20
s 374
= 373 375
v n25
s 377
= 3 378
imp 379 6
all 380
imp 381 6
imp 382 156
all 383
all 384
v n23
s 386
s 387
* 388 10
s 389
= 162 390
imp 391 6
all 392
imp 393 6
* 2 390
+ 395 160
= 0 396
imp 397 6
all 398
imp 399 6
imp 400 6
imp 394 401
imp 402 6
imp 403 6
imp 385 404
imp 405 6
imp 406 6
imp 116 407
imp 408 6
imp 409 6
all 410
imp 411 6
imp 412 6
all 413
imp 414 6
= 3 358
imp 416 6
all 417
imp 418 6
imp 419 156
all 420
all 421
v n15
s 423
* 424 10
s 425
= 206 426
imp 427 6
all 428
imp 429 6
* 2 426
+ 431 91
= 0 432
imp 433 6
all 434
imp 435 6
imp 436 6
imp 430 437
imp 438 6
imp 439 6
imp 422 440
imp 441 6
imp 442 6
imp 116 443
imp 444 6
imp 445 6
all 446
imp 447 6
imp 448 6
all 449
imp 450 6
= 3 75
imp 452 6
all 453
imp 454 6
imp 455 156
all 456
all 457
+ 226 2
* 266 10
s 460
= 459 461
imp 462 6
all 463
imp 464 6
* 2 461
+ 466 89
= 0 467
imp 468 6
all 469
imp 470 6
imp 471 6
imp 465 472
imp 473 6
imp 474 6
imp 458 475
imp 476 6
imp 477 6
imp 116 478
imp 479 6
imp 480 6
all 481
imp 482 6
imp 483 6
all 484
imp 485 6
* 96 91
= 487 0
imp 488 6
imp 486 489
imp 490 6
imp 491 6
imp 451 492
imp 493 6
imp 494 6
imp 415 495
imp 496 6
imp 497 6
imp 376 498
imp 499 6
imp 500 6
all 501
imp 502 6
imp 503 6
all 504
imp 505 6
imp 506 6
all 507
imp 508 6
imp 509 6
all 510
imp 511 6
imp 372 512
imp 513 6
imp 367 514
imp 515 6
= 91 96
imp 517 6
imp 516 518
imp 519 6
imp 520 6
imp 357 521
imp 522 6
imp 523 6
imp 333 524
imp 525 6
imp 526 6
imp 296 527
imp 528 6
imp 529 6
all 530
imp 531 6
imp 532 6
all 533
imp 534 6
imp 535 6
all 536
imp 537 6
imp 538 6
all 539
imp 540 6
* 2 10
= 0 542
imp 543 6
imp 541 544
imp 545 6
imp 546 6
imp 258 547
imp 548 6
imp 549 6
all 550
imp 551 6
imp 552 6
all 553
imp 554 6
+ 0 10
s 556
+ 557 2
s 226
* 559 91
s 560
= 558 561
imp 562 6
all 563
imp 564 6
* 2 561
+ 566 556
= 160 567
imp 568 6
all 569
imp 570 6
imp 571 6
imp 565 572
imp 573 6
imp 574 6
imp 555 575
imp 576 6
imp 577 6
imp 241 578
imp 579 6
imp 580 6
all 581
imp 582 6
imp 583 6
all 584
imp 585 6
imp 225 586
all 587
imp 588 6
imp 221 589
imp 590 6
imp 591 6
imp 204 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
= 459 208
imp 601 6
all 602
imp 603 6
+ 213 89
= 0 605
imp 606 6
all 607
imp 608 6
imp 609 6
imp 604 610
imp 611 6
* 161 268
s 613
= 3 614
imp 615 6
all 616
imp 617 6
* 2 614
+ 619 0
= 374 620
imp 621 6
all 622
imp 623 6
imp 624 6
imp 618 625
imp 626 6
imp 627 547
imp 628 6
imp 629 6
all 630
imp 631 6
imp 632 6
all 633
imp 634 6
imp 635 575
imp 636 6
imp 637 6
imp 241 638
imp 639 6
imp 640 6
all 641
imp 642 6
imp 643 6
all 644
imp 645 6
imp 225 646
all 647
imp 648 6
imp 612 649
imp 650 6
imp 651 6
imp 204 652
imp 653 6
imp 654 6
all 655
imp 656 6
imp 657 6
all 658
imp 659 6
+ 91 10
+ 0 2
+ 89 662
= 661 663
imp 664 6
imp 660 665
imp 666 6
imp 667 6
imp 600 668
imp 669 6
imp 670 6
imp 191 671
imp 672 6
imp 673 6
all 674
imp 675 6
imp 676 6
all 677
imp 678 6
imp 679 6
all 680
imp 681 6
imp 682 6
imp 98 683
imp 684 6
* 161 358
s 686
= 3 687
imp 688 6
all 689
imp 690 6
v n18
* 2 687
+ 693 0
= 692 694
imp 695 6
all 696
imp 697 6
imp 698 6
imp 691 699
imp 700 6
imp 701 547
imp 702 6
imp 703 6
all 704
imp 705 6
imp 706 6
all 707
imp 708 6
imp 709 575
imp 710 6
imp 711 6
imp 241 712
imp 713 6
imp 714 6
all 715
imp 716 6
imp 717 6
all 718
imp 719 6
imp 225 720
all 721
imp 722 6
imp 221 723
imp 724 6
imp 725 6
imp 204 726
imp 727 6
imp 728 6
all 729
imp 730 6
imp 731 6
all 732
imp 733 6
* 161 423
s 735
= 3 736
imp 737 6
all 738
imp 739 6
v n16
* 2 736
+ 742 0
= 741 743
imp 744 6
all 745
imp 746 6
imp 747 6
imp 740 748
imp 749 6
imp 750 547
imp 751 6
imp 752 6
all 753
imp 754 6
imp 755 6
all 756
imp 757 6
imp 758 575
imp 759 6
imp 760 6
imp 241 761
imp 762 6
imp 763 6
all 764
imp 765 6
imp 766 6
all 767
imp 768 6
imp 225 769
all 770
imp 771 6
imp 612 772
imp 773 6
imp 774 6
imp 204 775
imp 776 6
imp 777 6
all 778
imp 779 6
imp 780 6
all 781
imp 782 6
imp 783 665
imp 784 6
imp 785 6
imp 734 786
imp 787 6
imp 788 6
imp 191 789
imp 790 6
imp 791 6
all 792
imp 793 6
imp 794 6
all 795
imp 796 6
imp 797 6
all 798
imp 799 6
imp 800 6
imp 98 801
imp 802 6
imp 685 803
imp 95 804
imp 88 805
imp 50 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
all 814
all 815
all 816
all 817
all 818"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernRowFLinked.target = (.imp Peanlib.BernSumFFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.BernSumFFormal.fullTarget fullTarget) := terminalExact ▸ BernRowFLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.BernSumFFormal.fullTarget)
    Peanlib.BernSumFFormal.fullPA.2.1 h0 Peanlib.BernSumFFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernRowFFormal
#print axioms Peanlib.BernRowFFormal.fullTargetExact
#print axioms Peanlib.BernRowFFormal.fullDerivation
#print axioms Peanlib.BernRowFFormal.fullPA
#print axioms Peanlib.BernRowFFormal.exportedNegative
