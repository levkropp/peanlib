import Replay
import FaulKernelEvenPrefixShiftEvenLinked
import FaulKernelEvenShiftEvenLinked
import FaulKernelEvenPrefixBeforeLinked
namespace Peanlib.FaulKernelEvenPrefixShiftEvenFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulKernelEvenPrefixShiftEvenLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
+ 0 1
v n4
= 8 9
imp 10 4
all 11
imp 12 4
v n2
v n1
+ 14 15
= 16 0
imp 13 17
+ 9 1
= 19 0
imp 20 4
all 21
imp 22 4
z
= 15 24
imp 23 25
imp 26 4
imp 18 27
imp 28 4
s 9
+ 30 1
= 31 0
imp 32 4
all 33
imp 34 4
= 1 24
imp 35 36
v n6
+ 38 0
v n7
= 39 40
s 24
s 42
+ 43 1
* 42 15
s 45
= 44 46
imp 47 4
all 48
imp 49 4
* 1 46
+ 51 42
= 14 52
imp 53 4
all 54
imp 55 4
imp 56 4
imp 50 57
imp 58 4
s 14
+ 60 1
v n12
= 61 62
imp 63 4
all 64
imp 65 4
s 15
+ 67 1
* 60 0
s 69
= 68 70
imp 71 4
all 72
imp 73 4
* 1 70
+ 75 15
= 9 76
imp 77 4
all 78
imp 79 4
imp 80 4
imp 74 81
imp 82 4
* 60 15
s 84
+ 85 1
s 60
* 87 0
s 88
= 86 89
imp 90 4
all 91
imp 92 4
* 1 89
+ 94 84
= 9 95
imp 96 4
all 97
imp 98 4
imp 99 4
imp 93 100
imp 101 4
imp 83 102
imp 66 103
all 104
all 105
v n5
s 107
+ 108 1
v n10
s 110
* 111 15
s 112
= 109 113
imp 114 4
all 115
imp 116 4
* 1 113
+ 118 107
= 14 119
imp 120 4
all 121
imp 122 4
imp 123 4
imp 117 124
imp 125 4
imp 126 4
imp 106 127
imp 128 4
imp 129 4
imp 59 130
imp 131 4
imp 132 4
all 133
imp 134 4
imp 135 4
all 136
imp 137 4
v n11
= 61 139
imp 140 4
all 141
imp 142 4
imp 143 103
all 144
all 145
v n9
s 147
* 148 15
s 149
= 31 150
imp 151 4
all 152
imp 153 4
* 1 150
+ 155 9
= 14 156
imp 157 4
all 158
imp 159 4
imp 160 4
imp 154 161
imp 162 4
imp 163 4
imp 146 164
imp 165 4
imp 166 4
imp 59 167
imp 168 4
imp 169 4
all 170
imp 171 4
imp 172 4
all 173
imp 174 4
v n8
= 61 176
imp 177 4
all 178
imp 179 4
imp 180 103
all 181
all 182
s 0
+ 184 1
s 38
* 186 15
s 187
= 185 188
imp 189 4
all 190
imp 191 4
* 1 188
+ 193 0
= 14 194
imp 195 4
all 196
imp 197 4
imp 198 4
imp 192 199
imp 200 4
imp 201 4
imp 183 202
imp 203 4
imp 204 4
imp 59 205
imp 206 4
imp 207 4
all 208
imp 209 4
imp 210 4
all 211
imp 212 4
* 15 1
* 214 9
= 215 14
imp 216 4
imp 213 217
imp 218 4
imp 219 4
imp 175 220
imp 221 4
imp 222 4
imp 138 223
imp 224 4
imp 225 4
imp 41 226
imp 227 4
imp 228 4
all 229
imp 230 4
imp 231 4
all 232
imp 233 4
imp 234 4
all 235
imp 236 4
imp 237 4
all 238
imp 239 4
imp 13 240
imp 241 4
imp 37 242
imp 243 4
+ 42 1
= 245 46
imp 246 4
all 247
imp 248 4
+ 51 24
= 14 250
imp 251 4
all 252
imp 253 4
imp 254 4
imp 249 255
imp 256 4
+ 176 107
s 258
* 259 15
s 260
= 31 261
imp 262 4
all 263
imp 264 4
* 1 261
+ 266 9
= 14 267
imp 268 4
all 269
imp 270 4
imp 271 4
imp 265 272
imp 273 4
+ 147 38
= 68 275
imp 276 4
all 277
imp 278 4
* 184 9
s 280
= 61 281
imp 282 4
all 283
imp 284 4
* 1 281
+ 286 14
= 107 287
imp 288 4
all 289
imp 290 4
imp 291 4
imp 285 292
imp 293 4
v n15
s 295
+ 296 1
= 297 38
imp 298 4
all 299
imp 300 4
imp 301 36
+ 38 1
= 303 295
imp 304 4
all 305
imp 306 4
+ 147 0
v n18
= 308 309
v n23
= 61 311
imp 312 4
all 313
imp 314 4
imp 315 103
all 316
all 317
v n21
s 319
* 320 15
s 321
= 109 322
imp 323 4
all 324
imp 325 4
* 1 322
+ 327 107
= 14 328
imp 329 4
all 330
imp 331 4
imp 332 4
imp 326 333
imp 334 4
imp 335 4
imp 318 336
imp 337 4
imp 338 4
imp 59 339
imp 340 4
imp 341 4
all 342
imp 343 4
imp 344 4
all 345
imp 346 4
v n14
= 61 348
imp 349 4
all 350
imp 351 4
imp 352 103
all 353
all 354
s 62
* 356 15
s 357
= 31 358
imp 359 4
all 360
imp 361 4
* 1 358
+ 363 9
= 14 364
imp 365 4
all 366
imp 367 4
imp 368 4
imp 362 369
imp 370 4
imp 371 4
imp 355 372
imp 373 4
imp 374 4
imp 59 375
imp 376 4
imp 377 4
all 378
imp 379 4
imp 380 4
all 381
imp 382 4
imp 383 220
imp 384 4
imp 385 4
imp 347 386
imp 387 4
imp 388 4
imp 310 389
imp 390 4
imp 391 4
all 392
imp 393 4
imp 394 4
all 395
imp 396 4
imp 397 4
all 398
imp 399 4
imp 400 4
all 401
imp 402 4
imp 307 403
imp 404 4
imp 302 405
imp 406 4
= 38 2
imp 408 4
all 409
imp 410 4
= 14 1
imp 411 412
imp 411 4
= 14 24
imp 414 415
imp 416 4
imp 413 417
imp 418 4
imp 419 4
imp 407 420
imp 421 4
imp 422 4
all 423
imp 424 4
v n13
= 109 426
imp 427 4
all 428
imp 429 4
imp 430 36
+ 426 1
= 432 107
imp 433 4
all 434
imp 435 4
v n16
+ 437 0
= 438 176
= 61 426
imp 440 4
all 441
imp 442 4
imp 443 103
all 444
all 445
s 139
* 447 15
s 448
= 109 449
imp 450 4
all 451
imp 452 4
* 1 449
+ 454 107
= 14 455
imp 456 4
all 457
imp 458 4
imp 459 4
imp 453 460
imp 461 4
imp 462 4
imp 446 463
imp 464 4
imp 465 4
imp 59 466
imp 467 4
imp 468 4
all 469
imp 470 4
imp 471 4
all 472
imp 473 4
= 61 319
imp 475 4
all 476
imp 477 4
imp 478 103
all 479
all 480
v n19
s 482
* 483 15
s 484
= 31 485
imp 486 4
all 487
imp 488 4
* 1 485
+ 490 9
= 14 491
imp 492 4
all 493
imp 494 4
imp 495 4
imp 489 496
imp 497 4
imp 498 4
imp 481 499
imp 500 4
imp 501 4
imp 59 502
imp 503 4
imp 504 4
all 505
imp 506 4
imp 507 4
all 508
imp 509 4
imp 510 220
imp 511 4
imp 512 4
imp 474 513
imp 514 4
imp 515 4
imp 439 516
imp 517 4
imp 518 4
all 519
imp 520 4
imp 521 4
all 522
imp 523 4
imp 524 4
all 525
imp 526 4
imp 527 4
all 528
imp 529 4
imp 436 530
imp 531 4
imp 431 532
imp 533 4
= 14 214
imp 535 4
imp 534 536
imp 537 4
imp 538 4
imp 425 539
imp 540 4
imp 541 4
all 542
imp 543 4
imp 544 4
all 545
imp 546 4
s 16
+ 548 1
s 184
* 550 9
s 551
= 549 552
imp 553 4
all 554
imp 555 4
* 1 552
+ 557 16
= 107 558
imp 559 4
all 560
imp 561 4
imp 562 4
imp 556 563
imp 564 4
imp 565 4
imp 547 566
imp 567 4
imp 568 4
imp 294 569
imp 570 4
imp 571 4
all 572
imp 573 4
imp 574 4
all 575
imp 576 4
imp 279 577
all 578
imp 579 4
imp 274 580
imp 581 4
imp 582 4
imp 257 583
imp 584 4
imp 585 4
all 586
imp 587 4
imp 588 4
all 589
imp 590 4
* 108 15
s 592
= 185 593
imp 594 4
all 595
imp 596 4
* 1 593
+ 598 0
= 14 599
imp 600 4
all 601
imp 602 4
imp 603 4
imp 597 604
imp 605 4
= 68 38
imp 607 4
all 608
imp 609 4
+ 447 1
= 611 9
imp 612 4
all 613
imp 614 4
imp 615 36
= 19 139
imp 617 4
all 618
imp 619 4
+ 40 0
= 621 348
= 61 482
imp 623 4
all 624
imp 625 4
imp 626 103
all 627
all 628
v n17
s 630
* 631 15
s 632
= 109 633
imp 634 4
all 635
imp 636 4
* 1 633
+ 638 107
= 14 639
imp 640 4
all 641
imp 642 4
imp 643 4
imp 637 644
imp 645 4
imp 646 4
imp 629 647
imp 648 4
imp 649 4
imp 59 650
imp 651 4
imp 652 4
all 653
imp 654 4
imp 655 4
all 656
imp 657 4
= 31 113
imp 659 4
all 660
imp 661 4
+ 118 9
= 14 663
imp 664 4
all 665
imp 666 4
imp 667 4
imp 662 668
imp 669 4
imp 670 4
imp 106 671
imp 672 4
imp 673 4
imp 59 674
imp 675 4
imp 676 4
all 677
imp 678 4
imp 679 4
all 680
imp 681 4
imp 682 220
imp 683 4
imp 684 4
imp 658 685
imp 686 4
imp 687 4
imp 622 688
imp 689 4
imp 690 4
all 691
imp 692 4
imp 693 4
all 694
imp 695 4
imp 696 4
all 697
imp 698 4
imp 699 4
all 700
imp 701 4
imp 620 702
imp 703 4
imp 616 704
imp 705 4
= 9 2
imp 707 4
all 708
imp 709 4
= 15 1
imp 710 711
imp 710 4
imp 713 25
imp 714 4
imp 712 715
imp 716 4
imp 717 4
imp 706 718
imp 719 4
imp 720 4
all 721
imp 722 4
imp 723 566
imp 724 4
imp 725 4
imp 294 726
imp 727 4
imp 728 4
all 729
imp 730 4
imp 731 4
all 732
imp 733 4
imp 610 734
all 735
imp 736 4
imp 606 737
imp 738 4
imp 739 4
imp 257 740
imp 741 4
imp 742 4
all 743
imp 744 4
imp 745 4
all 746
imp 747 4
* 0 1
= 15 749
imp 748 750
imp 591 751
all 752
all 753
all 754
imp 244 755
imp 29 756
imp 7 757
all 758
all 759
all 760
all 761"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulKernelEvenPrefixShiftEvenLinked.target = (.imp FaulKernelEvenShiftEvenLinked.target (.imp FaulKernelEvenPrefixBeforeLinked.target fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulKernelEvenShiftEvenLinked.target (.imp FaulKernelEvenPrefixBeforeLinked.target fullTarget)) := terminalExact ▸ FaulKernelEvenPrefixShiftEvenLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulKernelEvenShiftEvenLinked.target)
    FaulKernelEvenShiftEvenLinked.paProof.2.1 h0 FaulKernelEvenShiftEvenLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulKernelEvenPrefixBeforeLinked.target)
    FaulKernelEvenPrefixBeforeLinked.paProof.2.1 h1 FaulKernelEvenPrefixBeforeLinked.paProof.2.2
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulKernelEvenPrefixShiftEvenFormal
#print axioms Peanlib.FaulKernelEvenPrefixShiftEvenFormal.fullTargetExact
#print axioms Peanlib.FaulKernelEvenPrefixShiftEvenFormal.fullDerivation
#print axioms Peanlib.FaulKernelEvenPrefixShiftEvenFormal.fullPA
#print axioms Peanlib.FaulKernelEvenPrefixShiftEvenFormal.exportedNegative
