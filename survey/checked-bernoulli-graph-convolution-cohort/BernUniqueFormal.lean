import Replay
import BernUniqueLinked
import BernAgreeFormal
namespace Peanlib.BernUniqueFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (BernUniqueLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n12
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n2
s 11
+ 12 2
v n6
* 1 14
s 15
= 13 16
imp 17 7
all 18
imp 19 7
v n7
* 2 16
+ 22 11
= 21 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 20 28
imp 29 7
v n1
s 31
+ 32 2
v n4
* 1 34
s 35
= 33 36
imp 37 7
all 38
imp 39 7
v n5
* 2 36
+ 42 31
= 41 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 40 48
imp 49 7
* 31 2
z
= 51 52
s 52
s 54
+ 55 2
* 54 31
s 57
= 56 58
imp 59 7
all 60
imp 61 7
* 2 58
+ 63 54
= 11 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
v n10
s 72
= 13 73
imp 74 7
all 75
imp 76 7
* 12 0
s 78
= 33 79
imp 80 7
all 81
imp 82 7
* 2 79
+ 84 31
= 34 85
imp 86 7
all 87
imp 88 7
imp 89 7
imp 83 90
imp 91 7
* 12 31
s 93
+ 94 2
s 12
* 96 0
s 97
= 95 98
imp 99 7
all 100
imp 101 7
* 2 98
+ 103 93
= 34 104
imp 105 7
all 106
imp 107 7
imp 108 7
imp 102 109
imp 110 7
imp 92 111
imp 77 112
all 113
all 114
s 41
+ 116 2
v n8
s 118
s 119
* 120 31
s 121
= 117 122
imp 123 7
all 124
imp 125 7
* 2 122
+ 127 41
= 11 128
imp 129 7
all 130
imp 131 7
imp 132 7
imp 126 133
imp 134 7
imp 135 7
imp 115 136
imp 137 7
imp 138 7
imp 71 139
imp 140 7
imp 141 7
all 142
imp 143 7
imp 144 7
all 145
imp 146 7
+ 54 2
= 148 58
imp 149 7
all 150
imp 151 7
+ 63 52
= 11 153
imp 154 7
all 155
imp 156 7
imp 157 7
imp 152 158
imp 159 7
s 34
+ 161 2
* 119 31
s 163
= 162 164
imp 165 7
all 166
imp 167 7
* 2 164
+ 169 34
= 11 170
imp 171 7
all 172
imp 173 7
imp 174 7
imp 168 175
imp 176 7
v n9
= 33 178
imp 179 7
all 180
imp 181 7
= 13 36
imp 183 7
all 184
imp 185 7
+ 42 11
= 41 187
imp 188 7
all 189
imp 190 7
imp 191 7
imp 186 192
imp 193 7
v n16
* 116 195
s 196
= 13 197
imp 198 7
all 199
imp 200 7
v n17
* 2 197
+ 203 11
= 202 204
imp 205 7
all 206
imp 207 7
imp 208 7
imp 201 209
imp 210 7
v n21
= 13 212
imp 213 7
all 214
imp 215 7
imp 216 112
all 217
all 218
s 14
+ 220 2
v n19
s 222
* 223 31
s 224
= 221 225
imp 226 7
all 227
imp 228 7
* 2 225
+ 230 14
= 11 231
imp 232 7
all 233
imp 234 7
imp 235 7
imp 229 236
imp 237 7
imp 238 7
imp 219 239
imp 240 7
imp 241 7
imp 71 242
imp 243 7
imp 244 7
all 245
imp 246 7
imp 247 7
all 248
imp 249 7
v n13
s 251
= 13 252
imp 253 7
all 254
imp 255 7
imp 256 112
all 257
all 258
v n11
s 260
s 261
* 262 31
s 263
= 117 264
imp 265 7
all 266
imp 267 7
* 2 264
+ 269 41
= 11 270
imp 271 7
all 272
imp 273 7
imp 274 7
imp 268 275
imp 276 7
imp 277 7
imp 259 278
imp 279 7
imp 280 7
imp 71 281
imp 282 7
imp 283 7
all 284
imp 285 7
imp 286 7
all 287
imp 288 7
= 11 52
= 31 52
imp 290 291
= 148 0
imp 293 7
all 294
imp 295 7
= 33 34
imp 297 7
all 298
imp 299 7
* 0 11
+ 301 2
= 302 34
imp 303 7
imp 300 304
imp 305 7
imp 306 7
all 307
imp 308 7
imp 296 309
imp 310 7
imp 292 311
imp 312 7
s 202
s 314
+ 315 2
= 316 178
imp 317 7
all 318
imp 319 7
= 2 52
imp 320 321
+ 178 2
= 323 314
imp 324 7
all 325
imp 326 7
+ 4 0
v n20
s 329
= 328 330
v n25
s 332
= 13 333
imp 334 7
all 335
imp 336 7
imp 337 112
all 338
all 339
v n23
s 341
s 342
* 343 31
s 344
= 117 345
imp 346 7
all 347
imp 348 7
* 2 345
+ 350 41
= 11 351
imp 352 7
all 353
imp 354 7
imp 355 7
imp 349 356
imp 357 7
imp 358 7
imp 340 359
imp 360 7
imp 361 7
imp 71 362
imp 363 7
imp 364 7
all 365
imp 366 7
imp 367 7
all 368
imp 369 7
= 13 202
imp 371 7
all 372
imp 373 7
imp 374 112
all 375
all 376
v n15
s 378
* 379 31
s 380
= 162 381
imp 382 7
all 383
imp 384 7
* 2 381
+ 386 34
= 11 387
imp 388 7
all 389
imp 390 7
imp 391 7
imp 385 392
imp 393 7
imp 394 7
imp 377 395
imp 396 7
imp 397 7
imp 71 398
imp 399 7
imp 400 7
all 401
imp 402 7
imp 403 7
all 404
imp 405 7
= 13 118
imp 407 7
all 408
imp 409 7
imp 410 112
all 411
all 412
* 220 31
s 414
= 3 415
imp 416 7
all 417
imp 418 7
* 2 415
+ 420 0
= 11 421
imp 422 7
all 423
imp 424 7
imp 425 7
imp 419 426
imp 427 7
imp 428 7
imp 413 429
imp 430 7
imp 431 7
imp 71 432
imp 433 7
imp 434 7
all 435
imp 436 7
imp 437 7
all 438
imp 439 7
* 51 34
= 441 11
imp 442 7
imp 440 443
imp 444 7
imp 445 7
imp 406 446
imp 447 7
imp 448 7
imp 370 449
imp 450 7
imp 451 7
imp 331 452
imp 453 7
imp 454 7
all 455
imp 456 7
imp 457 7
all 458
imp 459 7
imp 460 7
all 461
imp 462 7
imp 463 7
all 464
imp 465 7
imp 327 466
imp 467 7
imp 322 468
imp 469 7
= 34 51
imp 471 7
imp 470 472
imp 473 7
imp 474 7
imp 313 475
imp 476 7
imp 477 7
imp 289 478
imp 479 7
imp 480 7
imp 250 481
imp 482 7
imp 483 7
all 484
imp 485 7
imp 486 7
all 487
imp 488 7
imp 489 7
all 490
imp 491 7
imp 492 7
all 493
imp 494 7
* 2 31
= 11 496
imp 497 7
imp 495 498
imp 499 7
imp 500 7
imp 211 501
imp 502 7
imp 503 7
all 504
imp 505 7
imp 506 7
all 507
imp 508 7
+ 11 31
s 510
+ 511 2
s 1
* 513 34
s 514
= 512 515
imp 516 7
all 517
imp 518 7
* 2 515
+ 520 510
= 41 521
imp 522 7
all 523
imp 524 7
imp 525 7
imp 519 526
imp 527 7
imp 528 7
imp 509 529
imp 530 7
imp 531 7
imp 194 532
imp 533 7
imp 534 7
all 535
imp 536 7
imp 537 7
all 538
imp 539 7
imp 182 540
all 541
imp 542 7
imp 177 543
imp 544 7
imp 545 7
imp 160 546
imp 547 7
imp 548 7
all 549
imp 550 7
imp 551 7
all 552
imp 553 7
= 3 164
imp 555 7
all 556
imp 557 7
+ 169 0
= 11 559
imp 560 7
all 561
imp 562 7
imp 563 7
imp 558 564
imp 565 7
v n14
* 116 567
s 568
= 13 569
imp 570 7
all 571
imp 572 7
* 2 569
+ 574 11
= 378 575
imp 576 7
all 577
imp 578 7
imp 579 7
imp 573 580
imp 581 7
imp 582 501
imp 583 7
imp 584 7
all 585
imp 586 7
imp 587 7
all 588
imp 589 7
imp 590 529
imp 591 7
imp 592 7
imp 194 593
imp 594 7
imp 595 7
all 596
imp 597 7
imp 598 7
all 599
imp 600 7
imp 182 601
all 602
imp 603 7
imp 566 604
imp 605 7
imp 606 7
imp 160 607
imp 608 7
imp 609 7
all 610
imp 611 7
imp 612 7
all 613
imp 614 7
+ 34 31
+ 11 2
+ 0 617
= 616 618
imp 619 7
imp 615 620
imp 621 7
imp 622 7
imp 554 623
imp 624 7
imp 625 7
imp 147 626
imp 627 7
imp 628 7
all 629
imp 630 7
imp 631 7
all 632
imp 633 7
imp 634 7
all 635
imp 636 7
imp 637 7
imp 53 638
imp 639 7
imp 50 640
imp 30 641
imp 10 642
all 643
all 644
all 645
+ 119 2
s 178
* 648 0
s 649
= 647 650
imp 651 7
all 652
imp 653 7
* 2 650
+ 655 118
= 34 656
imp 657 7
all 658
imp 659 7
imp 660 7
imp 654 661
imp 662 7
s 21
+ 664 2
* 648 31
s 666
= 665 667
imp 668 7
all 669
imp 670 7
* 2 667
+ 672 21
= 11 673
imp 674 7
all 675
imp 676 7
imp 677 7
imp 671 678
imp 679 7
imp 680 7
imp 663 681
imp 682 7
imp 683 7
imp 646 684
imp 685 7
imp 686 7
all 687
imp 688 7
imp 689 7
all 690
imp 691 7
imp 692 7
all 693
imp 694 7
imp 695 7
all 696
imp 697 7
= 221 650
imp 699 7
all 700
imp 701 7
+ 655 14
= 34 703
imp 704 7
all 705
imp 706 7
imp 707 7
imp 702 708
imp 709 7
= 117 667
imp 711 7
all 712
imp 713 7
+ 672 41
= 11 715
imp 716 7
all 717
imp 718 7
imp 719 7
imp 714 720
imp 721 7
imp 722 7
imp 710 723
imp 724 7
imp 725 7
imp 646 726
imp 727 7
imp 728 7
all 729
imp 730 7
imp 731 7
all 732
imp 733 7
imp 734 7
all 735
imp 736 7
imp 737 7
all 738
imp 739 7
= 0 31
= 11 2
imp 742 7
imp 741 743
imp 744 7
imp 740 745
imp 698 746
all 747
all 748
all 749
all 750
all 751"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernUniqueLinked.target = (.imp Peanlib.BernAgreeFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.BernAgreeFormal.fullTarget fullTarget) := terminalExact ▸ BernUniqueLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.BernAgreeFormal.fullTarget)
    Peanlib.BernAgreeFormal.fullPA.2.1 h0 Peanlib.BernAgreeFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernUniqueFormal
#print axioms Peanlib.BernUniqueFormal.fullTargetExact
#print axioms Peanlib.BernUniqueFormal.fullDerivation
#print axioms Peanlib.BernUniqueFormal.fullPA
#print axioms Peanlib.BernUniqueFormal.exportedNegative
