import Replay
import EisensteinRotationSolutionLinked
import EisensteinRotationLinked
import EisensteinGcdAppsFormal
import EisensteinCubeGraphLinked
namespace Peanlib.EisensteinRotationSolutionFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (EisensteinRotationSolutionLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "z
* 0 0
+ 1 1
s 0
* 0 3
* 3 0
+ 4 5
+ 2 6
v n2
+ 7 8
* 3 3
+ 10 1
+ 2 11
v n3
+ 12 13
= 9 14
+ 4 1
+ 5 1
+ 16 17
+ 18 6
v n0
+ 19 20
+ 1 5
+ 16 22
+ 23 11
v n1
+ 24 25
= 21 26
bot
imp 27 28
imp 15 29
imp 30 28
* 13 0
* 8 0
+ 32 33
* 20 3
* 25 0
+ 35 36
+ 34 37
+ 38 0
+ 33 32
* 25 3
* 20 0
+ 41 42
+ 40 43
+ 44 3
= 39 45
* 13 3
+ 47 33
+ 36 42
+ 48 49
+ 50 37
+ 51 0
* 8 3
+ 53 32
+ 42 36
+ 54 55
+ 56 43
+ 57 0
= 52 58
imp 59 28
imp 46 60
imp 61 28
imp 62 28
imp 31 63
imp 64 28
imp 65 28
all 66
imp 67 28
imp 68 28
all 69
imp 70 28
imp 71 28
all 72
imp 73 28
imp 74 28
all 75
imp 76 28
+ 1 10
+ 5 4
+ 78 79
+ 80 8
+ 79 78
+ 82 13
= 81 83
+ 78 78
+ 85 79
+ 86 20
+ 79 79
+ 88 78
+ 89 25
= 87 90
imp 91 28
imp 84 92
imp 93 28
+ 32 53
+ 42 41
+ 95 96
+ 97 0
+ 33 47
+ 36 35
+ 99 100
+ 101 3
= 98 102
+ 95 100
+ 104 96
+ 105 0
+ 99 96
+ 107 100
+ 108 0
= 106 109
imp 110 28
imp 103 111
imp 112 28
imp 113 28
imp 94 114
imp 115 28
imp 116 28
all 117
imp 118 28
imp 119 28
all 120
imp 121 28
imp 122 28
all 123
imp 124 28
imp 125 28
all 126
imp 127 28
v n11
* 129 13
v n10
* 131 8
+ 130 132
v n8
* 134 25
v n9
* 136 20
+ 135 137
+ 133 138
+ 139 0
* 131 13
* 129 8
+ 141 142
* 136 25
* 134 20
+ 144 145
+ 143 146
+ 147 3
= 140 148
* 129 25
* 131 20
+ 150 151
* 136 13
* 134 8
+ 153 154
+ 152 155
+ 156 138
+ 157 0
* 131 25
* 129 20
+ 159 160
* 134 13
* 136 8
+ 162 163
+ 161 164
+ 165 146
+ 166 0
= 158 167
imp 168 28
imp 149 169
imp 170 28
imp 171 28
all 172
imp 173 28
imp 174 28
all 175
imp 176 28
imp 177 28
all 178
imp 179 28
imp 180 28
all 181
imp 182 28
* 0 13
* 3 8
+ 184 185
* 0 25
* 3 20
+ 187 188
+ 186 189
v n6
+ 190 191
* 3 13
* 0 8
+ 193 194
* 3 25
* 0 20
+ 196 197
+ 195 198
v n7
+ 199 200
= 192 201
+ 189 195
+ 203 189
v n4
+ 204 205
+ 198 186
+ 207 198
v n5
+ 208 209
= 206 210
imp 211 28
imp 202 212
imp 213 28
imp 214 28
all 215
imp 216 28
imp 217 28
all 218
imp 219 28
imp 220 28
all 221
imp 222 28
imp 223 28
all 224
imp 225 28
imp 226 28
* 131 200
* 129 191
+ 228 229
* 136 209
* 134 205
+ 231 232
+ 230 233
+ 190 234
* 129 200
* 131 191
+ 236 237
* 134 209
* 136 205
+ 239 240
+ 238 241
+ 199 242
= 235 243
* 131 209
* 129 205
+ 245 246
* 134 200
* 136 191
+ 248 249
+ 247 250
+ 251 233
+ 204 252
* 129 209
* 131 205
+ 254 255
* 136 200
* 134 191
+ 257 258
+ 256 259
+ 260 241
+ 208 261
= 253 262
imp 263 28
imp 244 264
imp 265 28
imp 266 28
all 267
imp 268 28
imp 269 28
all 270
imp 271 28
imp 272 28
all 273
imp 274 28
imp 275 28
all 276
imp 277 28
imp 278 28
imp 227 279
imp 183 280
all 281
all 282
all 283
all 284
all 285
all 286
all 287
all 288
v n13
+ 290 136
+ 129 200
+ 291 292
s 3
s 294
* 295 25
+ 293 296
v n12
+ 298 134
+ 131 191
+ 299 300
+ 301 0
* 295 20
+ 302 303
= 297 304
imp 305 28
all 306
imp 307 28
imp 308 28
all 309
imp 310 28
+ 190 131
+ 199 129
= 312 313
+ 204 134
+ 208 136
= 315 316
imp 317 28
imp 314 318
imp 319 28
imp 320 28
all 321
imp 322 28
imp 323 28
all 324
imp 325 28
imp 326 28
all 327
imp 328 28
imp 329 28
all 330
imp 331 28
imp 332 28
v n19
* 200 334
v n18
* 191 336
+ 335 337
v n17
* 205 339
v n16
* 209 341
+ 340 342
+ 338 343
v n15
* 13 345
v n14
* 8 347
+ 346 348
* 20 290
* 25 298
+ 350 351
+ 349 352
+ 344 353
+ 354 0
* 191 334
* 200 336
+ 356 357
* 209 339
* 205 341
+ 359 360
+ 358 361
* 8 345
* 13 347
+ 363 364
* 25 290
* 20 298
+ 366 367
+ 365 368
+ 362 369
+ 370 3
= 355 371
* 200 339
* 191 341
+ 373 374
* 209 334
* 205 336
+ 376 377
+ 375 378
+ 379 343
* 13 290
* 8 298
+ 381 382
* 25 345
* 20 347
+ 384 385
+ 383 386
+ 387 352
+ 380 388
+ 389 0
* 191 339
* 200 341
+ 391 392
* 205 334
* 209 336
+ 394 395
+ 393 396
+ 397 361
* 8 290
* 13 298
+ 399 400
* 20 345
* 25 347
+ 402 403
+ 401 404
+ 405 368
+ 398 406
+ 407 0
= 390 408
imp 409 28
imp 372 410
imp 411 28
imp 412 28
all 413
imp 414 28
imp 415 28
all 416
imp 417 28
imp 418 28
all 419
imp 420 28
imp 421 28
all 422
imp 423 28
imp 424 28
all 425
imp 426 28
imp 427 28
all 428
imp 429 28
imp 430 28
all 431
imp 432 28
imp 433 28
all 434
imp 435 28
* 129 129
* 131 131
+ 437 438
* 134 136
* 136 134
+ 440 441
+ 439 442
+ 443 8
* 131 129
* 129 131
+ 445 446
* 136 136
* 134 134
+ 448 449
+ 447 450
+ 451 13
= 444 452
* 129 136
* 131 134
+ 454 455
* 136 129
* 134 131
+ 457 458
+ 456 459
+ 460 442
+ 461 20
* 131 136
* 129 134
+ 463 464
* 134 129
* 136 131
+ 466 467
+ 465 468
+ 469 450
+ 470 25
= 462 471
imp 472 28
imp 453 473
imp 474 28
* 13 129
* 8 131
+ 476 477
* 20 136
* 25 134
+ 479 480
+ 478 481
+ 482 191
* 8 129
* 13 131
+ 484 485
* 25 136
* 20 134
+ 487 488
+ 486 489
+ 490 200
= 483 491
* 13 136
* 8 134
+ 493 494
* 25 129
* 20 131
+ 496 497
+ 495 498
+ 499 481
+ 500 205
* 8 136
* 13 134
+ 502 503
* 20 129
* 25 131
+ 505 506
+ 504 507
+ 508 489
+ 509 209
= 501 510
imp 511 28
imp 492 512
imp 513 28
imp 514 28
imp 475 515
imp 516 28
imp 517 28
all 518
imp 519 28
imp 520 28
all 521
imp 522 28
imp 523 28
all 524
imp 525 28
imp 526 28
all 527
imp 528 28
* 200 200
* 191 191
+ 530 531
* 205 209
* 209 205
+ 533 534
+ 532 535
+ 536 8
* 191 200
* 200 191
+ 538 539
* 209 209
* 205 205
+ 541 542
+ 540 543
+ 544 13
= 537 545
* 200 209
* 191 205
+ 547 548
* 209 200
* 205 191
+ 550 551
+ 549 552
+ 553 535
+ 554 20
* 191 209
* 200 205
+ 556 557
* 205 200
* 209 191
+ 559 560
+ 558 561
+ 562 543
+ 563 25
= 555 564
imp 565 28
imp 546 566
imp 567 28
* 13 200
* 8 191
+ 569 570
* 20 209
* 25 205
+ 572 573
+ 571 574
+ 575 131
* 8 200
* 13 191
+ 577 578
* 25 209
* 20 205
+ 580 581
+ 579 582
+ 583 129
= 576 584
* 13 209
* 8 205
+ 586 587
* 25 200
* 20 191
+ 589 590
+ 588 591
+ 592 574
+ 593 134
* 8 209
* 13 205
+ 595 596
* 20 200
* 25 191
+ 598 599
+ 597 600
+ 601 582
+ 602 136
= 594 603
imp 604 28
imp 585 605
imp 606 28
imp 607 28
imp 568 608
imp 609 28
imp 610 28
all 611
imp 612 28
imp 613 28
all 614
imp 615 28
imp 616 28
all 617
imp 618 28
imp 619 28
all 620
imp 621 28
v n23
* 200 623
v n22
* 191 625
+ 624 626
v n21
* 205 628
v n20
* 209 630
+ 629 631
+ 627 632
+ 633 482
+ 634 0
* 191 623
* 200 625
+ 636 637
* 209 628
* 205 630
+ 639 640
+ 638 641
+ 642 490
+ 643 3
= 635 644
* 200 628
* 191 630
+ 646 647
* 209 623
* 205 625
+ 649 650
+ 648 651
+ 652 632
+ 653 500
+ 654 0
* 191 628
* 200 630
+ 656 657
* 205 623
* 209 625
+ 659 660
+ 658 661
+ 662 641
+ 663 509
+ 664 0
= 655 665
imp 666 28
imp 645 667
imp 668 28
imp 669 28
all 670
imp 671 28
imp 672 28
all 673
imp 674 28
imp 675 28
all 676
imp 677 28
imp 678 28
all 679
imp 680 28
imp 681 28
all 682
imp 683 28
imp 684 28
all 685
imp 686 28
imp 687 28
all 688
imp 689 28
imp 690 28
all 691
imp 692 28
+ 184 194
+ 296 197
+ 694 695
+ 336 191
+ 696 697
+ 187 303
+ 694 699
+ 334 200
+ 700 701
= 698 702
+ 187 197
* 295 8
+ 184 705
+ 704 706
+ 707 695
+ 341 205
+ 708 709
* 295 13
+ 711 194
+ 704 712
+ 713 699
+ 339 209
+ 714 715
= 710 716
imp 717 28
imp 703 718
imp 719 28
imp 720 28
all 721
imp 722 28
imp 723 28
all 724
imp 725 28
imp 726 28
all 727
imp 728 28
imp 729 28
all 730
imp 731 28
imp 732 28
imp 227 733
imp 734 28
imp 735 28
imp 693 736
imp 737 28
imp 738 28
imp 622 739
imp 740 28
imp 741 28
all 742
imp 743 28
imp 744 28
all 745
imp 746 28
imp 747 28
all 748
imp 749 28
imp 750 28
all 751
imp 752 28
imp 529 753
imp 436 754
imp 333 755
imp 311 756
all 757
all 758
all 759
all 760
all 761
all 762
all 763
all 764
all 765
all 766
all 767
all 768
imp 769 28
imp 289 770
imp 771 28
imp 772 28
imp 128 773
imp 774 28
imp 775 28
imp 77 776
imp 777 28"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinRotationSolutionLinked.target = (.imp EisensteinRotationLinked.target (.imp Peanlib.EisensteinGcdAppsFormal.fullTarget (.imp EisensteinCubeGraphLinked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp EisensteinRotationLinked.target (.imp Peanlib.EisensteinGcdAppsFormal.fullTarget (.imp EisensteinCubeGraphLinked.target fullTarget))) := terminalExact ▸ EisensteinRotationSolutionLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := EisensteinRotationLinked.target)
    EisensteinRotationLinked.paProof.2.1 h0 EisensteinRotationLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.EisensteinGcdAppsFormal.fullTarget)
    Peanlib.EisensteinGcdAppsFormal.fullPA.2.1 h1 Peanlib.EisensteinGcdAppsFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := EisensteinCubeGraphLinked.target)
    EisensteinCubeGraphLinked.paProof.2.1 h2 EisensteinCubeGraphLinked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinRotationSolutionFormal

#print axioms Peanlib.EisensteinRotationSolutionFormal.fullTargetExact
#print axioms Peanlib.EisensteinRotationSolutionFormal.fullDerivation
#print axioms Peanlib.EisensteinRotationSolutionFormal.fullPA
#print axioms Peanlib.EisensteinRotationSolutionFormal.exportedNegative
