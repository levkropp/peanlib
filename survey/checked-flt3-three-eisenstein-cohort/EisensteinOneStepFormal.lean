import Replay
import EisensteinOneStepLinked
import EisensteinSetupReduceFormal
import EisensteinReducedStepFormal
namespace Peanlib.EisensteinOneStepFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (EisensteinOneStepLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n20
z
+ 0 1
v n19
+ 3 1
= 2 4
v n18
+ 6 1
v n17
+ 8 1
= 7 9
bot
imp 10 11
imp 5 12
imp 13 11
imp 14 11
v n3
* 1 16
s 1
v n2
* 18 19
+ 17 20
v n1
* 1 22
v n0
* 18 24
+ 23 25
+ 21 26
v n31
+ 27 28
* 18 16
* 1 19
+ 30 31
* 18 22
* 1 24
+ 33 34
+ 32 35
v n32
+ 36 37
= 29 38
+ 26 32
+ 40 26
v n29
+ 41 42
+ 35 21
+ 44 35
v n30
+ 45 46
= 43 47
imp 48 11
imp 39 49
imp 50 11
imp 51 11
all 52
imp 53 11
imp 54 11
all 55
imp 56 11
imp 57 11
all 58
imp 59 11
imp 60 11
all 61
imp 62 11
imp 63 11
v n27
+ 27 65
v n28
+ 36 67
= 66 68
v n25
+ 41 70
v n26
+ 45 72
= 71 73
imp 74 11
imp 69 75
imp 76 11
imp 77 11
all 78
imp 79 11
imp 80 11
all 81
imp 82 11
imp 83 11
all 84
imp 85 11
imp 86 11
all 87
imp 88 11
imp 89 11
v n23
+ 27 91
v n24
+ 36 93
= 92 94
v n21
+ 41 96
v n22
+ 45 98
= 97 99
imp 100 11
imp 95 101
imp 102 11
imp 103 11
all 104
imp 105 11
imp 106 11
all 107
imp 108 11
imp 109 11
all 110
imp 111 11
imp 112 11
all 113
imp 114 11
v n7
v n36
* 116 117
v n6
v n35
* 119 120
+ 118 121
v n4
v n34
* 123 124
v n5
v n33
* 126 127
+ 125 128
+ 122 129
* 16 37
* 19 28
+ 131 132
* 24 46
* 22 42
+ 134 135
+ 133 136
+ 130 137
+ 138 1
* 119 117
* 116 120
+ 140 141
* 126 124
* 123 127
+ 143 144
+ 142 145
* 19 37
* 16 28
+ 147 148
* 22 46
* 24 42
+ 150 151
+ 149 152
+ 146 153
+ 154 18
= 139 155
* 116 124
* 119 127
+ 157 158
* 126 117
* 123 120
+ 160 161
+ 159 162
+ 163 129
* 16 46
* 19 42
+ 165 166
* 22 37
* 24 28
+ 168 169
+ 167 170
+ 171 136
+ 164 172
+ 173 1
* 119 124
* 116 127
+ 175 176
* 123 117
* 126 120
+ 178 179
+ 177 180
+ 181 145
* 19 46
* 16 42
+ 183 184
* 24 37
* 22 28
+ 186 187
+ 185 188
+ 189 152
+ 182 190
+ 191 1
= 174 192
imp 193 11
imp 156 194
imp 195 11
imp 196 11
all 197
imp 198 11
imp 199 11
all 200
imp 201 11
imp 202 11
all 203
imp 204 11
imp 205 11
all 206
imp 207 11
imp 208 11
all 209
imp 210 11
imp 211 11
all 212
imp 213 11
imp 214 11
all 215
imp 216 11
imp 217 11
all 218
imp 219 11
* 0 16
* 3 19
+ 221 222
* 8 22
* 6 24
+ 224 225
+ 223 226
+ 227 1
* 3 16
* 0 19
+ 229 230
* 6 22
* 8 24
+ 232 233
+ 231 234
+ 235 18
= 228 236
* 0 22
* 3 24
+ 238 239
* 6 16
* 8 19
+ 241 242
+ 240 243
+ 244 226
+ 245 1
* 3 22
* 0 24
+ 247 248
* 8 16
* 6 19
+ 250 251
+ 249 252
+ 253 234
+ 254 1
= 246 255
imp 256 11
imp 237 257
imp 258 11
imp 259 11
all 260
imp 261 11
imp 262 11
all 263
imp 264 11
imp 265 11
all 266
imp 267 11
imp 268 11
all 269
imp 270 11
* 37 37
* 28 28
+ 272 273
* 42 46
* 46 42
+ 275 276
+ 274 277
+ 278 19
* 28 37
* 37 28
+ 280 281
* 46 46
* 42 42
+ 283 284
+ 282 285
+ 286 16
= 279 287
* 37 46
* 28 42
+ 289 290
* 46 37
* 42 28
+ 292 293
+ 291 294
+ 295 277
+ 296 24
* 28 46
* 37 42
+ 298 299
* 42 37
* 46 28
+ 301 302
+ 300 303
+ 304 285
+ 305 22
= 297 306
imp 307 11
imp 288 308
imp 309 11
v n15
+ 137 311
v n16
+ 153 313
= 312 314
v n13
+ 172 316
v n14
+ 190 318
= 317 319
imp 320 11
imp 315 321
imp 322 11
imp 323 11
imp 310 324
imp 325 11
imp 326 11
all 327
imp 328 11
imp 329 11
all 330
imp 331 11
imp 332 11
all 333
imp 334 11
imp 335 11
all 336
imp 337 11
* 67 67
* 65 65
+ 339 340
* 70 72
* 72 70
+ 342 343
+ 341 344
+ 345 19
* 65 67
* 67 65
+ 347 348
* 72 72
* 70 70
+ 350 351
+ 349 352
+ 353 16
= 346 354
* 67 72
* 65 70
+ 356 357
* 72 67
* 70 65
+ 359 360
+ 358 361
+ 362 344
+ 363 24
* 65 72
* 67 70
+ 365 366
* 70 67
* 72 65
+ 368 369
+ 367 370
+ 371 352
+ 372 22
= 364 373
imp 374 11
imp 355 375
imp 376 11
* 16 67
* 19 65
+ 378 379
* 24 72
* 22 70
+ 381 382
+ 380 383
v n11
+ 384 385
* 19 67
* 16 65
+ 387 388
* 22 72
* 24 70
+ 390 391
+ 389 392
v n12
+ 393 394
= 386 395
* 16 72
* 19 70
+ 397 398
* 22 67
* 24 65
+ 400 401
+ 399 402
+ 403 383
v n9
+ 404 405
* 19 72
* 16 70
+ 407 408
* 24 67
* 22 65
+ 410 411
+ 409 412
+ 413 392
v n10
+ 414 415
= 406 416
imp 417 11
imp 396 418
imp 419 11
imp 420 11
imp 377 421
imp 422 11
imp 423 11
all 424
imp 425 11
imp 426 11
all 427
imp 428 11
imp 429 11
all 430
imp 431 11
imp 432 11
all 433
imp 434 11
* 93 93
* 91 91
+ 436 437
* 96 98
* 98 96
+ 439 440
+ 438 441
+ 442 19
* 91 93
* 93 91
+ 444 445
* 98 98
* 96 96
+ 447 448
+ 446 449
+ 450 16
= 443 451
* 93 98
* 91 96
+ 453 454
* 98 93
* 96 91
+ 456 457
+ 455 458
+ 459 441
+ 460 24
* 91 98
* 93 96
+ 462 463
* 96 93
* 98 91
+ 465 466
+ 464 467
+ 468 449
+ 469 22
= 461 470
imp 471 11
imp 452 472
imp 473 11
* 16 93
* 19 91
+ 475 476
* 24 98
* 22 96
+ 478 479
+ 477 480
+ 481 116
* 19 93
* 16 91
+ 483 484
* 22 98
* 24 96
+ 486 487
+ 485 488
v n8
+ 489 490
= 482 491
* 16 98
* 19 96
+ 493 494
* 22 93
* 24 91
+ 496 497
+ 495 498
+ 499 480
+ 500 126
* 19 98
* 16 96
+ 502 503
* 24 93
* 22 91
+ 505 506
+ 504 507
+ 508 488
+ 509 119
= 501 510
imp 511 11
imp 492 512
imp 513 11
imp 514 11
imp 474 515
imp 516 11
imp 517 11
all 518
imp 519 11
imp 520 11
all 521
imp 522 11
imp 523 11
all 524
imp 525 11
imp 526 11
all 527
imp 528 11
+ 394 490
* 311 123
* 313 16
+ 531 532
* 318 19
* 316 22
+ 534 535
+ 533 536
+ 530 537
+ 385 116
* 313 123
* 311 16
+ 540 541
* 316 19
* 318 22
+ 543 544
+ 542 545
+ 539 546
= 538 547
+ 415 119
* 311 19
* 313 22
+ 550 551
* 316 123
* 318 16
+ 553 554
+ 552 555
+ 556 536
+ 549 557
+ 405 126
* 313 19
* 311 22
+ 560 561
* 318 123
* 316 16
+ 563 564
+ 562 565
+ 566 545
+ 559 567
= 558 568
imp 569 11
imp 548 570
imp 571 11
imp 572 11
imp 529 573
imp 574 11
imp 575 11
imp 435 576
imp 577 11
imp 578 11
imp 338 579
imp 580 11
imp 581 11
imp 271 582
imp 583 11
imp 584 11
imp 220 585
imp 586 11
imp 587 11
imp 115 588
imp 589 11
imp 590 11
imp 90 591
imp 592 11
imp 593 11
imp 64 594
imp 595 11
imp 596 11
imp 15 597
imp 598 11
* 0 0
* 3 3
+ 600 601
* 3 6
* 0 8
+ 603 604
+ 602 605
* 6 6
* 8 8
+ 607 608
+ 606 609
+ 610 1
* 3 0
* 0 3
+ 612 613
* 0 6
* 3 8
+ 615 616
+ 614 617
* 8 6
* 6 8
+ 619 620
+ 618 621
+ 622 24
= 611 623
s 22
+ 625 24
= 626 46
imp 627 11
all 628
imp 629 11
imp 599 11
imp 630 631
imp 632 11
imp 633 11
imp 624 634
imp 635 11
imp 636 11
all 637
imp 638 11
imp 639 11
all 640
imp 641 11
imp 642 11
all 643
imp 644 11
imp 645 11
all 646
imp 647 11
imp 648 11
all 649
imp 650 11
imp 651 11
all 652
imp 653 11
imp 654 11
all 655
imp 656 11
imp 657 11
all 658
imp 659 11
imp 660 11
all 661
imp 662 11
imp 663 11
all 664
imp 665 11
imp 666 11
all 667
imp 668 11
imp 669 11
all 670
imp 671 11
imp 672 11
all 673
imp 674 11
imp 675 11
all 676
imp 677 11
imp 678 11
all 679
imp 680 11
imp 681 11
all 682
imp 683 11
imp 684 11
all 685
imp 686 11
imp 687 11
all 688
imp 689 11
imp 690 11
all 691
imp 692 11
imp 693 11
all 694
imp 695 11
imp 696 11
all 697
imp 698 11
imp 699 11
all 700
imp 701 11
imp 702 11
all 703
imp 704 11
imp 705 11
all 706
imp 707 11
imp 708 11
all 709
imp 710 11
imp 711 11
all 712
imp 713 11
imp 714 11
all 715
imp 716 11
imp 717 11
all 718
imp 719 11
imp 720 11
all 721
imp 722 11
imp 624 723
imp 599 724
all 725
all 726
all 727
all 728
all 729
all 730
all 731
all 732
all 733
all 734
all 735
all 736
all 737
all 738
all 739
all 740
all 741
all 742
all 743
all 744
all 745
all 746
all 747
all 748
all 749
all 750
all 751
all 752
all 753"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinOneStepLinked.target = (.imp Peanlib.EisensteinSetupReduceFormal.fullTarget (.imp Peanlib.EisensteinReducedStepFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.EisensteinSetupReduceFormal.fullTarget (.imp Peanlib.EisensteinReducedStepFormal.fullTarget fullTarget)) := terminalExact ▸ EisensteinOneStepLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.EisensteinSetupReduceFormal.fullTarget)
    Peanlib.EisensteinSetupReduceFormal.fullPA.2.1 h0 Peanlib.EisensteinSetupReduceFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.EisensteinReducedStepFormal.fullTarget)
    Peanlib.EisensteinReducedStepFormal.fullPA.2.1 h1 Peanlib.EisensteinReducedStepFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinOneStepFormal

#print axioms Peanlib.EisensteinOneStepFormal.fullTargetExact
#print axioms Peanlib.EisensteinOneStepFormal.fullDerivation
#print axioms Peanlib.EisensteinOneStepFormal.fullPA
#print axioms Peanlib.EisensteinOneStepFormal.exportedNegative
