import Replay
import FaulWeightScaleCellLinked
import FaulWtermValueFormal
import BernScaleFormal
namespace Peanlib.FaulWeightScaleCellFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulWeightScaleCellLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
v n7
= 11 12
imp 13 6
all 14
imp 15 6
z
s 17
s 18
+ 19 2
v n1
* 18 21
s 22
= 20 23
imp 24 6
all 25
imp 26 6
v n2
* 2 23
+ 29 18
= 28 30
imp 31 6
all 32
imp 33 6
imp 34 6
imp 27 35
imp 36 6
s 28
+ 38 2
v n16
= 39 40
imp 41 6
all 42
imp 43 6
s 21
+ 45 2
v n3
* 38 47
s 48
= 46 49
imp 50 6
all 51
imp 52 6
v n4
* 2 49
+ 55 21
= 54 56
imp 57 6
all 58
imp 59 6
imp 60 6
imp 53 61
imp 62 6
* 38 21
s 64
+ 65 2
s 38
* 67 47
s 68
= 66 69
imp 70 6
all 71
imp 72 6
* 2 69
+ 74 64
= 54 75
imp 76 6
all 77
imp 78 6
imp 79 6
imp 73 80
imp 81 6
imp 63 82
imp 44 83
all 84
all 85
s 12
+ 87 2
v n14
s 89
* 90 21
s 91
= 88 92
imp 93 6
all 94
imp 95 6
* 2 92
+ 97 12
= 28 98
imp 99 6
all 100
imp 101 6
imp 102 6
imp 96 103
imp 104 6
imp 105 6
imp 86 106
imp 107 6
imp 108 6
imp 37 109
imp 110 6
imp 111 6
all 112
imp 113 6
imp 114 6
all 115
imp 116 6
= 39 90
imp 118 6
all 119
imp 120 6
imp 121 83
all 122
all 123
v n12
s 125
s 126
* 127 21
s 128
= 11 129
imp 130 6
all 131
imp 132 6
* 2 129
+ 134 4
= 28 135
imp 136 6
all 137
imp 138 6
imp 139 6
imp 133 140
imp 141 6
imp 142 6
imp 124 143
imp 144 6
imp 145 6
imp 37 146
imp 147 6
imp 148 6
all 149
imp 150 6
imp 151 6
all 152
imp 153 6
= 47 17
= 28 17
imp 155 156
+ 18 2
= 158 54
imp 159 6
all 160
imp 161 6
= 46 0
imp 163 6
all 164
imp 165 6
* 54 47
+ 167 2
= 168 0
imp 169 6
imp 166 170
imp 171 6
imp 172 6
all 173
imp 174 6
imp 162 175
imp 176 6
imp 157 177
imp 178 6
v n11
s 180
s 181
+ 182 2
v n10
= 183 184
imp 185 6
all 186
imp 187 6
= 21 17
imp 188 189
+ 184 2
= 191 181
imp 192 6
all 193
imp 194 6
v n13
+ 196 47
= 197 90
v n19
s 199
= 39 200
imp 201 6
all 202
imp 203 6
imp 204 83
all 205
all 206
v n17
s 208
s 209
* 210 21
s 211
= 3 212
imp 213 6
all 214
imp 215 6
* 2 212
+ 217 0
= 28 218
imp 219 6
all 220
imp 221 6
imp 222 6
imp 216 223
imp 224 6
imp 225 6
imp 207 226
imp 227 6
imp 228 6
imp 37 229
imp 230 6
imp 231 6
all 232
imp 233 6
imp 234 6
all 235
imp 236 6
v n18
= 39 238
imp 239 6
all 240
imp 241 6
imp 242 83
all 243
all 244
s 54
+ 246 2
s 40
* 248 21
s 249
= 247 250
imp 251 6
all 252
imp 253 6
* 2 250
+ 255 54
= 28 256
imp 257 6
all 258
imp 259 6
imp 260 6
imp 254 261
imp 262 6
imp 263 6
imp 245 264
imp 265 6
imp 266 6
imp 37 267
imp 268 6
imp 269 6
all 270
imp 271 6
imp 272 6
all 273
imp 274 6
v n8
= 39 276
imp 277 6
all 278
imp 279 6
imp 280 83
all 281
all 282
s 47
+ 284 2
* 10 21
s 286
= 285 287
imp 288 6
all 289
imp 290 6
* 2 287
+ 292 47
= 28 293
imp 294 6
all 295
imp 296 6
imp 297 6
imp 291 298
imp 299 6
imp 300 6
imp 283 301
imp 302 6
imp 303 6
imp 37 304
imp 305 6
imp 306 6
all 307
imp 308 6
imp 309 6
all 310
imp 311 6
* 21 2
* 313 0
= 314 28
imp 315 6
imp 312 316
imp 317 6
imp 318 6
imp 275 319
imp 320 6
imp 321 6
imp 237 322
imp 323 6
imp 324 6
imp 198 325
imp 326 6
imp 327 6
all 328
imp 329 6
imp 330 6
all 331
imp 332 6
imp 333 6
all 334
imp 335 6
imp 336 6
all 337
imp 338 6
imp 195 339
imp 340 6
imp 190 341
imp 342 6
s 184
* 344 196
s 345
= 46 346
imp 347 6
all 348
imp 349 6
* 2 346
+ 351 21
= 89 352
imp 353 6
all 354
imp 355 6
imp 356 6
imp 350 357
imp 358 6
* 28 21
* 360 2
= 276 361
imp 362 6
imp 359 363
imp 364 6
imp 365 6
imp 343 366
imp 367 6
imp 368 6
imp 179 369
imp 370 6
imp 371 6
imp 154 372
imp 373 6
imp 374 6
imp 117 375
imp 376 6
imp 377 6
all 378
imp 379 6
imp 380 6
all 381
imp 382 6
imp 383 6
all 384
imp 385 6
imp 386 6
all 387
imp 388 6
imp 389 6
all 390
imp 391 6
* 87 184
s 393
= 39 394
imp 395 6
all 396
imp 397 6
* 2 394
+ 399 28
= 180 400
imp 401 6
all 402
imp 403 6
imp 404 6
imp 398 405
imp 406 6
= 11 92
imp 408 6
all 409
imp 410 6
+ 97 4
= 28 412
imp 413 6
all 414
imp 415 6
imp 416 6
imp 411 417
imp 418 6
imp 419 6
imp 86 420
imp 421 6
imp 422 6
imp 37 423
imp 424 6
imp 425 6
all 426
imp 427 6
imp 428 6
all 429
imp 430 6
v n15
s 432
= 39 433
imp 434 6
all 435
imp 436 6
imp 437 83
all 438
all 439
s 196
s 441
* 442 21
s 443
= 3 444
imp 445 6
all 446
imp 447 6
* 2 444
+ 449 0
= 28 450
imp 451 6
all 452
imp 453 6
imp 454 6
imp 448 455
imp 456 6
imp 457 6
imp 440 458
imp 459 6
imp 460 6
imp 37 461
imp 462 6
imp 463 6
all 464
imp 465 6
imp 466 6
all 467
imp 468 6
imp 156 189
= 158 47
imp 471 6
all 472
imp 473 6
= 46 54
imp 475 6
all 476
imp 477 6
* 47 28
+ 479 2
= 480 54
imp 481 6
imp 478 482
imp 483 6
imp 484 6
all 485
imp 486 6
imp 474 487
imp 488 6
imp 470 489
imp 490 6
+ 127 2
= 492 180
imp 493 6
all 494
imp 495 6
= 2 17
imp 496 497
+ 180 2
= 499 126
imp 500 6
all 501
imp 502 6
+ 89 47
= 504 433
v n20
s 506
= 39 507
imp 508 6
all 509
imp 510 6
imp 511 83
all 512
all 513
s 238
s 515
* 516 21
s 517
= 3 518
imp 519 6
all 520
imp 521 6
* 2 518
+ 523 0
= 28 524
imp 525 6
all 526
imp 527 6
imp 528 6
imp 522 529
imp 530 6
imp 531 6
imp 514 532
imp 533 6
imp 534 6
imp 37 535
imp 536 6
imp 537 6
all 538
imp 539 6
imp 540 6
all 541
imp 542 6
= 39 199
imp 544 6
all 545
imp 546 6
imp 547 83
all 548
all 549
* 209 21
s 551
= 247 552
imp 553 6
all 554
imp 555 6
* 2 552
+ 557 54
= 28 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 556 563
imp 564 6
imp 565 6
imp 550 566
imp 567 6
imp 568 6
imp 37 569
imp 570 6
imp 571 6
all 572
imp 573 6
imp 574 6
all 575
imp 576 6
* 313 54
= 578 28
imp 579 6
imp 312 580
imp 581 6
imp 582 6
imp 577 583
imp 584 6
imp 585 6
imp 543 586
imp 587 6
imp 588 6
imp 505 589
imp 590 6
imp 591 6
all 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 600 6
all 601
imp 602 6
imp 503 603
imp 604 6
imp 498 605
imp 606 6
= 54 313
imp 608 6
imp 607 609
imp 610 6
imp 611 6
imp 491 612
imp 613 6
imp 614 6
imp 469 615
imp 616 6
imp 617 6
imp 431 618
imp 619 6
imp 620 6
all 621
imp 622 6
imp 623 6
all 624
imp 625 6
imp 626 6
all 627
imp 628 6
imp 629 6
all 630
imp 631 6
* 2 21
= 54 633
imp 634 6
imp 632 635
imp 636 6
imp 637 6
imp 407 638
imp 639 6
imp 640 6
all 641
imp 642 6
imp 643 6
all 644
imp 645 6
= 39 180
imp 647 6
all 648
imp 649 6
imp 650 83
all 651
all 652
v n9
s 654
* 655 21
s 656
= 247 657
imp 658 6
all 659
imp 660 6
* 2 657
+ 662 54
= 28 663
imp 664 6
all 665
imp 666 6
imp 667 6
imp 661 668
imp 669 6
imp 670 6
imp 653 671
imp 672 6
imp 673 6
imp 37 674
imp 675 6
imp 676 6
all 677
imp 678 6
imp 679 6
all 680
imp 681 6
= 39 184
imp 683 6
all 684
imp 685 6
imp 686 83
all 687
all 688
s 276
* 690 21
s 691
= 285 692
imp 693 6
all 694
imp 695 6
* 2 692
+ 697 47
= 28 698
imp 699 6
all 700
imp 701 6
imp 702 6
imp 696 703
imp 704 6
imp 705 6
imp 689 706
imp 707 6
imp 708 6
imp 37 709
imp 710 6
imp 711 6
all 712
imp 713 6
imp 714 6
all 715
imp 716 6
* 47 2
* 21 28
= 718 719
imp 717 720
imp 682 721
imp 646 722
imp 392 723
imp 16 724
imp 9 725
all 726
all 727
all 728
all 729
all 730
all 731
all 732
all 733
all 734"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulWeightScaleCellLinked.target = (.imp Peanlib.FaulWtermValueFormal.fullTarget (.imp Peanlib.BernScaleFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulWtermValueFormal.fullTarget (.imp Peanlib.BernScaleFormal.fullTarget fullTarget)) := terminalExact ▸ FaulWeightScaleCellLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulWtermValueFormal.fullTarget)
    Peanlib.FaulWtermValueFormal.fullPA.2.1 h0 Peanlib.FaulWtermValueFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.BernScaleFormal.fullTarget)
    Peanlib.BernScaleFormal.fullPA.2.1 h1 Peanlib.BernScaleFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulWeightScaleCellFormal
#print axioms Peanlib.FaulWeightScaleCellFormal.fullTargetExact
#print axioms Peanlib.FaulWeightScaleCellFormal.fullDerivation
#print axioms Peanlib.FaulWeightScaleCellFormal.fullPA
#print axioms Peanlib.FaulWeightScaleCellFormal.exportedNegative
