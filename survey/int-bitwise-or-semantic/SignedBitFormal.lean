import Replay
import SignedNatBitsLinked
namespace Peanlib.SignedBitFormal
open Peanis
noncomputable section
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def fullTarget : Form := implicationBody Replay.target
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
v n12
= 24 108
imp 109 9
all 110
imp 111 9
* 5 2
s 113
+ 114 3
= 115 55
imp 116 9
all 117
imp 118 9
+ 60 113
= 39 120
imp 121 9
all 122
imp 123 9
imp 124 9
imp 119 125
imp 126 9
imp 48 127
imp 112 128
all 129
all 130
v n9
s 132
+ 133 3
v n10
s 135
* 136 5
s 137
= 134 138
imp 139 9
all 140
imp 141 9
* 3 138
+ 143 132
= 13 144
imp 145 9
all 146
imp 147 9
imp 148 9
imp 142 149
imp 150 9
imp 151 9
imp 131 152
imp 153 9
imp 154 9
imp 22 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 160 9
all 161
imp 162 9
= 25 0
v n5
= 165 0
imp 164 166
+ 1 3
= 168 49
imp 169 9
all 170
imp 171 9
v n8
= 31 173
imp 174 9
all 175
imp 176 9
* 49 25
+ 178 3
= 179 108
imp 180 9
imp 177 181
imp 182 9
imp 183 9
all 184
imp 185 9
imp 172 186
imp 187 9
imp 167 188
imp 189 9
= 39 0
imp 164 191
* 49 165
+ 193 3
v n11
= 194 195
imp 196 9
imp 177 197
imp 198 9
imp 199 9
all 200
imp 201 9
imp 172 202
imp 203 9
imp 192 204
imp 205 9
= 32 0
imp 164 207
* 49 39
+ 209 3
= 210 135
imp 211 9
imp 177 212
imp 213 9
imp 214 9
all 215
imp 216 9
imp 172 217
imp 218 9
imp 208 219
imp 220 9
= 2 0
= 13 165
imp 222 223
= 168 2
imp 225 9
all 226
imp 227 9
= 74 2
imp 229 9
all 230
imp 231 9
* 2 3
+ 233 32
= 234 25
imp 235 9
all 236
imp 237 9
imp 238 9
imp 232 239
imp 240 9
imp 228 241
imp 242 9
imp 224 243
imp 244 9
= 5 39
imp 222 246
= 24 2
imp 248 9
all 249
imp 250 9
+ 233 13
= 252 165
imp 253 9
all 254
imp 255 9
imp 256 9
imp 251 257
imp 258 9
imp 228 259
imp 260 9
imp 247 261
imp 262 9
= 3 32
imp 222 264
= 31 2
imp 266 9
all 267
imp 268 9
+ 233 5
= 270 39
imp 271 9
all 272
imp 273 9
imp 274 9
imp 269 275
imp 276 9
imp 228 277
imp 278 9
imp 265 279
imp 280 9
v n14
* 282 5
= 3 283
imp 166 284
v n13
* 286 13
= 3 287
imp 191 288
imp 166 9
imp 191 9
= 13 0
= 5 0
v n15
= 3 294
imp 293 295
imp 292 296
imp 291 297
imp 290 298
= 5 1
= 3 282
imp 300 301
imp 292 302
imp 291 303
imp 290 304
= 13 1
= 3 286
imp 293 307
imp 306 308
imp 291 309
imp 290 310
= 3 108
imp 300 312
imp 306 313
imp 291 314
imp 290 315
imp 316 9
imp 311 317
imp 318 9
imp 319 9
imp 305 320
imp 321 9
imp 322 9
imp 299 323
imp 324 9
imp 325 9
imp 289 326
imp 327 9
imp 328 9
imp 285 329
imp 330 9
imp 281 331
imp 263 332
imp 245 333
imp 221 334
imp 206 335
imp 190 336
imp 163 337
all 338
all 339
all 340
all 341
all 342
all 343
all 344
all 345
= 210 132
imp 347 9
imp 177 348
imp 349 9
imp 350 9
all 351
imp 352 9
imp 172 353
imp 354 9
imp 208 355
imp 356 9
imp 357 334
imp 206 358
imp 190 359
imp 163 360
all 361
all 362
all 363
all 364
all 365
all 366
all 367
all 368
= 5 3
imp 369 370
imp 346 371
all 372
all 373
all 374
all 375
all 376
all 377
all 378
all 379
= 3 6
imp 166 381
* 1 13
= 3 383
imp 191 384
= 3 0
imp 293 386
imp 292 387
imp 291 388
imp 290 389
= 3 1
imp 300 391
imp 292 392
imp 291 393
imp 290 394
imp 293 391
imp 306 396
imp 291 397
imp 290 398
imp 306 392
imp 291 400
imp 290 401
imp 402 9
imp 399 403
imp 404 9
imp 405 9
imp 395 406
imp 407 9
imp 408 9
imp 390 409
imp 410 9
imp 411 9
imp 385 412
imp 413 9
imp 414 9
imp 382 415
imp 416 9
imp 281 417
imp 263 418
imp 245 419
imp 221 420
imp 206 421
imp 190 422
imp 163 423
all 424
all 425
all 426
all 427
all 428
all 429
all 430
all 431
imp 357 420
imp 206 433
imp 190 434
imp 163 435
all 436
all 437
all 438
all 439
all 440
all 441
all 442
all 443
imp 444 370
imp 432 445
all 446
all 447
all 448
all 449
* 0 13
= 3 451
imp 191 452
imp 306 387
imp 291 454
imp 290 455
imp 300 386
imp 306 457
imp 291 458
imp 290 459
imp 460 9
imp 456 461
imp 462 9
imp 463 9
imp 395 464
imp 465 9
imp 466 9
imp 390 467
imp 468 9
imp 469 9
imp 453 470
imp 471 9
imp 472 9
imp 382 473
imp 474 9
imp 281 475
imp 263 476
imp 245 477
imp 221 478
imp 206 479
imp 190 480
imp 163 481
all 482
all 483
all 484
all 485
all 486
all 487
all 488
all 489
= 179 195
imp 491 9
imp 177 492
imp 493 9
imp 494 9
all 495
imp 496 9
imp 172 497
imp 498 9
imp 167 499
imp 500 9
= 194 108
imp 502 9
imp 177 503
imp 504 9
imp 505 9
all 506
imp 507 9
imp 172 508
imp 509 9
imp 192 510
imp 511 9
* 0 5
= 3 513
imp 166 514
imp 292 457
imp 291 516
imp 290 517
imp 399 461
imp 519 9
imp 520 9
imp 518 521
imp 522 9
imp 523 9
imp 390 524
imp 525 9
imp 526 9
imp 385 527
imp 528 9
imp 529 9
imp 515 530
imp 531 9
imp 281 532
imp 263 533
imp 245 534
imp 357 535
imp 512 536
imp 501 537
imp 163 538
all 539
all 540
all 541
all 542
all 543
all 544
all 545
all 546
imp 547 370
imp 490 548
all 549
all 550
all 551
all 552
imp 221 535
imp 206 554
imp 190 555
imp 163 556
all 557
all 558
all 559
all 560
all 561
all 562
all 563
all 564
imp 206 536
imp 190 566
imp 163 567
all 568
all 569
all 570
all 571
all 572
all 573
all 574
all 575
imp 576 370
imp 565 577
all 578
all 579
all 580
all 581
imp 456 403
imp 583 9
imp 584 9
imp 518 585
imp 586 9
imp 587 9
imp 390 588
imp 589 9
imp 590 9
imp 453 591
imp 592 9
imp 593 9
imp 515 594
imp 595 9
imp 281 596
imp 263 597
imp 245 598
imp 221 599
imp 206 600
imp 190 601
imp 163 602
all 603
all 604
all 605
all 606
all 607
all 608
all 609
all 610
imp 357 599
imp 206 612
imp 190 613
imp 163 614
all 615
all 616
all 617
all 618
all 619
all 620
all 621
all 622
imp 623 370
imp 611 624
all 625
all 626
all 627
all 628
imp 629 9
imp 582 630
imp 631 9
imp 632 9
imp 553 633
imp 634 9
imp 635 9
imp 450 636
imp 637 9
imp 450 9
imp 553 639
imp 640 9
imp 641 9
imp 582 642
imp 643 9
imp 644 9
imp 629 645
imp 646 9
imp 553 9
imp 450 648
imp 649 9
imp 650 9
imp 629 651
imp 652 9
imp 653 9
imp 582 654
imp 655 9
imp 395 521
imp 657 9
imp 658 9
imp 390 659
imp 660 9
imp 661 9
imp 385 662
imp 663 9
imp 664 9
imp 382 665
imp 666 9
imp 281 667
imp 263 668
imp 245 669
imp 221 670
imp 206 671
imp 190 672
imp 163 673
all 674
all 675
all 676
all 677
all 678
all 679
all 680
all 681
imp 357 670
imp 206 683
imp 190 684
imp 163 685
all 686
all 687
all 688
all 689
all 690
all 691
all 692
all 693
imp 694 370
imp 682 695
all 696
all 697
all 698
all 699
imp 700 9
imp 700 701
imp 702 9
imp 703 9
imp 700 704
imp 705 9
imp 706 9
imp 700 707
imp 708 9
imp 709 9
imp 656 710
imp 711 9
imp 712 9
imp 647 713
imp 714 9
imp 715 9
imp 638 716
imp 717 9
imp 718 9
imp 380 719
imp 720 9
imp 721 9
imp 107 722
imp 723 9"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl Replay.paProof.2.2 SignedNatBitsLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.SignedBitFormal
#print axioms Peanlib.SignedBitFormal.fullTargetExact
#print axioms Peanlib.SignedBitFormal.fullDerivation
#print axioms Peanlib.SignedBitFormal.fullPA
#print axioms Peanlib.SignedBitFormal.exportedNegative
