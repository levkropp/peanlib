import LucasScaleLinked
namespace Peanlib.LucasScaleFormal
open Peanis
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
noncomputable def implicationBody : Form → Form := Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
noncomputable def fullTarget : Form := implicationBody LucasScaleLinked.target
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n6
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n4
* 5 27
s 28
+ 29 3
v n3
* 5 31
= 30 32
imp 33 7
all 34
imp 35 7
= 11 0
imp 36 37
+ 32 3
= 39 28
imp 40 7
all 41
imp 42 7
v n8
* 44 13
+ 45 31
v n7
* 44 47
= 46 48
* 1 11
s 50
= 4 51
imp 52 7
all 53
imp 54 7
v n2
* 3 51
+ 57 1
= 56 58
imp 59 7
all 60
imp 61 7
imp 62 7
imp 55 63
imp 64 7
s 56
+ 66 3
v n13
v n12
* 68 69
= 67 70
imp 71 7
all 72
imp 73 7
s 11
+ 75 3
* 66 31
s 77
= 76 78
imp 79 7
all 80
imp 81 7
* 3 78
+ 83 11
= 27 84
imp 85 7
all 86
imp 87 7
imp 88 7
imp 82 89
imp 90 7
* 66 11
s 92
+ 93 3
s 66
* 95 31
s 96
= 94 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 92
= 27 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 91 110
imp 74 111
all 112
all 113
s 5
+ 115 3
v n11
v n10
* 117 118
s 119
* 120 11
s 121
= 116 122
imp 123 7
all 124
imp 125 7
* 3 122
+ 127 5
= 56 128
imp 129 7
all 130
imp 131 7
imp 132 7
imp 126 133
imp 134 7
imp 135 7
imp 114 136
imp 137 7
imp 138 7
imp 65 139
imp 140 7
imp 141 7
all 142
imp 143 7
imp 144 7
all 145
imp 146 7
* 68 117
= 67 148
imp 149 7
all 150
imp 151 7
imp 152 111
all 153
all 154
s 27
+ 156 3
v n9
* 117 158
s 159
* 160 11
s 161
= 157 162
imp 163 7
all 164
imp 165 7
* 3 162
+ 167 27
= 56 168
imp 169 7
all 170
imp 171 7
imp 172 7
imp 166 173
imp 174 7
imp 175 7
imp 155 176
imp 177 7
imp 178 7
imp 65 179
imp 180 7
imp 181 7
all 182
imp 183 7
imp 184 7
all 185
imp 186 7
= 67 44
imp 188 7
all 189
imp 190 7
imp 191 111
all 192
all 193
s 31
+ 195 3
s 13
* 197 11
s 198
= 196 199
imp 200 7
all 201
imp 202 7
* 3 199
+ 204 31
= 56 205
imp 206 7
all 207
imp 208 7
imp 209 7
imp 203 210
imp 211 7
imp 212 7
imp 194 213
imp 214 7
imp 215 7
imp 65 216
imp 217 7
imp 218 7
all 219
imp 220 7
imp 221 7
all 222
imp 223 7
* 12 5
= 225 56
imp 226 7
imp 224 227
imp 228 7
imp 229 7
imp 187 230
imp 231 7
imp 232 7
imp 147 233
imp 234 7
imp 235 7
imp 49 236
imp 237 7
imp 238 7
all 239
imp 240 7
imp 241 7
all 242
imp 243 7
imp 244 7
all 245
imp 246 7
imp 247 7
all 248
imp 249 7
imp 43 250
imp 251 7
imp 38 252
imp 253 7
= 157 31
imp 255 7
all 256
imp 257 7
= 3 0
imp 258 259
+ 31 3
= 261 27
imp 262 7
all 263
imp 264 7
+ 13 31
= 266 47
= 67 69
imp 268 7
all 269
imp 270 7
imp 271 111
all 272
all 273
s 118
* 275 11
s 276
= 116 277
imp 278 7
all 279
imp 280 7
* 3 277
+ 282 5
= 56 283
imp 284 7
all 285
imp 286 7
imp 287 7
imp 281 288
imp 289 7
imp 290 7
imp 274 291
imp 292 7
imp 293 7
imp 65 294
imp 295 7
imp 296 7
all 297
imp 298 7
imp 299 7
all 300
imp 301 7
= 67 117
imp 303 7
all 304
imp 305 7
imp 306 111
all 307
all 308
s 158
* 310 11
s 311
= 157 312
imp 313 7
all 314
imp 315 7
* 3 312
+ 317 27
= 56 318
imp 319 7
all 320
imp 321 7
imp 322 7
imp 316 323
imp 324 7
imp 325 7
imp 309 326
imp 327 7
imp 328 7
imp 65 329
imp 330 7
imp 331 7
all 332
imp 333 7
imp 334 7
all 335
imp 336 7
* 12 27
= 338 56
imp 339 7
imp 224 340
imp 341 7
imp 342 7
imp 337 343
imp 344 7
imp 345 7
imp 302 346
imp 347 7
imp 348 7
imp 267 349
imp 350 7
imp 351 7
all 352
imp 353 7
imp 354 7
all 355
imp 356 7
imp 357 7
all 358
imp 359 7
imp 360 7
all 361
imp 362 7
imp 265 363
imp 364 7
imp 260 365
imp 366 7
* 13 11
+ 31 368
* 13 3
+ 56 370
= 369 371
imp 372 7
all 373
imp 374 7
imp 375 7
all 376
imp 377 7
imp 367 378
imp 254 379
imp 26 380
all 381
all 382
all 383
all 384
all 385
= 4 31
imp 387 7
all 388
imp 389 7
= 12 27
imp 391 7
all 392
imp 393 7
= 3 31
imp 19 395
imp 394 396
all 397
imp 398 7
imp 390 399
imp 400 7
* 11 117
s 402
+ 403 3
= 404 97
imp 405 7
all 406
imp 407 7
+ 102 402
= 27 409
imp 410 7
all 411
imp 412 7
imp 413 7
imp 408 414
imp 415 7
imp 91 416
imp 191 417
all 418
all 419
= 116 199
imp 421 7
all 422
imp 423 7
+ 204 5
= 56 425
imp 426 7
all 427
imp 428 7
imp 429 7
imp 424 430
imp 431 7
imp 432 7
imp 420 433
imp 434 7
imp 435 7
imp 65 436
imp 437 7
imp 438 7
all 439
imp 440 7
imp 441 7
all 442
imp 443 7
* 31 13
s 445
+ 446 3
* 31 5
= 447 448
imp 449 7
all 450
imp 451 7
imp 452 37
+ 448 3
= 454 445
imp 455 7
all 456
imp 457 7
* 13 44
+ 459 31
* 13 158
= 460 461
v n14
* 117 463
= 67 464
imp 465 7
all 466
imp 467 7
imp 468 111
all 469
all 470
* 158 69
s 472
* 473 11
s 474
= 116 475
imp 476 7
all 477
imp 478 7
* 3 475
+ 480 5
= 56 481
imp 482 7
all 483
imp 484 7
imp 485 7
imp 479 486
imp 487 7
imp 488 7
imp 471 489
imp 490 7
imp 491 7
imp 65 492
imp 493 7
imp 494 7
all 495
imp 496 7
imp 497 7
all 498
imp 499 7
* 117 68
= 67 501
imp 502 7
all 503
imp 504 7
imp 505 111
all 506
all 507
* 158 117
s 509
* 510 11
s 511
= 157 512
imp 513 7
all 514
imp 515 7
* 3 512
+ 517 27
= 56 518
imp 519 7
all 520
imp 521 7
imp 522 7
imp 516 523
imp 524 7
imp 525 7
imp 508 526
imp 527 7
imp 528 7
imp 65 529
imp 530 7
imp 531 7
all 532
imp 533 7
imp 534 7
all 535
imp 536 7
imp 537 230
imp 538 7
imp 539 7
imp 500 540
imp 541 7
imp 542 7
imp 462 543
imp 544 7
imp 545 7
all 546
imp 547 7
imp 548 7
all 549
imp 550 7
imp 551 7
all 552
imp 553 7
imp 554 7
all 555
imp 556 7
imp 458 557
imp 558 7
imp 453 559
imp 560 7
+ 197 3
= 562 5
imp 563 7
all 564
imp 565 7
imp 566 259
+ 5 3
= 568 13
imp 569 7
all 570
imp 571 7
+ 44 31
= 573 158
= 67 463
imp 575 7
all 576
imp 577 7
imp 578 111
all 579
all 580
s 69
* 582 11
s 583
= 116 584
imp 585 7
all 586
imp 587 7
* 3 584
+ 589 5
= 56 590
imp 591 7
all 592
imp 593 7
imp 594 7
imp 588 595
imp 596 7
imp 597 7
imp 581 598
imp 599 7
imp 600 7
imp 65 601
imp 602 7
imp 603 7
all 604
imp 605 7
imp 606 7
all 607
imp 608 7
= 67 68
imp 610 7
all 611
imp 612 7
imp 613 111
all 614
all 615
s 117
* 617 11
s 618
= 157 619
imp 620 7
all 621
imp 622 7
* 3 619
+ 624 27
= 56 625
imp 626 7
all 627
imp 628 7
imp 629 7
imp 623 630
imp 631 7
imp 632 7
imp 616 633
imp 634 7
imp 635 7
imp 65 636
imp 637 7
imp 638 7
all 639
imp 640 7
imp 641 7
all 642
imp 643 7
imp 644 343
imp 645 7
imp 646 7
imp 609 647
imp 648 7
imp 649 7
imp 574 650
imp 651 7
imp 652 7
all 653
imp 654 7
imp 655 7
all 656
imp 657 7
imp 658 7
all 659
imp 660 7
imp 661 7
all 662
imp 663 7
imp 572 664
imp 665 7
imp 567 666
imp 667 7
* 44 11
+ 31 669
* 44 3
+ 56 671
= 670 672
imp 673 7
all 674
imp 675 7
imp 676 7
all 677
imp 678 7
imp 668 679
imp 561 680
imp 444 681
all 682
all 683
all 684
all 685
imp 401 686
all 687
all 688
all 689
imp 690 7
imp 386 691
imp 692 7"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl LucasScaleLinked.paProof.2.2 Replay.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end Peanlib.LucasScaleFormal
#print axioms Peanlib.LucasScaleFormal.fullTargetExact
#print axioms Peanlib.LucasScaleFormal.fullDerivation
#print axioms Peanlib.LucasScaleFormal.fullPA
#print axioms Peanlib.LucasScaleFormal.exportedNegative

