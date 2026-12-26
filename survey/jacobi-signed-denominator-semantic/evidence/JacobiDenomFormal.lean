import Replay
import QuadraticFormalLinks
import JacobiDenomLinked
open Peanis
namespace Peanlib.JacobiDenomLinks
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def universalBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ _ _ _ => .bot) (fun a _ => a) (fun _ _ => .bot)
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p=>p) (fun _ rec p=>rec (implicationBody p)) n
def fullTarget : Form := discharge 1 JacobiDenomLinked.target
def expectedFullTarget : Form := peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
v n9
= 25 82
imp 83 10
all 84
imp 85 10
v n14
* 24 87
s 88
= 32 89
imp 90 10
all 91
imp 92 10
v n15
* 2 89
+ 95 6
= 94 96
imp 97 10
all 98
imp 99 10
imp 100 10
imp 93 101
imp 102 10
z
s 104
s 105
+ 106 2
= 107 6
imp 108 10
all 109
imp 110 10
* 6 2
= 112 14
imp 113 10
all 114
imp 115 10
= 2 105
imp 117 10
= 2 6
imp 118 119
imp 116 120
all 121
imp 122 10
imp 111 123
imp 124 10
imp 103 125
imp 86 126
all 127
all 128
v n16
= 25 130
imp 131 10
all 132
imp 133 10
v n12
* 24 135
s 136
= 32 137
imp 138 10
all 139
imp 140 10
v n13
* 2 137
+ 143 6
= 142 144
imp 145 10
all 146
imp 147 10
imp 148 10
imp 141 149
imp 150 10
imp 151 125
imp 134 152
all 153
all 154
= 25 40
imp 156 10
all 157
imp 158 10
v n10
* 24 160
s 161
= 32 162
imp 163 10
all 164
imp 165 10
v n11
* 2 162
+ 168 6
= 167 169
imp 170 10
all 171
imp 172 10
imp 173 10
imp 166 174
imp 175 10
imp 176 125
imp 159 177
all 178
all 179
* 105 6
s 181
= 107 182
imp 183 10
all 184
imp 185 10
* 2 182
+ 187 105
= 14 188
imp 189 10
all 190
imp 191 10
imp 192 10
imp 186 193
imp 194 10
s 33
+ 196 2
s 82
* 198 6
s 199
= 197 200
imp 201 10
all 202
imp 203 10
* 2 200
+ 205 33
= 14 206
imp 207 10
all 208
imp 209 10
imp 210 10
imp 204 211
imp 212 10
= 32 160
imp 214 10
all 215
imp 216 10
* 1 4
s 218
= 25 219
imp 220 10
all 221
imp 222 10
v n5
* 2 219
+ 225 14
= 224 226
imp 227 10
all 228
imp 229 10
imp 230 10
imp 223 231
imp 232 10
v n17
* 1 234
s 235
= 32 236
imp 237 10
all 238
imp 239 10
v n18
* 2 236
+ 242 6
= 241 243
imp 244 10
all 245
imp 246 10
imp 247 10
imp 240 248
imp 249 10
* 14 6
s 251
+ 252 2
s 1
* 254 4
s 255
= 253 256
imp 257 10
all 258
imp 259 10
* 2 256
+ 261 251
= 224 262
imp 263 10
all 264
imp 265 10
imp 266 10
imp 260 267
imp 268 10
imp 269 10
imp 250 270
imp 271 10
imp 272 10
imp 233 273
imp 274 10
imp 275 10
all 276
imp 277 10
imp 278 10
all 279
imp 280 10
imp 217 281
all 282
imp 283 10
imp 213 284
imp 285 10
imp 286 10
imp 195 287
imp 288 10
imp 289 10
all 290
imp 291 10
imp 292 10
all 293
imp 294 10
s 26
+ 296 2
s 130
* 298 6
s 299
= 297 300
imp 301 10
all 302
imp 303 10
* 2 300
+ 305 26
= 14 306
imp 307 10
all 308
imp 309 10
imp 310 10
imp 304 311
imp 312 10
= 32 234
imp 314 10
all 315
imp 316 10
* 1 94
s 318
= 32 319
imp 320 10
all 321
imp 322 10
* 2 319
+ 324 6
= 130 325
imp 326 10
all 327
imp 328 10
imp 329 10
imp 323 330
imp 331 10
imp 332 270
imp 333 10
imp 334 10
imp 233 335
imp 336 10
imp 337 10
all 338
imp 339 10
imp 340 10
all 341
imp 342 10
imp 317 343
all 344
imp 345 10
imp 313 346
imp 347 10
imp 348 10
imp 195 349
imp 350 10
imp 351 10
all 352
imp 353 10
imp 354 10
all 355
imp 356 10
* 33 26
s 358
+ 359 2
s 40
* 361 6
s 362
= 360 363
imp 364 10
all 365
imp 366 10
* 2 363
+ 368 358
= 14 369
imp 370 10
all 371
imp 372 10
imp 373 10
imp 367 374
imp 375 10
= 32 82
imp 377 10
all 378
imp 379 10
* 1 142
s 381
= 32 382
imp 383 10
all 384
imp 385 10
* 2 382
+ 387 6
= 87 388
imp 389 10
all 390
imp 391 10
imp 392 10
imp 386 393
imp 394 10
imp 395 270
imp 396 10
imp 397 10
imp 233 398
imp 399 10
imp 400 10
all 401
imp 402 10
imp 403 10
all 404
imp 405 10
imp 380 406
all 407
imp 408 10
imp 376 409
imp 410 10
imp 411 10
imp 195 412
imp 413 10
imp 414 10
all 415
imp 416 10
imp 417 10
all 418
imp 419 10
s 224
+ 421 2
= 422 200
imp 423 10
all 424
imp 425 10
+ 205 224
= 14 427
imp 428 10
all 429
imp 430 10
imp 431 10
imp 426 432
imp 433 10
* 5 241
s 435
= 32 436
imp 437 10
all 438
imp 439 10
v n19
* 2 436
+ 442 6
= 441 443
imp 444 10
all 445
imp 446 10
imp 447 10
imp 440 448
imp 449 10
= 2 104
= 6 104
imp 451 452
imp 451 10
v n24
* 0 6
+ 455 456
v n23
+ 458 14
* 0 2
+ 459 460
= 457 461
imp 462 10
all 463
imp 464 10
imp 465 10
all 466
imp 467 10
* 14 2
= 469 6
imp 470 10
all 471
imp 472 10
= 14 104
imp 473 474
imp 473 10
* 14 14
* 4 6
+ 477 478
* 4 2
+ 0 480
= 479 481
imp 482 10
all 483
imp 484 10
imp 485 10
all 486
imp 487 10
imp 488 10
all 489
imp 490 10
= 14 105
imp 491 492
imp 491 10
= 14 106
imp 494 495
imp 496 10
imp 493 497
imp 498 10
imp 476 499
imp 500 10
imp 475 501
imp 502 10
imp 503 10
imp 468 504
imp 505 10
imp 506 10
all 507
imp 508 10
imp 454 509
imp 510 10
imp 453 511
imp 512 10
imp 513 10
imp 450 514
imp 515 10
imp 516 10
all 517
imp 518 10
imp 519 270
imp 520 10
imp 521 10
imp 233 522
imp 523 10
imp 524 10
all 525
imp 526 10
imp 527 10
all 528
imp 529 10
imp 217 530
all 531
imp 532 10
imp 434 533
imp 534 10
imp 535 10
imp 195 536
imp 537 10
imp 538 10
all 539
imp 540 10
imp 541 10
all 542
imp 543 10
+ 5 2
= 545 300
imp 546 10
all 547
imp 548 10
+ 305 4
= 14 550
imp 551 10
all 552
imp 553 10
imp 554 10
imp 549 555
imp 556 10
* 5 130
s 558
= 32 559
imp 560 10
all 561
imp 562 10
* 2 559
+ 564 6
= 234 565
imp 566 10
all 567
imp 568 10
imp 569 10
imp 563 570
imp 571 10
imp 572 514
imp 573 10
imp 574 10
all 575
imp 576 10
imp 577 270
imp 578 10
imp 579 10
imp 233 580
imp 581 10
imp 582 10
all 583
imp 584 10
imp 585 10
all 586
imp 587 10
imp 317 588
all 589
imp 590 10
imp 557 591
imp 592 10
imp 593 10
imp 195 594
imp 595 10
imp 596 10
all 597
imp 598 10
imp 599 10
all 600
imp 601 10
= 3 363
imp 603 10
all 604
imp 605 10
+ 368 0
= 14 607
imp 608 10
all 609
imp 610 10
imp 611 10
imp 606 612
imp 613 10
* 5 87
s 615
= 32 616
imp 617 10
all 618
imp 619 10
* 2 616
+ 621 6
= 94 622
imp 623 10
all 624
imp 625 10
imp 626 10
imp 620 627
imp 628 10
imp 629 514
imp 630 10
imp 631 10
all 632
imp 633 10
imp 634 270
imp 635 10
imp 636 10
imp 233 637
imp 638 10
imp 639 10
all 640
imp 641 10
imp 642 10
all 643
imp 644 10
imp 380 645
all 646
imp 647 10
imp 614 648
imp 649 10
imp 650 10
imp 195 651
imp 652 10
imp 653 10
all 654
imp 655 10
imp 656 10
all 657
imp 658 10
= 2 251
imp 659 660
imp 602 661
imp 544 662
imp 420 663
imp 357 664
imp 295 665
imp 180 666
imp 155 667
imp 129 668
all 669
all 670
all 671
all 672
all 673
all 674
all 675
all 676
all 677
all 678
all 679
all 680
all 681
all 682
all 683
all 684
imp 685 10
imp 81 686
imp 687 10"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl) JacobiDenomLinked.paProof.2.2 Peanlib.QuadraticLinks.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.JacobiDenomLinks
#print axioms Peanlib.JacobiDenomLinks.fullTargetExact
#print axioms Peanlib.JacobiDenomLinks.fullDerivation
#print axioms Peanlib.JacobiDenomLinks.fullPA
#print axioms Peanlib.JacobiDenomLinks.exportedNegative
