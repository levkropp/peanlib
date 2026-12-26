import Replay
import EisensteinDomainLinked
import EisensteinCoprimeLinked
import EisensteinCubeAlgebraLinked

namespace Peanlib.EisensteinCubeAlgebraFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail EisensteinCubeAlgebraLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n11
v n3
* 0 1
v n10
v n2
* 3 4
+ 2 5
v n8
v n1
* 7 8
v n9
v n0
* 10 11
+ 9 12
+ 6 13
v n6
+ 14 15
* 3 1
* 0 4
+ 17 18
* 10 8
* 7 11
+ 20 21
+ 19 22
v n7
+ 23 24
= 16 25
* 0 8
* 3 11
+ 27 28
* 10 1
* 7 4
+ 30 31
+ 29 32
+ 33 13
v n4
+ 34 35
* 3 8
* 0 11
+ 37 38
* 7 1
* 10 4
+ 40 41
+ 39 42
+ 43 22
v n5
+ 44 45
= 36 46
bot
imp 47 48
imp 26 49
imp 50 48
imp 51 48
all 52
imp 53 48
imp 54 48
all 55
imp 56 48
imp 57 48
all 58
imp 59 48
imp 60 48
all 61
imp 62 48
z
+ 1 64
+ 4 64
= 65 66
+ 8 64
+ 11 64
= 68 69
imp 70 48
imp 67 71
imp 72 48
imp 73 48
+ 24 64
+ 15 64
= 75 76
+ 45 64
+ 35 64
= 78 79
imp 80 48
imp 77 81
imp 82 48
imp 83 48
imp 74 84
imp 63 85
all 86
all 87
all 88
all 89
all 90
all 91
all 92
all 93
+ 0 64
+ 3 64
= 95 96
+ 10 64
+ 7 64
= 98 99
imp 100 48
imp 97 101
imp 102 48
imp 103 48
* 0 24
* 3 15
+ 105 106
* 7 45
* 10 35
+ 108 109
+ 107 110
v n18
+ 111 112
* 3 24
* 0 15
+ 114 115
* 10 45
* 7 35
+ 117 118
+ 116 119
v n19
+ 120 121
= 113 122
* 0 45
* 3 35
+ 124 125
* 10 24
* 7 15
+ 127 128
+ 126 129
+ 130 110
v n16
+ 131 132
* 3 45
* 0 35
+ 134 135
* 7 24
* 10 15
+ 137 138
+ 136 139
+ 140 119
v n17
+ 141 142
= 133 143
imp 144 48
imp 123 145
imp 146 48
v n14
+ 14 148
v n15
+ 23 150
= 149 151
v n12
+ 34 153
v n13
+ 44 155
= 154 156
imp 157 48
imp 152 158
imp 159 48
v n27
* 24 161
v n26
* 15 163
+ 162 164
v n25
* 35 166
v n24
* 45 168
+ 167 169
+ 165 170
v n23
* 1 172
v n22
* 4 174
+ 173 175
v n21
* 11 177
v n20
* 8 179
+ 178 180
+ 176 181
+ 171 182
+ 183 112
* 15 161
* 24 163
+ 185 186
* 45 166
* 35 168
+ 188 189
+ 187 190
* 4 172
* 1 174
+ 192 193
* 8 177
* 11 179
+ 195 196
+ 194 197
+ 191 198
+ 199 121
= 184 200
* 24 166
* 15 168
+ 202 203
* 45 161
* 35 163
+ 205 206
+ 204 207
+ 208 170
* 1 177
* 4 179
+ 210 211
* 8 172
* 11 174
+ 213 214
+ 212 215
+ 216 181
+ 209 217
+ 218 132
* 15 166
* 24 168
+ 220 221
* 35 161
* 45 163
+ 223 224
+ 222 225
+ 226 190
* 4 177
* 1 179
+ 228 229
* 11 172
* 8 174
+ 231 232
+ 230 233
+ 234 197
+ 227 235
+ 236 142
= 219 237
imp 238 48
imp 201 239
imp 240 48
imp 241 48
all 242
imp 243 48
imp 244 48
all 245
imp 246 48
imp 247 48
all 248
imp 249 48
imp 250 48
all 251
imp 252 48
imp 253 48
all 254
imp 255 48
imp 256 48
all 257
imp 258 48
imp 259 48
all 260
imp 261 48
imp 262 48
all 263
imp 264 48
* 24 150
* 15 148
+ 266 267
* 35 155
* 45 153
+ 269 270
+ 268 271
* 1 0
* 4 3
+ 273 274
* 11 10
* 8 7
+ 276 277
+ 275 278
+ 272 279
+ 280 64
* 15 150
* 24 148
+ 282 283
* 45 155
* 35 153
+ 285 286
+ 284 287
* 4 0
* 1 3
+ 289 290
* 8 10
* 11 7
+ 292 293
+ 291 294
+ 288 295
s 64
+ 296 297
= 281 298
* 24 155
* 15 153
+ 300 301
* 45 150
* 35 148
+ 303 304
+ 302 305
+ 306 271
* 1 10
* 4 7
+ 308 309
* 8 0
* 11 3
+ 311 312
+ 310 313
+ 314 278
+ 307 315
+ 316 64
* 15 155
* 24 153
+ 318 319
* 35 150
* 45 148
+ 321 322
+ 320 323
+ 324 287
* 4 10
* 1 7
+ 326 327
* 11 0
* 8 3
+ 329 330
+ 328 331
+ 332 294
+ 325 333
+ 334 64
= 317 335
imp 336 48
imp 299 337
imp 338 48
imp 339 48
all 340
imp 341 48
imp 342 48
all 343
imp 344 48
imp 345 48
all 346
imp 347 48
imp 348 48
all 349
imp 350 48
imp 351 48
all 352
imp 353 48
imp 354 48
all 355
imp 356 48
imp 357 48
all 358
imp 359 48
imp 360 48
all 361
imp 362 48
imp 265 363
imp 160 364
imp 147 365
imp 104 366
all 367
all 368
all 369
all 370
all 371
all 372
all 373
all 374
all 375
all 376
all 377
all 378
all 379
all 380
all 381
all 382
all 383
all 384
all 385
all 386
* 24 1
* 15 4
+ 388 389
* 35 8
* 45 11
+ 391 392
+ 390 393
+ 394 3
* 15 1
* 24 4
+ 396 397
* 45 8
* 35 11
+ 399 400
+ 398 401
+ 402 0
= 395 403
* 24 8
* 15 11
+ 405 406
* 45 1
* 35 4
+ 408 409
+ 407 410
+ 411 393
+ 412 7
* 15 8
* 24 11
+ 414 415
* 35 1
* 45 4
+ 417 418
+ 416 419
+ 420 401
+ 421 10
= 413 422
imp 423 48
imp 404 424
imp 425 48
imp 426 48
all 427
imp 428 48
imp 429 48
all 430
imp 431 48
imp 432 48
all 433
imp 434 48
imp 435 48
all 436
imp 437 48
+ 394 64
+ 402 297
= 439 440
+ 412 64
+ 421 64
= 442 443
imp 444 48
imp 441 445
imp 446 48
imp 447 48
all 448
imp 449 48
imp 450 48
all 451
imp 452 48
imp 453 48
all 454
imp 455 48
imp 456 48
all 457
imp 458 48
imp 459 52
imp 460 48
imp 461 48
all 462
imp 463 48
imp 464 48
all 465
imp 466 48
imp 467 48
all 468
imp 469 48
imp 470 48
all 471
imp 472 48
imp 438 473
imp 63 474
imp 84 475
all 476
all 477
all 478
all 479
all 480
all 481
all 482
all 483
* 24 172
* 15 174
+ 485 486
* 35 177
* 45 179
+ 488 489
+ 487 490
+ 491 279
+ 492 64
* 15 172
* 24 174
+ 494 495
* 45 177
* 35 179
+ 497 498
+ 496 499
+ 500 295
+ 501 297
= 493 502
* 24 177
* 15 179
+ 504 505
* 45 172
* 35 174
+ 507 508
+ 506 509
+ 510 490
+ 511 315
+ 512 64
* 15 177
* 24 179
+ 514 515
* 35 172
* 45 174
+ 517 518
+ 516 519
+ 520 499
+ 521 333
+ 522 64
= 513 523
imp 524 48
imp 503 525
imp 526 48
imp 527 48
all 528
imp 529 48
imp 530 48
all 531
imp 532 48
imp 533 48
all 534
imp 535 48
imp 536 48
all 537
imp 538 48
imp 539 48
all 540
imp 541 48
imp 542 48
all 543
imp 544 48
imp 545 48
all 546
imp 547 48
imp 548 48
all 549
imp 550 48
* 1 121
* 4 112
+ 552 553
* 11 142
* 8 132
+ 555 556
+ 554 557
+ 272 558
+ 559 64
* 4 121
* 1 112
+ 561 562
* 8 142
* 11 132
+ 564 565
+ 563 566
+ 288 567
+ 568 297
= 560 569
* 1 142
* 4 132
+ 571 572
* 8 121
* 11 112
+ 574 575
+ 573 576
+ 577 557
+ 307 578
+ 579 64
* 4 142
* 1 132
+ 581 582
* 11 121
* 8 112
+ 584 585
+ 583 586
+ 587 566
+ 325 588
+ 589 64
= 580 590
imp 591 48
imp 570 592
imp 593 48
imp 594 48
all 595
imp 596 48
imp 597 48
all 598
imp 599 48
imp 600 48
all 601
imp 602 48
imp 603 48
all 604
imp 605 48
imp 606 48
all 607
imp 608 48
imp 609 48
all 610
imp 611 48
imp 612 48
all 613
imp 614 48
imp 615 48
all 616
imp 617 48
* 150 0
* 148 3
+ 619 620
* 153 10
* 155 7
+ 622 623
+ 621 624
+ 625 402
* 148 0
* 150 3
+ 627 628
* 155 10
* 153 7
+ 630 631
+ 629 632
+ 633 394
= 626 634
* 150 10
* 148 7
+ 636 637
* 155 0
* 153 3
+ 639 640
+ 638 641
+ 642 624
+ 643 421
* 148 10
* 150 7
+ 645 646
* 153 0
* 155 3
+ 648 649
+ 647 650
+ 651 632
+ 652 412
= 644 653
imp 654 48
imp 635 655
imp 656 48
+ 14 112
+ 23 121
= 658 659
+ 34 132
+ 44 142
= 661 662
imp 663 48
imp 660 664
imp 665 48
imp 666 48
imp 459 667
imp 668 48
imp 669 48
all 670
imp 671 48
imp 672 48
all 673
imp 674 48
imp 675 48
all 676
imp 677 48
imp 678 48
all 679
imp 680 48
imp 657 681
imp 618 682
imp 551 683
imp 84 684
all 685
all 686
all 687
all 688
all 689
all 690
all 691
all 692
all 693
all 694
all 695
all 696
all 697
all 698
all 699
all 700
imp 701 48
imp 484 702
imp 703 48
imp 704 48
imp 387 705
imp 706 48
imp 707 48
imp 94 708
imp 709 48"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinCubeAlgebraLinked.target =
    .imp EisensteinDomainLinked.target (.imp EisensteinCoprimeLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h : Derives .pa [] (.imp EisensteinDomainLinked.target (.imp EisensteinCoprimeLinked.target fullTarget)) :=
    terminalExact ▸ EisensteinCubeAlgebraLinked.paProof.2.2
  have first : Derives .pa [] (.imp EisensteinCoprimeLinked.target fullTarget) :=
    Derives.app (a := EisensteinDomainLinked.target) EisensteinDomainLinked.paProof.2.1 h EisensteinDomainLinked.paProof.2.2
  exact Derives.app (a := EisensteinCoprimeLinked.target) EisensteinCoprimeLinked.paProof.2.1 first EisensteinCoprimeLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinCubeAlgebraFormal

#print axioms Peanlib.EisensteinCubeAlgebraFormal.fullTargetExact
#print axioms Peanlib.EisensteinCubeAlgebraFormal.fullDerivation
#print axioms Peanlib.EisensteinCubeAlgebraFormal.fullPA
#print axioms Peanlib.EisensteinCubeAlgebraFormal.exportedNegative
