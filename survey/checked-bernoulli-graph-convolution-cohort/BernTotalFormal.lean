import Replay
import BernTotalLinked
import BernTraceFormal
namespace Peanlib.BernTotalFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (BernTotalLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n10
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
= 13 5
imp 72 7
all 73
imp 74 7
* 12 0
s 76
= 33 77
imp 78 7
all 79
imp 80 7
* 2 77
+ 82 31
= 34 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
* 12 31
s 91
+ 92 2
s 12
* 94 0
s 95
= 93 96
imp 97 7
all 98
imp 99 7
* 2 96
+ 101 91
= 34 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
imp 90 109
imp 75 110
all 111
all 112
s 41
+ 114 2
v n8
s 116
s 117
* 118 31
s 119
= 115 120
imp 121 7
all 122
imp 123 7
* 2 120
+ 125 41
= 11 126
imp 127 7
all 128
imp 129 7
imp 130 7
imp 124 131
imp 132 7
imp 133 7
imp 113 134
imp 135 7
imp 136 7
imp 71 137
imp 138 7
imp 139 7
all 140
imp 141 7
imp 142 7
all 143
imp 144 7
+ 54 2
= 146 58
imp 147 7
all 148
imp 149 7
+ 63 52
= 11 151
imp 152 7
all 153
imp 154 7
imp 155 7
imp 150 156
imp 157 7
s 34
+ 159 2
* 117 31
s 161
= 160 162
imp 163 7
all 164
imp 165 7
* 2 162
+ 167 34
= 11 168
imp 169 7
all 170
imp 171 7
imp 172 7
imp 166 173
imp 174 7
v n9
= 33 176
imp 177 7
all 178
imp 179 7
= 13 36
imp 181 7
all 182
imp 183 7
+ 42 11
= 41 185
imp 186 7
all 187
imp 188 7
imp 189 7
imp 184 190
imp 191 7
v n16
* 114 193
s 194
= 13 195
imp 196 7
all 197
imp 198 7
v n17
* 2 195
+ 201 11
= 200 202
imp 203 7
all 204
imp 205 7
imp 206 7
imp 199 207
imp 208 7
v n21
= 13 210
imp 211 7
all 212
imp 213 7
imp 214 110
all 215
all 216
s 14
+ 218 2
v n19
s 220
* 221 31
s 222
= 219 223
imp 224 7
all 225
imp 226 7
* 2 223
+ 228 14
= 11 229
imp 230 7
all 231
imp 232 7
imp 233 7
imp 227 234
imp 235 7
imp 236 7
imp 217 237
imp 238 7
imp 239 7
imp 71 240
imp 241 7
imp 242 7
all 243
imp 244 7
imp 245 7
all 246
imp 247 7
v n13
s 249
= 13 250
imp 251 7
all 252
imp 253 7
imp 254 110
all 255
all 256
v n11
s 258
s 259
* 260 31
s 261
= 115 262
imp 263 7
all 264
imp 265 7
* 2 262
+ 267 41
= 11 268
imp 269 7
all 270
imp 271 7
imp 272 7
imp 266 273
imp 274 7
imp 275 7
imp 257 276
imp 277 7
imp 278 7
imp 71 279
imp 280 7
imp 281 7
all 282
imp 283 7
imp 284 7
all 285
imp 286 7
= 11 52
= 31 52
imp 288 289
= 146 0
imp 291 7
all 292
imp 293 7
= 33 34
imp 295 7
all 296
imp 297 7
* 0 11
+ 299 2
= 300 34
imp 301 7
imp 298 302
imp 303 7
imp 304 7
all 305
imp 306 7
imp 294 307
imp 308 7
imp 290 309
imp 310 7
s 200
s 312
+ 313 2
= 314 176
imp 315 7
all 316
imp 317 7
= 2 52
imp 318 319
+ 176 2
= 321 312
imp 322 7
all 323
imp 324 7
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 13 332
imp 333 7
all 334
imp 335 7
imp 336 110
all 337
all 338
v n23
s 340
s 341
* 342 31
s 343
= 115 344
imp 345 7
all 346
imp 347 7
* 2 344
+ 349 41
= 11 350
imp 351 7
all 352
imp 353 7
imp 354 7
imp 348 355
imp 356 7
imp 357 7
imp 339 358
imp 359 7
imp 360 7
imp 71 361
imp 362 7
imp 363 7
all 364
imp 365 7
imp 366 7
all 367
imp 368 7
= 13 200
imp 370 7
all 371
imp 372 7
imp 373 110
all 374
all 375
v n15
s 377
* 378 31
s 379
= 160 380
imp 381 7
all 382
imp 383 7
* 2 380
+ 385 34
= 11 386
imp 387 7
all 388
imp 389 7
imp 390 7
imp 384 391
imp 392 7
imp 393 7
imp 376 394
imp 395 7
imp 396 7
imp 71 397
imp 398 7
imp 399 7
all 400
imp 401 7
imp 402 7
all 403
imp 404 7
= 13 116
imp 406 7
all 407
imp 408 7
imp 409 110
all 410
all 411
* 218 31
s 413
= 3 414
imp 415 7
all 416
imp 417 7
* 2 414
+ 419 0
= 11 420
imp 421 7
all 422
imp 423 7
imp 424 7
imp 418 425
imp 426 7
imp 427 7
imp 412 428
imp 429 7
imp 430 7
imp 71 431
imp 432 7
imp 433 7
all 434
imp 435 7
imp 436 7
all 437
imp 438 7
* 51 34
= 440 11
imp 441 7
imp 439 442
imp 443 7
imp 444 7
imp 405 445
imp 446 7
imp 447 7
imp 369 448
imp 449 7
imp 450 7
imp 330 451
imp 452 7
imp 453 7
all 454
imp 455 7
imp 456 7
all 457
imp 458 7
imp 459 7
all 460
imp 461 7
imp 462 7
all 463
imp 464 7
imp 325 465
imp 466 7
imp 320 467
imp 468 7
= 34 51
imp 470 7
imp 469 471
imp 472 7
imp 473 7
imp 311 474
imp 475 7
imp 476 7
imp 287 477
imp 478 7
imp 479 7
imp 248 480
imp 481 7
imp 482 7
all 483
imp 484 7
imp 485 7
all 486
imp 487 7
imp 488 7
all 489
imp 490 7
imp 491 7
all 492
imp 493 7
* 2 31
= 11 495
imp 496 7
imp 494 497
imp 498 7
imp 499 7
imp 209 500
imp 501 7
imp 502 7
all 503
imp 504 7
imp 505 7
all 506
imp 507 7
+ 11 31
s 509
+ 510 2
s 1
* 512 34
s 513
= 511 514
imp 515 7
all 516
imp 517 7
* 2 514
+ 519 509
= 41 520
imp 521 7
all 522
imp 523 7
imp 524 7
imp 518 525
imp 526 7
imp 527 7
imp 508 528
imp 529 7
imp 530 7
imp 192 531
imp 532 7
imp 533 7
all 534
imp 535 7
imp 536 7
all 537
imp 538 7
imp 180 539
all 540
imp 541 7
imp 175 542
imp 543 7
imp 544 7
imp 158 545
imp 546 7
imp 547 7
all 548
imp 549 7
imp 550 7
all 551
imp 552 7
= 3 162
imp 554 7
all 555
imp 556 7
+ 167 0
= 11 558
imp 559 7
all 560
imp 561 7
imp 562 7
imp 557 563
imp 564 7
v n14
* 114 566
s 567
= 13 568
imp 569 7
all 570
imp 571 7
* 2 568
+ 573 11
= 377 574
imp 575 7
all 576
imp 577 7
imp 578 7
imp 572 579
imp 580 7
imp 581 500
imp 582 7
imp 583 7
all 584
imp 585 7
imp 586 7
all 587
imp 588 7
imp 589 528
imp 590 7
imp 591 7
imp 192 592
imp 593 7
imp 594 7
all 595
imp 596 7
imp 597 7
all 598
imp 599 7
imp 180 600
all 601
imp 602 7
imp 565 603
imp 604 7
imp 605 7
imp 158 606
imp 607 7
imp 608 7
all 609
imp 610 7
imp 611 7
all 612
imp 613 7
+ 34 31
+ 11 2
+ 0 616
= 615 617
imp 618 7
imp 614 619
imp 620 7
imp 621 7
imp 553 622
imp 623 7
imp 624 7
imp 145 625
imp 626 7
imp 627 7
all 628
imp 629 7
imp 630 7
all 631
imp 632 7
imp 633 7
all 634
imp 635 7
imp 636 7
imp 53 637
imp 638 7
imp 50 639
imp 30 640
imp 10 641
all 642
all 643
all 644
s 21
* 646 0
s 647
= 219 648
imp 649 7
all 650
imp 651 7
* 2 648
+ 653 14
= 34 654
imp 655 7
all 656
imp 657 7
imp 658 7
imp 652 659
imp 660 7
* 646 31
s 662
= 115 663
imp 664 7
all 665
imp 666 7
* 2 663
+ 668 41
= 11 669
imp 670 7
all 671
imp 672 7
imp 673 7
imp 667 674
imp 675 7
imp 676 7
imp 661 677
imp 678 7
imp 679 7
imp 645 680
imp 681 7
imp 682 7
all 683
imp 684 7
imp 685 7
all 686
imp 687 7
imp 688 7
all 689
imp 690 7
imp 691 7
all 692
imp 693 7
imp 694 7
all 695
imp 696 7
imp 697 7
all 698
imp 699 7
all 700"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernTotalLinked.target = (.imp Peanlib.BernTraceFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.BernTraceFormal.fullTarget fullTarget) := terminalExact ▸ BernTotalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.BernTraceFormal.fullTarget)
    Peanlib.BernTraceFormal.fullPA.2.1 h0 Peanlib.BernTraceFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernTotalFormal
#print axioms Peanlib.BernTotalFormal.fullTargetExact
#print axioms Peanlib.BernTotalFormal.fullDerivation
#print axioms Peanlib.BernTotalFormal.fullPA
#print axioms Peanlib.BernTotalFormal.exportedNegative
