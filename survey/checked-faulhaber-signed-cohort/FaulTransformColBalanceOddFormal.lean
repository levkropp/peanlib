import Replay
import FaulTransformColBalanceOddLinked
import FaulKernelEvenTotalLinked
import FaulKernelOddTotalLinked
import FaulTransformEvenColValueLinked
import FaulKernelTruncatedOddFormal
import FaulTransformOddColValueLinked
namespace Peanlib.FaulTransformColBalanceOddFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulTransformColBalanceOddLinked.target)))))
def expectedFullTarget : Form :=
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 2 2
= 4 10
imp 11 6
all 12
imp 13 6
imp 14 6
z
s 16
+ 17 2
v n1
* 17 19
s 20
= 18 21
imp 22 6
all 23
imp 24 6
v n2
* 2 21
+ 27 16
= 26 28
imp 29 6
all 30
imp 31 6
imp 32 6
imp 25 33
imp 34 6
s 4
+ 36 2
v n7
s 38
* 39 19
s 40
= 37 41
imp 42 6
all 43
imp 44 6
* 2 41
+ 46 4
= 26 47
imp 48 6
all 49
imp 50 6
imp 51 6
imp 45 52
imp 53 6
s 19
+ 55 2
v n8
= 56 57
imp 58 6
all 59
imp 60 6
s 26
+ 62 2
v n3
s 64
* 65 0
s 66
= 63 67
imp 68 6
all 69
imp 70 6
* 2 67
+ 72 26
= 4 73
imp 74 6
all 75
imp 76 6
imp 77 6
imp 71 78
imp 79 6
v n15
s 81
+ 82 2
= 83 57
imp 84 6
all 85
imp 86 6
= 2 16
imp 87 88
+ 57 2
= 90 81
imp 91 6
all 92
imp 93 6
v n11
+ 95 64
v n18
= 96 97
s 17
+ 99 2
= 100 21
imp 101 6
all 102
imp 103 6
+ 27 17
= 26 105
imp 106 6
all 107
imp 108 6
imp 109 6
imp 104 110
imp 111 6
v n23
= 63 113
imp 114 6
all 115
imp 116 6
* 62 64
s 118
= 56 119
imp 120 6
all 121
imp 122 6
* 2 119
+ 124 19
= 0 125
imp 126 6
all 127
imp 128 6
imp 129 6
imp 123 130
imp 131 6
* 62 19
s 133
+ 134 2
s 62
* 136 64
s 137
= 135 138
imp 139 6
all 140
imp 141 6
* 2 138
+ 143 133
= 0 144
imp 145 6
all 146
imp 147 6
imp 148 6
imp 142 149
imp 150 6
imp 132 151
imp 117 152
all 153
all 154
v n21
s 156
* 157 19
s 158
= 37 159
imp 160 6
all 161
imp 162 6
* 2 159
+ 164 4
= 26 165
imp 166 6
all 167
imp 168 6
imp 169 6
imp 163 170
imp 171 6
imp 172 6
imp 155 173
imp 174 6
imp 175 6
imp 112 176
imp 177 6
imp 178 6
all 179
imp 180 6
imp 181 6
all 182
imp 183 6
v n16
= 63 185
imp 186 6
all 187
imp 188 6
imp 189 152
all 190
all 191
v n14
s 193
* 194 19
s 195
= 3 196
imp 197 6
all 198
imp 199 6
* 2 196
+ 201 0
= 26 202
imp 203 6
all 204
imp 205 6
imp 206 6
imp 200 207
imp 208 6
imp 209 6
imp 192 210
imp 211 6
imp 212 6
imp 112 213
imp 214 6
imp 215 6
all 216
imp 217 6
imp 218 6
all 219
imp 220 6
= 63 57
imp 222 6
all 223
imp 224 6
imp 225 152
all 226
all 227
+ 65 2
v n6
s 230
* 231 19
s 232
= 229 233
imp 234 6
all 235
imp 236 6
* 2 233
+ 238 64
= 26 239
imp 240 6
all 241
imp 242 6
imp 243 6
imp 237 244
imp 245 6
imp 246 6
imp 228 247
imp 248 6
imp 249 6
imp 112 250
imp 251 6
imp 252 6
all 253
imp 254 6
imp 255 6
all 256
imp 257 6
* 19 2
* 259 0
= 260 26
imp 261 6
imp 258 262
imp 263 6
imp 264 6
imp 221 265
imp 266 6
imp 267 6
imp 184 268
imp 269 6
imp 270 6
imp 98 271
imp 272 6
imp 273 6
all 274
imp 275 6
imp 276 6
all 277
imp 278 6
imp 279 6
all 280
imp 281 6
imp 282 6
all 283
imp 284 6
imp 94 285
imp 286 6
imp 89 287
imp 288 6
= 57 10
imp 290 6
all 291
imp 292 6
= 26 2
imp 293 294
imp 293 6
= 26 16
imp 296 297
imp 298 6
imp 295 299
imp 300 6
imp 301 6
imp 289 302
imp 303 6
imp 304 6
all 305
imp 306 6
+ 39 2
v n13
= 308 309
imp 310 6
all 311
imp 312 6
imp 313 88
+ 309 2
= 315 38
imp 316 6
all 317
imp 318 6
+ 185 64
v n10
= 320 321
= 63 81
imp 323 6
all 324
imp 325 6
imp 326 152
all 327
all 328
s 309
* 330 19
s 331
= 37 332
imp 333 6
all 334
imp 335 6
* 2 332
+ 337 4
= 26 338
imp 339 6
all 340
imp 341 6
imp 342 6
imp 336 343
imp 344 6
imp 345 6
imp 329 346
imp 347 6
imp 348 6
imp 112 349
imp 350 6
imp 351 6
all 352
imp 353 6
imp 354 6
all 355
imp 356 6
= 63 156
imp 358 6
all 359
imp 360 6
imp 361 152
all 362
all 363
v n19
s 365
* 366 19
s 367
= 3 368
imp 369 6
all 370
imp 371 6
* 2 368
+ 373 0
= 26 374
imp 375 6
all 376
imp 377 6
imp 378 6
imp 372 379
imp 380 6
imp 381 6
imp 364 382
imp 383 6
imp 384 6
imp 112 385
imp 386 6
imp 387 6
all 388
imp 389 6
imp 390 6
all 391
imp 392 6
imp 393 265
imp 394 6
imp 395 6
imp 357 396
imp 397 6
imp 398 6
imp 322 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
imp 319 413
imp 414 6
imp 314 415
imp 416 6
= 64 259
imp 418 6
imp 417 419
imp 420 6
imp 421 6
imp 307 422
imp 423 6
imp 424 6
all 425
imp 426 6
imp 427 6
all 428
imp 429 6
s 95
* 431 309
s 432
= 56 433
imp 434 6
all 435
imp 436 6
* 2 433
+ 438 19
= 193 439
imp 440 6
all 441
imp 442 6
imp 443 6
imp 437 444
imp 445 6
= 26 259
imp 447 6
imp 446 448
imp 449 6
imp 450 6
imp 430 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
+ 26 19
s 460
+ 461 2
s 65
* 463 0
s 464
= 462 465
imp 466 6
all 467
imp 468 6
* 2 465
+ 470 460
= 4 471
imp 472 6
all 473
imp 474 6
imp 475 6
imp 469 476
imp 477 6
imp 478 6
imp 459 479
imp 480 6
imp 481 6
imp 80 482
imp 483 6
imp 484 6
all 485
imp 486 6
imp 487 6
all 488
imp 489 6
imp 61 490
all 491
imp 492 6
imp 54 493
imp 494 6
imp 495 6
imp 35 496
imp 497 6
imp 498 6
all 499
imp 500 6
imp 501 6
all 502
imp 503 6
= 3 41
imp 505 6
all 506
imp 507 6
+ 46 0
= 26 509
imp 510 6
all 511
imp 512 6
imp 513 6
imp 508 514
imp 515 6
imp 296 294
imp 293 297
imp 518 6
imp 517 519
imp 520 6
imp 521 6
imp 289 522
imp 523 6
imp 524 6
all 525
imp 526 6
imp 527 422
imp 528 6
imp 529 6
all 530
imp 531 6
imp 532 6
all 533
imp 534 6
imp 535 451
imp 536 6
imp 537 6
all 538
imp 539 6
imp 540 6
all 541
imp 542 6
imp 543 479
imp 544 6
imp 545 6
imp 80 546
imp 547 6
imp 548 6
all 549
imp 550 6
imp 551 6
all 552
imp 553 6
imp 61 554
all 555
imp 556 6
imp 516 557
imp 558 6
imp 559 6
imp 35 560
imp 561 6
imp 562 6
all 563
imp 564 6
imp 565 6
all 566
imp 567 6
* 231 57
s 569
= 63 570
imp 571 6
all 572
imp 573 6
v n9
* 2 570
+ 576 26
= 575 577
imp 578 6
all 579
imp 580 6
imp 581 6
imp 574 582
imp 583 6
= 308 230
imp 585 6
all 586
imp 587 6
imp 588 88
+ 230 2
= 590 38
imp 591 6
all 592
imp 593 6
+ 575 64
= 595 321
= 63 193
imp 597 6
all 598
imp 599 6
imp 600 152
all 601
all 602
v n12
s 604
* 605 19
s 606
= 3 607
imp 608 6
all 609
imp 610 6
* 2 607
+ 612 0
= 26 613
imp 614 6
all 615
imp 616 6
imp 617 6
imp 611 618
imp 619 6
imp 620 6
imp 603 621
imp 622 6
imp 623 6
imp 112 624
imp 625 6
imp 626 6
all 627
imp 628 6
imp 629 6
all 630
imp 631 6
imp 632 265
imp 633 6
imp 634 6
imp 357 635
imp 636 6
imp 637 6
imp 596 638
imp 639 6
imp 640 6
all 641
imp 642 6
imp 643 6
all 644
imp 645 6
imp 646 6
all 647
imp 648 6
imp 649 6
all 650
imp 651 6
imp 594 652
imp 653 6
imp 589 654
imp 655 6
imp 656 448
imp 657 6
imp 658 6
imp 584 659
imp 660 6
imp 661 6
all 662
imp 663 6
imp 664 6
all 665
imp 666 6
+ 19 2
= 26 668
imp 667 669
imp 568 670
imp 504 671
imp 15 672
imp 9 673
all 674
all 675
all 676
all 677
all 678
all 679
all 680"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulTransformColBalanceOddLinked.target = (.imp FaulKernelEvenTotalLinked.target (.imp FaulKernelOddTotalLinked.target (.imp FaulTransformEvenColValueLinked.target (.imp Peanlib.FaulKernelTruncatedOddFormal.fullTarget (.imp FaulTransformOddColValueLinked.target fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulKernelEvenTotalLinked.target (.imp FaulKernelOddTotalLinked.target (.imp FaulTransformEvenColValueLinked.target (.imp Peanlib.FaulKernelTruncatedOddFormal.fullTarget (.imp FaulTransformOddColValueLinked.target fullTarget))))) := terminalExact ▸ FaulTransformColBalanceOddLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulKernelEvenTotalLinked.target)
    FaulKernelEvenTotalLinked.paProof.2.1 h0 FaulKernelEvenTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulKernelOddTotalLinked.target)
    FaulKernelOddTotalLinked.paProof.2.1 h1 FaulKernelOddTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulTransformEvenColValueLinked.target)
    FaulTransformEvenColValueLinked.paProof.2.1 h2 FaulTransformEvenColValueLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulKernelTruncatedOddFormal.fullTarget)
    Peanlib.FaulKernelTruncatedOddFormal.fullPA.2.1 h3 Peanlib.FaulKernelTruncatedOddFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := FaulTransformOddColValueLinked.target)
    FaulTransformOddColValueLinked.paProof.2.1 h4 FaulTransformOddColValueLinked.paProof.2.2
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulTransformColBalanceOddFormal
#print axioms Peanlib.FaulTransformColBalanceOddFormal.fullTargetExact
#print axioms Peanlib.FaulTransformColBalanceOddFormal.fullDerivation
#print axioms Peanlib.FaulTransformColBalanceOddFormal.fullPA
#print axioms Peanlib.FaulTransformColBalanceOddFormal.exportedNegative
