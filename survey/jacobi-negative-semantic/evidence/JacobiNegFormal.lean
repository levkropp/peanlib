import Replay
import JacobiSuppFormal
import LegendreSignedFormal
import JacobiSignedFormal
import JacobiNegLinked
open Peanis
namespace Peanlib.JacobiNegLinks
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
def fullTarget : Form := discharge 3 JacobiNegLinked.target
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
z
s 82
s 83
+ 84 2
= 85 26
imp 86 10
all 87
imp 88 10
* 6 2
= 90 33
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 26
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
v n5
= 104 84
imp 105 10
= 104 82
= 14 82
imp 107 108
imp 107 10
* 40 6
+ 33 111
+ 26 14
* 40 2
+ 113 114
= 112 115
imp 116 10
all 117
imp 118 10
imp 119 10
all 120
imp 121 10
* 33 2
= 123 6
imp 124 10
all 125
imp 126 10
= 0 82
imp 127 128
imp 127 10
* 14 14
v n9
* 132 6
+ 131 133
* 132 2
+ 0 135
= 134 136
imp 137 10
all 138
imp 139 10
imp 140 10
all 141
imp 142 10
imp 143 10
all 144
imp 145 10
= 0 83
imp 146 147
imp 146 10
= 0 84
imp 149 150
imp 151 10
imp 148 152
imp 153 10
imp 130 154
imp 155 10
imp 129 156
imp 157 10
imp 158 10
imp 122 159
imp 160 10
imp 161 10
all 162
imp 163 10
imp 110 164
imp 165 10
imp 109 166
imp 167 10
= 6 82
imp 107 169
+ 26 111
+ 33 14
+ 172 114
= 171 173
imp 174 10
all 175
imp 176 10
imp 177 10
all 178
imp 179 10
imp 127 108
= 14 83
imp 146 182
= 14 84
imp 149 184
imp 185 10
imp 183 186
imp 187 10
imp 130 188
imp 189 10
imp 181 190
imp 191 10
imp 192 10
imp 180 193
imp 194 10
imp 195 10
all 196
imp 197 10
imp 110 198
imp 199 10
imp 170 200
imp 201 10
s 84
s 203
s 204
s 205
s 206
s 207
= 208 82
= 83 104
imp 209 210
+ 83 2
= 212 208
imp 213 10
all 214
imp 215 10
= 85 208
imp 217 10
all 218
imp 219 10
* 208 2
+ 221 83
= 222 26
imp 223 10
all 224
imp 225 10
imp 226 10
imp 220 227
imp 228 10
imp 216 229
imp 230 10
imp 211 231
imp 232 10
imp 233 10
= 205 104
imp 209 235
+ 206 2
= 237 208
imp 238 10
all 239
imp 240 10
+ 221 205
= 242 26
imp 243 10
all 244
imp 245 10
imp 246 10
imp 241 247
imp 248 10
imp 216 249
imp 250 10
imp 236 251
imp 252 10
imp 234 253
imp 254 95
imp 254 10
= 2 84
imp 256 257
imp 258 10
imp 255 259
imp 260 10
* 203 6
+ 0 262
* 14 4
* 203 2
+ 264 265
= 263 266
imp 267 10
all 268
imp 269 10
imp 270 10
all 271
imp 272 10
imp 261 273
imp 202 274
imp 168 275
imp 106 276
imp 103 277
all 278
all 279
all 280
all 281
all 282
all 283
= 25 33
imp 285 10
all 286
imp 287 10
* 24 40
s 289
= 32 290
imp 291 10
all 292
imp 293 10
* 2 290
+ 295 6
= 132 296
imp 297 10
all 298
imp 299 10
imp 300 10
imp 294 301
imp 302 10
= 85 6
imp 304 10
all 305
imp 306 10
= 90 14
imp 308 10
all 309
imp 310 10
= 2 6
imp 96 312
imp 311 313
all 314
imp 315 10
imp 307 316
imp 317 10
imp 257 10
imp 319 10
imp 318 320
imp 321 10
imp 303 322
imp 288 323
all 324
all 325
* 83 6
s 327
= 85 328
imp 329 10
all 330
imp 331 10
* 2 328
+ 333 83
= 14 334
imp 335 10
all 336
imp 337 10
imp 338 10
imp 332 339
imp 340 10
s 26
+ 342 2
s 33
* 344 6
s 345
= 343 346
imp 347 10
all 348
imp 349 10
* 2 346
+ 351 26
= 14 352
imp 353 10
all 354
imp 355 10
imp 356 10
imp 350 357
imp 358 10
= 32 40
imp 360 10
all 361
imp 362 10
* 1 4
s 364
= 25 365
imp 366 10
all 367
imp 368 10
* 2 365
+ 370 14
= 104 371
imp 372 10
all 373
imp 374 10
imp 375 10
imp 369 376
imp 377 10
v n11
* 1 379
s 380
= 32 381
imp 382 10
all 383
imp 384 10
v n12
* 2 381
+ 387 6
= 386 388
imp 389 10
all 390
imp 391 10
imp 392 10
imp 385 393
imp 394 10
* 14 6
s 396
+ 397 2
s 1
* 399 4
s 400
= 398 401
imp 402 10
all 403
imp 404 10
* 2 401
+ 406 396
= 104 407
imp 408 10
all 409
imp 410 10
imp 411 10
imp 405 412
imp 413 10
imp 414 10
imp 395 415
imp 416 10
imp 417 10
imp 378 418
imp 419 10
imp 420 10
all 421
imp 422 10
imp 423 10
all 424
imp 425 10
imp 363 426
all 427
imp 428 10
imp 359 429
imp 430 10
imp 431 10
imp 341 432
imp 433 10
imp 434 10
all 435
imp 436 10
imp 437 10
all 438
imp 439 10
s 104
+ 441 2
= 442 346
imp 443 10
all 444
imp 445 10
+ 351 104
= 14 447
imp 448 10
all 449
imp 450 10
imp 451 10
imp 446 452
imp 453 10
* 5 386
s 455
= 32 456
imp 457 10
all 458
imp 459 10
v n13
* 2 456
+ 462 6
= 461 463
imp 464 10
all 465
imp 466 10
imp 467 10
imp 460 468
imp 469 10
= 2 82
imp 471 169
imp 471 10
v n17
* 0 6
+ 474 475
v n16
+ 477 14
* 0 2
+ 478 479
= 476 480
imp 481 10
all 482
imp 483 10
imp 484 10
all 485
imp 486 10
* 14 2
= 488 6
imp 489 10
all 490
imp 491 10
imp 492 108
imp 492 10
* 4 6
+ 131 495
* 4 2
+ 0 497
= 496 498
imp 499 10
all 500
imp 501 10
imp 502 10
all 503
imp 504 10
imp 505 10
all 506
imp 507 10
imp 508 182
imp 508 10
imp 510 184
imp 511 10
imp 509 512
imp 513 10
imp 494 514
imp 515 10
imp 493 516
imp 517 10
imp 518 10
imp 487 519
imp 520 10
imp 521 10
all 522
imp 523 10
imp 473 524
imp 525 10
imp 472 526
imp 527 10
imp 528 10
imp 470 529
imp 530 10
imp 531 10
all 532
imp 533 10
imp 534 415
imp 535 10
imp 536 10
imp 378 537
imp 538 10
imp 539 10
all 540
imp 541 10
imp 542 10
all 543
imp 544 10
imp 363 545
all 546
imp 547 10
imp 454 548
imp 549 10
imp 550 10
imp 341 551
imp 552 10
imp 553 10
all 554
imp 555 10
imp 556 10
all 557
imp 558 10
+ 5 2
= 560 346
imp 561 10
all 562
imp 563 10
+ 351 4
= 14 565
imp 566 10
all 567
imp 568 10
imp 569 10
imp 564 570
imp 571 10
+ 477 475
+ 474 14
+ 574 479
= 573 575
imp 576 10
all 577
imp 578 10
imp 579 10
all 580
imp 581 10
imp 582 519
imp 583 10
imp 584 10
all 585
imp 586 10
imp 473 587
imp 588 10
imp 472 589
imp 590 10
imp 591 10
imp 470 592
imp 593 10
imp 594 10
all 595
imp 596 10
imp 597 415
imp 598 10
imp 599 10
imp 378 600
imp 601 10
imp 602 10
all 603
imp 604 10
imp 605 10
all 606
imp 607 10
imp 363 608
all 609
imp 610 10
imp 572 611
imp 612 10
imp 613 10
imp 341 614
imp 615 10
imp 616 10
all 617
imp 618 10
imp 619 10
all 620
imp 621 10
= 83 0
imp 209 623
= 222 4
imp 625 10
all 626
imp 627 10
imp 628 10
imp 220 629
imp 630 10
imp 216 631
imp 632 10
imp 624 633
imp 634 10
imp 635 10
= 205 0
imp 209 637
= 242 4
imp 639 10
all 640
imp 641 10
imp 642 10
imp 241 643
imp 644 10
imp 216 645
imp 646 10
imp 638 647
imp 648 10
imp 636 649
imp 650 95
imp 650 10
imp 652 257
imp 653 10
imp 651 654
imp 655 10
imp 656 273
imp 622 657
imp 559 658
imp 440 659
imp 326 660
all 661
all 662
all 663
all 664
all 665
all 666
all 667
all 668
all 669
imp 670 10
imp 284 671
imp 672 10
imp 673 10
imp 81 674
imp 675 10"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl)
    (Derives.app (by rfl) (Derives.app (by rfl) JacobiNegLinked.paProof.2.2 Peanlib.JacobiSuppLinks.fullDerivation) Peanlib.LegendreSignedLinks.fullDerivation)
    Peanlib.JacobiSignedLinks.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.JacobiNegLinks
#print axioms Peanlib.JacobiNegLinks.fullTargetExact
#print axioms Peanlib.JacobiNegLinks.fullDerivation
#print axioms Peanlib.JacobiNegLinks.fullPA
#print axioms Peanlib.JacobiNegLinks.exportedNegative
