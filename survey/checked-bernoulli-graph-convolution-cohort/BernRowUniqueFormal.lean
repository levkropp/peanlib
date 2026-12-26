import Replay
import BernRowUniqueLinked
import BernFoldUniqueFormal
namespace Peanlib.BernRowUniqueFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (BernRowUniqueLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n2
* 0 1
z
= 2 3
s 3
s 5
v n0
+ 6 7
v n1
* 5 9
s 10
= 8 11
bot
imp 12 13
all 14
imp 15 13
* 7 11
+ 17 5
= 1 18
imp 19 13
all 20
imp 21 13
imp 22 13
imp 16 23
imp 24 13
s 1
+ 26 7
v n12
s 28
= 27 29
imp 30 13
all 31
imp 32 13
s 9
+ 34 7
* 26 0
s 36
= 35 37
imp 38 13
all 39
imp 40 13
v n4
* 7 37
+ 43 9
= 42 44
imp 45 13
all 46
imp 47 13
imp 48 13
imp 41 49
imp 50 13
* 26 9
s 52
+ 53 7
s 26
* 55 0
s 56
= 54 57
imp 58 13
all 59
imp 60 13
* 7 57
+ 62 52
= 42 63
imp 64 13
all 65
imp 66 13
imp 67 13
imp 61 68
imp 69 13
imp 51 70
imp 33 71
all 72
all 73
v n5
s 75
+ 76 7
v n10
s 78
s 79
* 80 9
s 81
= 77 82
imp 83 13
all 84
imp 85 13
* 7 82
+ 87 75
= 1 88
imp 89 13
all 90
imp 91 13
imp 92 13
imp 86 93
imp 94 13
imp 95 13
imp 74 96
imp 97 13
imp 98 13
imp 25 99
imp 100 13
imp 101 13
all 102
imp 103 13
imp 104 13
all 105
imp 106 13
+ 5 7
= 108 11
imp 109 13
all 110
imp 111 13
+ 17 3
= 1 113
imp 114 13
all 115
imp 116 13
imp 117 13
imp 112 118
imp 119 13
s 42
+ 121 7
* 79 9
s 123
= 122 124
imp 125 13
all 126
imp 127 13
* 7 124
+ 129 42
= 1 130
imp 131 13
all 132
imp 133 13
imp 134 13
imp 128 135
imp 136 13
v n11
= 35 138
imp 139 13
all 140
imp 141 13
s 0
* 143 42
s 144
= 27 145
imp 146 13
all 147
imp 148 13
* 7 145
+ 150 1
= 75 151
imp 152 13
all 153
imp 154 13
imp 155 13
imp 149 156
imp 157 13
v n18
* 76 159
s 160
= 27 161
imp 162 13
all 163
imp 164 13
v n19
* 7 161
+ 167 1
= 166 168
imp 169 13
all 170
imp 171 13
imp 172 13
imp 165 173
imp 174 13
v n23
= 27 176
imp 177 13
all 178
imp 179 13
imp 180 71
all 181
all 182
v n6
s 184
+ 185 7
v n21
s 187
* 188 9
s 189
= 186 190
imp 191 13
all 192
imp 193 13
* 7 190
+ 195 184
= 1 196
imp 197 13
all 198
imp 199 13
imp 200 13
imp 194 201
imp 202 13
imp 203 13
imp 183 204
imp 205 13
imp 206 13
imp 25 207
imp 208 13
imp 209 13
all 210
imp 211 13
imp 212 13
all 213
imp 214 13
v n13
s 216
= 27 217
imp 218 13
all 219
imp 220 13
imp 221 71
all 222
all 223
s 138
s 225
* 226 9
s 227
= 77 228
imp 229 13
all 230
imp 231 13
* 7 228
+ 233 75
= 1 234
imp 235 13
all 236
imp 237 13
imp 238 13
imp 232 239
imp 240 13
imp 241 13
imp 224 242
imp 243 13
imp 244 13
imp 25 245
imp 246 13
imp 247 13
all 248
imp 249 13
imp 250 13
all 251
imp 252 13
= 1 3
= 9 3
imp 254 255
= 108 0
imp 257 13
all 258
imp 259 13
= 35 42
imp 261 13
all 262
imp 263 13
+ 2 7
= 265 42
imp 266 13
imp 264 267
imp 268 13
imp 269 13
all 270
imp 271 13
imp 260 272
imp 273 13
imp 256 274
imp 275 13
s 166
s 277
+ 278 7
v n9
= 279 280
imp 281 13
all 282
imp 283 13
= 7 3
imp 284 285
+ 280 7
= 287 277
imp 288 13
all 289
imp 290 13
+ 28 0
v n22
s 293
= 292 294
v n27
s 296
= 27 297
imp 298 13
all 299
imp 300 13
imp 301 71
all 302
all 303
v n25
s 305
s 306
* 307 9
s 308
= 77 309
imp 310 13
all 311
imp 312 13
* 7 309
+ 314 75
= 1 315
imp 316 13
all 317
imp 318 13
imp 319 13
imp 313 320
imp 321 13
imp 322 13
imp 304 323
imp 324 13
imp 325 13
imp 25 326
imp 327 13
imp 328 13
all 329
imp 330 13
imp 331 13
all 332
imp 333 13
v n17
= 27 335
imp 336 13
all 337
imp 338 13
imp 339 71
all 340
all 341
v n15
s 343
* 344 9
s 345
= 122 346
imp 347 13
all 348
imp 349 13
* 7 346
+ 351 42
= 1 352
imp 353 13
all 354
imp 355 13
imp 356 13
imp 350 357
imp 358 13
imp 359 13
imp 342 360
imp 361 13
imp 362 13
imp 25 363
imp 364 13
imp 365 13
all 366
imp 367 13
imp 368 13
all 369
imp 370 13
v n8
= 27 372
imp 373 13
all 374
imp 375 13
imp 376 71
all 377
all 378
+ 143 7
* 185 9
s 381
= 380 382
imp 383 13
all 384
imp 385 13
* 7 382
+ 387 0
= 1 388
imp 389 13
all 390
imp 391 13
imp 392 13
imp 386 393
imp 394 13
imp 395 13
imp 379 396
imp 397 13
imp 398 13
imp 25 399
imp 400 13
imp 401 13
all 402
imp 403 13
imp 404 13
all 405
imp 406 13
* 9 7
* 408 42
= 409 1
imp 410 13
imp 407 411
imp 412 13
imp 413 13
imp 371 414
imp 415 13
imp 416 13
imp 334 417
imp 418 13
imp 419 13
imp 295 420
imp 421 13
imp 422 13
all 423
imp 424 13
imp 425 13
all 426
imp 427 13
imp 428 13
all 429
imp 430 13
imp 431 13
all 432
imp 433 13
imp 291 434
imp 435 13
imp 286 436
imp 437 13
= 42 408
imp 439 13
imp 438 440
imp 441 13
imp 442 13
imp 276 443
imp 444 13
imp 445 13
imp 253 446
imp 447 13
imp 448 13
imp 215 449
imp 450 13
imp 451 13
all 452
imp 453 13
imp 454 13
all 455
imp 456 13
imp 457 13
all 458
imp 459 13
imp 460 13
all 461
imp 462 13
* 7 9
= 1 464
imp 465 13
imp 463 466
imp 467 13
imp 468 13
imp 175 469
imp 470 13
imp 471 13
all 472
imp 473 13
imp 474 13
all 475
imp 476 13
+ 1 9
s 478
+ 479 7
s 143
* 481 42
s 482
= 480 483
imp 484 13
all 485
imp 486 13
* 7 483
+ 488 478
= 75 489
imp 490 13
all 491
imp 492 13
imp 493 13
imp 487 494
imp 495 13
imp 496 13
imp 477 497
imp 498 13
imp 499 13
imp 158 500
imp 501 13
imp 502 13
all 503
imp 504 13
imp 505 13
all 506
imp 507 13
imp 142 508
all 509
imp 510 13
imp 137 511
imp 512 13
imp 513 13
imp 120 514
imp 515 13
imp 516 13
all 517
imp 518 13
imp 519 13
all 520
imp 521 13
= 380 124
imp 523 13
all 524
imp 525 13
+ 129 0
= 1 527
imp 528 13
all 529
imp 530 13
imp 531 13
imp 526 532
imp 533 13
v n16
* 76 535
s 536
= 27 537
imp 538 13
all 539
imp 540 13
* 7 537
+ 542 1
= 335 543
imp 544 13
all 545
imp 546 13
imp 547 13
imp 541 548
imp 549 13
imp 550 469
imp 551 13
imp 552 13
all 553
imp 554 13
imp 555 13
all 556
imp 557 13
imp 558 497
imp 559 13
imp 560 13
imp 158 561
imp 562 13
imp 563 13
all 564
imp 565 13
imp 566 13
all 567
imp 568 13
imp 142 569
all 570
imp 571 13
imp 534 572
imp 573 13
imp 574 13
imp 120 575
imp 576 13
imp 577 13
all 578
imp 579 13
imp 580 13
all 581
imp 582 13
+ 184 9
+ 1 7
+ 75 585
= 584 586
imp 587 13
imp 583 588
imp 589 13
imp 590 13
imp 522 591
imp 592 13
imp 593 13
imp 107 594
imp 595 13
imp 596 13
all 597
imp 598 13
imp 599 13
all 600
imp 601 13
imp 602 13
all 603
imp 604 13
imp 605 13
imp 4 606
imp 607 13
= 408 3
+ 42 9
+ 0 585
= 610 611
imp 612 13
imp 583 613
imp 614 13
imp 615 13
imp 522 616
imp 617 13
imp 618 13
imp 107 619
imp 620 13
imp 621 13
all 622
imp 623 13
imp 624 13
all 625
imp 626 13
imp 627 13
all 628
imp 629 13
imp 630 13
imp 609 631
imp 632 13
= 0 9
= 1 7
imp 635 13
imp 634 636
imp 637 13
imp 633 638
imp 608 639
all 640
all 641
all 642
all 643
all 644
all 645
all 646
all 647
all 648"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernRowUniqueLinked.target = (.imp Peanlib.BernFoldUniqueFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.BernFoldUniqueFormal.fullTarget fullTarget) := terminalExact ▸ BernRowUniqueLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.BernFoldUniqueFormal.fullTarget)
    Peanlib.BernFoldUniqueFormal.fullPA.2.1 h0 Peanlib.BernFoldUniqueFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernRowUniqueFormal
#print axioms Peanlib.BernRowUniqueFormal.fullTargetExact
#print axioms Peanlib.BernRowUniqueFormal.fullDerivation
#print axioms Peanlib.BernRowUniqueFormal.fullPA
#print axioms Peanlib.BernRowUniqueFormal.exportedNegative
