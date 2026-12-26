import Replay
import BernReadyLinked
import BernCoeffTotalLinked
import BernScaleFormal
import BernAdjacentLinked
namespace Peanlib.BernReadyFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (BernReadyLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n6
v n5
+ 10 11
v n7
= 12 13
z
s 15
s 16
+ 17 2
* 16 0
s 19
= 18 20
imp 21 6
all 22
imp 23 6
* 2 20
+ 25 16
= 4 26
imp 27 6
all 28
imp 29 6
imp 30 6
imp 24 31
imp 32 6
s 4
+ 34 2
v n12
= 35 36
imp 37 6
all 38
imp 39 6
v n3
* 34 41
s 42
= 3 43
imp 44 6
all 45
imp 46 6
v n4
* 2 43
+ 49 0
= 48 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 47 55
imp 56 6
* 34 0
s 58
+ 59 2
s 34
* 61 41
s 62
= 60 63
imp 64 6
all 65
imp 66 6
* 2 63
+ 68 58
= 48 69
imp 70 6
all 71
imp 72 6
imp 73 6
imp 67 74
imp 75 6
imp 57 76
imp 40 77
all 78
all 79
s 13
+ 81 2
v n10
s 83
* 84 0
s 85
= 82 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 13
= 4 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 99 6
imp 80 100
imp 101 6
imp 102 6
imp 33 103
imp 104 6
imp 105 6
all 106
imp 107 6
imp 108 6
all 109
imp 110 6
v n11
s 112
= 35 113
imp 114 6
all 115
imp 116 6
imp 117 77
all 118
all 119
s 10
+ 121 2
v n9
s 123
s 124
* 125 0
s 126
= 122 127
imp 128 6
all 129
imp 130 6
* 2 127
+ 132 10
= 4 133
imp 134 6
all 135
imp 136 6
imp 137 6
imp 131 138
imp 139 6
imp 140 6
imp 120 141
imp 142 6
imp 143 6
imp 33 144
imp 145 6
imp 146 6
all 147
imp 148 6
imp 149 6
all 150
imp 151 6
v n8
s 153
+ 154 2
= 155 13
imp 156 6
all 157
imp 158 6
= 4 15
imp 159 160
+ 13 2
= 162 153
imp 163 6
all 164
imp 165 6
+ 83 41
= 167 112
v n16
= 35 169
imp 170 6
all 171
imp 172 6
imp 173 77
all 174
all 175
s 11
+ 177 2
v n14
s 179
* 180 0
s 181
= 178 182
imp 183 6
all 184
imp 185 6
* 2 182
+ 187 11
= 4 188
imp 189 6
all 190
imp 191 6
imp 192 6
imp 186 193
imp 194 6
imp 195 6
imp 176 196
imp 197 6
imp 198 6
imp 33 199
imp 200 6
imp 201 6
all 202
imp 203 6
imp 204 6
all 205
imp 206 6
v n15
= 35 208
imp 209 6
all 210
imp 211 6
imp 212 77
all 213
all 214
s 48
+ 216 2
v n13
s 218
* 219 0
s 220
= 217 221
imp 222 6
all 223
imp 224 6
* 2 221
+ 226 48
= 4 227
imp 228 6
all 229
imp 230 6
imp 231 6
imp 225 232
imp 233 6
imp 234 6
imp 215 235
imp 236 6
imp 237 6
imp 33 238
imp 239 6
imp 240 6
all 241
imp 242 6
imp 243 6
all 244
imp 245 6
= 35 153
imp 247 6
all 248
imp 249 6
imp 250 77
all 251
all 252
s 41
+ 254 2
* 121 0
s 256
= 255 257
imp 258 6
all 259
imp 260 6
* 2 257
+ 262 41
= 4 263
imp 264 6
all 265
imp 266 6
imp 267 6
imp 261 268
imp 269 6
imp 270 6
imp 253 271
imp 272 6
imp 273 6
imp 33 274
imp 275 6
imp 276 6
all 277
imp 278 6
imp 279 6
all 280
imp 281 6
* 0 2
* 283 10
= 284 4
imp 285 6
imp 282 286
imp 287 6
imp 288 6
imp 246 289
imp 290 6
imp 291 6
imp 207 292
imp 293 6
imp 294 6
imp 168 295
imp 296 6
imp 297 6
all 298
imp 299 6
imp 300 6
all 301
imp 302 6
imp 303 6
all 304
imp 305 6
imp 306 6
all 307
imp 308 6
imp 166 309
imp 310 6
imp 161 311
imp 312 6
s 154
+ 314 2
= 315 13
imp 316 6
all 317
imp 318 6
= 0 15
imp 319 320
= 162 154
imp 322 6
all 323
imp 324 6
= 167 113
s 169
= 35 327
imp 328 6
all 329
imp 330 6
imp 331 77
all 332
all 333
s 180
* 335 0
s 336
= 178 337
imp 338 6
all 339
imp 340 6
* 2 337
+ 342 11
= 4 343
imp 344 6
all 345
imp 346 6
imp 347 6
imp 341 348
imp 349 6
imp 350 6
imp 334 351
imp 352 6
imp 353 6
imp 33 354
imp 355 6
imp 356 6
all 357
imp 358 6
imp 359 6
all 360
imp 361 6
* 283 11
= 363 4
imp 364 6
imp 282 365
imp 366 6
imp 367 6
imp 246 368
imp 369 6
imp 370 6
imp 362 371
imp 372 6
imp 373 6
imp 326 374
imp 375 6
imp 376 6
all 377
imp 378 6
imp 379 6
all 380
imp 381 6
imp 382 6
all 383
imp 384 6
imp 385 6
all 386
imp 387 6
imp 325 388
imp 389 6
imp 321 390
imp 391 6
= 122 182
imp 393 6
all 394
imp 395 6
+ 187 10
= 4 397
imp 398 6
all 399
imp 400 6
imp 401 6
imp 396 402
imp 403 6
imp 404 6
imp 176 405
imp 406 6
imp 407 6
imp 33 408
imp 409 6
imp 410 6
all 411
imp 412 6
imp 413 6
all 414
imp 415 6
s 208
= 35 417
imp 418 6
all 419
imp 420 6
imp 421 77
all 422
all 423
s 219
* 425 0
s 426
= 178 427
imp 428 6
all 429
imp 430 6
* 2 427
+ 432 11
= 4 433
imp 434 6
all 435
imp 436 6
imp 437 6
imp 431 438
imp 439 6
imp 440 6
imp 424 441
imp 442 6
imp 443 6
imp 33 444
imp 445 6
imp 446 6
all 447
imp 448 6
imp 449 6
all 450
imp 451 6
imp 160 320
+ 16 2
= 454 41
imp 455 6
all 456
imp 457 6
= 3 48
imp 459 6
all 460
imp 461 6
* 41 4
+ 463 2
= 464 48
imp 465 6
imp 462 466
imp 467 6
imp 468 6
all 469
imp 470 6
imp 458 471
imp 472 6
imp 453 473
imp 474 6
s 36
s 476
+ 477 2
= 478 112
imp 479 6
all 480
imp 481 6
= 2 15
imp 482 483
+ 112 2
= 485 476
imp 486 6
all 487
imp 488 6
+ 179 41
= 490 417
v n20
s 492
= 35 493
imp 494 6
all 495
imp 496 6
imp 497 77
all 498
all 499
v n18
s 501
s 502
* 503 0
s 504
= 178 505
imp 506 6
all 507
imp 508 6
* 2 505
+ 510 11
= 4 511
imp 512 6
all 513
imp 514 6
imp 515 6
imp 509 516
imp 517 6
imp 518 6
imp 500 519
imp 520 6
imp 521 6
imp 33 522
imp 523 6
imp 524 6
all 525
imp 526 6
imp 527 6
all 528
imp 529 6
v n19
= 35 531
imp 532 6
all 533
imp 534 6
imp 535 77
all 536
all 537
v n17
s 539
* 540 0
s 541
= 217 542
imp 543 6
all 544
imp 545 6
* 2 542
+ 547 48
= 4 548
imp 549 6
all 550
imp 551 6
imp 552 6
imp 546 553
imp 554 6
imp 555 6
imp 538 556
imp 557 6
imp 558 6
imp 33 559
imp 560 6
imp 561 6
all 562
imp 563 6
imp 564 6
all 565
imp 566 6
* 283 48
= 568 4
imp 569 6
imp 282 570
imp 571 6
imp 572 6
imp 567 573
imp 574 6
imp 575 6
imp 530 576
imp 577 6
imp 578 6
imp 491 579
imp 580 6
imp 581 6
all 582
imp 583 6
imp 584 6
all 585
imp 586 6
imp 587 6
all 588
imp 589 6
imp 590 6
all 591
imp 592 6
imp 489 593
imp 594 6
imp 484 595
imp 596 6
= 48 283
imp 598 6
imp 597 599
imp 600 6
imp 601 6
imp 475 602
imp 603 6
imp 604 6
imp 452 605
imp 606 6
imp 607 6
imp 416 608
imp 609 6
imp 610 6
all 611
imp 612 6
imp 613 6
all 614
imp 615 6
imp 616 6
all 617
imp 618 6
imp 619 6
all 620
imp 621 6
* 2 41
* 48 0
= 623 624
* 177 0
* 81 4
= 626 627
imp 628 6
imp 625 629
imp 630 6
imp 631 6
imp 622 632
imp 633 6
imp 634 6
imp 392 635
imp 636 6
imp 637 6
imp 313 638
imp 639 6
imp 640 6
imp 152 641
imp 642 6
imp 643 6
imp 111 644
imp 645 6
imp 646 6
imp 14 647
imp 648 6
imp 649 6
all 650
imp 651 6
imp 652 6
all 653
imp 654 6
imp 655 6
all 656
imp 657 6
imp 658 6
all 659
imp 660 6
imp 661 6
all 662
imp 663 6
imp 664 6
all 665
imp 666 6
imp 9 667
all 668
all 669"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernReadyLinked.target = (.imp BernCoeffTotalLinked.target (.imp Peanlib.BernScaleFormal.fullTarget (.imp BernAdjacentLinked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp BernCoeffTotalLinked.target (.imp Peanlib.BernScaleFormal.fullTarget (.imp BernAdjacentLinked.target fullTarget))) := terminalExact ▸ BernReadyLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := BernCoeffTotalLinked.target)
    BernCoeffTotalLinked.paProof.2.1 h0 BernCoeffTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.BernScaleFormal.fullTarget)
    Peanlib.BernScaleFormal.fullPA.2.1 h1 Peanlib.BernScaleFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := BernAdjacentLinked.target)
    BernAdjacentLinked.paProof.2.1 h2 BernAdjacentLinked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernReadyFormal
#print axioms Peanlib.BernReadyFormal.fullTargetExact
#print axioms Peanlib.BernReadyFormal.fullDerivation
#print axioms Peanlib.BernReadyFormal.fullPA
#print axioms Peanlib.BernReadyFormal.exportedNegative
