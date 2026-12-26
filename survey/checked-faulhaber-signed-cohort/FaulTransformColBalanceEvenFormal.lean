import Replay
import FaulTransformColBalanceEvenLinked
import FaulKernelEvenTotalLinked
import FaulKernelOddTotalLinked
import FaulTransformEvenColValueLinked
import FaulKernelTruncatedEvenFormal
import FaulTransformOddColValueLinked
namespace Peanlib.FaulTransformColBalanceEvenFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulTransformColBalanceEvenLinked.target)))))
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
z
s 15
+ 16 2
v n1
* 16 18
s 19
= 17 20
imp 21 6
all 22
imp 23 6
v n2
* 2 20
+ 26 15
= 25 27
imp 28 6
all 29
imp 30 6
imp 31 6
imp 24 32
imp 33 6
s 4
+ 35 2
v n7
s 37
* 38 18
s 39
= 36 40
imp 41 6
all 42
imp 43 6
* 2 40
+ 45 4
= 25 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 44 51
imp 52 6
s 18
+ 54 2
v n8
= 55 56
imp 57 6
all 58
imp 59 6
s 25
+ 61 2
v n3
s 63
* 64 0
s 65
= 62 66
imp 67 6
all 68
imp 69 6
* 2 66
+ 71 25
= 4 72
imp 73 6
all 74
imp 75 6
imp 76 6
imp 70 77
imp 78 6
v n15
s 80
+ 81 2
= 82 56
imp 83 6
all 84
imp 85 6
= 2 15
imp 86 87
+ 56 2
= 89 80
imp 90 6
all 91
imp 92 6
v n11
+ 94 63
v n18
= 95 96
s 16
+ 98 2
= 99 20
imp 100 6
all 101
imp 102 6
+ 26 16
= 25 104
imp 105 6
all 106
imp 107 6
imp 108 6
imp 103 109
imp 110 6
v n23
= 62 112
imp 113 6
all 114
imp 115 6
* 61 63
s 117
= 55 118
imp 119 6
all 120
imp 121 6
* 2 118
+ 123 18
= 0 124
imp 125 6
all 126
imp 127 6
imp 128 6
imp 122 129
imp 130 6
* 61 18
s 132
+ 133 2
s 61
* 135 63
s 136
= 134 137
imp 138 6
all 139
imp 140 6
* 2 137
+ 142 132
= 0 143
imp 144 6
all 145
imp 146 6
imp 147 6
imp 141 148
imp 149 6
imp 131 150
imp 116 151
all 152
all 153
v n21
s 155
* 156 18
s 157
= 36 158
imp 159 6
all 160
imp 161 6
* 2 158
+ 163 4
= 25 164
imp 165 6
all 166
imp 167 6
imp 168 6
imp 162 169
imp 170 6
imp 171 6
imp 154 172
imp 173 6
imp 174 6
imp 111 175
imp 176 6
imp 177 6
all 178
imp 179 6
imp 180 6
all 181
imp 182 6
v n16
= 62 184
imp 185 6
all 186
imp 187 6
imp 188 151
all 189
all 190
v n14
s 192
* 193 18
s 194
= 3 195
imp 196 6
all 197
imp 198 6
* 2 195
+ 200 0
= 25 201
imp 202 6
all 203
imp 204 6
imp 205 6
imp 199 206
imp 207 6
imp 208 6
imp 191 209
imp 210 6
imp 211 6
imp 111 212
imp 213 6
imp 214 6
all 215
imp 216 6
imp 217 6
all 218
imp 219 6
= 62 56
imp 221 6
all 222
imp 223 6
imp 224 151
all 225
all 226
+ 64 2
v n6
s 229
* 230 18
s 231
= 228 232
imp 233 6
all 234
imp 235 6
* 2 232
+ 237 63
= 25 238
imp 239 6
all 240
imp 241 6
imp 242 6
imp 236 243
imp 244 6
imp 245 6
imp 227 246
imp 247 6
imp 248 6
imp 111 249
imp 250 6
imp 251 6
all 252
imp 253 6
imp 254 6
all 255
imp 256 6
* 18 2
* 258 0
= 259 25
imp 260 6
imp 257 261
imp 262 6
imp 263 6
imp 220 264
imp 265 6
imp 266 6
imp 183 267
imp 268 6
imp 269 6
imp 97 270
imp 271 6
imp 272 6
all 273
imp 274 6
imp 275 6
all 276
imp 277 6
imp 278 6
all 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 93 284
imp 285 6
imp 88 286
imp 287 6
= 56 10
imp 289 6
all 290
imp 291 6
= 25 2
imp 292 293
imp 292 6
= 25 15
imp 295 296
imp 297 6
imp 294 298
imp 299 6
imp 300 6
imp 288 301
imp 302 6
imp 303 6
all 304
imp 305 6
+ 38 2
v n13
= 307 308
imp 309 6
all 310
imp 311 6
imp 312 87
+ 308 2
= 314 37
imp 315 6
all 316
imp 317 6
+ 184 63
v n10
= 319 320
= 62 80
imp 322 6
all 323
imp 324 6
imp 325 151
all 326
all 327
s 308
* 329 18
s 330
= 36 331
imp 332 6
all 333
imp 334 6
* 2 331
+ 336 4
= 25 337
imp 338 6
all 339
imp 340 6
imp 341 6
imp 335 342
imp 343 6
imp 344 6
imp 328 345
imp 346 6
imp 347 6
imp 111 348
imp 349 6
imp 350 6
all 351
imp 352 6
imp 353 6
all 354
imp 355 6
= 62 155
imp 357 6
all 358
imp 359 6
imp 360 151
all 361
all 362
v n19
s 364
* 365 18
s 366
= 3 367
imp 368 6
all 369
imp 370 6
* 2 367
+ 372 0
= 25 373
imp 374 6
all 375
imp 376 6
imp 377 6
imp 371 378
imp 379 6
imp 380 6
imp 363 381
imp 382 6
imp 383 6
imp 111 384
imp 385 6
imp 386 6
all 387
imp 388 6
imp 389 6
all 390
imp 391 6
imp 392 264
imp 393 6
imp 394 6
imp 356 395
imp 396 6
imp 397 6
imp 321 398
imp 399 6
imp 400 6
all 401
imp 402 6
imp 403 6
all 404
imp 405 6
imp 406 6
all 407
imp 408 6
imp 409 6
all 410
imp 411 6
imp 318 412
imp 413 6
imp 313 414
imp 415 6
= 63 258
imp 417 6
imp 416 418
imp 419 6
imp 420 6
imp 306 421
imp 422 6
imp 423 6
all 424
imp 425 6
imp 426 6
all 427
imp 428 6
s 94
* 430 308
s 431
= 55 432
imp 433 6
all 434
imp 435 6
* 2 432
+ 437 18
= 192 438
imp 439 6
all 440
imp 441 6
imp 442 6
imp 436 443
imp 444 6
= 25 258
imp 446 6
imp 445 447
imp 448 6
imp 449 6
imp 429 450
imp 451 6
imp 452 6
all 453
imp 454 6
imp 455 6
all 456
imp 457 6
+ 25 18
s 459
+ 460 2
s 64
* 462 0
s 463
= 461 464
imp 465 6
all 466
imp 467 6
* 2 464
+ 469 459
= 4 470
imp 471 6
all 472
imp 473 6
imp 474 6
imp 468 475
imp 476 6
imp 477 6
imp 458 478
imp 479 6
imp 480 6
imp 79 481
imp 482 6
imp 483 6
all 484
imp 485 6
imp 486 6
all 487
imp 488 6
imp 60 489
all 490
imp 491 6
imp 53 492
imp 493 6
imp 494 6
imp 34 495
imp 496 6
imp 497 6
all 498
imp 499 6
imp 500 6
all 501
imp 502 6
= 3 40
imp 504 6
all 505
imp 506 6
+ 45 0
= 25 508
imp 509 6
all 510
imp 511 6
imp 512 6
imp 507 513
imp 514 6
imp 295 293
imp 292 296
imp 517 6
imp 516 518
imp 519 6
imp 520 6
imp 288 521
imp 522 6
imp 523 6
all 524
imp 525 6
imp 526 421
imp 527 6
imp 528 6
all 529
imp 530 6
imp 531 6
all 532
imp 533 6
imp 534 450
imp 535 6
imp 536 6
all 537
imp 538 6
imp 539 6
all 540
imp 541 6
imp 542 478
imp 543 6
imp 544 6
imp 79 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
imp 60 553
all 554
imp 555 6
imp 515 556
imp 557 6
imp 558 6
imp 34 559
imp 560 6
imp 561 6
all 562
imp 563 6
imp 564 6
all 565
imp 566 6
* 230 56
s 568
= 62 569
imp 570 6
all 571
imp 572 6
v n9
* 2 569
+ 575 25
= 574 576
imp 577 6
all 578
imp 579 6
imp 580 6
imp 573 581
imp 582 6
= 307 229
imp 584 6
all 585
imp 586 6
imp 587 87
+ 229 2
= 589 37
imp 590 6
all 591
imp 592 6
+ 574 63
= 594 320
= 62 192
imp 596 6
all 597
imp 598 6
imp 599 151
all 600
all 601
v n12
s 603
* 604 18
s 605
= 3 606
imp 607 6
all 608
imp 609 6
* 2 606
+ 611 0
= 25 612
imp 613 6
all 614
imp 615 6
imp 616 6
imp 610 617
imp 618 6
imp 619 6
imp 602 620
imp 621 6
imp 622 6
imp 111 623
imp 624 6
imp 625 6
all 626
imp 627 6
imp 628 6
all 629
imp 630 6
imp 631 264
imp 632 6
imp 633 6
imp 356 634
imp 635 6
imp 636 6
imp 595 637
imp 638 6
imp 639 6
all 640
imp 641 6
imp 642 6
all 643
imp 644 6
imp 645 6
all 646
imp 647 6
imp 648 6
all 649
imp 650 6
imp 593 651
imp 652 6
imp 588 653
imp 654 6
imp 655 447
imp 656 6
imp 657 6
imp 583 658
imp 659 6
imp 660 6
all 661
imp 662 6
imp 663 6
all 664
imp 665 6
+ 25 2
= 667 18
imp 666 668
imp 567 669
imp 503 670
imp 14 671
imp 9 672
all 673
all 674
all 675
all 676
all 677
all 678
all 679"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulTransformColBalanceEvenLinked.target = (.imp FaulKernelEvenTotalLinked.target (.imp FaulKernelOddTotalLinked.target (.imp FaulTransformEvenColValueLinked.target (.imp Peanlib.FaulKernelTruncatedEvenFormal.fullTarget (.imp FaulTransformOddColValueLinked.target fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulKernelEvenTotalLinked.target (.imp FaulKernelOddTotalLinked.target (.imp FaulTransformEvenColValueLinked.target (.imp Peanlib.FaulKernelTruncatedEvenFormal.fullTarget (.imp FaulTransformOddColValueLinked.target fullTarget))))) := terminalExact ▸ FaulTransformColBalanceEvenLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulKernelEvenTotalLinked.target)
    FaulKernelEvenTotalLinked.paProof.2.1 h0 FaulKernelEvenTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulKernelOddTotalLinked.target)
    FaulKernelOddTotalLinked.paProof.2.1 h1 FaulKernelOddTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulTransformEvenColValueLinked.target)
    FaulTransformEvenColValueLinked.paProof.2.1 h2 FaulTransformEvenColValueLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulKernelTruncatedEvenFormal.fullTarget)
    Peanlib.FaulKernelTruncatedEvenFormal.fullPA.2.1 h3 Peanlib.FaulKernelTruncatedEvenFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := FaulTransformOddColValueLinked.target)
    FaulTransformOddColValueLinked.paProof.2.1 h4 FaulTransformOddColValueLinked.paProof.2.2
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulTransformColBalanceEvenFormal
#print axioms Peanlib.FaulTransformColBalanceEvenFormal.fullTargetExact
#print axioms Peanlib.FaulTransformColBalanceEvenFormal.fullDerivation
#print axioms Peanlib.FaulTransformColBalanceEvenFormal.fullPA
#print axioms Peanlib.FaulTransformColBalanceEvenFormal.exportedNegative
