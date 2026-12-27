import Replay
import FaulFixedRowBalance5Linked
import FaulUniformTotalLinked
import FaulFixedRow5Formal
namespace Peanlib.FaulFixedRowBalance5Formal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulFixedRowBalance5Linked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n0
+ 0 1
z
s 3
s 4
s 5
s 6
s 7
= 2 8
bot
imp 9 10
all 11
imp 12 10
+ 4 1
v n1
* 4 15
s 16
= 14 17
imp 18 10
all 19
imp 20 10
v n2
* 1 17
+ 23 3
= 22 24
imp 25 10
all 26
imp 27 10
imp 28 10
imp 21 29
imp 30 10
v n4
s 32
+ 33 1
v n5
s 35
* 36 15
s 37
= 34 38
imp 39 10
all 40
imp 41 10
* 1 38
+ 43 32
= 22 44
imp 45 10
all 46
imp 47 10
imp 48 10
imp 42 49
imp 50 10
s 15
+ 52 1
v n6
= 53 54
imp 55 10
all 56
imp 57 10
s 22
+ 59 1
s 0
* 61 32
s 62
= 60 63
imp 64 10
all 65
imp 66 10
* 1 63
+ 68 22
= 35 69
imp 70 10
all 71
imp 72 10
imp 73 10
imp 67 74
imp 75 10
v n24
* 36 77
s 78
= 60 79
imp 80 10
all 81
imp 82 10
v n25
* 1 79
+ 85 22
= 84 86
imp 87 10
all 88
imp 89 10
imp 90 10
imp 83 91
imp 92 10
v n10
s 94
+ 95 1
= 96 35
imp 97 10
all 98
imp 99 10
= 1 3
imp 100 101
+ 35 1
= 103 94
imp 104 10
all 105
imp 106 10
v n8
+ 108 0
v n13
= 109 110
+ 5 1
= 112 17
imp 113 10
all 114
imp 115 10
+ 23 4
= 22 117
imp 118 10
all 119
imp 120 10
imp 121 10
imp 116 122
imp 123 10
v n18
= 60 125
imp 126 10
all 127
imp 128 10
* 59 0
s 130
= 53 131
imp 132 10
all 133
imp 134 10
* 1 131
+ 136 15
= 32 137
imp 138 10
all 139
imp 140 10
imp 141 10
imp 135 142
imp 143 10
* 59 15
s 145
+ 146 1
s 59
* 148 0
s 149
= 147 150
imp 151 10
all 152
imp 153 10
* 1 150
+ 155 145
= 32 156
imp 157 10
all 158
imp 159 10
imp 160 10
imp 154 161
imp 162 10
imp 144 163
imp 129 164
all 165
all 166
+ 36 1
v n16
s 169
* 170 15
s 171
= 168 172
imp 173 10
all 174
imp 175 10
* 1 172
+ 177 35
= 22 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 176 183
imp 184 10
imp 185 10
imp 167 186
imp 187 10
imp 188 10
imp 124 189
imp 190 10
imp 191 10
all 192
imp 193 10
imp 194 10
all 195
imp 196 10
= 60 110
imp 198 10
all 199
imp 200 10
imp 201 164
all 202
all 203
v n11
s 205
* 206 15
s 207
= 34 208
imp 209 10
all 210
imp 211 10
* 1 208
+ 213 32
= 22 214
imp 215 10
all 216
imp 217 10
imp 218 10
imp 212 219
imp 220 10
imp 221 10
imp 204 222
imp 223 10
imp 224 10
imp 124 225
imp 226 10
imp 227 10
all 228
imp 229 10
imp 230 10
all 231
imp 232 10
= 60 108
imp 234 10
all 235
imp 236 10
imp 237 164
all 238
all 239
+ 61 1
s 54
* 242 15
s 243
= 241 244
imp 245 10
all 246
imp 247 10
* 1 244
+ 249 0
= 22 250
imp 251 10
all 252
imp 253 10
imp 254 10
imp 248 255
imp 256 10
imp 257 10
imp 240 258
imp 259 10
imp 260 10
imp 124 261
imp 262 10
imp 263 10
all 264
imp 265 10
imp 266 10
all 267
imp 268 10
* 15 1
* 270 32
= 271 22
imp 272 10
imp 269 273
imp 274 10
imp 275 10
imp 233 276
imp 277 10
imp 278 10
imp 197 279
imp 280 10
imp 281 10
imp 111 282
imp 283 10
imp 284 10
all 285
imp 286 10
imp 287 10
all 288
imp 289 10
imp 290 10
all 291
imp 292 10
imp 293 10
all 294
imp 295 10
imp 107 296
imp 297 10
imp 102 298
imp 299 10
= 22 270
imp 301 10
imp 300 302
imp 303 10
imp 304 10
imp 93 305
imp 306 10
imp 307 10
all 308
imp 309 10
imp 310 10
all 311
imp 312 10
+ 22 15
s 314
+ 315 1
s 61
* 317 32
s 318
= 316 319
imp 320 10
all 321
imp 322 10
* 1 319
+ 324 314
= 35 325
imp 326 10
all 327
imp 328 10
imp 329 10
imp 323 330
imp 331 10
imp 332 10
imp 313 333
imp 334 10
imp 335 10
imp 76 336
imp 337 10
imp 338 10
all 339
imp 340 10
imp 341 10
all 342
imp 343 10
imp 58 344
all 345
imp 346 10
imp 51 347
imp 348 10
imp 349 10
imp 31 350
imp 351 10
imp 352 10
all 353
imp 354 10
imp 355 10
all 356
imp 357 10
= 241 38
imp 359 10
all 360
imp 361 10
+ 43 0
= 22 363
imp 364 10
all 365
imp 366 10
imp 367 10
imp 362 368
imp 369 10
v n22
* 36 371
s 372
= 60 373
imp 374 10
all 375
imp 376 10
v n23
* 1 373
+ 379 22
= 378 380
imp 381 10
all 382
imp 383 10
imp 384 10
imp 377 385
imp 386 10
imp 387 305
imp 388 10
imp 389 10
all 390
imp 391 10
imp 392 10
all 393
imp 394 10
imp 395 333
imp 396 10
imp 397 10
imp 76 398
imp 399 10
imp 400 10
all 401
imp 402 10
imp 403 10
all 404
imp 405 10
imp 58 406
all 407
imp 408 10
imp 370 409
imp 410 10
imp 411 10
imp 31 412
imp 413 10
imp 414 10
all 415
imp 416 10
imp 417 10
all 418
imp 419 10
* 22 110
+ 1 421
= 15 422
imp 420 423
imp 358 424
imp 13 425
all 426
all 427
all 428
v n14
* 4 430
s 431
= 96 432
imp 433 10
all 434
imp 435 10
v n15
* 1 432
+ 438 94
= 437 439
imp 440 10
all 441
imp 442 10
imp 443 10
imp 436 444
imp 445 10
v n9
s 447
+ 448 1
* 5 430
s 450
= 449 451
imp 452 10
all 453
imp 454 10
* 1 451
+ 456 447
= 437 457
imp 458 10
all 459
imp 460 10
imp 461 10
imp 455 462
imp 463 10
s 108
+ 465 1
* 6 430
s 467
= 466 468
imp 469 10
all 470
imp 471 10
* 1 468
+ 473 108
= 437 474
imp 475 10
all 476
imp 477 10
imp 478 10
imp 472 479
imp 480 10
v n7
s 482
+ 483 1
* 7 430
s 485
= 484 486
imp 487 10
all 488
imp 489 10
* 1 486
+ 491 482
= 437 492
imp 493 10
all 494
imp 495 10
imp 496 10
imp 490 497
imp 498 10
+ 242 1
* 8 430
s 501
= 500 502
imp 503 10
all 504
imp 505 10
* 1 502
+ 507 54
= 437 508
imp 509 10
all 510
imp 511 10
imp 512 10
imp 506 513
imp 514 10
v n12
* 4 516
s 517
= 168 518
imp 519 10
all 520
imp 521 10
* 1 518
+ 523 35
= 110 524
imp 525 10
all 526
imp 527 10
imp 528 10
imp 522 529
imp 530 10
* 5 516
s 532
= 34 533
imp 534 10
all 535
imp 536 10
* 1 533
+ 538 32
= 110 539
imp 540 10
all 541
imp 542 10
imp 543 10
imp 537 544
imp 545 10
* 6 516
s 547
= 241 548
imp 549 10
all 550
imp 551 10
* 1 548
+ 553 0
= 110 554
imp 555 10
all 556
imp 557 10
imp 558 10
imp 552 559
imp 560 10
* 7 516
s 562
= 60 563
imp 564 10
all 565
imp 566 10
* 1 563
+ 568 22
= 110 569
imp 570 10
all 571
imp 572 10
imp 573 10
imp 567 574
imp 575 10
* 8 516
s 577
= 53 578
imp 579 10
all 580
imp 581 10
* 1 578
+ 583 15
= 110 584
imp 585 10
all 586
imp 587 10
imp 588 10
imp 582 589
imp 590 10
* 4 447
+ 3 592
* 8 108
+ 593 594
s 8
s 596
s 597
s 598
s 599
* 600 482
+ 595 601
* 600 54
+ 602 603
* 8 35
+ 604 605
* 4 32
+ 3 607
* 8 0
+ 608 609
* 600 22
+ 610 611
* 600 15
+ 612 613
* 8 1
+ 614 615
* 8 94
+ 616 617
= 606 618
imp 591 619
imp 576 620
imp 561 621
imp 546 622
imp 531 623
imp 515 624
imp 499 625
imp 481 626
imp 464 627
imp 446 628
imp 429 629
all 630
all 631
all 632
all 633
all 634
all 635
all 636
all 637
all 638
all 639
all 640
all 641
all 642
all 643
all 644"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedRowBalance5Linked.target = (.imp FaulUniformTotalLinked.target (.imp Peanlib.FaulFixedRow5Formal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformTotalLinked.target (.imp Peanlib.FaulFixedRow5Formal.fullTarget fullTarget)) := terminalExact ▸ FaulFixedRowBalance5Linked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformTotalLinked.target)
    FaulUniformTotalLinked.paProof.2.1 h0 FaulUniformTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulFixedRow5Formal.fullTarget)
    Peanlib.FaulFixedRow5Formal.fullPA.2.1 h1 Peanlib.FaulFixedRow5Formal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulFixedRowBalance5Formal
#print axioms Peanlib.FaulFixedRowBalance5Formal.fullTargetExact
#print axioms Peanlib.FaulFixedRowBalance5Formal.fullDerivation
#print axioms Peanlib.FaulFixedRowBalance5Formal.fullPA
#print axioms Peanlib.FaulFixedRowBalance5Formal.exportedNegative
