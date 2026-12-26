import Replay
import EisensteinInductionLinked
import EisensteinOneStepFormal
namespace Peanlib.EisensteinInductionFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (EisensteinInductionLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n19
z
+ 0 1
v n18
+ 3 1
= 2 4
v n17
+ 6 1
v n16
+ 8 1
= 7 9
bot
imp 10 11
imp 5 12
imp 13 11
imp 14 11
v n3
* 1 16
s 1
v n2
* 18 19
+ 17 20
v n1
* 1 22
v n0
* 18 24
+ 23 25
+ 21 26
v n30
+ 27 28
* 18 16
* 1 19
+ 30 31
* 18 22
* 1 24
+ 33 34
+ 32 35
v n31
+ 36 37
= 29 38
+ 26 32
+ 40 26
v n28
+ 41 42
+ 35 21
+ 44 35
v n29
+ 45 46
= 43 47
imp 48 11
imp 39 49
imp 50 11
imp 51 11
all 52
imp 53 11
imp 54 11
all 55
imp 56 11
imp 57 11
all 58
imp 59 11
imp 60 11
all 61
imp 62 11
imp 63 11
v n26
+ 27 65
v n27
+ 36 67
= 66 68
v n24
+ 41 70
v n25
+ 45 72
= 71 73
imp 74 11
imp 69 75
imp 76 11
imp 77 11
all 78
imp 79 11
imp 80 11
all 81
imp 82 11
imp 83 11
all 84
imp 85 11
imp 86 11
all 87
imp 88 11
imp 89 11
v n22
+ 27 91
v n23
+ 36 93
= 92 94
v n20
+ 41 96
v n21
+ 45 98
= 97 99
imp 100 11
imp 95 101
imp 102 11
imp 103 11
all 104
imp 105 11
imp 106 11
all 107
imp 108 11
imp 109 11
all 110
imp 111 11
imp 112 11
all 113
imp 114 11
v n7
v n35
* 116 117
v n6
v n34
* 119 120
+ 118 121
v n4
v n33
* 123 124
v n5
v n32
* 126 127
+ 125 128
+ 122 129
* 16 37
* 19 28
+ 131 132
* 24 46
* 22 42
+ 134 135
+ 133 136
+ 130 137
+ 138 1
* 119 117
* 116 120
+ 140 141
* 126 124
* 123 127
+ 143 144
+ 142 145
* 19 37
* 16 28
+ 147 148
* 22 46
* 24 42
+ 150 151
+ 149 152
+ 146 153
+ 154 18
= 139 155
* 116 124
* 119 127
+ 157 158
* 126 117
* 123 120
+ 160 161
+ 159 162
+ 163 129
* 16 46
* 19 42
+ 165 166
* 22 37
* 24 28
+ 168 169
+ 167 170
+ 171 136
+ 164 172
+ 173 1
* 119 124
* 116 127
+ 175 176
* 123 117
* 126 120
+ 178 179
+ 177 180
+ 181 145
* 19 46
* 16 42
+ 183 184
* 24 37
* 22 28
+ 186 187
+ 185 188
+ 189 152
+ 182 190
+ 191 1
= 174 192
imp 193 11
imp 156 194
imp 195 11
imp 196 11
all 197
imp 198 11
imp 199 11
all 200
imp 201 11
imp 202 11
all 203
imp 204 11
imp 205 11
all 206
imp 207 11
imp 208 11
all 209
imp 210 11
imp 211 11
all 212
imp 213 11
imp 214 11
all 215
imp 216 11
imp 217 11
all 218
imp 219 11
* 0 16
* 3 19
+ 221 222
* 8 22
* 6 24
+ 224 225
+ 223 226
+ 227 1
* 3 16
* 0 19
+ 229 230
* 6 22
* 8 24
+ 232 233
+ 231 234
+ 235 18
= 228 236
* 0 22
* 3 24
+ 238 239
* 6 16
* 8 19
+ 241 242
+ 240 243
+ 244 226
+ 245 1
* 3 22
* 0 24
+ 247 248
* 8 16
* 6 19
+ 250 251
+ 249 252
+ 253 234
+ 254 1
= 246 255
imp 256 11
imp 237 257
imp 258 11
imp 259 11
all 260
imp 261 11
imp 262 11
all 263
imp 264 11
imp 265 11
all 266
imp 267 11
imp 268 11
all 269
imp 270 11
* 37 37
* 28 28
+ 272 273
* 42 46
* 46 42
+ 275 276
+ 274 277
+ 278 19
* 28 37
* 37 28
+ 280 281
* 46 46
* 42 42
+ 283 284
+ 282 285
+ 286 16
= 279 287
* 37 46
* 28 42
+ 289 290
* 46 37
* 42 28
+ 292 293
+ 291 294
+ 295 277
+ 296 24
* 28 46
* 37 42
+ 298 299
* 42 37
* 46 28
+ 301 302
+ 300 303
+ 304 285
+ 305 22
= 297 306
imp 307 11
imp 288 308
imp 309 11
v n14
+ 137 311
v n15
+ 153 313
= 312 314
v n12
+ 172 316
v n13
+ 190 318
= 317 319
imp 320 11
imp 315 321
imp 322 11
imp 323 11
imp 310 324
imp 325 11
imp 326 11
all 327
imp 328 11
imp 329 11
all 330
imp 331 11
imp 332 11
all 333
imp 334 11
imp 335 11
all 336
imp 337 11
* 67 67
* 65 65
+ 339 340
* 70 72
* 72 70
+ 342 343
+ 341 344
+ 345 19
* 65 67
* 67 65
+ 347 348
* 72 72
* 70 70
+ 350 351
+ 349 352
+ 353 16
= 346 354
* 67 72
* 65 70
+ 356 357
* 72 67
* 70 65
+ 359 360
+ 358 361
+ 362 344
+ 363 24
* 65 72
* 67 70
+ 365 366
* 70 67
* 72 65
+ 368 369
+ 367 370
+ 371 352
+ 372 22
= 364 373
imp 374 11
imp 355 375
imp 376 11
* 16 67
* 19 65
+ 378 379
* 24 72
* 22 70
+ 381 382
+ 380 383
v n10
+ 384 385
* 19 67
* 16 65
+ 387 388
* 22 72
* 24 70
+ 390 391
+ 389 392
v n11
+ 393 394
= 386 395
* 16 72
* 19 70
+ 397 398
* 22 67
* 24 65
+ 400 401
+ 399 402
+ 403 383
v n8
+ 404 405
* 19 72
* 16 70
+ 407 408
* 24 67
* 22 65
+ 410 411
+ 409 412
+ 413 392
v n9
+ 414 415
= 406 416
imp 417 11
imp 396 418
imp 419 11
imp 420 11
imp 377 421
imp 422 11
imp 423 11
all 424
imp 425 11
imp 426 11
all 427
imp 428 11
imp 429 11
all 430
imp 431 11
imp 432 11
all 433
imp 434 11
* 93 93
* 91 91
+ 436 437
* 96 98
* 98 96
+ 439 440
+ 438 441
+ 442 19
* 91 93
* 93 91
+ 444 445
* 98 98
* 96 96
+ 447 448
+ 446 449
+ 450 16
= 443 451
* 93 98
* 91 96
+ 453 454
* 98 93
* 96 91
+ 456 457
+ 455 458
+ 459 441
+ 460 24
* 91 98
* 93 96
+ 462 463
* 96 93
* 98 91
+ 465 466
+ 464 467
+ 468 449
+ 469 22
= 461 470
imp 471 11
imp 452 472
imp 473 11
* 16 93
* 19 91
+ 475 476
* 24 98
* 22 96
+ 478 479
+ 477 480
+ 481 119
* 19 93
* 16 91
+ 483 484
* 22 98
* 24 96
+ 486 487
+ 485 488
+ 489 116
= 482 490
* 16 98
* 19 96
+ 492 493
* 22 93
* 24 91
+ 495 496
+ 494 497
+ 498 480
+ 499 123
* 19 98
* 16 96
+ 501 502
* 24 93
* 22 91
+ 504 505
+ 503 506
+ 507 488
+ 508 126
= 500 509
imp 510 11
imp 491 511
imp 512 11
imp 513 11
imp 474 514
imp 515 11
imp 516 11
all 517
imp 518 11
imp 519 11
all 520
imp 521 11
imp 522 11
all 523
imp 524 11
imp 525 11
all 526
imp 527 11
+ 394 116
* 311 16
* 313 19
+ 530 531
* 318 22
* 316 24
+ 533 534
+ 532 535
+ 529 536
+ 385 119
* 313 16
* 311 19
+ 539 540
* 316 22
* 318 24
+ 542 543
+ 541 544
+ 538 545
= 537 546
+ 415 126
* 311 22
* 313 24
+ 549 550
* 316 16
* 318 19
+ 552 553
+ 551 554
+ 555 535
+ 548 556
+ 405 123
* 313 22
* 311 24
+ 559 560
* 318 16
* 316 19
+ 562 563
+ 561 564
+ 565 544
+ 558 566
= 557 567
imp 568 11
imp 547 569
imp 570 11
imp 571 11
imp 528 572
imp 573 11
imp 574 11
imp 435 575
imp 576 11
imp 577 11
imp 338 578
imp 579 11
imp 580 11
imp 271 581
imp 582 11
imp 583 11
imp 220 584
imp 585 11
imp 586 11
imp 115 587
imp 588 11
imp 589 11
imp 90 590
imp 591 11
imp 592 11
imp 64 593
imp 594 11
imp 595 11
imp 15 596
imp 597 11
* 0 0
* 3 3
+ 599 600
* 3 6
* 0 8
+ 602 603
+ 601 604
* 6 6
* 8 8
+ 606 607
+ 605 608
+ 609 1
* 3 0
* 0 3
+ 611 612
* 0 6
* 3 8
+ 614 615
+ 613 616
* 8 6
* 6 8
+ 618 619
+ 617 620
+ 621 42
= 610 622
imp 623 11
imp 598 624
all 625
all 626
all 627
all 628
all 629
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
all 644
all 645
all 646
all 647
all 648
all 649
all 650
all 651
all 652
all 653"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinInductionLinked.target = (.imp Peanlib.EisensteinOneStepFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.EisensteinOneStepFormal.fullTarget fullTarget) := terminalExact ▸ EisensteinInductionLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.EisensteinOneStepFormal.fullTarget)
    Peanlib.EisensteinOneStepFormal.fullPA.2.1 h0 Peanlib.EisensteinOneStepFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinInductionFormal

#print axioms Peanlib.EisensteinInductionFormal.fullTargetExact
#print axioms Peanlib.EisensteinInductionFormal.fullDerivation
#print axioms Peanlib.EisensteinInductionFormal.fullPA
#print axioms Peanlib.EisensteinInductionFormal.exportedNegative
