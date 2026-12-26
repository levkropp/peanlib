import LLOrderHalfLinked
import LLOrderLeastLinked
import LLOrderProjectionLinked
namespace Peanlib.LucasOrderFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 65536
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def fullTarget : Form := implicationBody (implicationBody Replay.target)
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n10
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n7
s 72
+ 73 3
v n8
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
s 25
s 104
= 24 105
imp 106 9
all 107
imp 108 9
imp 109 68
all 110
all 111
v n6
s 113
+ 114 3
s 76
s 116
* 117 5
s 118
= 115 119
imp 120 9
all 121
imp 122 9
* 3 119
+ 124 113
= 13 125
imp 126 9
all 127
imp 128 9
imp 129 9
imp 123 130
imp 131 9
imp 132 9
imp 112 133
imp 134 9
imp 135 9
imp 22 136
imp 137 9
imp 138 9
all 139
imp 140 9
imp 141 9
all 142
imp 143 9
+ 13 1
= 145 32
= 4 32
imp 147 9
all 148
imp 149 9
+ 2 5
= 151 13
imp 150 152
+ 32 3
= 154 2
imp 155 9
all 156
imp 157 9
= 5 0
imp 158 159
imp 160 9
imp 153 161
imp 162 9
v n5
= 164 0
s 2
s 166
= 13 167
imp 165 168
+ 1 3
= 170 113
imp 171 9
all 172
imp 173 9
s 32
+ 175 3
= 176 113
imp 177 9
all 178
imp 179 9
* 113 3
+ 181 32
= 182 167
imp 183 9
all 184
imp 185 9
imp 186 9
imp 180 187
imp 188 9
imp 174 189
imp 190 9
imp 169 191
imp 192 9
= 176 7
imp 194 9
all 195
imp 196 9
+ 14 32
= 13 198
imp 199 9
all 200
imp 201 9
imp 202 9
imp 197 203
imp 204 9
v n11
= 24 206
imp 207 9
all 208
imp 209 9
= 75 0
* 5 5
+ 212 72
= 3 213
imp 211 214
v n9
= 170 216
imp 217 9
all 218
imp 219 9
= 31 216
imp 221 9
all 222
imp 223 9
* 216 3
+ 225 5
* 13 13
+ 227 75
= 226 228
imp 229 9
all 230
imp 231 9
imp 232 9
imp 224 233
imp 234 9
imp 220 235
imp 236 9
imp 215 237
imp 238 9
s 175
* 240 39
s 241
= 31 242
imp 243 9
all 244
imp 245 9
* 3 242
+ 247 5
= 164 248
imp 249 9
all 250
imp 251 9
imp 252 9
imp 246 253
imp 254 9
imp 255 9
imp 239 256
imp 257 9
imp 258 9
all 259
imp 260 9
imp 48 261
imp 210 262
all 263
all 264
s 216
* 266 5
s 267
= 170 268
imp 269 9
all 270
imp 271 9
* 3 268
+ 273 0
= 13 274
imp 275 9
all 276
imp 277 9
imp 278 9
imp 272 279
imp 280 9
imp 281 9
imp 265 282
imp 283 9
imp 284 9
imp 205 285
imp 286 9
imp 287 9
imp 193 288
imp 289 9
imp 290 9
all 291
imp 292 9
imp 293 9
all 294
imp 295 9
imp 296 9
all 297
imp 298 9
= 13 1
= 3 1
imp 300 301
imp 300 9
= 4 5
imp 304 9
all 305
imp 306 9
* 5 3
= 308 32
imp 309 9
all 310
imp 311 9
= 31 13
imp 313 9
all 314
imp 315 9
= 308 39
imp 317 9
all 318
imp 319 9
imp 320 9
imp 316 321
imp 307 322
all 323
imp 324 9
imp 312 325
imp 326 9
imp 327 9
imp 307 328
imp 329 9
imp 303 330
imp 331 9
imp 302 332
imp 333 9
* 1 32
s 335
= 4 336
imp 337 9
all 338
imp 339 9
* 3 336
+ 341 1
= 39 342
imp 343 9
all 344
imp 345 9
imp 346 9
imp 340 347
imp 348 9
= 170 7
imp 350 9
all 351
imp 352 9
+ 14 0
= 13 354
imp 355 9
all 356
imp 357 9
imp 358 9
imp 353 359
imp 360 9
s 164
+ 362 3
v n13
= 363 364
imp 365 9
all 366
imp 367 9
s 39
+ 369 3
* 362 75
s 371
= 370 372
imp 373 9
all 374
imp 375 9
* 3 372
+ 377 39
= 216 378
imp 379 9
all 380
imp 381 9
imp 382 9
imp 376 383
imp 384 9
* 362 113
s 386
= 176 387
imp 388 9
all 389
imp 390 9
* 3 387
+ 392 32
= 72 393
imp 394 9
all 395
imp 396 9
imp 397 9
imp 391 398
imp 399 9
s 362
* 401 75
s 402
= 24 403
imp 404 9
all 405
imp 406 9
* 3 403
+ 408 13
= 216 409
imp 410 9
all 411
imp 412 9
imp 413 9
imp 407 414
imp 415 9
* 401 113
s 417
= 31 418
imp 419 9
all 420
imp 421 9
* 3 418
+ 423 5
= 72 424
imp 425 9
all 426
imp 427 9
imp 428 9
imp 422 429
imp 430 9
= 31 25
imp 432 9
all 433
imp 434 9
imp 435 9
imp 29 436
imp 437 9
* 2 164
* 166 39
+ 439 440
* 206 5
+ 441 442
* 206 3
+ 32 444
= 443 445
imp 446 9
all 447
imp 448 9
imp 449 9
all 450
imp 451 9
* 2 39
+ 164 453
+ 454 442
+ 13 444
= 455 456
imp 457 9
all 458
imp 459 9
imp 460 9
all 461
imp 462 9
imp 463 9
imp 452 464
imp 465 9
imp 466 9
imp 438 467
imp 468 9
imp 431 469
imp 416 470
imp 400 471
imp 385 472
imp 368 473
all 474
all 475
all 476
all 477
all 478
* 76 32
s 480
= 4 481
imp 482 9
all 483
imp 484 9
* 3 481
+ 486 1
= 39 487
imp 488 9
all 489
imp 490 9
imp 491 9
imp 485 492
imp 493 9
= 170 78
imp 495 9
all 496
imp 497 9
+ 83 0
= 13 499
imp 500 9
all 501
imp 502 9
imp 503 9
imp 498 504
imp 505 9
imp 506 9
imp 494 507
imp 508 9
imp 509 9
imp 479 510
imp 511 9
imp 512 9
imp 361 513
imp 514 9
imp 515 9
imp 349 516
imp 517 9
imp 518 9
all 519
imp 520 9
imp 521 9
all 522
imp 523 9
imp 524 9
all 525
imp 526 9
imp 527 9
all 528
imp 529 9
= 170 5
imp 531 9
all 532
imp 533 9
= 31 164
imp 535 9
all 536
imp 537 9
= 363 25
imp 539 9
all 540
imp 541 9
= 31 206
imp 543 9
all 544
imp 545 9
imp 546 9
imp 210 547
imp 548 9
v n12
* 550 5
+ 441 551
* 550 3
+ 32 553
= 552 554
imp 555 9
all 556
imp 557 9
imp 558 9
all 559
imp 560 9
+ 454 551
+ 13 553
= 562 563
imp 564 9
all 565
imp 566 9
imp 567 9
all 568
imp 569 9
imp 570 9
imp 561 571
imp 572 9
imp 573 9
imp 549 574
imp 575 9
imp 431 576
imp 416 577
imp 400 578
imp 385 579
imp 542 580
all 581
all 582
all 583
all 584
all 585
* 362 32
s 587
= 4 588
imp 589 9
all 590
imp 591 9
* 3 588
+ 593 1
= 39 594
imp 595 9
all 596
imp 597 9
imp 598 9
imp 592 599
imp 600 9
* 362 5
s 602
= 170 603
imp 604 9
all 605
imp 606 9
* 3 603
+ 608 0
= 13 609
imp 610 9
all 611
imp 612 9
imp 613 9
imp 607 614
imp 615 9
imp 616 9
imp 601 617
imp 618 9
imp 619 9
imp 586 620
imp 621 9
imp 622 9
imp 361 623
imp 624 9
imp 625 9
imp 349 626
imp 627 9
imp 628 9
all 629
imp 630 9
imp 631 9
all 632
imp 633 9
imp 634 9
all 635
imp 636 9
imp 637 9
all 638
imp 639 9
imp 640 9
imp 538 641
imp 534 642
all 643
imp 644 9
imp 530 645
imp 646 9
imp 334 647
imp 299 648
imp 163 649
imp 146 650
imp 144 651
imp 103 652
all 653
all 654
all 655
all 656
all 657
all 658"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl Replay.paProof.2.2 LLOrderHalfLinked.paProof.2.2)
    (Derives.app rfl LLOrderProjectionLinked.paProof.2.2 LLOrderLeastLinked.paProof.2.2)
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.LucasOrderFormal
#print axioms Peanlib.LucasOrderFormal.fullTargetExact
#print axioms Peanlib.LucasOrderFormal.fullDerivation
#print axioms Peanlib.LucasOrderFormal.fullPA
#print axioms Peanlib.LucasOrderFormal.exportedNegative
