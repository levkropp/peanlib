import Replay
import BernTraceLinked
import BernRowTotalFormal
import BernRowFFormal
namespace Peanlib.BernTraceFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (BernTraceLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n8
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
s 4
s 117
* 118 30
s 119
= 116 120
imp 121 6
all 122
imp 123 6
* 2 120
+ 125 40
= 10 126
imp 127 6
all 128
imp 129 6
imp 130 6
imp 124 131
imp 132 6
imp 133 6
imp 114 134
imp 135 6
imp 136 6
imp 70 137
imp 138 6
imp 139 6
all 140
imp 141 6
imp 142 6
all 143
imp 144 6
+ 53 2
= 146 57
imp 147 6
all 148
imp 149 6
+ 62 51
= 10 151
imp 152 6
all 153
imp 154 6
imp 155 6
imp 150 156
imp 157 6
s 33
+ 159 2
* 117 30
s 161
= 160 162
imp 163 6
all 164
imp 165 6
* 2 162
+ 167 33
= 10 168
imp 169 6
all 170
imp 171 6
imp 172 6
imp 166 173
imp 174 6
v n9
= 32 176
imp 177 6
all 178
imp 179 6
= 12 35
imp 181 6
all 182
imp 183 6
+ 41 10
= 40 185
imp 186 6
all 187
imp 188 6
imp 189 6
imp 184 190
imp 191 6
v n16
* 115 193
s 194
= 12 195
imp 196 6
all 197
imp 198 6
v n17
* 2 195
+ 201 10
= 200 202
imp 203 6
all 204
imp 205 6
imp 206 6
imp 199 207
imp 208 6
v n21
= 12 210
imp 211 6
all 212
imp 213 6
imp 214 111
all 215
all 216
s 13
+ 218 2
v n19
s 220
* 221 30
s 222
= 219 223
imp 224 6
all 225
imp 226 6
* 2 223
+ 228 13
= 10 229
imp 230 6
all 231
imp 232 6
imp 233 6
imp 227 234
imp 235 6
imp 236 6
imp 217 237
imp 238 6
imp 239 6
imp 70 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
v n13
s 249
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 146 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 200
s 312
+ 313 2
= 314 176
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 176 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 200
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 160 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 4
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 218 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 248 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 209 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 192 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 180 539
all 540
imp 541 6
imp 175 542
imp 543 6
imp 544 6
imp 158 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 162
imp 554 6
all 555
imp 556 6
+ 167 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 192 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 180 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 158 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 145 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
imp 636 6
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
imp 645 6
all 646
imp 647 6
imp 648 6
all 649
imp 650 6
imp 651 6
all 652
imp 653 6
imp 654 6
all 655
imp 656 6
all 657"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernTraceLinked.target = (.imp Peanlib.BernRowTotalFormal.fullTarget (.imp Peanlib.BernRowFFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.BernRowTotalFormal.fullTarget (.imp Peanlib.BernRowFFormal.fullTarget fullTarget)) := terminalExact ▸ BernTraceLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.BernRowTotalFormal.fullTarget)
    Peanlib.BernRowTotalFormal.fullPA.2.1 h0 Peanlib.BernRowTotalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.BernRowFFormal.fullTarget)
    Peanlib.BernRowFFormal.fullPA.2.1 h1 Peanlib.BernRowFFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernTraceFormal
#print axioms Peanlib.BernTraceFormal.fullTargetExact
#print axioms Peanlib.BernTraceFormal.fullDerivation
#print axioms Peanlib.BernTraceFormal.fullPA
#print axioms Peanlib.BernTraceFormal.exportedNegative
