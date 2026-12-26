import Replay
import BernRowTotalLinked
import BernFoldTotalFormal
namespace Peanlib.BernRowTotalFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (BernRowTotalLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
s 3
s 5
+ 6 1
* 5 0
s 8
= 7 9
bot
imp 10 11
all 12
imp 13 11
v n2
* 1 9
+ 16 5
= 15 17
imp 18 11
all 19
imp 20 11
imp 21 11
imp 14 22
imp 23 11
s 15
+ 25 1
v n10
s 27
= 26 28
imp 29 11
all 30
imp 31 11
s 0
+ 33 1
v n3
* 25 35
s 36
= 34 37
imp 38 11
all 39
imp 40 11
v n4
* 1 37
+ 43 0
= 42 44
imp 45 11
all 46
imp 47 11
imp 48 11
imp 41 49
imp 50 11
* 25 0
s 52
+ 53 1
s 25
* 55 35
s 56
= 54 57
imp 58 11
all 59
imp 60 11
* 1 57
+ 62 52
= 42 63
imp 64 11
all 65
imp 66 11
imp 67 11
imp 61 68
imp 69 11
imp 51 70
imp 32 71
all 72
all 73
v n5
s 75
+ 76 1
v n8
s 78
s 79
* 80 0
s 81
= 77 82
imp 83 11
all 84
imp 85 11
* 1 82
+ 87 75
= 15 88
imp 89 11
all 90
imp 91 11
imp 92 11
imp 86 93
imp 94 11
imp 95 11
imp 74 96
imp 97 11
imp 98 11
imp 24 99
imp 100 11
imp 101 11
all 102
imp 103 11
imp 104 11
all 105
imp 106 11
+ 5 1
= 108 9
imp 109 11
all 110
imp 111 11
+ 16 3
= 15 113
imp 114 11
all 115
imp 116 11
imp 117 11
imp 112 118
imp 119 11
s 42
+ 121 1
* 79 0
s 123
= 122 124
imp 125 11
all 126
imp 127 11
* 1 124
+ 129 42
= 15 130
imp 131 11
all 132
imp 133 11
imp 134 11
imp 128 135
imp 136 11
v n9
= 34 138
imp 139 11
all 140
imp 141 11
s 35
* 143 42
s 144
= 26 145
imp 146 11
all 147
imp 148 11
* 1 145
+ 150 15
= 75 151
imp 152 11
all 153
imp 154 11
imp 155 11
imp 149 156
imp 157 11
v n16
* 76 159
s 160
= 26 161
imp 162 11
all 163
imp 164 11
v n17
* 1 161
+ 167 15
= 166 168
imp 169 11
all 170
imp 171 11
imp 172 11
imp 165 173
imp 174 11
v n21
= 26 176
imp 177 11
all 178
imp 179 11
imp 180 71
all 181
all 182
v n6
s 184
+ 185 1
v n19
s 187
* 188 0
s 189
= 186 190
imp 191 11
all 192
imp 193 11
* 1 190
+ 195 184
= 15 196
imp 197 11
all 198
imp 199 11
imp 200 11
imp 194 201
imp 202 11
imp 203 11
imp 183 204
imp 205 11
imp 206 11
imp 24 207
imp 208 11
imp 209 11
all 210
imp 211 11
imp 212 11
all 213
imp 214 11
v n13
s 216
= 26 217
imp 218 11
all 219
imp 220 11
imp 221 71
all 222
all 223
v n11
s 225
s 226
* 227 0
s 228
= 77 229
imp 230 11
all 231
imp 232 11
* 1 229
+ 234 75
= 15 235
imp 236 11
all 237
imp 238 11
imp 239 11
imp 233 240
imp 241 11
imp 242 11
imp 224 243
imp 244 11
imp 245 11
imp 24 246
imp 247 11
imp 248 11
all 249
imp 250 11
imp 251 11
all 252
imp 253 11
= 15 3
= 0 3
imp 255 256
= 108 35
imp 258 11
all 259
imp 260 11
= 34 42
imp 262 11
all 263
imp 264 11
* 35 15
+ 266 1
= 267 42
imp 268 11
imp 265 269
imp 270 11
imp 271 11
all 272
imp 273 11
imp 261 274
imp 275 11
imp 257 276
imp 277 11
s 166
s 279
+ 280 1
= 281 138
imp 282 11
all 283
imp 284 11
= 1 3
imp 285 286
+ 138 1
= 288 279
imp 289 11
all 290
imp 291 11
v n12
+ 293 35
v n20
s 295
= 294 296
v n25
s 298
= 26 299
imp 300 11
all 301
imp 302 11
imp 303 71
all 304
all 305
v n23
s 307
s 308
* 309 0
s 310
= 77 311
imp 312 11
all 313
imp 314 11
* 1 311
+ 316 75
= 15 317
imp 318 11
all 319
imp 320 11
imp 321 11
imp 315 322
imp 323 11
imp 324 11
imp 306 325
imp 326 11
imp 327 11
imp 24 328
imp 329 11
imp 330 11
all 331
imp 332 11
imp 333 11
all 334
imp 335 11
= 26 166
imp 337 11
all 338
imp 339 11
imp 340 71
all 341
all 342
v n15
s 344
* 345 0
s 346
= 122 347
imp 348 11
all 349
imp 350 11
* 1 347
+ 352 42
= 15 353
imp 354 11
all 355
imp 356 11
imp 357 11
imp 351 358
imp 359 11
imp 360 11
imp 343 361
imp 362 11
imp 363 11
imp 24 364
imp 365 11
imp 366 11
all 367
imp 368 11
imp 369 11
all 370
imp 371 11
= 26 78
imp 373 11
all 374
imp 375 11
imp 376 71
all 377
all 378
+ 143 1
* 185 0
s 381
= 380 382
imp 383 11
all 384
imp 385 11
* 1 382
+ 387 35
= 15 388
imp 389 11
all 390
imp 391 11
imp 392 11
imp 386 393
imp 394 11
imp 395 11
imp 379 396
imp 397 11
imp 398 11
imp 24 399
imp 400 11
imp 401 11
all 402
imp 403 11
imp 404 11
all 405
imp 406 11
* 2 42
= 408 15
imp 409 11
imp 407 410
imp 411 11
imp 412 11
imp 372 413
imp 414 11
imp 415 11
imp 336 416
imp 417 11
imp 418 11
imp 297 419
imp 420 11
imp 421 11
all 422
imp 423 11
imp 424 11
all 425
imp 426 11
imp 427 11
all 428
imp 429 11
imp 430 11
all 431
imp 432 11
imp 292 433
imp 434 11
imp 287 435
imp 436 11
= 42 2
imp 438 11
imp 437 439
imp 440 11
imp 441 11
imp 278 442
imp 443 11
imp 444 11
imp 254 445
imp 446 11
imp 447 11
imp 215 448
imp 449 11
imp 450 11
all 451
imp 452 11
imp 453 11
all 454
imp 455 11
imp 456 11
all 457
imp 458 11
imp 459 11
all 460
imp 461 11
* 1 0
= 15 463
imp 464 11
imp 462 465
imp 466 11
imp 467 11
imp 175 468
imp 469 11
imp 470 11
all 471
imp 472 11
imp 473 11
all 474
imp 475 11
+ 15 0
s 477
+ 478 1
s 143
* 480 42
s 481
= 479 482
imp 483 11
all 484
imp 485 11
* 1 482
+ 487 477
= 75 488
imp 489 11
all 490
imp 491 11
imp 492 11
imp 486 493
imp 494 11
imp 495 11
imp 476 496
imp 497 11
imp 498 11
imp 158 499
imp 500 11
imp 501 11
all 502
imp 503 11
imp 504 11
all 505
imp 506 11
imp 142 507
all 508
imp 509 11
imp 137 510
imp 511 11
imp 512 11
imp 120 513
imp 514 11
imp 515 11
all 516
imp 517 11
imp 518 11
all 519
imp 520 11
= 380 124
imp 522 11
all 523
imp 524 11
+ 129 35
= 15 526
imp 527 11
all 528
imp 529 11
imp 530 11
imp 525 531
imp 532 11
v n14
* 76 534
s 535
= 26 536
imp 537 11
all 538
imp 539 11
* 1 536
+ 541 15
= 344 542
imp 543 11
all 544
imp 545 11
imp 546 11
imp 540 547
imp 548 11
imp 549 468
imp 550 11
imp 551 11
all 552
imp 553 11
imp 554 11
all 555
imp 556 11
imp 557 496
imp 558 11
imp 559 11
imp 158 560
imp 561 11
imp 562 11
all 563
imp 564 11
imp 565 11
all 566
imp 567 11
imp 142 568
all 569
imp 570 11
imp 533 571
imp 572 11
imp 573 11
imp 120 574
imp 575 11
imp 576 11
all 577
imp 578 11
imp 579 11
all 580
imp 581 11
+ 42 0
+ 15 1
+ 35 584
= 583 585
imp 586 11
imp 582 587
imp 588 11
imp 589 11
imp 521 590
imp 591 11
imp 592 11
imp 107 593
imp 594 11
imp 595 11
all 596
imp 597 11
imp 598 11
all 599
imp 600 11
imp 601 11
all 602
imp 603 11
imp 604 11
imp 4 605
imp 606 11
imp 607 11
all 608
imp 609 11
imp 610 11
all 611
imp 612 11
all 613
all 614
all 615
all 616
all 617"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernRowTotalLinked.target = (.imp Peanlib.BernFoldTotalFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.BernFoldTotalFormal.fullTarget fullTarget) := terminalExact ▸ BernRowTotalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.BernFoldTotalFormal.fullTarget)
    Peanlib.BernFoldTotalFormal.fullPA.2.1 h0 Peanlib.BernFoldTotalFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernRowTotalFormal
#print axioms Peanlib.BernRowTotalFormal.fullTargetExact
#print axioms Peanlib.BernRowTotalFormal.fullDerivation
#print axioms Peanlib.BernRowTotalFormal.fullPA
#print axioms Peanlib.BernRowTotalFormal.exportedNegative
