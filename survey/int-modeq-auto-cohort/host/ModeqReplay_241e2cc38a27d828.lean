import IntTrancheReplays

namespace Replay_modeq_auto_241e2cc38a27d828
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n7
v n3
v n5
* 1 2
v n2
v n4
* 4 5
+ 3 6
+ 0 7
v n6
v n1
* 4 10
v n0
* 1 12
+ 11 13
+ 9 14
+ 8 15
* 4 2
* 1 5
+ 17 18
+ 9 19
* 1 10
* 4 12
+ 21 22
+ 0 23
+ 20 24
= 16 25
bot
imp 26 27
all 28
imp 29 27
imp 30 27
all 31
imp 32 27
all 33
all 34
all 35
all 36
all 37
all 38"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 5 25
= 20 26
all 27
all 28
all 29
v n6
v n4
* 17 32
v n3
* 5 34
+ 33 35
+ 31 36
v n5
* 5 32
* 17 1
+ 39 40
+ 38 41
+ 37 42
* 17 34
+ 39 44
+ 38 45
* 5 1
+ 33 47
+ 31 48
+ 46 49
= 43 50
bot
imp 51 52
all 53
imp 54 52
v n7
* 34 38
+ 57 33
+ 56 58
* 17 5
* 34 1
+ 60 61
+ 31 62
+ 59 63
* 17 38
* 34 32
+ 65 66
+ 31 67
* 34 5
+ 69 40
+ 56 70
+ 68 71
= 64 72
imp 73 52
all 74
imp 75 52
imp 76 52
hyp
spec 77 34 78
* 1 17
+ 35 80
+ 38 81
* 1 34
* 5 17
+ 83 84
+ 32 85
+ 82 86
+ 86 82
= 87 88
spec 53 17 78
+ 37 46
= 91 1
+ 32 38
+ 35 93
+ 84 94
+ 83 95
+ 80 96
+ 46 37
= 1 98
= 98 1
+ 84 32
+ 83 101
+ 35 38
+ 80 103
+ 102 104
+ 44 38
+ 39 106
+ 33 31
+ 35 108
+ 107 109
= 110 1
+ 80 95
+ 83 112
+ 35 1
+ 39 114
+ 39 1
+ 35 116
= 115 117
+ 65 8
+ 65 1
+ 5 120
= 119 121
all 122
spec 29 83 78
spec 123 80 124
spec 118 95 125
+ 101 104
+ 83 127
+ 106 109
+ 39 129
= 130 116
= 129 1
+ 80 94
+ 84 133
+ 44 114
+ 44 1
+ 35 136
= 135 137
+ 66 8
+ 66 1
+ 5 140
= 139 141
all 142
spec 29 84 78
spec 143 80 144
spec 138 94 145
+ 32 104
+ 84 147
+ 38 109
+ 44 149
= 150 136
= 149 1
+ 32 103
+ 80 153
+ 38 108
+ 35 155
= 156 114
+ 33 1
+ 38 158
+ 38 1
+ 33 160
= 159 161
+ 31 8
+ 31 1
+ 5 164
= 163 165
all 166
spec 29 32 78
spec 167 35 168
spec 162 38 169
refl 154
law 171
subst 157 153 94 170 172
+ 38 114
+ 35 160
= 174 175
spec 167 80 168
spec 176 103 177
subst 152 154 133 173 178
refl 148
law 180
subst 151 147 133 179 181
+ 106 1
+ 44 160
= 183 184
+ 66 5
+ 186 1
= 187 139
all 188
spec 23 84 78
spec 189 32 190
spec 185 104 191
subst 132 148 134 182 192
subst 132 134 112 146 193
refl 128
law 195
subst 131 127 112 194 196
+ 107 1
+ 39 183
= 198 199
+ 65 5
+ 201 1
= 202 119
all 203
spec 23 83 78
spec 204 101 205
spec 200 104 206
subst 111 128 113 197 207
subst 111 113 97 126 208
+ 102 82
+ 107 37
= 211 198
= 37 1
+ 80 35
+ 38 214
+ 35 33
+ 31 216
= 217 1
+ 38 35
+ 80 219
+ 31 33
+ 35 221
= 222 114
+ 1 31
= 164 224
spec 15 38 78
spec 225 35 226
refl 220
law 228
subst 223 219 103 227 229
+ 31 114
+ 35 164
= 231 232
+ 56 8
+ 56 1
+ 5 235
= 234 236
all 237
spec 29 38 78
spec 238 80 239
spec 233 35 240
subst 218 220 104 230 241
= 37 164
+ 1 33
= 158 244
spec 15 35 78
spec 245 80 246
refl 82
law 248
subst 243 81 214 247 249
subst 213 215 104 242 250
refl 210
law 252
subst 212 82 104 251 253
+ 1 37
= 98 255
= 46 1
+ 32 84
+ 83 258
+ 38 44
+ 39 260
= 261 116
+ 1 38
= 160 263
spec 15 32 78
spec 264 84 265
refl 259
law 267
subst 262 258 101 266 268
+ 38 116
+ 39 160
= 270 271
spec 167 83 168
spec 272 84 273
subst 257 259 102 269 274
refl 88
law 276
subst 256 86 102 275 277
subst 100 210 105 254 278
subst 100 105 97 209 279
subst 99 88 97 280 277
+ 104 102
+ 109 107
= 283 1
+ 103 102
+ 80 285
+ 108 107
+ 35 287
= 288 114
= 287 1
+ 84 93
+ 83 291
+ 35 292
+ 38 31
+ 44 294
+ 39 295
+ 33 296
= 297 1
+ 35 291
+ 83 299
+ 33 295
+ 39 301
= 302 116
+ 33 136
+ 44 158
= 304 305
+ 57 8
+ 57 1
+ 5 308
= 307 309
all 310
spec 29 35 78
spec 311 84 312
spec 306 93 313
refl 300
law 315
subst 303 299 95 314 316
+ 33 116
+ 39 158
= 318 319
spec 311 83 312
spec 320 291 321
subst 298 300 96 317 322
+ 38 102
+ 35 324
+ 31 107
+ 33 326
= 327 158
= 326 1
+ 38 101
+ 83 330
+ 31 106
+ 39 332
= 333 116
= 332 1
+ 38 32
+ 84 336
+ 31 38
+ 44 338
= 339 136
spec 225 32 226
refl 337
law 342
subst 340 336 93 341 343
+ 31 136
+ 44 164
= 345 346
spec 238 84 239
spec 347 32 348
subst 335 337 291 344 349
refl 331
law 351
subst 334 330 291 350 352
+ 31 116
+ 39 164
= 354 355
spec 238 83 239
spec 356 101 357
subst 329 331 292 353 358
refl 325
law 360
subst 328 324 292 359 361
+ 108 1
+ 33 164
= 363 364
+ 57 5
+ 366 1
= 367 307
all 368
spec 23 35 78
spec 369 38 370
spec 365 102 371
subst 290 325 293 362 372
subst 290 293 96 323 373
refl 286
law 375
subst 289 285 96 374 376
+ 109 1
+ 35 363
= 378 379
+ 33 5
+ 381 1
+ 33 8
= 382 383
all 384
spec 23 80 78
spec 385 103 386
spec 380 102 387
subst 284 286 97 377 388
+ 104 86
+ 109 46
= 391 378
refl 390
law 393
subst 392 86 102 275 394
+ 1 46
= 91 396
refl 87
law 398
subst 397 82 104 251 399
subst 92 390 282 395 400
subst 92 282 97 389 401
subst 92 97 88 281 402
mp 89 90 403
intro 404
mp 55 79 405
intro 406
gen 407
gen 408
gen 409
gen 410
gen 411
gen 412
intro 413
+ 34 18
= 415 1
+ 34 17
+ 417 5
= 418 1
+ 5 17
+ 420 1
+ 17 34
+ 422 1
+ 34 1
+ 17 424
= 423 425
+ 34 5
+ 427 1
+ 34 8
= 428 429
all 430
spec 23 5 78
spec 431 17 432
spec 426 1 433
= 418 13
+ 1 34
= 424 436
spec 15 17 78
spec 437 5 438
refl 19
law 440
subst 435 18 420 439 441
subst 419 421 26 434 442
= 1 418
+ 417 1
+ 34 25
= 445 446
+ 32 5
+ 448 1
+ 32 8
= 449 450
all 451
spec 23 17 78
spec 452 5 453
spec 447 1 454
subst 444 19 20 455 441
subst 416 19 26 443 456
gen 457
gen 458
gen 459
mp 30 414 460
intro 461
s 1
+ 18 463
+ 5 463
+ 17 465
= 464 466
imp 21 467
all 468
+ 8 0
+ 1 0
+ 5 471
= 470 472
ind 21
+ 18 0
= 475 1
= 18 25
+ 5 0
= 1 478
add0 1
law 480
refl 471
law 482
subst 479 471 1 481 483
refl 8
law 485
subst 477 1 471 484 486
add0 8
law 488
subst 476 8 472 487 489
mp 473 474 490
+ 417 6
= 492 1
s 19
s 418
= 495 1
s 20
s 415
= 498 1
+ 17 9
s 18
+ 34 501
= 502 424
+ 17 6
= 1 504
addS 5 1
law 506
refl 465
law 508
subst 505 465 9 507 509
refl 500
law 511
subst 503 9 465 510 512
= 1 502
addS 17 8
law 515
subst 514 500 497 516 512
subst 499 500 466 513 517
= 495 463
refl 494
law 520
subst 519 19 20 78 521
subst 496 497 466 518 522
addS 18 1
law 524
subst 493 494 466 523 525
intro 526
gen 527
mp 469 491 528
gen 529
gen 530
mp 24 462 531
intro 532
+ 463 5
= 465 534
imp 14 535
all 536
= 471 2
ind 14
= 478 1
+ 0 5
= 1 541
spec 3 1 78
refl 2
law 544
subst 542 2 1 543 545
subst 540 1 2 546 481
mp 538 539 547
= 504 1
= 501 1
s 13
+ 6 17
= 1 552
spec 11 1 78
spec 10 5 554
refl 534
law 556
subst 553 534 551 555 557
= 501 463
refl 9
law 560
subst 559 8 13 78 561
subst 550 551 534 558 562
subst 549 9 534 563 507
intro 564
gen 565
mp 537 548 566
gen 567
mp 16 533 568
intro 569
+ 6 463
s 465
= 571 572
imp 10 573
all 574
+ 463 0
s 471
= 576 577
ind 10
+ 6 0
= 580 1
= 6 463
refl 463
law 583
subst 582 1 471 484 584
add0 463
law 586
subst 581 463 577 585 587
mp 578 579 588
s 17
+ 590 6
= 591 1
s 7
+ 590 5
s 594
= 595 1
s 9
s 501
= 598 463
refl 597
law 600
subst 599 9 465 510 601
= 595 463
refl 593
law 604
subst 603 7 9 78 605
subst 596 597 572 602 606
addS 6 1
law 608
subst 592 593 572 607 609
intro 610
gen 611
mp 575 589 612
gen 613
mp 12 570 614
intro 615
+ 0 463
= 617 463
imp 3 618
all 619
+ 0 0
= 621 0
ind 3
add0 0
law 624
mp 622 623 625
+ 0 6
= 627 1
s 2
s 541
= 630 463
refl 629
law 632
subst 631 2 1 78 633
addS 0 1
law 635
subst 628 629 463 634 636
intro 637
gen 638
mp 620 626 639
mp 4 616 640"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, ((((n0 + ((n4 * n2) + (n5 * n3))) + (n1 + ((n5 * n6) + (n4 * n7)))) = ((n1 + ((n5 * n2) + (n4 * n3))) + (n0 + ((n4 * n6) + (n5 * n7))))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n0 + ((n4 * n2) + (n5 * n3))) + (n1 + ((n5 * n6) + (n4 * n7)))) = ((n1 + ((n5 * n2) + (n4 * n3))) + (n0 + ((n4 * n6) + (n5 * n7))))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_modeq_auto_241e2cc38a27d828
