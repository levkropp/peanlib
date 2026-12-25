import IntMoreReplays

namespace Replay_enatc_addstrict_d30e173b4cdd
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
s 9
+ 10 1
v n1
= 11 12
imp 13 5
all 14
imp 15 5
+ 0 9
s 17
+ 18 1
+ 3 12
= 19 20
imp 21 5
all 22
imp 23 5
imp 16 24
imp 8 25
all 26
all 27
all 28
all 29"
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
v n4
+ 31 1
v n3
= 32 33
bot
imp 34 35
all 36
hyp
v n5
+ 39 33
s 40
+ 41 1
+ 31 17
= 42 43
imp 44 35
all 45
imp 46 35
s 33
+ 48 1
= 49 17
imp 50 35
all 51
v n6
+ 53 31
s 54
+ 55 1
= 56 40
imp 57 35
all 58
imp 59 35
+ 41 8
= 61 43
spec 58 8 38
+ 55 18
= 64 1
+ 39 5
+ 66 49
+ 53 17
s 31
+ 69 5
+ 68 70
= 71 1
+ 31 49
+ 39 70
+ 39 1
= 74 75
refl 73
law 77
subst 76 49 17 38 78
+ 1 70
= 71 80
refl 67
law 82
subst 81 66 31 38 83
subst 72 73 43 79 84
s 0
+ 33 39
+ 5 87
+ 1 88
+ 86 89
= 1 71
+ 5 39
+ 1 33
+ 86 93
+ 92 94
+ 17 53
+ 5 31
+ 86 97
+ 96 98
= 99 1
+ 1 87
+ 86 101
+ 5 102
+ 31 53
+ 5 104
+ 86 105
+ 17 106
= 107 1
+ 5 101
+ 86 109
+ 17 105
+ 86 111
+ 86 1
= 112 113
+ 33 8
+ 33 1
+ 5 116
= 115 117
all 118
spec 29 5 38
spec 119 1 120
spec 27 87 121
refl 110
law 123
subst 114 109 89 122 124
+ 17 113
+ 86 25
= 126 127
spec 119 86 120
spec 128 101 129
subst 108 110 90 125 130
+ 39 94
+ 5 132
+ 53 98
+ 17 134
= 135 25
= 134 1
+ 39 93
+ 86 138
+ 53 97
+ 86 140
= 141 113
= 140 1
+ 1 40
+ 5 54
= 145 8
+ 53 1
+ 1 53
= 147 148
spec 15 39 38
spec 149 33 150
refl 144
law 152
subst 146 40 87 151 153
+ 53 8
+ 5 147
= 155 156
v n7
+ 158 8
+ 158 1
+ 5 160
= 159 161
all 162
spec 29 39 38
spec 163 1 164
spec 157 33 165
subst 143 144 101 154 166
refl 139
law 168
subst 142 138 101 167 169
+ 53 113
+ 86 147
= 171 172
spec 163 86 164
spec 173 93 174
subst 137 139 102 170 175
refl 133
law 177
subst 136 132 102 176 178
+ 96 1
+ 17 147
= 180 181
+ 33 5
+ 183 1
= 184 115
all 185
spec 23 5 38
spec 186 39 187
spec 182 94 188
subst 100 133 103 179 189
subst 100 103 90 131 190
+ 92 49
+ 96 70
= 193 180
= 70 1
+ 86 33
+ 196 1
+ 86 31
+ 198 5
= 199 1
+ 86 116
+ 31 5
+ 86 202
= 203 113
+ 1 31
= 32 205
spec 15 33 38
spec 206 1 207
refl 201
law 209
subst 204 116 93 208 210
+ 198 1
+ 86 32
= 212 213
+ 86 5
+ 215 1
+ 86 8
= 216 217
all 218
spec 23 86 38
spec 219 33 220
spec 214 1 221
subst 200 201 94 211 222
= 70 13
= 69 1
+ 33 86
spec 206 86 207
+ 31 86
= 1 228
= 228 1
+ 33 0
s 231
+ 31 0
s 233
s 1
= 234 235
add0 33
law 237
refl 232
law 239
subst 236 231 33 238 240
addS 33 0
law 242
subst 230 232 48 241 243
refl 226
law 245
subst 229 226 48 244 246
subst 225 226 196 227 247
refl 49
law 249
subst 224 48 196 248 250
subst 195 197 94 223 251
refl 192
law 253
subst 194 49 94 252 254
spec 149 5 150
subst 81 66 92 256 83
subst 72 192 95 255 257
subst 72 95 90 191 258
subst 91 67 90 259 83
+ 86 87
+ 261 13
+ 86 104
+ 5 17
+ 263 264
= 265 1
+ 87 13
+ 86 267
+ 104 264
+ 86 269
= 270 113
= 269 1
+ 1 92
+ 33 273
+ 5 96
+ 31 275
= 276 1
+ 33 92
+ 1 278
+ 31 96
+ 5 280
= 281 8
+ 31 25
+ 17 32
= 283 284
+ 39 8
+ 5 75
= 286 287
all 288
spec 29 33 38
spec 289 5 290
spec 285 39 291
refl 279
law 293
subst 282 278 88 292 294
+ 31 8
+ 5 32
= 296 297
spec 289 1 290
spec 298 92 299
subst 277 279 89 295 300
+ 39 13
+ 33 302
+ 53 264
+ 31 304
= 305 32
= 304 1
+ 1 66
+ 5 68
= 309 8
refl 308
law 311
subst 310 66 92 256 312
spec 157 5 165
subst 307 308 273 313 314
refl 303
law 316
subst 306 302 273 315 317
+ 104 1
+ 31 147
= 319 320
+ 66 1
= 322 286
all 323
spec 23 33 38
spec 324 39 325
spec 321 13 326
subst 272 303 274 318 327
subst 272 274 89 301 328
refl 268
law 330
subst 271 267 89 329 331
+ 263 1
+ 86 319
= 333 334
spec 219 87 220
spec 335 13 336
subst 266 268 90 332 337
+ 261 8
+ 263 18
= 340 333
+ 1 17
= 25 342
spec 15 5 38
spec 343 1 344
refl 339
law 346
subst 341 8 13 345 347
+ 1 18
= 64 349
= 55 1
+ 87 86
+ 104 86
= 353 1
+ 86 39
+ 33 355
+ 31 113
= 357 213
spec 289 86 290
spec 358 39 359
+ 39 86
+ 33 361
+ 53 86
+ 31 363
= 364 32
spec 149 86 150
refl 362
law 367
subst 365 361 355 366 368
spec 321 86 326
subst 354 362 356 369 370
subst 354 356 261 360 371
s 87
= 1 353
+ 87 0
s 375
+ 104 0
s 377
= 378 235
add0 87
law 380
refl 376
law 382
subst 379 375 87 381 383
addS 87 0
law 385
subst 354 376 373 384 386
refl 352
law 388
subst 374 352 373 387 389
= 55 235
refl 41
law 392
subst 391 40 87 151 393
subst 351 373 352 390 394
subst 351 352 261 372 395
refl 61
law 397
subst 350 41 261 396 398
subst 65 339 262 348 399
subst 65 262 90 338 400
subst 65 90 67 260 401
subst 65 67 43 85 402
mp 62 63 403
intro 404
mp 60 38 405
intro 406
gen 407
mp 52 38 408
intro 409
dne 410
mp 47 38 411
intro 412
gen 413
mp 37 38 414
intro 415
dne 416
intro 417
intro 418
gen 419
gen 420
gen 421
gen 422
intro 423
+ 33 18
= 425 1
+ 33 17
+ 427 5
= 428 1
+ 264 1
+ 17 33
+ 431 1
+ 17 116
= 432 433
spec 186 17 187
spec 434 1 435
= 428 13
= 116 93
spec 15 17 38
spec 438 5 439
refl 19
law 441
subst 437 18 264 440 442
subst 429 430 26 436 443
= 1 428
+ 427 1
+ 33 25
= 446 447
+ 202 1
= 449 296
all 450
spec 23 17 38
spec 451 5 452
spec 448 1 453
subst 445 19 20 454 442
subst 426 19 26 444 455
gen 456
gen 457
gen 458
mp 30 424 459
intro 460
+ 18 235
+ 5 235
+ 17 463
= 462 464
imp 21 465
all 466
+ 8 0
+ 1 0
+ 5 469
= 468 470
ind 21
+ 18 0
= 473 1
= 18 25
+ 5 0
= 1 476
add0 1
law 478
refl 469
law 480
subst 477 469 1 479 481
refl 8
law 483
subst 475 1 469 482 484
add0 8
law 486
subst 474 8 470 485 487
mp 471 472 488
+ 427 6
= 490 1
s 19
s 428
= 493 1
s 20
s 425
= 496 1
+ 17 9
s 18
+ 33 499
= 500 116
+ 17 6
= 1 502
addS 5 1
law 504
refl 463
law 506
subst 503 463 9 505 507
refl 498
law 509
subst 501 9 463 508 510
= 1 500
addS 17 8
law 513
subst 512 498 495 514 510
subst 497 498 464 511 515
= 493 235
refl 492
law 518
subst 517 19 20 38 519
subst 494 495 464 516 520
addS 18 1
law 522
subst 491 492 464 521 523
intro 524
gen 525
mp 467 489 526
gen 527
gen 528
mp 24 461 529
intro 530
+ 235 5
= 463 532
imp 14 533
all 534
= 469 2
ind 14
= 476 1
+ 0 5
= 1 539
spec 3 1 38
refl 2
law 542
subst 540 2 1 541 543
subst 538 1 2 544 479
mp 536 537 545
= 502 1
= 499 1
s 13
+ 6 17
= 1 550
spec 11 1 38
spec 10 5 552
refl 532
law 554
subst 551 532 549 553 555
= 499 235
refl 9
law 558
subst 557 8 13 38 559
subst 548 549 532 556 560
subst 547 9 532 561 505
intro 562
gen 563
mp 535 546 564
gen 565
mp 16 531 566
intro 567
+ 6 235
s 463
= 569 570
imp 10 571
all 572
+ 235 0
s 469
= 574 575
ind 10
+ 6 0
= 578 1
= 6 235
refl 235
law 581
subst 580 1 469 482 582
add0 235
law 584
subst 579 235 575 583 585
mp 576 577 586
s 17
+ 588 6
= 589 1
s 7
+ 588 5
s 592
= 593 1
s 9
s 499
= 596 235
refl 595
law 598
subst 597 9 463 508 599
= 593 235
refl 591
law 602
subst 601 7 9 38 603
subst 594 595 570 600 604
addS 6 1
law 606
subst 590 591 570 605 607
intro 608
gen 609
mp 573 587 610
gen 611
mp 12 568 612
intro 613
+ 0 235
= 615 235
imp 3 616
all 617
+ 0 0
= 619 0
ind 3
add0 0
law 622
mp 620 621 623
+ 0 6
= 625 1
s 2
s 539
= 628 235
refl 627
law 630
subst 629 2 1 38 631
addS 0 1
law 633
subst 626 627 235 632 634
intro 635
gen 636
mp 618 624 637
mp 4 614 638"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n0 + n2)) + n4) = (n1 + n3)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ (n0 + n2)) + n4) = (n1 + n3))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_enatc_addstrict_d30e173b4cdd
