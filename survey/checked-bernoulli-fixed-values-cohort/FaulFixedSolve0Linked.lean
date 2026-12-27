import Replay

namespace FaulFixedSolve0Linked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n1
* 1 2
+ 0 3
v n0
* 1 5
+ 0 6
v n2
* 1 8
+ 7 9
= 4 10
+ 5 8
= 2 12
imp 11 13
all 14
all 15
all 16"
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
= 25 8
= 17 5
imp 26 27
all 28
all 29
all 30
+ 1 17
= 32 13
imp 33 27
all 34
all 35
all 36
* 0 1
= 38 0
all 39
s 0
* 41 1
= 42 1
all 43
* 17 8
* 17 5
* 17 1
+ 46 47
= 45 48
all 49
all 50
all 51
= 17 1
* 41 5
* 0 17
+ 54 55
* 41 17
v n3
* 0 58
+ 57 59
= 60 1
+ 42 57
* 41 58
+ 54 63
= 64 1
+ 1 57
+ 5 63
= 67 8
hyp
spec 43 17 69
refl 66
law 71
subst 68 57 17 70 72
+ 1 63
= 64 74
spec 43 1 69
refl 62
law 77
subst 75 42 1 76 78
subst 65 66 32 73 79
+ 0 55
+ 81 56
+ 81 62
= 82 83
+ 1 60
+ 1 64
= 85 86
= 60 64
imp 87 88
v n4
* 0 90
+ 63 91
+ 1 92
= 93 13
= 92 5
imp 94 95
all 96
spec 36 56 69
spec 97 62 98
spec 89 81 99
+ 0 59
+ 101 60
= 102 1
+ 0 54
+ 0 57
= 105 1
* 41 104
* 41 105
= 108 1
+ 0 42
+ 110 57
* 41 111
+ 104 63
* 41 113
= 114 1
+ 101 64
= 1 116
= 116 1
+ 0 32
spec 3 32 69
+ 0 62
+ 0 64
= 122 2
refl 121
law 124
subst 123 62 32 80 125
= 116 86
= 101 1
+ 0 0
add0 0
law 130
= 101 2
spec 39 17 69
refl 81
law 134
subst 132 55 0 133 135
subst 128 129 0 131 136
refl 83
law 138
subst 127 81 0 137 139
subst 118 121 119 126 140
subst 118 119 32 120 141
subst 117 83 32 142 139
* 41 32
+ 5 58
* 41 145
= 146 1
* 41 8
+ 54 42
= 148 149
all 150
spec 51 41 69
spec 151 1 152
spec 150 17 153
subst 147 62 32 80 154
= 114 42
= 113 1
= 113 74
= 104 1
spec 3 1 69
= 104 2
refl 110
law 162
subst 161 42 1 76 163
subst 159 2 1 160 164
refl 111
law 166
subst 158 110 1 165 167
subst 157 66 32 73 168
refl 112
law 170
subst 156 111 32 169 171
subst 115 144 32 155 172
subst 115 32 83 143 173
= 108 42
refl 107
law 176
subst 175 104 111 69 177
subst 109 112 83 174 178
= 1 108
spec 43 5 69
+ 0 5
spec 3 5 69
= 105 2
refl 104
law 185
subst 184 54 5 181 186
subst 106 182 5 183 187
subst 175 104 5 188 177
subst 109 54 5 181 189
subst 180 107 5 190 177
subst 106 5 107 191 188
subst 106 107 83 179 192
= 1 105
subst 194 104 5 188 186
+ 0 56
+ 0 60
= 197 2
+ 5 0
add0 5
law 200
+ 5 55
+ 17 59
= 203 25
refl 202
law 205
subst 204 55 0 133 206
+ 1 59
= 60 208
refl 56
law 210
subst 209 54 5 181 211
subst 61 202 199 207 212
subst 61 199 5 201 213
refl 196
law 215
subst 198 56 5 214 216
= 102 85
refl 82
law 219
subst 218 81 0 137 220
subst 103 196 182 217 221
subst 103 182 5 183 222
subst 103 5 104 195 223
subst 103 104 83 193 224
mp 84 100 225
subst 61 62 32 80 226
= 1 60
subst 228 56 5 214 211
subst 53 56 32 227 229
intro 230
gen 231
gen 232
gen 233
intro 234
s 1
+ 5 236
* 17 237
* 17 236
+ 46 239
= 238 240
imp 49 241
all 242
+ 1 0
* 5 244
* 5 1
* 5 0
+ 246 247
= 245 248
ind 49
* 17 199
= 251 1
= 46 1
+ 246 0
+ 46 0
+ 46 1
= 255 256
* 17 0
= 1 258
mul0 5
law 260
refl 247
law 262
subst 259 247 0 261 263
refl 254
law 265
subst 257 0 247 264 266
= 1 255
add0 246
law 269
subst 268 254 246 270 266
subst 253 254 248 267 271
= 251 47
add0 1
law 274
refl 245
law 276
subst 273 244 1 275 277
subst 252 246 248 272 278
mp 249 250 279
+ 17 6
* 58 281
= 282 1
* 17 9
s 18
* 58 285
= 286 1
+ 45 17
* 58 18
+ 289 58
= 290 1
+ 48 17
* 58 17
* 58 5
+ 293 294
+ 295 58
= 296 1
+ 47 17
+ 46 298
+ 294 58
+ 293 300
+ 293 1
= 301 302
* 58 6
= 1 304
mulS 17 1
law 306
refl 239
law 308
subst 305 239 298 307 309
refl 299
law 311
subst 303 298 239 310 312
+ 295 1
+ 294 1
+ 293 315
= 314 316
* 90 58
+ 318 5
+ 319 1
+ 318 8
= 320 321
all 322
spec 23 46 69
spec 323 47 324
spec 317 17 325
subst 297 299 240 313 326
+ 1 58
= 290 328
refl 288
law 330
subst 329 45 48 69 331
subst 291 292 240 327 332
mulS 17 8
law 334
subst 287 288 240 333 335
* 58 1
= 282 337
addS 5 1
law 339
refl 238
law 341
subst 338 237 9 340 342
subst 283 284 240 336 343
intro 344
gen 345
mp 243 280 346
gen 347
gen 348
mp 52 235 349
intro 350
* 41 236
= 352 236
imp 43 353
all 354
* 41 0
= 356 0
ind 43
mul0 41
law 359
mp 357 358 360
* 41 6
= 362 1
+ 42 41
+ 54 41
= 365 1
+ 42 0
s 367
+ 54 0
s 369
= 370 1
s 42
s 54
= 373 236
refl 372
law 375
subst 374 42 1 69 376
= 370 236
add0 42
law 379
refl 368
law 381
subst 378 367 42 380 382
subst 371 372 236 377 383
addS 42 0
law 385
subst 366 368 236 384 386
mulS 41 1
law 388
subst 363 364 236 387 389
intro 390
gen 391
mp 355 361 392
mp 44 351 393
intro 394
* 0 236
= 396 0
imp 39 397
all 398
* 0 0
= 400 0
ind 39
mul0 0
law 403
mp 401 402 404
* 0 6
= 406 1
+ 38 0
* 0 5
+ 409 0
= 410 1
add0 38
law 412
subst 411 38 0 69 413
mulS 0 1
law 415
subst 407 408 0 414 416
intro 417
gen 418
mp 399 405 419
mp 40 395 420
intro 421
+ 58 1
= 423 25
= 58 17
imp 424 425
+ 90 1
= 427 8
= 90 5
imp 428 429
all 430
spec 30 17 69
spec 431 5 432
spec 426 1 433
+ 58 5
= 435 1
= 145 1
spec 15 1 69
spec 14 5 438
subst 437 13 8 439 69
= 423 328
spec 15 17 69
spec 441 1 442
subst 436 32 8 440 443
mp 26 434 444
intro 445
gen 446
gen 447
gen 448
mp 37 422 449
intro 450
+ 17 236
= 452 237
imp 453 27
imp 28 454
all 455
= 199 244
= 5 1
imp 457 458
ind 28
+ 17 0
= 461 1
subst 462 244 1 275 69
= 1 461
refl 199
law 465
subst 464 199 5 201 466
subst 53 199 1 463 467
intro 468
mp 459 460 469
s 25
= 471 9
inj 25 8
law 473
s 435
= 475 1
+ 58 6
= 477 1
subst 478 237 9 340 69
= 1 477
addS 17 1
law 481
refl 452
law 483
subst 480 452 471 482 484
subst 476 452 9 479 485
mp 472 474 486
mp 26 69 487
intro 488
intro 489
gen 490
mp 456 470 491
gen 492
gen 493
mp 31 451 494
intro 495
+ 18 236
+ 17 237
= 497 498
imp 21 499
all 500
+ 8 0
+ 5 244
= 502 503
ind 21
+ 18 0
= 506 1
= 18 25
= 1 199
refl 244
law 510
subst 509 244 1 275 511
refl 8
law 513
subst 508 1 244 512 514
add0 8
law 516
subst 507 8 503 515 517
mp 504 505 518
+ 58 17
+ 520 6
= 521 1
s 19
+ 520 5
s 524
= 525 1
s 20
+ 58 18
s 528
= 529 1
+ 17 9
+ 58 285
= 532 423
= 1 281
refl 237
law 535
subst 534 237 9 340 536
refl 531
law 538
subst 533 9 237 537 539
= 1 532
addS 17 8
law 542
subst 541 531 527 543 539
subst 530 531 498 540 544
= 525 236
refl 523
law 547
subst 546 19 20 69 548
subst 526 527 498 545 549
addS 18 1
law 551
subst 522 523 498 550 552
intro 553
gen 554
mp 501 519 555
gen 556
gen 557
mp 24 496 558
intro 559
+ 236 5
= 237 561
imp 14 562
all 563
= 244 2
ind 14
= 199 1
= 1 182
refl 2
law 569
subst 568 2 1 160 570
subst 567 1 2 571 275
mp 565 566 572
= 281 1
= 285 1
s 13
+ 6 17
= 1 577
spec 11 1 69
spec 10 5 579
refl 561
law 581
subst 578 561 576 580 582
= 285 236
refl 9
law 585
subst 584 8 13 69 586
subst 575 576 561 583 587
subst 574 9 561 588 340
intro 589
gen 590
mp 564 573 591
gen 592
mp 16 560 593
intro 594
+ 6 236
s 237
= 596 597
imp 10 598
all 599
+ 236 0
s 244
= 601 602
ind 10
+ 6 0
= 605 1
= 6 236
refl 236
law 608
subst 607 1 244 512 609
add0 236
law 611
subst 606 236 602 610 612
mp 603 604 613
s 17
+ 615 6
= 616 1
s 7
+ 615 5
s 619
= 620 1
s 9
s 285
= 623 236
refl 622
law 625
subst 624 9 237 537 626
= 620 236
refl 618
law 629
subst 628 7 9 69 630
subst 621 622 597 627 631
addS 6 1
law 633
subst 617 618 597 632 634
intro 635
gen 636
mp 600 614 637
gen 638
mp 12 595 639
intro 640
+ 0 236
= 642 236
imp 3 643
all 644
= 129 0
ind 3
mp 646 647 131
+ 0 6
= 649 1
s 2
s 182
= 652 236
refl 651
law 654
subst 653 2 1 69 655
addS 0 1
law 657
subst 650 651 236 656 658
intro 659
gen 660
mp 645 648 661
mp 4 641 662"
run_cmd PeanisMeta.Checked.install ``target ``certificate `FaulFixedSolve0Linked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((0 + ((Nat.succ 0) * n1)) = ((0 + ((Nat.succ 0) * n2)) + ((Nat.succ 0) * n0))) → (n1 = (n2 + n0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((0 + ((Nat.succ 0) * n1)) = ((0 + ((Nat.succ 0) * n2)) + ((Nat.succ 0) * n0))) → (n1 = (n2 + n0)))))) :=
  exportedNegative

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end FaulFixedSolve0Linked
