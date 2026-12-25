import IntMoreReplays

namespace Replay_parity_auto_b08834f2b77d044a
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
s 0
v n0
+ 1 2
z
s 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
= 2 4
imp 12 8
= 2 5
imp 13 14
imp 11 15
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
= 1 0
bot
imp 38 39
s 1
= 5 41
imp 42 39
all 43
imp 44 39
imp 40 45
all 46
= 8 0
imp 48 38
all 49
all 50
s 0
s 52
= 7 53
imp 54 39
all 55
hyp
= 5 52
= 17 41
imp 59 39
all 60
= 5 0
imp 62 39
spec 46 5 57
mp 63 64 57
= 17 52
+ 53 8
+ 53 0
= 67 68
v n3
= 70 1
= 41 52
= 1 5
= 25 0
imp 74 38
spec 50 5 57
spec 75 1 76
+ 1 18
+ 1 0
= 78 79
= 18 0
imp 80 81
+ 70 17
+ 1 83
= 84 13
= 83 5
imp 85 86
all 87
spec 36 8 57
spec 88 0 89
spec 82 53 90
mp 69 91 57
mp 48 77 92
refl 1
law 94
subst 73 1 0 93 95
refl 52
law 97
subst 72 0 1 96 98
subst 71 41 52 99 57
intro 100
+ 53 18
= 102 1
s 41
+ 104 5
s 6
+ 106 17
= 107 1
= 53 1
+ 52 52
= 1 68
= 68 1
+ 110 0
add0 110
law 114
= 68 79
= 1 110
= 110 1
+ 52 0
s 119
= 120 41
add0 52
law 122
refl 120
law 124
subst 121 119 52 123 125
addS 52 0
law 127
subst 118 120 53 126 128
refl 110
law 130
subst 117 110 53 129 131
refl 68
law 133
subst 116 53 110 132 134
subst 112 113 110 115 135
subst 111 68 110 136 134
subst 109 110 68 137 132
+ 41 17
= 139 53
= 1 6
= 1 70
refl 17
law 143
subst 142 17 41 57 144
refl 41
law 146
subst 141 41 17 145 147
subst 140 17 41 148 57
subst 108 53 68 138 149
+ 52 13
+ 52 151
= 1 107
+ 52 1
+ 52 154
+ 155 5
+ 52 5
+ 52 157
+ 158 17
= 159 1
+ 154 5
+ 52 161
+ 157 17
+ 52 163
= 164 154
+ 157 1
+ 52 8
= 166 167
all 168
spec 23 52 57
spec 169 1 170
spec 168 5 171
refl 162
law 173
subst 165 161 151 172 174
+ 158 1
+ 52 166
= 176 177
spec 169 154 170
spec 178 5 179
subst 160 162 152 175 180
= 107 32
= 106 1
+ 154 52
+ 157 52
= 185 1
+ 1 52
+ 52 187
+ 5 52
+ 52 189
= 190 154
spec 15 1 57
spec 14 52 192
refl 188
law 194
subst 191 187 154 193 195
spec 168 52 171
subst 186 188 155 196 197
s 154
= 1 185
+ 154 0
s 201
+ 157 0
s 203
= 204 41
add0 154
law 206
refl 202
law 208
subst 205 201 154 207 209
addS 154 0
law 211
subst 186 202 199 210 212
refl 184
law 214
subst 200 184 199 213 215
= 106 41
= 6 1
= 1 189
= 189 1
s 79
+ 5 0
s 222
= 223 41
add0 1
law 225
refl 221
law 227
subst 224 79 1 226 228
addS 1 0
law 230
subst 220 221 41 229 231
refl 187
law 233
subst 219 187 41 232 234
subst 218 187 154 193 235
refl 104
law 237
subst 217 41 154 236 238
subst 183 199 184 216 239
subst 183 184 155 198 240
refl 105
law 242
subst 182 104 155 241 243
subst 108 156 152 181 244
subst 153 105 152 245 243
+ 110 13
+ 110 1
= 248 155
spec 169 52 170
spec 249 13 250
+ 110 8
+ 110 18
= 253 248
= 25 32
spec 15 5 57
spec 255 1 256
refl 252
law 258
subst 254 8 13 257 259
= 102 78
refl 67
law 262
subst 261 53 110 132 263
subst 103 252 247 260 264
subst 103 247 152 251 265
subst 103 152 105 246 266
subst 103 105 68 150 267
mp 69 101 268
mp 66 57 269
intro 270
gen 271
mp 61 65 272
intro 273
dne 274
mp 58 57 275
intro 276
gen 277
mp 56 57 278
intro 279
dne 280
intro 281
intro 282
gen 283
intro 284
+ 5 41
= 286 0
= 41 0
imp 287 288
imp 49 289
all 290
= 79 0
= 0 0
imp 292 293
ind 49
refl 0
law 296
intro 297
mp 294 295 298
= 9 0
nz 8
law 301
s 18
= 303 1
+ 17 6
= 1 305
addS 5 1
law 307
refl 286
law 309
subst 306 286 9 308 310
subst 304 286 0 57 311
mp 300 302 312
intro 313
dne 314
intro 315
intro 316
gen 317
mp 291 299 318
gen 319
mp 51 285 320
intro 321
imp 288 39
= 6 41
imp 324 39
all 325
imp 326 39
imp 323 327
imp 46 328
all 329
imp 293 39
= 0 41
imp 332 39
all 333
imp 334 39
imp 331 335
ind 46
mp 293 57 297
intro 338
dne 339
intro 340
mp 336 337 341
= 41 41
spec 325 1 57
mp 343 344 147
intro 345
intro 346
intro 347
gen 348
mp 330 342 349
mp 47 322 350
intro 351
+ 70 1
= 353 25
= 70 17
imp 354 355
v n4
+ 357 1
= 358 8
= 357 5
imp 359 360
all 361
spec 30 17 57
spec 362 5 363
spec 356 1 364
+ 70 5
= 366 1
+ 5 70
= 368 1
spec 14 5 192
subst 369 13 8 370 57
+ 1 70
= 353 372
spec 15 17 57
spec 373 1 374
subst 367 32 8 371 375
mp 26 365 376
intro 377
gen 378
gen 379
gen 380
mp 37 352 381
intro 382
+ 17 41
= 384 286
imp 385 27
imp 28 386
all 387
= 222 79
= 5 1
imp 389 390
ind 28
= 17 1
+ 17 0
= 394 1
subst 395 79 1 226 57
= 1 394
add0 5
law 398
refl 222
law 400
subst 397 222 5 399 401
subst 393 222 1 396 402
intro 403
mp 391 392 404
s 25
= 406 9
inj 25 8
law 408
s 366
= 410 1
+ 70 6
= 412 1
subst 413 286 9 308 57
= 1 412
addS 17 1
law 416
refl 384
law 418
subst 415 384 406 417 419
subst 411 384 9 414 420
mp 407 409 421
mp 26 57 422
intro 423
intro 424
gen 425
mp 388 405 426
gen 427
gen 428
mp 31 383 429
intro 430
+ 18 41
+ 17 286
= 432 433
imp 21 434
all 435
+ 8 0
+ 5 79
= 437 438
ind 21
+ 18 0
= 441 1
= 18 25
= 1 222
refl 79
law 445
subst 444 79 1 226 446
refl 8
law 448
subst 443 1 79 447 449
add0 8
law 451
subst 442 8 438 450 452
mp 439 440 453
+ 83 6
= 455 1
s 19
+ 83 5
s 458
= 459 1
s 20
+ 70 18
s 462
= 463 1
+ 17 9
+ 70 303
= 466 353
refl 465
law 468
subst 467 9 286 311 469
= 1 466
addS 17 8
law 472
subst 471 465 461 473 469
subst 464 465 433 470 474
= 459 41
refl 457
law 477
subst 476 19 20 57 478
subst 460 461 433 475 479
addS 18 1
law 481
subst 456 457 433 480 482
intro 483
gen 484
mp 436 454 485
gen 486
gen 487
mp 24 431 488
intro 489
+ 41 5
= 286 491
imp 14 492
all 493
= 79 2
ind 14
= 222 1
+ 0 5
= 1 498
spec 3 1 57
refl 2
law 501
subst 499 2 1 500 502
subst 497 1 2 503 226
mp 495 496 504
= 305 1
s 13
+ 6 17
= 1 508
spec 11 1 57
spec 10 5 510
refl 491
law 512
subst 509 491 507 511 513
= 303 41
refl 9
law 516
subst 515 8 13 57 517
subst 304 507 491 514 518
subst 506 9 491 519 308
intro 520
gen 521
mp 494 505 522
gen 523
mp 16 490 524
intro 525
+ 6 41
s 286
= 527 528
imp 10 529
all 530
+ 41 0
= 532 221
ind 10
+ 6 0
= 535 1
subst 324 1 79 447 147
add0 41
law 538
subst 536 41 221 537 539
mp 533 534 540
s 17
+ 542 6
= 543 1
s 7
+ 542 5
s 546
= 547 1
s 9
s 303
= 550 41
refl 549
law 552
subst 551 9 286 311 553
= 547 41
refl 545
law 556
subst 555 7 9 57 557
subst 548 549 528 554 558
addS 6 1
law 560
subst 544 545 528 559 561
intro 562
gen 563
mp 531 541 564
gen 565
mp 12 526 566
intro 567
+ 0 41
= 569 41
imp 3 570
all 571
+ 0 0
= 573 0
ind 3
add0 0
law 576
mp 574 575 577
+ 0 6
= 579 1
s 2
s 498
= 582 41
refl 581
law 584
subst 583 2 1 57 585
addS 0 1
law 587
subst 580 581 41 586 588
intro 589
gen 590
mp 572 578 591
mp 4 568 592"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_parity_auto_b08834f2b77d044a
