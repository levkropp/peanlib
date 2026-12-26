import Replay

namespace PellMinimumTerminalLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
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
v n6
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
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
= 24 0
imp 108 9
all 109
imp 110 9
* 5 25
s 112
+ 113 3
= 114 55
imp 115 9
all 116
imp 117 9
+ 60 112
= 39 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 118 124
imp 125 9
imp 48 126
imp 111 127
all 128
all 129
= 74 7
imp 131 9
all 132
imp 133 9
+ 14 32
= 13 135
imp 136 9
all 137
imp 138 9
imp 139 9
imp 134 140
imp 141 9
imp 142 9
imp 130 143
imp 144 9
imp 145 9
imp 22 146
imp 147 9
imp 148 9
all 149
imp 150 9
imp 151 9
all 152
imp 153 9
= 3 1
imp 154 155
all 156
all 157
= 24 49
imp 159 9
all 160
imp 161 9
v n8
* 5 163
s 164
+ 165 3
= 166 55
imp 167 9
all 168
imp 169 9
+ 60 164
= 39 171
imp 172 9
all 173
imp 174 9
imp 175 9
imp 170 176
imp 177 9
imp 48 178
imp 162 179
all 180
all 181
+ 75 3
v n5
s 184
* 185 5
s 186
= 183 187
imp 188 9
all 189
imp 190 9
* 3 187
+ 192 39
= 13 193
imp 194 9
all 195
imp 196 9
imp 197 9
imp 191 198
imp 199 9
imp 200 9
imp 182 201
imp 202 9
imp 203 9
imp 22 204
imp 205 9
imp 206 9
all 207
imp 208 9
imp 209 9
all 210
imp 211 9
s 49
= 24 213
imp 214 9
all 215
imp 216 9
imp 217 179
all 218
all 219
s 185
* 221 5
s 222
= 74 223
imp 224 9
all 225
imp 226 9
* 3 223
+ 228 32
= 13 229
imp 230 9
all 231
imp 232 9
imp 233 9
imp 227 234
imp 235 9
imp 236 9
imp 220 237
imp 238 9
imp 239 9
imp 22 240
imp 241 9
imp 242 9
all 243
imp 244 9
imp 245 9
all 246
imp 247 9
* 5 32
= 3 249
imp 248 250
imp 212 251
all 252
all 253
all 254
all 255
imp 256 9
imp 158 257
imp 258 9
imp 259 9
imp 107 260
imp 261 9
+ 1 3
= 263 13
imp 264 9
all 265
imp 266 9
* 3 3
= 13 268
imp 269 9
all 270
s 2
s 272
* 273 49
+ 274 2
* 275 275
* 275 276
* 275 277
s 278
= 24 279
imp 280 9
all 281
imp 282 9
* 5 272
s 284
+ 285 3
= 286 55
imp 287 9
all 288
imp 289 9
+ 60 284
= 39 291
imp 292 9
all 293
imp 294 9
imp 295 9
imp 290 296
imp 297 9
imp 48 298
imp 283 299
all 300
all 301
* 273 184
+ 303 2
* 304 304
* 304 305
* 304 306
s 307
s 308
* 309 5
s 310
= 74 311
imp 312 9
all 313
imp 314 9
* 3 311
+ 316 32
= 13 317
imp 318 9
all 319
imp 320 9
imp 321 9
imp 315 322
imp 323 9
imp 324 9
imp 302 325
imp 326 9
imp 327 9
imp 22 328
imp 329 9
imp 330 9
all 331
imp 332 9
imp 333 9
all 334
imp 335 9
= 24 184
imp 337 9
all 338
imp 339 9
s 273
+ 274 341
* 5 342
s 343
+ 344 3
= 345 55
imp 346 9
all 347
imp 348 9
+ 60 343
= 39 350
imp 351 9
all 352
imp 353 9
imp 354 9
imp 349 355
imp 356 9
imp 48 357
imp 340 358
all 359
all 360
* 73 5
s 362
= 183 363
imp 364 9
all 365
imp 366 9
* 3 363
+ 368 39
= 13 369
imp 370 9
all 371
imp 372 9
imp 373 9
imp 367 374
imp 375 9
imp 376 9
imp 361 377
imp 378 9
imp 379 9
imp 22 380
imp 381 9
imp 382 9
all 383
imp 384 9
imp 385 9
all 386
imp 387 9
imp 388 9
imp 336 389
imp 390 9
imp 391 9
all 392
imp 393 9
+ 13 3
* 39 39
* 2 39
+ 396 397
+ 398 2
* 32 32
* 399 400
= 395 401
imp 402 9
all 403
imp 404 9
+ 5 3
= 406 401
imp 407 9
all 408
imp 409 9
= 4 13
imp 411 9
all 412
imp 413 9
= 263 5
imp 415 9
all 416
imp 417 9
* 5 5
* 32 268
+ 420 1
= 419 421
imp 422 9
imp 418 423
imp 424 9
* 184 268
+ 426 1
= 419 427
imp 428 9
imp 418 429
imp 430 9
imp 431 9
all 432
imp 433 9
+ 32 3
= 435 5
imp 436 9
all 437
imp 438 9
imp 434 439
all 440
imp 441 9
imp 425 442
imp 443 9
imp 444 9
imp 414 445
imp 446 9
imp 447 9
imp 410 448
imp 449 9
imp 450 9
imp 405 451
imp 452 9
imp 453 9
all 454
imp 455 9
imp 456 9
all 457
imp 458 9
imp 394 459
imp 271 460
imp 267 461
all 462
all 463
* 13 268
+ 465 1
= 419 466
* 0 0
+ 419 468
* 13 0
* 0 3
+ 470 471
* 472 3
* 13 3
+ 468 474
* 475 0
+ 473 476
+ 469 477
+ 478 0
* 0 5
* 5 0
+ 480 481
* 475 3
* 472 0
+ 483 484
+ 482 485
+ 486 1
= 479 487
* 5 3
+ 489 468
* 3 0
+ 480 491
+ 490 492
+ 493 0
+ 471 481
* 3 5
+ 496 468
+ 495 497
+ 498 0
= 494 499
+ 474 468
* 501 0
+ 471 470
* 503 3
+ 502 504
+ 469 505
+ 506 0
* 503 0
* 501 3
+ 508 509
+ 482 510
+ 511 1
= 507 512
+ 481 471
+ 514 497
+ 515 0
+ 468 489
+ 517 492
+ 518 0
= 516 519
imp 520 9
imp 513 521
imp 522 9
imp 523 9
imp 500 524
imp 525 9
imp 526 9
imp 488 527
imp 528 9
imp 467 529
all 530
all 531
all 532
* 32 13
= 534 0
= 489 0
* 13 13
+ 400 537
* 39 3
+ 539 480
* 540 5
* 39 5
+ 471 542
* 543 3
+ 541 544
+ 538 545
+ 546 0
* 13 32
+ 548 534
* 543 5
* 540 3
+ 550 551
+ 549 552
+ 553 1
= 547 554
+ 32 13
* 556 556
* 406 406
* 39 558
+ 559 1
= 557 560
imp 555 561
imp 536 562
imp 535 563
all 564
all 565
all 566
all 567
all 568
imp 467 418
imp 414 570
all 571
all 572
all 573
imp 574 9
imp 569 575
imp 576 9
imp 577 9
imp 533 578
imp 579 9
imp 580 9
imp 464 581
imp 582 9
imp 583 9
imp 262 584
imp 585 9
imp 574 586
imp 569 587
imp 533 588
imp 464 589
imp 262 590"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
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
v n6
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
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
= 24 0
imp 108 9
all 109
imp 110 9
* 5 25
s 112
+ 113 3
= 114 55
imp 115 9
all 116
imp 117 9
+ 60 112
= 39 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 118 124
imp 125 9
imp 48 126
imp 111 127
all 128
all 129
= 74 7
imp 131 9
all 132
imp 133 9
+ 14 32
= 13 135
imp 136 9
all 137
imp 138 9
imp 139 9
imp 134 140
imp 141 9
imp 142 9
imp 130 143
imp 144 9
imp 145 9
imp 22 146
imp 147 9
imp 148 9
all 149
imp 150 9
imp 151 9
all 152
imp 153 9
= 3 1
imp 154 155
all 156
all 157
= 24 49
imp 159 9
all 160
imp 161 9
v n8
* 5 163
s 164
+ 165 3
= 166 55
imp 167 9
all 168
imp 169 9
+ 60 164
= 39 171
imp 172 9
all 173
imp 174 9
imp 175 9
imp 170 176
imp 177 9
imp 48 178
imp 162 179
all 180
all 181
+ 75 3
v n5
s 184
* 185 5
s 186
= 183 187
imp 188 9
all 189
imp 190 9
* 3 187
+ 192 39
= 13 193
imp 194 9
all 195
imp 196 9
imp 197 9
imp 191 198
imp 199 9
imp 200 9
imp 182 201
imp 202 9
imp 203 9
imp 22 204
imp 205 9
imp 206 9
all 207
imp 208 9
imp 209 9
all 210
imp 211 9
s 49
= 24 213
imp 214 9
all 215
imp 216 9
imp 217 179
all 218
all 219
s 185
* 221 5
s 222
= 74 223
imp 224 9
all 225
imp 226 9
* 3 223
+ 228 32
= 13 229
imp 230 9
all 231
imp 232 9
imp 233 9
imp 227 234
imp 235 9
imp 236 9
imp 220 237
imp 238 9
imp 239 9
imp 22 240
imp 241 9
imp 242 9
all 243
imp 244 9
imp 245 9
all 246
imp 247 9
* 5 32
= 3 249
imp 248 250
imp 212 251
all 252
all 253
all 254
all 255
imp 256 9
imp 158 257
imp 258 9
imp 259 9
imp 107 260
imp 261 9
imp 262 262
+ 1 3
= 264 13
imp 265 9
all 266
imp 267 9
* 3 3
= 13 269
imp 270 9
all 271
s 2
s 273
* 274 49
+ 275 2
* 276 276
* 276 277
* 276 278
s 279
= 24 280
imp 281 9
all 282
imp 283 9
* 5 273
s 285
+ 286 3
= 287 55
imp 288 9
all 289
imp 290 9
+ 60 285
= 39 292
imp 293 9
all 294
imp 295 9
imp 296 9
imp 291 297
imp 298 9
imp 48 299
imp 284 300
all 301
all 302
* 274 184
+ 304 2
* 305 305
* 305 306
* 305 307
s 308
s 309
* 310 5
s 311
= 74 312
imp 313 9
all 314
imp 315 9
* 3 312
+ 317 32
= 13 318
imp 319 9
all 320
imp 321 9
imp 322 9
imp 316 323
imp 324 9
imp 325 9
imp 303 326
imp 327 9
imp 328 9
imp 22 329
imp 330 9
imp 331 9
all 332
imp 333 9
imp 334 9
all 335
imp 336 9
= 24 184
imp 338 9
all 339
imp 340 9
s 274
+ 275 342
* 5 343
s 344
+ 345 3
= 346 55
imp 347 9
all 348
imp 349 9
+ 60 344
= 39 351
imp 352 9
all 353
imp 354 9
imp 355 9
imp 350 356
imp 357 9
imp 48 358
imp 341 359
all 360
all 361
* 73 5
s 363
= 183 364
imp 365 9
all 366
imp 367 9
* 3 364
+ 369 39
= 13 370
imp 371 9
all 372
imp 373 9
imp 374 9
imp 368 375
imp 376 9
imp 377 9
imp 362 378
imp 379 9
imp 380 9
imp 22 381
imp 382 9
imp 383 9
all 384
imp 385 9
imp 386 9
all 387
imp 388 9
imp 389 9
imp 337 390
imp 391 9
imp 392 9
all 393
imp 394 9
+ 13 3
* 39 39
* 2 39
+ 397 398
+ 399 2
* 32 32
* 400 401
= 396 402
imp 403 9
all 404
imp 405 9
+ 5 3
= 407 402
imp 408 9
all 409
imp 410 9
= 4 13
imp 412 9
all 413
imp 414 9
= 264 5
imp 416 9
all 417
imp 418 9
* 5 5
* 32 269
+ 421 1
= 420 422
imp 423 9
imp 419 424
imp 425 9
* 184 269
+ 427 1
= 420 428
imp 429 9
imp 419 430
imp 431 9
imp 432 9
all 433
imp 434 9
+ 32 3
= 436 5
imp 437 9
all 438
imp 439 9
imp 435 440
all 441
imp 442 9
imp 426 443
imp 444 9
imp 445 9
imp 415 446
imp 447 9
imp 448 9
imp 411 449
imp 450 9
imp 451 9
imp 406 452
imp 453 9
imp 454 9
all 455
imp 456 9
imp 457 9
all 458
imp 459 9
imp 395 460
imp 272 461
imp 268 462
all 463
all 464
imp 465 465
* 13 269
+ 467 1
= 420 468
* 0 0
+ 420 470
* 13 0
* 0 3
+ 472 473
* 474 3
* 13 3
+ 470 476
* 477 0
+ 475 478
+ 471 479
+ 480 0
* 0 5
* 5 0
+ 482 483
* 477 3
* 474 0
+ 485 486
+ 484 487
+ 488 1
= 481 489
* 5 3
+ 491 470
* 3 0
+ 482 493
+ 492 494
+ 495 0
+ 473 483
* 3 5
+ 498 470
+ 497 499
+ 500 0
= 496 501
+ 476 470
* 503 0
+ 473 472
* 505 3
+ 504 506
+ 471 507
+ 508 0
* 505 0
* 503 3
+ 510 511
+ 484 512
+ 513 1
= 509 514
+ 483 473
+ 516 499
+ 517 0
+ 470 491
+ 519 494
+ 520 0
= 518 521
imp 522 9
imp 515 523
imp 524 9
imp 525 9
imp 502 526
imp 527 9
imp 528 9
imp 490 529
imp 530 9
imp 469 531
all 532
all 533
all 534
imp 535 535
* 32 13
= 537 0
= 491 0
* 13 13
+ 401 540
* 39 3
+ 542 482
* 543 5
* 39 5
+ 473 545
* 546 3
+ 544 547
+ 541 548
+ 549 0
* 13 32
+ 551 537
* 546 5
* 543 3
+ 553 554
+ 552 555
+ 556 1
= 550 557
+ 32 13
* 559 559
* 407 407
* 39 561
+ 562 1
= 560 563
imp 558 564
imp 539 565
imp 538 566
all 567
all 568
all 569
all 570
all 571
imp 572 572
imp 469 419
imp 415 574
all 575
all 576
all 577
imp 578 578
imp 578 9
imp 572 580
imp 581 9
imp 582 9
imp 535 583
imp 584 9
imp 585 9
imp 465 586
imp 587 9
hyp
mp 262 589 589
mp 262 589 590
mp 465 589 589
mp 465 589 592
mp 535 589 589
mp 535 589 594
mp 572 589 589
mp 572 589 596
mp 578 589 589
mp 578 597 598
intro 599
mp 582 595 600
intro 601
mp 585 593 602
intro 603
mp 588 591 604
intro 605
intro 606
intro 607
intro 608
intro 609
intro 610
intro 611
intro 589
mp 579 612 613
intro 614
mp 573 615 613
intro 616
mp 536 617 613
intro 618
mp 466 619 613
intro 620
mp 263 621 613"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellMinimumTerminalLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n2 * n0)))))))) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((n4 * n4) = ((n0 * (n5 * n5)) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → (((((((n1 * n1) + (0 * 0)) + ((((n0 * 0) + (0 * n2)) * n2) + (((0 * 0) + (n0 * n2)) * 0))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * 0) + (n0 * n2)) * n2) + (((n0 * 0) + (0 * n2)) * 0))) + (Nat.succ 0))) → ((((((((n1 * n2) + (0 * 0)) + ((0 * n1) + (n2 * 0))) + 0) = ((((0 * n2) + (n1 * 0)) + ((n2 * n1) + (0 * 0))) + 0)) → ((((((((n1 * n1) + (0 * 0)) + ((((n0 * n2) + (0 * 0)) * 0) + (((0 * n2) + (n0 * 0)) * n2))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * n2) + (n0 * 0)) * 0) + (((n0 * n2) + (0 * 0)) * n2))) + (Nat.succ 0))) → ((((((n1 * 0) + (0 * n2)) + ((n2 * n1) + (0 * 0))) + 0) = ((((0 * 0) + (n1 * n2)) + ((0 * n1) + (n2 * 0))) + 0)) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → ((((((n1 * n1) + (n2 * n2)) + ((((n0 * n4) + (0 * n3)) * n3) + (((0 * n4) + (n0 * n3)) * n4))) + 0) = ((((n2 * n1) + (n1 * n2)) + ((((0 * n4) + (n0 * n3)) * n3) + (((n0 * n4) + (0 * n3)) * n4))) + (Nat.succ 0))) → (((n1 + n2) * (n1 + n2)) = ((n0 * ((n3 + n4) * (n3 + n4))) + (Nat.succ 0))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) → (((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n2 * n0)))))))) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((n4 * n4) = ((n0 * (n5 * n5)) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → (((((((n1 * n1) + (0 * 0)) + ((((n0 * 0) + (0 * n2)) * n2) + (((0 * 0) + (n0 * n2)) * 0))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * 0) + (n0 * n2)) * n2) + (((n0 * 0) + (0 * n2)) * 0))) + (Nat.succ 0))) → ((((((((n1 * n2) + (0 * 0)) + ((0 * n1) + (n2 * 0))) + 0) = ((((0 * n2) + (n1 * 0)) + ((n2 * n1) + (0 * 0))) + 0)) → ((((((((n1 * n1) + (0 * 0)) + ((((n0 * n2) + (0 * 0)) * 0) + (((0 * n2) + (n0 * 0)) * n2))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * n2) + (n0 * 0)) * 0) + (((n0 * n2) + (0 * 0)) * n2))) + (Nat.succ 0))) → ((((((n1 * 0) + (0 * n2)) + ((n2 * n1) + (0 * 0))) + 0) = ((((0 * 0) + (n1 * n2)) + ((0 * n1) + (n2 * 0))) + 0)) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → ((((((n1 * n1) + (n2 * n2)) + ((((n0 * n4) + (0 * n3)) * n3) + (((0 * n4) + (n0 * n3)) * n4))) + 0) = ((((n2 * n1) + (n1 * n2)) + ((((0 * n4) + (n0 * n3)) * n3) + (((n0 * n4) + (0 * n3)) * n4))) + (Nat.succ 0))) → (((n1 + n2) * (n1 + n2)) = ((n0 * ((n3 + n4) * (n3 + n4))) + (Nat.succ 0))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → (n3 = (n2 * n0)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → ((∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)))))))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, ((n2 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n4 : Nat, ((n3 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ ((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0)))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) ∧ ((n4 * n4) = ((n0 * (n5 * n5)) + (Nat.succ 0))))) → (∃ n5 : Nat, ((n2 + n5) = n4))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → ((((((n1 * n1) + (0 * 0)) + ((((n0 * 0) + (0 * n2)) * n2) + (((0 * 0) + (n0 * n2)) * 0))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * 0) + (n0 * n2)) * n2) + (((n0 * 0) + (0 * n2)) * 0))) + (Nat.succ 0))) ∧ ((((((n1 * n2) + (0 * 0)) + ((0 * n1) + (n2 * 0))) + 0) = ((((0 * n2) + (n1 * 0)) + ((n2 * n1) + (0 * 0))) + 0)) ∧ ((((((n1 * n1) + (0 * 0)) + ((((n0 * n2) + (0 * 0)) * 0) + (((0 * n2) + (n0 * 0)) * n2))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * n2) + (n0 * 0)) * 0) + (((n0 * n2) + (0 * 0)) * n2))) + (Nat.succ 0))) ∧ (((((n1 * 0) + (0 * n2)) + ((n2 * n1) + (0 * 0))) + 0) = ((((0 * 0) + (n1 * n2)) + ((0 * n1) + (n2 * 0))) + 0))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → ((((((n1 * n1) + (n2 * n2)) + ((((n0 * n4) + (0 * n3)) * n3) + (((0 * n4) + (n0 * n3)) * n4))) + 0) = ((((n2 * n1) + (n1 * n2)) + ((((0 * n4) + (n0 * n3)) * n3) + (((n0 * n4) + (0 * n3)) * n4))) + (Nat.succ 0))) → (((n1 + n2) * (n1 + n2)) = ((n0 * ((n3 + n4) * (n3 + n4))) + (Nat.succ 0))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → (n3 = (n2 * n0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → ((∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)))))))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, ((n2 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n4 : Nat, ((n3 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ ((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0)))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) ∧ ((n4 * n4) = ((n0 * (n5 * n5)) + (Nat.succ 0))))) → (∃ n5 : Nat, ((n2 + n5) = n4))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → ((((((n1 * n1) + (0 * 0)) + ((((n0 * 0) + (0 * n2)) * n2) + (((0 * 0) + (n0 * n2)) * 0))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * 0) + (n0 * n2)) * n2) + (((n0 * 0) + (0 * n2)) * 0))) + (Nat.succ 0))) ∧ ((((((n1 * n2) + (0 * 0)) + ((0 * n1) + (n2 * 0))) + 0) = ((((0 * n2) + (n1 * 0)) + ((n2 * n1) + (0 * 0))) + 0)) ∧ ((((((n1 * n1) + (0 * 0)) + ((((n0 * n2) + (0 * 0)) * 0) + (((0 * n2) + (n0 * 0)) * n2))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * n2) + (n0 * 0)) * 0) + (((n0 * n2) + (0 * 0)) * n2))) + (Nat.succ 0))) ∧ (((((n1 * 0) + (0 * n2)) + ((n2 * n1) + (0 * 0))) + 0) = ((((0 * 0) + (n1 * n2)) + ((0 * n1) + (n2 * 0))) + 0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → ((((((n1 * n1) + (n2 * n2)) + ((((n0 * n4) + (0 * n3)) * n3) + (((0 * n4) + (n0 * n3)) * n4))) + 0) = ((((n2 * n1) + (n1 * n2)) + ((((0 * n4) + (n0 * n3)) * n3) + (((n0 * n4) + (0 * n3)) * n4))) + (Nat.succ 0))) → (((n1 + n2) * (n1 + n2)) = ((n0 * ((n3 + n4) * (n3 + n4))) + (Nat.succ 0))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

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
end PellMinimumTerminalLinked
