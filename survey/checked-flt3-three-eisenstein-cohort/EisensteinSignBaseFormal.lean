import Replay
import EisensteinSignBaseLinked
import EisensteinCoprimeLinked
namespace Peanlib.EisensteinSignBaseFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (EisensteinSignBaseLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n11
* 0 0
v n10
* 2 2
+ 1 3
v n8
v n9
* 5 6
* 6 5
+ 7 8
+ 4 9
v n2
+ 10 11
* 2 0
* 0 2
+ 13 14
* 6 6
* 5 5
+ 16 17
+ 15 18
v n3
+ 19 20
= 12 21
* 0 6
* 2 5
+ 23 24
* 6 0
* 5 2
+ 26 27
+ 25 28
+ 29 9
v n0
+ 30 31
* 2 6
* 0 5
+ 33 34
* 5 0
* 6 2
+ 36 37
+ 35 38
+ 39 18
v n1
+ 40 41
= 32 42
bot
imp 43 44
imp 22 45
imp 46 44
* 20 0
* 11 2
+ 48 49
* 31 6
* 41 5
+ 51 52
+ 50 53
v n6
+ 54 55
* 11 0
* 20 2
+ 57 58
* 41 6
* 31 5
+ 60 61
+ 59 62
v n7
+ 63 64
= 56 65
* 20 6
* 11 5
+ 67 68
* 41 0
* 31 2
+ 70 71
+ 69 72
+ 73 53
v n4
+ 74 75
* 11 6
* 20 5
+ 77 78
* 31 0
* 41 2
+ 80 81
+ 79 82
+ 83 62
v n5
+ 84 85
= 76 86
imp 87 44
imp 66 88
imp 89 44
imp 90 44
imp 47 91
imp 92 44
imp 93 44
all 94
imp 95 44
imp 96 44
all 97
imp 98 44
imp 99 44
all 100
imp 101 44
imp 102 44
all 103
imp 104 44
* 0 20
* 2 11
+ 106 107
* 5 41
* 6 31
+ 109 110
+ 108 111
+ 112 55
* 2 20
* 0 11
+ 114 115
* 6 41
* 5 31
+ 117 118
+ 116 119
+ 120 64
= 113 121
* 0 41
* 2 31
+ 123 124
* 6 20
* 5 11
+ 126 127
+ 125 128
+ 129 111
+ 130 75
* 2 41
* 0 31
+ 132 133
* 5 20
* 6 11
+ 135 136
+ 134 137
+ 138 119
+ 139 85
= 131 140
imp 141 44
imp 122 142
imp 143 44
imp 144 44
all 145
imp 146 44
imp 147 44
all 148
imp 149 44
imp 150 44
all 151
imp 152 44
imp 153 44
all 154
imp 155 44
imp 105 156
all 157
all 158
all 159
all 160
all 161
all 162
all 163
all 164
v n19
* 166 166
v n18
* 168 168
+ 167 169
v n16
v n17
* 171 172
* 172 171
+ 173 174
+ 170 175
+ 176 11
* 168 166
* 166 168
+ 178 179
* 172 172
* 171 171
+ 181 182
+ 180 183
+ 184 20
= 177 185
* 166 172
* 168 171
+ 187 188
* 172 166
* 171 168
+ 190 191
+ 189 192
+ 193 175
+ 194 31
* 168 172
* 166 171
+ 196 197
* 171 166
* 172 168
+ 199 200
+ 198 201
+ 202 183
+ 203 41
= 195 204
imp 205 44
imp 186 206
imp 207 44
* 20 166
* 11 168
+ 209 210
* 31 172
* 41 171
+ 212 213
+ 211 214
v n14
+ 215 216
* 11 166
* 20 168
+ 218 219
* 41 172
* 31 171
+ 221 222
+ 220 223
v n15
+ 224 225
= 217 226
* 20 172
* 11 171
+ 228 229
* 41 166
* 31 168
+ 231 232
+ 230 233
+ 234 214
v n12
+ 235 236
* 11 172
* 20 171
+ 238 239
* 31 166
* 41 168
+ 241 242
+ 240 243
+ 244 223
v n13
+ 245 246
= 237 247
imp 248 44
imp 227 249
imp 250 44
imp 251 44
imp 208 252
imp 253 44
imp 254 44
all 255
imp 256 44
imp 257 44
all 258
imp 259 44
imp 260 44
all 261
imp 262 44
imp 263 44
all 264
imp 265 44
* 0 64
* 2 55
+ 267 268
* 5 85
* 6 75
+ 270 271
+ 269 272
+ 273 11
* 2 64
* 0 55
+ 275 276
* 6 85
* 5 75
+ 278 279
+ 277 280
+ 281 20
= 274 282
* 0 85
* 2 75
+ 284 285
* 6 64
* 5 55
+ 287 288
+ 286 289
+ 290 272
+ 291 31
* 2 85
* 0 75
+ 293 294
* 5 64
* 6 55
+ 296 297
+ 295 298
+ 299 280
+ 300 41
= 292 301
imp 302 44
imp 283 303
imp 304 44
* 166 20
* 168 11
+ 306 307
* 171 41
* 172 31
+ 309 310
+ 308 311
+ 312 55
* 168 20
* 166 11
+ 314 315
* 172 41
* 171 31
+ 317 318
+ 316 319
+ 320 64
= 313 321
* 166 41
* 168 31
+ 323 324
* 172 20
* 171 11
+ 326 327
+ 325 328
+ 329 311
+ 330 75
* 168 41
* 166 31
+ 332 333
* 171 20
* 172 11
+ 335 336
+ 334 337
+ 338 319
+ 339 85
= 331 340
imp 341 44
imp 322 342
imp 343 44
imp 344 44
all 345
imp 346 44
imp 347 44
all 348
imp 349 44
imp 350 44
all 351
imp 352 44
imp 353 44
all 354
imp 355 44
imp 305 356
imp 266 357
all 358
all 359
all 360
all 361
all 362
all 363
all 364
all 365
all 366
all 367
all 368
all 369
all 370
all 371
all 372
all 373
z
* 375 20
s 375
* 377 11
+ 376 378
* 375 41
* 377 31
+ 380 381
+ 379 382
+ 383 55
* 377 20
* 375 11
+ 385 386
* 377 41
* 375 31
+ 388 389
+ 387 390
+ 391 64
= 384 392
+ 382 387
+ 394 382
+ 395 75
+ 390 379
+ 397 390
+ 398 85
= 396 399
imp 400 44
imp 393 401
imp 402 44
imp 403 44
all 404
imp 405 44
imp 406 44
all 407
imp 408 44
imp 409 44
all 410
imp 411 44
imp 412 44
all 413
imp 414 44
imp 415 44
+ 383 2
+ 391 0
= 417 418
+ 395 5
+ 398 6
= 420 421
imp 422 44
imp 419 423
imp 424 44
imp 425 44
all 426
imp 427 44
imp 428 44
all 429
imp 430 44
imp 431 44
all 432
imp 433 44
imp 434 44
all 435
imp 436 44
imp 437 44
imp 416 438
imp 156 439
all 440
all 441
all 442
all 443
all 444
all 445
all 446
all 447
+ 383 64
+ 391 55
= 449 450
+ 395 85
+ 398 75
= 452 453
imp 454 44
imp 451 455
imp 456 44
imp 457 44
all 458
imp 459 44
imp 460 44
all 461
imp 462 44
imp 463 44
all 464
imp 465 44
imp 466 44
all 467
imp 468 44
imp 469 44
imp 416 470
all 471
all 472
all 473
all 474
* 64 225
* 55 216
+ 476 477
* 75 246
* 85 236
+ 479 480
+ 478 481
+ 482 54
+ 483 375
* 55 225
* 64 216
+ 485 486
* 85 246
* 75 236
+ 488 489
+ 487 490
+ 491 63
+ 492 377
= 484 493
* 64 246
* 55 236
+ 495 496
* 85 225
* 75 216
+ 498 499
+ 497 500
+ 501 481
+ 502 74
+ 503 375
* 55 246
* 64 236
+ 505 506
* 75 225
* 85 216
+ 508 509
+ 507 510
+ 511 490
+ 512 84
+ 513 375
= 504 514
imp 515 44
imp 494 516
imp 517 44
imp 518 44
all 519
imp 520 44
imp 521 44
all 522
imp 523 44
imp 524 44
all 525
imp 526 44
imp 527 44
all 528
imp 529 44
imp 530 44
all 531
imp 532 44
imp 533 44
all 534
imp 535 44
imp 536 44
all 537
imp 538 44
imp 539 44
all 540
imp 541 44
+ 58 57
+ 61 60
+ 543 544
+ 482 545
+ 546 375
+ 49 48
+ 52 51
+ 548 549
+ 491 550
+ 551 377
= 547 552
+ 78 77
+ 81 80
+ 554 555
+ 556 544
+ 502 557
+ 558 375
+ 68 67
+ 71 70
+ 560 561
+ 562 549
+ 512 563
+ 564 375
= 559 565
imp 566 44
imp 553 567
imp 568 44
imp 569 44
all 570
imp 571 44
imp 572 44
all 573
imp 574 44
imp 575 44
all 576
imp 577 44
imp 578 44
all 579
imp 580 44
imp 581 44
all 582
imp 583 44
imp 584 44
all 585
imp 586 44
imp 587 44
all 588
imp 589 44
imp 590 44
all 591
imp 592 44
imp 542 593
all 594
all 595
all 596
all 597
all 598
all 599
all 600
all 601
imp 602 44
imp 475 603
imp 604 44
imp 605 44
imp 448 606
imp 607 44
imp 608 44
imp 374 609
imp 610 44
imp 611 44
imp 165 612
imp 613 44"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinSignBaseLinked.target = (.imp EisensteinCoprimeLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp EisensteinCoprimeLinked.target fullTarget) := terminalExact ▸ EisensteinSignBaseLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := EisensteinCoprimeLinked.target)
    EisensteinCoprimeLinked.paProof.2.1 h0 EisensteinCoprimeLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinSignBaseFormal

#print axioms Peanlib.EisensteinSignBaseFormal.fullTargetExact
#print axioms Peanlib.EisensteinSignBaseFormal.fullDerivation
#print axioms Peanlib.EisensteinSignBaseFormal.fullPA
#print axioms Peanlib.EisensteinSignBaseFormal.exportedNegative
