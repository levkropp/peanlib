import Replay
import FaulWtermValueLinked
import BernQuotLinked
namespace Peanlib.FaulWtermValueFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulWtermValueLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n6
s 0
v n0
+ 1 2
v n8
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
+ 12 2
v n1
* 11 14
s 15
= 13 16
imp 17 6
all 18
imp 19 6
v n2
* 2 16
+ 22 11
= 21 23
imp 24 6
all 25
imp 26 6
imp 27 6
imp 20 28
imp 29 6
s 21
+ 31 2
v n17
= 32 33
imp 34 6
all 35
imp 36 6
s 14
+ 38 2
v n3
* 31 40
s 41
= 39 42
imp 43 6
all 44
imp 45 6
v n4
* 2 42
+ 48 14
= 47 49
imp 50 6
all 51
imp 52 6
imp 53 6
imp 46 54
imp 55 6
* 31 14
s 57
+ 58 2
s 31
* 60 40
s 61
= 59 62
imp 63 6
all 64
imp 65 6
* 2 62
+ 67 57
= 47 68
imp 69 6
all 70
imp 71 6
imp 72 6
imp 66 73
imp 74 6
imp 56 75
imp 37 76
all 77
all 78
v n7
s 80
+ 81 2
v n15
s 83
* 84 14
s 85
= 82 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 80
= 21 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 99 6
imp 79 100
imp 101 6
imp 102 6
imp 30 103
imp 104 6
imp 105 6
all 106
imp 107 6
imp 108 6
all 109
imp 110 6
= 32 84
imp 112 6
all 113
imp 114 6
imp 115 76
all 116
all 117
v n13
s 119
s 120
* 121 14
s 122
= 3 123
imp 124 6
all 125
imp 126 6
* 2 123
+ 128 0
= 21 129
imp 130 6
all 131
imp 132 6
imp 133 6
imp 127 134
imp 135 6
imp 136 6
imp 118 137
imp 138 6
imp 139 6
imp 30 140
imp 141 6
imp 142 6
all 143
imp 144 6
imp 145 6
all 146
imp 147 6
= 40 10
= 21 10
imp 149 150
+ 11 2
= 152 47
imp 153 6
all 154
imp 155 6
v n5
= 39 157
imp 158 6
all 159
imp 160 6
* 47 40
+ 162 2
= 163 157
imp 164 6
imp 161 165
imp 166 6
imp 167 6
all 168
imp 169 6
imp 156 170
imp 171 6
imp 151 172
imp 173 6
v n12
s 175
+ 176 2
v n11
= 177 178
imp 179 6
all 180
imp 181 6
= 14 10
imp 182 183
+ 178 2
= 185 175
imp 186 6
all 187
imp 188 6
v n14
+ 190 40
= 191 83
v n20
= 32 193
imp 194 6
all 195
imp 196 6
imp 197 76
all 198
all 199
s 157
+ 201 2
v n18
s 203
* 204 14
s 205
= 202 206
imp 207 6
all 208
imp 209 6
* 2 206
+ 211 157
= 21 212
imp 213 6
all 214
imp 215 6
imp 216 6
imp 210 217
imp 218 6
imp 219 6
imp 200 220
imp 221 6
imp 222 6
imp 30 223
imp 224 6
imp 225 6
all 226
imp 227 6
imp 228 6
all 229
imp 230 6
v n19
= 32 232
imp 233 6
all 234
imp 235 6
imp 236 76
all 237
all 238
s 47
+ 240 2
s 33
* 242 14
s 243
= 241 244
imp 245 6
all 246
imp 247 6
* 2 244
+ 249 47
= 21 250
imp 251 6
all 252
imp 253 6
imp 254 6
imp 248 255
imp 256 6
imp 257 6
imp 239 258
imp 259 6
imp 260 6
imp 30 261
imp 262 6
imp 263 6
all 264
imp 265 6
imp 266 6
all 267
imp 268 6
= 32 4
imp 270 6
all 271
imp 272 6
imp 273 76
all 274
all 275
s 40
+ 277 2
* 1 14
s 279
= 278 280
imp 281 6
all 282
imp 283 6
* 2 280
+ 285 40
= 21 286
imp 287 6
all 288
imp 289 6
imp 290 6
imp 284 291
imp 292 6
imp 293 6
imp 276 294
imp 295 6
imp 296 6
imp 30 297
imp 298 6
imp 299 6
all 300
imp 301 6
imp 302 6
all 303
imp 304 6
* 14 2
* 306 157
= 307 21
imp 308 6
imp 305 309
imp 310 6
imp 311 6
imp 269 312
imp 313 6
imp 314 6
imp 231 315
imp 316 6
imp 317 6
imp 192 318
imp 319 6
imp 320 6
all 321
imp 322 6
imp 323 6
all 324
imp 325 6
imp 326 6
all 327
imp 328 6
imp 329 6
all 330
imp 331 6
imp 189 332
imp 333 6
imp 184 334
imp 335 6
s 178
* 337 190
s 338
= 39 339
imp 340 6
all 341
imp 342 6
* 2 339
+ 344 14
= 83 345
imp 346 6
all 347
imp 348 6
imp 349 6
imp 343 350
imp 351 6
v n9
* 21 14
* 354 2
= 353 355
imp 356 6
imp 352 357
imp 358 6
imp 359 6
imp 336 360
imp 361 6
imp 362 6
imp 174 363
imp 364 6
imp 365 6
imp 148 366
imp 367 6
imp 368 6
imp 111 369
imp 370 6
imp 371 6
all 372
imp 373 6
imp 374 6
all 375
imp 376 6
imp 377 6
all 378
imp 379 6
imp 380 6
all 381
imp 382 6
imp 383 6
all 384
imp 385 6
= 32 175
imp 387 6
all 388
imp 389 6
imp 390 76
all 391
all 392
v n10
s 394
* 395 14
s 396
= 3 397
imp 398 6
all 399
imp 400 6
* 2 397
+ 402 0
= 21 403
imp 404 6
all 405
imp 406 6
imp 407 6
imp 401 408
imp 409 6
imp 410 6
imp 393 411
imp 412 6
imp 413 6
imp 30 414
imp 415 6
imp 416 6
all 417
imp 418 6
imp 419 6
all 420
imp 421 6
= 32 395
imp 423 6
all 424
imp 425 6
imp 426 76
all 427
all 428
s 4
s 430
* 431 14
s 432
= 202 433
imp 434 6
all 435
imp 436 6
* 2 433
+ 438 157
= 21 439
imp 440 6
all 441
imp 442 6
imp 443 6
imp 437 444
imp 445 6
imp 446 6
imp 429 447
imp 448 6
imp 449 6
imp 30 450
imp 451 6
imp 452 6
all 453
imp 454 6
imp 455 6
all 456
imp 457 6
= 82 0
imp 459 6
all 460
imp 461 6
imp 462 183
+ 0 2
= 464 80
imp 465 6
all 466
imp 467 6
+ 353 40
= 469 394
= 32 83
imp 471 6
all 472
imp 473 6
imp 474 76
all 475
all 476
* 120 14
s 478
= 202 479
imp 480 6
all 481
imp 482 6
* 2 479
+ 484 157
= 21 485
imp 486 6
all 487
imp 488 6
imp 489 6
imp 483 490
imp 491 6
imp 492 6
imp 477 493
imp 494 6
imp 495 6
imp 30 496
imp 497 6
imp 498 6
all 499
imp 500 6
imp 501 6
all 502
imp 503 6
= 32 190
imp 505 6
all 506
imp 507 6
imp 508 76
all 509
all 510
* 176 14
s 512
= 241 513
imp 514 6
all 515
imp 516 6
* 2 513
+ 518 47
= 21 519
imp 520 6
all 521
imp 522 6
imp 523 6
imp 517 524
imp 525 6
imp 526 6
imp 511 527
imp 528 6
imp 529 6
imp 30 530
imp 531 6
imp 532 6
all 533
imp 534 6
imp 535 6
all 536
imp 537 6
imp 538 312
imp 539 6
imp 540 6
imp 504 541
imp 542 6
imp 543 6
imp 470 544
imp 545 6
imp 546 6
all 547
imp 548 6
imp 549 6
all 550
imp 551 6
imp 552 6
all 553
imp 554 6
imp 555 6
all 556
imp 557 6
imp 468 558
imp 559 6
imp 463 560
imp 561 6
* 1 353
s 563
= 39 564
imp 565 6
all 566
imp 567 6
* 2 564
+ 569 14
= 394 570
imp 571 6
all 572
imp 573 6
imp 574 6
imp 568 575
imp 576 6
* 47 21
* 40 14
* 579 2
= 578 580
imp 577 581
imp 562 582
imp 458 583
imp 422 584
imp 386 585
imp 9 586
all 587
all 588
all 589
all 590
all 591
all 592
all 593
all 594
all 595
all 596"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulWtermValueLinked.target = (.imp BernQuotLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp BernQuotLinked.target fullTarget) := terminalExact ▸ FaulWtermValueLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := BernQuotLinked.target)
    BernQuotLinked.paProof.2.1 h0 BernQuotLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulWtermValueFormal
#print axioms Peanlib.FaulWtermValueFormal.fullTargetExact
#print axioms Peanlib.FaulWtermValueFormal.fullDerivation
#print axioms Peanlib.FaulWtermValueFormal.fullPA
#print axioms Peanlib.FaulWtermValueFormal.exportedNegative
