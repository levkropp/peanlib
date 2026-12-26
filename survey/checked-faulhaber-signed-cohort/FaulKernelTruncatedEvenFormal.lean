import Replay
import FaulKernelTruncatedEvenLinked
import FaulKernelEvenTermTotalLinked
import FaulKernelOddTermTotalLinked
import FaulKernelEvenLastEvenLinked
import FaulKernelFullCancelFormal
import FaulKernelEvenSnocLinked
import FaulKernelOddSnocLinked
import FaulKernelOddLastEvenLinked
namespace Peanlib.FaulKernelTruncatedEvenFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulKernelTruncatedEvenLinked.target)))))))
def expectedFullTarget : Form :=
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 2 2
= 4 10
imp 11 6
all 12
imp 13 6
s 4
+ 15 2
= 16 0
imp 17 6
all 18
imp 19 6
v n2
z
= 21 22
imp 20 23
+ 0 2
= 25 4
imp 26 6
all 27
imp 28 6
v n7
v n3
+ 30 31
v n8
= 32 33
s 22
s 35
+ 36 2
v n1
* 35 38
s 39
= 37 40
imp 41 6
all 42
imp 43 6
* 2 40
+ 45 35
= 21 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 44 51
imp 52 6
s 21
+ 54 2
v n13
= 55 56
imp 57 6
all 58
imp 59 6
s 38
+ 61 2
* 54 31
s 63
= 62 64
imp 65 6
all 66
imp 67 6
* 2 64
+ 69 38
= 0 70
imp 71 6
all 72
imp 73 6
imp 74 6
imp 68 75
imp 76 6
* 54 38
s 78
+ 79 2
s 54
* 81 31
s 82
= 80 83
imp 84 6
all 85
imp 86 6
* 2 83
+ 88 78
= 0 89
imp 90 6
all 91
imp 92 6
imp 93 6
imp 87 94
imp 95 6
imp 77 96
imp 60 97
all 98
all 99
v n11
s 101
* 102 38
s 103
= 16 104
imp 105 6
all 106
imp 107 6
* 2 104
+ 109 4
= 21 110
imp 111 6
all 112
imp 113 6
imp 114 6
imp 108 115
imp 116 6
imp 117 6
imp 100 118
imp 119 6
imp 120 6
imp 53 121
imp 122 6
imp 123 6
all 124
imp 125 6
imp 126 6
all 127
imp 128 6
v n12
= 55 130
imp 131 6
all 132
imp 133 6
imp 134 97
all 135
all 136
v n10
s 138
* 139 38
s 140
= 3 141
imp 142 6
all 143
imp 144 6
* 2 141
+ 146 0
= 21 147
imp 148 6
all 149
imp 150 6
imp 151 6
imp 145 152
imp 153 6
imp 154 6
imp 137 155
imp 156 6
imp 157 6
imp 53 158
imp 159 6
imp 160 6
all 161
imp 162 6
imp 163 6
all 164
imp 165 6
= 55 33
imp 167 6
all 168
imp 169 6
imp 170 97
all 171
all 172
s 31
+ 174 2
v n6
s 176
* 177 38
s 178
= 175 179
imp 180 6
all 181
imp 182 6
* 2 179
+ 184 31
= 21 185
imp 186 6
all 187
imp 188 6
imp 189 6
imp 183 190
imp 191 6
imp 192 6
imp 173 193
imp 194 6
imp 195 6
imp 53 196
imp 197 6
imp 198 6
all 199
imp 200 6
imp 201 6
all 202
imp 203 6
* 38 2
* 205 176
= 206 21
imp 207 6
imp 204 208
imp 209 6
imp 210 6
imp 166 211
imp 212 6
imp 213 6
imp 129 214
imp 215 6
imp 216 6
imp 34 217
imp 218 6
imp 219 6
all 220
imp 221 6
imp 222 6
all 223
imp 224 6
imp 225 6
all 226
imp 227 6
imp 228 6
all 229
imp 230 6
imp 29 231
imp 232 6
imp 24 233
imp 234 6
+ 35 2
= 236 40
imp 237 6
all 238
imp 239 6
+ 45 22
= 21 241
imp 242 6
all 243
imp 244 6
imp 245 6
imp 240 246
imp 247 6
s 30
* 249 38
s 250
= 3 251
imp 252 6
all 253
imp 254 6
* 2 251
+ 256 0
= 21 257
imp 258 6
all 259
imp 260 6
imp 261 6
imp 255 262
imp 263 6
= 62 33
imp 265 6
all 266
imp 267 6
* 174 0
s 269
= 55 270
imp 271 6
all 272
imp 273 6
* 2 270
+ 275 21
= 4 276
imp 277 6
all 278
imp 279 6
imp 280 6
imp 274 281
imp 282 6
s 56
+ 284 2
= 285 176
imp 286 6
all 287
imp 288 6
= 2 22
imp 289 290
+ 176 2
= 292 56
imp 293 6
all 294
imp 295 6
v n9
+ 297 31
v n16
= 298 299
v n21
= 55 301
imp 302 6
all 303
imp 304 6
imp 305 97
all 306
all 307
v n19
s 309
* 310 38
s 311
= 16 312
imp 313 6
all 314
imp 315 6
* 2 312
+ 317 4
= 21 318
imp 319 6
all 320
imp 321 6
imp 322 6
imp 316 323
imp 324 6
imp 325 6
imp 308 326
imp 327 6
imp 328 6
imp 53 329
imp 330 6
imp 331 6
all 332
imp 333 6
imp 334 6
all 335
imp 336 6
v n14
= 55 338
imp 339 6
all 340
imp 341 6
imp 342 97
all 343
all 344
s 130
* 346 38
s 347
= 3 348
imp 349 6
all 350
imp 351 6
* 2 348
+ 353 0
= 21 354
imp 355 6
all 356
imp 357 6
imp 358 6
imp 352 359
imp 360 6
imp 361 6
imp 345 362
imp 363 6
imp 364 6
imp 53 365
imp 366 6
imp 367 6
all 368
imp 369 6
imp 370 6
all 371
imp 372 6
* 205 0
= 374 21
imp 375 6
imp 204 376
imp 377 6
imp 378 6
imp 373 379
imp 380 6
imp 381 6
imp 337 382
imp 383 6
imp 384 6
imp 300 385
imp 386 6
imp 387 6
all 388
imp 389 6
imp 390 6
all 391
imp 392 6
imp 393 6
all 394
imp 395 6
imp 396 6
all 397
imp 398 6
imp 296 399
imp 400 6
imp 291 401
imp 402 6
= 176 10
imp 404 6
all 405
imp 406 6
= 21 2
imp 407 408
imp 407 6
imp 410 23
imp 411 6
imp 409 412
imp 413 6
imp 414 6
imp 403 415
imp 416 6
imp 417 6
all 418
imp 419 6
= 16 101
imp 421 6
all 422
imp 423 6
imp 424 290
+ 101 2
= 426 4
imp 427 6
all 428
imp 429 6
+ 338 31
= 431 33
= 55 309
imp 433 6
all 434
imp 435 6
imp 436 97
all 437
all 438
v n17
s 440
* 441 38
s 442
= 3 443
imp 444 6
all 445
imp 446 6
* 2 443
+ 448 0
= 21 449
imp 450 6
all 451
imp 452 6
imp 453 6
imp 447 454
imp 455 6
imp 456 6
imp 439 457
imp 458 6
imp 459 6
imp 53 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 465 6
all 466
imp 467 6
imp 468 379
imp 469 6
imp 470 6
imp 129 471
imp 472 6
imp 473 6
imp 432 474
imp 475 6
imp 476 6
all 477
imp 478 6
imp 479 6
all 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 430 488
imp 489 6
imp 425 490
imp 491 6
= 21 205
imp 493 6
imp 492 494
imp 495 6
imp 496 6
imp 420 497
imp 498 6
imp 499 6
all 500
imp 501 6
imp 502 6
all 503
imp 504 6
+ 21 38
s 506
+ 507 2
s 174
* 509 0
s 510
= 508 511
imp 512 6
all 513
imp 514 6
* 2 511
+ 516 506
= 4 517
imp 518 6
all 519
imp 520 6
imp 521 6
imp 515 522
imp 523 6
imp 524 6
imp 505 525
imp 526 6
imp 527 6
imp 283 528
imp 529 6
imp 530 6
all 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 268 536
all 537
imp 538 6
imp 264 539
imp 540 6
imp 541 6
imp 248 542
imp 543 6
imp 544 6
all 545
imp 546 6
imp 547 6
all 548
imp 549 6
= 175 251
imp 551 6
all 552
imp 553 6
+ 256 31
= 21 555
imp 556 6
all 557
imp 558 6
imp 559 6
imp 554 560
imp 561 6
imp 410 408
imp 407 23
imp 564 6
imp 563 565
imp 566 6
imp 567 6
imp 403 568
imp 569 6
imp 570 6
all 571
imp 572 6
imp 573 497
imp 574 6
imp 575 6
all 576
imp 577 6
imp 578 6
all 579
imp 580 6
imp 581 525
imp 582 6
imp 583 6
imp 283 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 6
all 590
imp 591 6
imp 268 592
all 593
imp 594 6
imp 562 595
imp 596 6
imp 597 6
imp 248 598
imp 599 6
imp 600 6
all 601
imp 602 6
imp 603 6
all 604
imp 605 6
+ 38 21
= 607 2
imp 606 608
imp 550 609
imp 235 610
imp 14 611
imp 9 612
all 613
all 614
all 615
all 616
all 617"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulKernelTruncatedEvenLinked.target = (.imp FaulKernelEvenTermTotalLinked.target (.imp FaulKernelOddTermTotalLinked.target (.imp FaulKernelEvenLastEvenLinked.target (.imp Peanlib.FaulKernelFullCancelFormal.fullTarget (.imp FaulKernelEvenSnocLinked.target (.imp FaulKernelOddSnocLinked.target (.imp FaulKernelOddLastEvenLinked.target fullTarget))))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulKernelEvenTermTotalLinked.target (.imp FaulKernelOddTermTotalLinked.target (.imp FaulKernelEvenLastEvenLinked.target (.imp Peanlib.FaulKernelFullCancelFormal.fullTarget (.imp FaulKernelEvenSnocLinked.target (.imp FaulKernelOddSnocLinked.target (.imp FaulKernelOddLastEvenLinked.target fullTarget))))))) := terminalExact ▸ FaulKernelTruncatedEvenLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulKernelEvenTermTotalLinked.target)
    FaulKernelEvenTermTotalLinked.paProof.2.1 h0 FaulKernelEvenTermTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulKernelOddTermTotalLinked.target)
    FaulKernelOddTermTotalLinked.paProof.2.1 h1 FaulKernelOddTermTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulKernelEvenLastEvenLinked.target)
    FaulKernelEvenLastEvenLinked.paProof.2.1 h2 FaulKernelEvenLastEvenLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulKernelFullCancelFormal.fullTarget)
    Peanlib.FaulKernelFullCancelFormal.fullPA.2.1 h3 Peanlib.FaulKernelFullCancelFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := FaulKernelEvenSnocLinked.target)
    FaulKernelEvenSnocLinked.paProof.2.1 h4 FaulKernelEvenSnocLinked.paProof.2.2
  have h6 := Derives.app (m := .pa) (a := FaulKernelOddSnocLinked.target)
    FaulKernelOddSnocLinked.paProof.2.1 h5 FaulKernelOddSnocLinked.paProof.2.2
  have h7 := Derives.app (m := .pa) (a := FaulKernelOddLastEvenLinked.target)
    FaulKernelOddLastEvenLinked.paProof.2.1 h6 FaulKernelOddLastEvenLinked.paProof.2.2
  exact h7
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulKernelTruncatedEvenFormal
#print axioms Peanlib.FaulKernelTruncatedEvenFormal.fullTargetExact
#print axioms Peanlib.FaulKernelTruncatedEvenFormal.fullDerivation
#print axioms Peanlib.FaulKernelTruncatedEvenFormal.fullPA
#print axioms Peanlib.FaulKernelTruncatedEvenFormal.exportedNegative
