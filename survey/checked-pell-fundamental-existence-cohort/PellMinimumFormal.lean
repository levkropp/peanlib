import Replay
import PellMinimumTerminalLinked
import PellApproxPowerLinked
import PellApproxMfinalFormal
import PellApproxMunitLinked
import PellApproxMdecodeFormal
import PellApproxMnonzeroLinked
namespace Peanlib.PellMinimumFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (PellMinimumTerminalLinked.target)))))
def expectedFullTarget : Form :=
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
imp 585 9"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellMinimumTerminalLinked.target = (.imp PellApproxPowerLinked.target (.imp Peanlib.PellApproxMfinalFormal.fullTarget (.imp PellApproxMunitLinked.target (.imp Peanlib.PellApproxMdecodeFormal.fullTarget (.imp PellApproxMnonzeroLinked.target fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxPowerLinked.target (.imp Peanlib.PellApproxMfinalFormal.fullTarget (.imp PellApproxMunitLinked.target (.imp Peanlib.PellApproxMdecodeFormal.fullTarget (.imp PellApproxMnonzeroLinked.target fullTarget))))) := terminalExact ▸ PellMinimumTerminalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxPowerLinked.target)
    PellApproxPowerLinked.paProof.2.1 h0 PellApproxPowerLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellApproxMfinalFormal.fullTarget)
    Peanlib.PellApproxMfinalFormal.fullPA.2.1 h1 Peanlib.PellApproxMfinalFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := PellApproxMunitLinked.target)
    PellApproxMunitLinked.paProof.2.1 h2 PellApproxMunitLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := Peanlib.PellApproxMdecodeFormal.fullTarget)
    Peanlib.PellApproxMdecodeFormal.fullPA.2.1 h3 Peanlib.PellApproxMdecodeFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := PellApproxMnonzeroLinked.target)
    PellApproxMnonzeroLinked.paProof.2.1 h4 PellApproxMnonzeroLinked.paProof.2.2
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellMinimumFormal
#print axioms Peanlib.PellMinimumFormal.fullTargetExact
#print axioms Peanlib.PellMinimumFormal.fullDerivation
#print axioms Peanlib.PellMinimumFormal.fullPA
#print axioms Peanlib.PellMinimumFormal.exportedNegative
