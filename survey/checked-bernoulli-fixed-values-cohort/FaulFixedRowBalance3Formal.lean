import Replay
import FaulFixedRowBalance3Linked
import FaulUniformTotalLinked
import FaulFixedRow3Formal
namespace Peanlib.FaulFixedRowBalance3Formal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulFixedRowBalance3Linked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n0
+ 0 1
z
s 3
s 4
s 5
s 6
s 7
= 2 8
bot
imp 9 10
all 11
imp 12 10
+ 4 1
v n1
* 4 15
s 16
= 14 17
imp 18 10
all 19
imp 20 10
v n2
* 1 17
+ 23 3
= 22 24
imp 25 10
all 26
imp 27 10
imp 28 10
imp 21 29
imp 30 10
v n4
s 32
+ 33 1
v n5
s 35
* 36 15
s 37
= 34 38
imp 39 10
all 40
imp 41 10
* 1 38
+ 43 32
= 22 44
imp 45 10
all 46
imp 47 10
imp 48 10
imp 42 49
imp 50 10
s 15
+ 52 1
v n6
= 53 54
imp 55 10
all 56
imp 57 10
s 22
+ 59 1
s 0
* 61 32
s 62
= 60 63
imp 64 10
all 65
imp 66 10
* 1 63
+ 68 22
= 35 69
imp 70 10
all 71
imp 72 10
imp 73 10
imp 67 74
imp 75 10
v n20
* 36 77
s 78
= 60 79
imp 80 10
all 81
imp 82 10
v n21
* 1 79
+ 85 22
= 84 86
imp 87 10
all 88
imp 89 10
imp 90 10
imp 83 91
imp 92 10
v n10
s 94
+ 95 1
= 96 35
imp 97 10
all 98
imp 99 10
= 1 3
imp 100 101
+ 35 1
= 103 94
imp 104 10
all 105
imp 106 10
v n8
+ 108 0
v n13
= 109 110
+ 5 1
= 112 17
imp 113 10
all 114
imp 115 10
+ 23 4
= 22 117
imp 118 10
all 119
imp 120 10
imp 121 10
imp 116 122
imp 123 10
v n18
= 60 125
imp 126 10
all 127
imp 128 10
* 59 0
s 130
= 53 131
imp 132 10
all 133
imp 134 10
* 1 131
+ 136 15
= 32 137
imp 138 10
all 139
imp 140 10
imp 141 10
imp 135 142
imp 143 10
* 59 15
s 145
+ 146 1
s 59
* 148 0
s 149
= 147 150
imp 151 10
all 152
imp 153 10
* 1 150
+ 155 145
= 32 156
imp 157 10
all 158
imp 159 10
imp 160 10
imp 154 161
imp 162 10
imp 144 163
imp 129 164
all 165
all 166
+ 36 1
v n16
s 169
* 170 15
s 171
= 168 172
imp 173 10
all 174
imp 175 10
* 1 172
+ 177 35
= 22 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 176 183
imp 184 10
imp 185 10
imp 167 186
imp 187 10
imp 188 10
imp 124 189
imp 190 10
imp 191 10
all 192
imp 193 10
imp 194 10
all 195
imp 196 10
= 60 110
imp 198 10
all 199
imp 200 10
imp 201 164
all 202
all 203
v n11
s 205
* 206 15
s 207
= 34 208
imp 209 10
all 210
imp 211 10
* 1 208
+ 213 32
= 22 214
imp 215 10
all 216
imp 217 10
imp 218 10
imp 212 219
imp 220 10
imp 221 10
imp 204 222
imp 223 10
imp 224 10
imp 124 225
imp 226 10
imp 227 10
all 228
imp 229 10
imp 230 10
all 231
imp 232 10
= 60 108
imp 234 10
all 235
imp 236 10
imp 237 164
all 238
all 239
+ 61 1
s 54
* 242 15
s 243
= 241 244
imp 245 10
all 246
imp 247 10
* 1 244
+ 249 0
= 22 250
imp 251 10
all 252
imp 253 10
imp 254 10
imp 248 255
imp 256 10
imp 257 10
imp 240 258
imp 259 10
imp 260 10
imp 124 261
imp 262 10
imp 263 10
all 264
imp 265 10
imp 266 10
all 267
imp 268 10
* 15 1
* 270 32
= 271 22
imp 272 10
imp 269 273
imp 274 10
imp 275 10
imp 233 276
imp 277 10
imp 278 10
imp 197 279
imp 280 10
imp 281 10
imp 111 282
imp 283 10
imp 284 10
all 285
imp 286 10
imp 287 10
all 288
imp 289 10
imp 290 10
all 291
imp 292 10
imp 293 10
all 294
imp 295 10
imp 107 296
imp 297 10
imp 102 298
imp 299 10
= 22 270
imp 301 10
imp 300 302
imp 303 10
imp 304 10
imp 93 305
imp 306 10
imp 307 10
all 308
imp 309 10
imp 310 10
all 311
imp 312 10
+ 22 15
s 314
+ 315 1
s 61
* 317 32
s 318
= 316 319
imp 320 10
all 321
imp 322 10
* 1 319
+ 324 314
= 35 325
imp 326 10
all 327
imp 328 10
imp 329 10
imp 323 330
imp 331 10
imp 332 10
imp 313 333
imp 334 10
imp 335 10
imp 76 336
imp 337 10
imp 338 10
all 339
imp 340 10
imp 341 10
all 342
imp 343 10
imp 58 344
all 345
imp 346 10
imp 51 347
imp 348 10
imp 349 10
imp 31 350
imp 351 10
imp 352 10
all 353
imp 354 10
imp 355 10
all 356
imp 357 10
= 241 38
imp 359 10
all 360
imp 361 10
+ 43 0
= 22 363
imp 364 10
all 365
imp 366 10
imp 367 10
imp 362 368
imp 369 10
* 36 125
s 371
= 60 372
imp 373 10
all 374
imp 375 10
v n19
* 1 372
+ 378 22
= 377 379
imp 380 10
all 381
imp 382 10
imp 383 10
imp 376 384
imp 385 10
imp 386 305
imp 387 10
imp 388 10
all 389
imp 390 10
imp 391 10
all 392
imp 393 10
imp 394 333
imp 395 10
imp 396 10
imp 76 397
imp 398 10
imp 399 10
all 400
imp 401 10
imp 402 10
all 403
imp 404 10
imp 58 405
all 406
imp 407 10
imp 370 408
imp 409 10
imp 410 10
imp 31 411
imp 412 10
imp 413 10
all 414
imp 415 10
imp 416 10
all 417
imp 418 10
v n9
* 22 420
+ 1 421
= 15 422
imp 419 423
imp 358 424
imp 13 425
all 426
all 427
all 428
+ 242 1
* 4 94
s 431
= 430 432
imp 433 10
all 434
imp 435 10
* 1 432
+ 437 54
= 205 438
imp 439 10
all 440
imp 441 10
imp 442 10
imp 436 443
imp 444 10
* 5 94
s 446
= 168 447
imp 448 10
all 449
imp 450 10
* 1 447
+ 452 35
= 205 453
imp 454 10
all 455
imp 456 10
imp 457 10
imp 451 458
imp 459 10
* 6 94
s 461
= 34 462
imp 463 10
all 464
imp 465 10
* 1 462
+ 467 32
= 205 468
imp 469 10
all 470
imp 471 10
imp 472 10
imp 466 473
imp 474 10
* 4 108
s 476
= 241 477
imp 478 10
all 479
imp 480 10
* 1 477
+ 482 0
= 420 483
imp 484 10
all 485
imp 486 10
imp 487 10
imp 481 488
imp 489 10
* 5 108
s 491
= 60 492
imp 493 10
all 494
imp 495 10
* 1 492
+ 497 22
= 420 498
imp 499 10
all 500
imp 501 10
imp 502 10
imp 496 503
imp 504 10
* 6 108
s 506
= 53 507
imp 508 10
all 509
imp 510 10
* 1 507
+ 512 15
= 420 513
imp 514 10
all 515
imp 516 10
imp 517 10
imp 511 518
imp 519 10
* 4 35
+ 3 521
* 6 32
+ 522 523
* 6 0
+ 524 525
* 4 22
+ 3 527
* 6 15
+ 528 529
* 6 1
+ 530 531
* 6 54
+ 532 533
= 526 534
imp 520 535
imp 505 536
imp 490 537
imp 475 538
imp 460 539
imp 445 540
imp 429 541
all 542
all 543
all 544
all 545
all 546
all 547
all 548
all 549
all 550
all 551
all 552"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedRowBalance3Linked.target = (.imp FaulUniformTotalLinked.target (.imp Peanlib.FaulFixedRow3Formal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformTotalLinked.target (.imp Peanlib.FaulFixedRow3Formal.fullTarget fullTarget)) := terminalExact ▸ FaulFixedRowBalance3Linked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformTotalLinked.target)
    FaulUniformTotalLinked.paProof.2.1 h0 FaulUniformTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulFixedRow3Formal.fullTarget)
    Peanlib.FaulFixedRow3Formal.fullPA.2.1 h1 Peanlib.FaulFixedRow3Formal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulFixedRowBalance3Formal
#print axioms Peanlib.FaulFixedRowBalance3Formal.fullTargetExact
#print axioms Peanlib.FaulFixedRowBalance3Formal.fullDerivation
#print axioms Peanlib.FaulFixedRowBalance3Formal.fullPA
#print axioms Peanlib.FaulFixedRowBalance3Formal.exportedNegative
