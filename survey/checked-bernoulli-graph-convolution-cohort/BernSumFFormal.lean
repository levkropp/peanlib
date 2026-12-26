import Replay
import BernSumFLinked
import BernPrefixFLinked
namespace Peanlib.BernSumFFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (BernSumFLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n9
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n10
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n7
* 1 30
s 31
= 12 32
imp 33 6
all 34
imp 35 6
v n8
* 2 32
+ 38 10
= 37 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 36 44
imp 45 6
imp 29 46
imp 9 47
all 48
all 49
+ 0 2
v n3
= 51 52
imp 53 6
all 54
imp 55 6
z
s 57
+ 58 2
* 58 10
s 60
= 59 61
imp 62 6
all 63
imp 64 6
* 2 61
+ 66 57
= 0 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
s 52
+ 75 2
v n4
s 77
* 78 10
s 79
= 76 80
imp 81 6
all 82
imp 83 6
* 2 80
+ 85 52
= 0 86
imp 87 6
all 88
imp 89 6
imp 90 6
imp 84 91
imp 92 6
= 12 4
imp 94 6
all 95
imp 96 6
* 75 77
s 98
= 3 99
imp 100 6
all 101
imp 102 6
* 2 99
+ 104 0
= 4 105
imp 106 6
all 107
imp 108 6
imp 109 6
imp 103 110
imp 111 6
s 4
v n14
* 113 114
s 115
= 3 116
imp 117 6
all 118
imp 119 6
v n15
* 2 116
+ 122 0
= 121 123
imp 124 6
all 125
imp 126 6
imp 127 6
imp 120 128
imp 129 6
s 58
+ 131 2
= 132 61
imp 133 6
all 134
imp 135 6
+ 66 58
= 0 137
imp 138 6
all 139
imp 140 6
imp 141 6
imp 136 142
imp 143 6
v n19
= 3 145
imp 146 6
all 147
imp 148 6
* 1 52
s 150
= 12 151
imp 152 6
all 153
imp 154 6
* 2 151
+ 156 10
= 77 157
imp 158 6
all 159
imp 160 6
imp 161 6
imp 155 162
imp 163 6
* 1 10
s 165
+ 166 2
s 1
* 168 52
s 169
= 167 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 165
= 77 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 164 183
imp 149 184
all 185
all 186
v n6
s 188
+ 189 2
v n17
s 191
* 192 10
s 193
= 190 194
imp 195 6
all 196
imp 197 6
* 2 194
+ 199 188
= 0 200
imp 201 6
all 202
imp 203 6
imp 204 6
imp 198 205
imp 206 6
imp 207 6
imp 187 208
imp 209 6
imp 210 6
imp 144 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
v n13
s 220
= 3 221
imp 222 6
all 223
imp 224 6
imp 225 184
all 226
all 227
+ 113 2
v n11
s 230
s 231
* 232 10
s 233
= 229 234
imp 235 6
all 236
imp 237 6
* 2 234
+ 239 4
= 0 240
imp 241 6
all 242
imp 243 6
imp 244 6
imp 238 245
imp 246 6
imp 247 6
imp 228 248
imp 249 6
imp 250 6
imp 144 251
imp 252 6
imp 253 6
all 254
imp 255 6
imp 256 6
all 257
imp 258 6
= 0 57
= 10 57
imp 260 261
= 59 52
imp 263 6
all 264
imp 265 6
= 12 77
imp 267 6
all 268
imp 269 6
* 52 0
+ 271 2
= 272 77
imp 273 6
imp 270 274
imp 275 6
imp 276 6
all 277
imp 278 6
imp 266 279
imp 280 6
imp 262 281
imp 282 6
s 121
s 284
+ 285 2
= 286 13
imp 287 6
all 288
imp 289 6
= 2 57
imp 290 291
+ 13 2
= 293 284
imp 294 6
all 295
imp 296 6
v n12
+ 298 52
v n18
s 300
= 299 301
v n23
s 303
= 3 304
imp 305 6
all 306
imp 307 6
imp 308 184
all 309
all 310
v n21
s 312
s 313
* 314 10
s 315
= 229 316
imp 317 6
all 318
imp 319 6
* 2 316
+ 321 4
= 0 322
imp 323 6
all 324
imp 325 6
imp 326 6
imp 320 327
imp 328 6
imp 329 6
imp 311 330
imp 331 6
imp 332 6
imp 144 333
imp 334 6
imp 335 6
all 336
imp 337 6
imp 338 6
all 339
imp 340 6
= 3 191
imp 342 6
all 343
imp 344 6
imp 345 184
all 346
all 347
+ 78 2
* 284 10
s 350
= 349 351
imp 352 6
all 353
imp 354 6
* 2 351
+ 356 77
= 0 357
imp 358 6
all 359
imp 360 6
imp 361 6
imp 355 362
imp 363 6
imp 364 6
imp 348 365
imp 366 6
imp 367 6
imp 144 368
imp 369 6
imp 370 6
all 371
imp 372 6
imp 373 6
all 374
imp 375 6
= 3 37
imp 377 6
all 378
imp 379 6
imp 380 184
all 381
all 382
* 189 10
s 384
= 76 385
imp 386 6
all 387
imp 388 6
* 2 385
+ 390 52
= 0 391
imp 392 6
all 393
imp 394 6
imp 395 6
imp 389 396
imp 397 6
imp 398 6
imp 383 399
imp 400 6
imp 401 6
imp 144 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
* 10 2
* 411 77
= 412 0
imp 413 6
imp 410 414
imp 415 6
imp 416 6
imp 376 417
imp 418 6
imp 419 6
imp 341 420
imp 421 6
imp 422 6
imp 302 423
imp 424 6
imp 425 6
all 426
imp 427 6
imp 428 6
all 429
imp 430 6
imp 431 6
all 432
imp 433 6
imp 434 6
all 435
imp 436 6
imp 297 437
imp 438 6
imp 292 439
imp 440 6
= 77 411
imp 442 6
imp 441 443
imp 444 6
imp 445 6
imp 283 446
imp 447 6
imp 448 6
imp 259 449
imp 450 6
imp 451 6
imp 219 452
imp 453 6
imp 454 6
all 455
imp 456 6
imp 457 6
all 458
imp 459 6
imp 460 6
all 461
imp 462 6
imp 463 6
all 464
imp 465 6
* 2 10
= 0 467
imp 468 6
imp 466 469
imp 470 6
imp 471 6
imp 130 472
imp 473 6
imp 474 6
all 475
imp 476 6
imp 477 6
all 478
imp 479 6
+ 0 10
s 481
+ 482 2
s 75
* 484 77
s 485
= 483 486
imp 487 6
all 488
imp 489 6
* 2 486
+ 491 481
= 4 492
imp 493 6
all 494
imp 495 6
imp 496 6
imp 490 497
imp 498 6
imp 499 6
imp 480 500
imp 501 6
imp 502 6
imp 112 503
imp 504 6
imp 505 6
all 506
imp 507 6
imp 508 6
all 509
imp 510 6
imp 97 511
all 512
imp 513 6
imp 93 514
imp 515 6
imp 516 6
imp 74 517
imp 518 6
imp 519 6
all 520
imp 521 6
imp 522 6
all 523
imp 524 6
* 113 298
s 526
= 3 527
imp 528 6
all 529
imp 530 6
* 2 527
+ 532 0
= 220 533
imp 534 6
all 535
imp 536 6
imp 537 6
imp 531 538
imp 539 6
imp 540 472
imp 541 6
imp 542 6
all 543
imp 544 6
imp 545 6
all 546
imp 547 6
imp 548 500
imp 549 6
imp 550 6
imp 112 551
imp 552 6
imp 553 6
all 554
imp 555 6
imp 556 6
all 557
imp 558 6
imp 97 559
all 560
imp 561 6
imp 93 562
imp 563 6
imp 564 6
imp 74 565
imp 566 6
imp 567 6
all 568
imp 569 6
imp 570 6
all 571
imp 572 6
imp 525 573
imp 56 574
imp 50 575
all 576
all 577
all 578
all 579
all 580
all 581
all 582
all 583"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernSumFLinked.target = (.imp BernPrefixFLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp BernPrefixFLinked.target fullTarget) := terminalExact ▸ BernSumFLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := BernPrefixFLinked.target)
    BernPrefixFLinked.paProof.2.1 h0 BernPrefixFLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernSumFFormal
#print axioms Peanlib.BernSumFFormal.fullTargetExact
#print axioms Peanlib.BernSumFFormal.fullDerivation
#print axioms Peanlib.BernSumFFormal.fullPA
#print axioms Peanlib.BernSumFFormal.exportedNegative
