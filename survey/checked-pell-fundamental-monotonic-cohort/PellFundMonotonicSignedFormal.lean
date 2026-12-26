import Replay
import PellFundMonotonicSignedLinked
import PellFundMonotonicPPFormal
import PellFundMonotonicPNLinked
import PellFundMonotonicNPFormal
import PellFundMonotonicNNFormal
namespace Peanlib.PellFundMonotonicSignedFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (PellFundMonotonicSignedLinked.target))))
def expectedFullTarget : Form :=
  peanis_table% "v n17
v n16
* 0 1
z
= 2 3
v n15
v n14
* 5 6
= 7 3
v n13
v n12
* 9 10
= 11 3
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
+ 32 5
s 35
v n0
+ 36 37
= 38 1
bot
imp 39 40
all 41
imp 42 40
s 9
+ 44 37
= 45 6
imp 46 40
all 47
imp 48 40
v n3
v n2
* 50 51
= 52 3
v n1
* 54 37
= 55 3
* 50 50
* 51 51
+ 57 58
v n20
* 54 54
* 37 37
+ 61 62
* 60 63
v n21
* 37 54
+ 66 55
* 65 67
+ 64 68
+ 59 69
+ 70 3
* 51 50
+ 72 52
* 65 63
* 60 67
+ 74 75
+ 73 76
+ 77 32
= 71 78
+ 32 50
s 80
+ 81 37
v n4
= 82 83
imp 84 40
all 85
imp 86 40
v n19
+ 60 88
+ 89 37
+ 83 50
= 90 91
imp 92 40
all 93
imp 94 40
imp 87 95
imp 79 96
imp 56 97
imp 53 98
all 99
all 100
all 101
all 102
imp 103 40
imp 49 104
imp 105 40
imp 106 40
imp 43 107
imp 108 40
v n11
v n10
* 110 111
= 112 3
v n9
v n8
* 114 115
= 116 3
= 111 3
+ 32 3
* 119 119
+ 120 32
+ 3 3
* 122 122
+ 123 3
+ 121 124
* 125 125
+ 126 121
s 127
+ 128 37
* 32 54
s 130
= 129 131
imp 132 40
all 133
imp 134 40
* 37 131
+ 136 127
= 51 137
imp 138 40
all 139
imp 140 40
imp 141 40
imp 135 142
imp 143 40
+ 111 114
* 145 145
+ 146 111
v n7
+ 115 148
* 149 149
+ 150 115
+ 147 151
* 152 152
+ 153 147
s 154
+ 155 37
s 6
* 157 54
s 158
= 156 159
imp 160 40
all 161
imp 162 40
* 37 159
+ 164 154
= 51 165
imp 166 40
all 167
imp 168 40
imp 169 40
imp 163 170
imp 171 40
s 50
+ 173 37
= 174 0
imp 175 40
all 176
imp 177 40
s 51
+ 179 37
* 173 83
s 181
= 180 182
imp 183 40
all 184
imp 185 40
v n5
* 37 182
+ 188 51
= 187 189
imp 190 40
all 191
imp 192 40
imp 193 40
imp 186 194
imp 195 40
s 54
+ 197 37
s 173
* 199 83
s 200
= 198 201
imp 202 40
all 203
imp 204 40
* 37 201
+ 206 54
= 187 207
imp 208 40
all 209
imp 210 40
imp 211 40
imp 205 212
imp 213 40
v n6
+ 148 215
* 216 216
+ 217 148
+ 187 83
* 219 219
+ 220 187
+ 218 221
* 222 222
+ 223 218
= 114 224
+ 50 51
* 226 226
+ 227 50
+ 54 37
* 229 229
+ 230 54
+ 228 231
* 232 232
+ 233 228
= 115 234
v n28
* 148 236
v n27
* 215 238
+ 237 239
v n30
v n26
* 187 242
v n25
* 83 244
+ 243 245
* 241 246
v n29
* 83 242
* 187 244
+ 249 250
* 248 251
+ 247 252
+ 240 253
+ 254 51
* 215 236
* 148 238
+ 256 257
* 248 246
* 241 251
+ 259 260
+ 258 261
+ 262 50
= 255 263
* 148 242
* 215 244
+ 265 266
* 187 236
* 83 238
+ 268 269
+ 267 270
+ 271 37
* 215 242
* 148 244
+ 273 274
* 83 236
* 187 238
+ 276 277
+ 275 278
+ 279 54
= 272 280
imp 281 40
imp 56 282
imp 283 40
imp 284 40
imp 264 285
imp 286 40
imp 287 40
imp 53 288
imp 289 40
imp 290 40
imp 235 291
imp 292 40
imp 293 40
imp 225 294
imp 295 40
imp 296 40
all 297
imp 298 40
imp 299 40
all 300
imp 301 40
imp 302 40
all 303
imp 304 40
imp 305 40
all 306
imp 307 40
imp 308 40
all 309
imp 310 40
imp 311 40
all 312
imp 313 40
imp 314 40
all 315
imp 316 40
imp 317 40
all 318
imp 319 40
imp 214 320
imp 196 321
imp 178 322
all 323
all 324
all 325
imp 326 40
imp 172 327
imp 328 40
imp 329 40
imp 144 330
imp 331 40
imp 332 40
all 333
imp 334 40
imp 335 40
all 336
imp 337 40
imp 118 338
= 110 3
+ 32 37
= 341 110
imp 342 40
all 343
imp 344 40
+ 215 187
* 346 346
+ 347 215
* 91 91
+ 349 83
+ 348 350
* 351 351
+ 352 348
s 353
+ 354 37
s 0
* 356 54
s 357
= 355 358
imp 359 40
all 360
imp 361 40
* 37 358
+ 363 353
= 51 364
imp 365 40
all 366
imp 367 40
imp 368 40
imp 362 369
imp 370 40
= 174 60
imp 372 40
all 373
imp 374 40
v n32
* 148 376
v n31
* 215 378
+ 377 379
v n34
* 187 241
* 83 248
+ 382 383
* 381 384
v n33
* 83 241
* 187 248
+ 387 388
* 386 389
+ 385 390
+ 380 391
+ 392 51
* 215 376
* 148 378
+ 394 395
* 386 384
* 381 389
+ 397 398
+ 396 399
+ 400 50
= 393 401
* 148 241
* 215 248
+ 403 404
* 187 376
* 83 378
+ 406 407
+ 405 408
+ 409 37
* 215 241
* 148 248
+ 411 412
* 83 376
* 187 378
+ 414 415
+ 413 416
+ 417 54
= 410 418
imp 419 40
imp 56 420
imp 421 40
imp 422 40
imp 402 423
imp 424 40
imp 425 40
imp 53 426
imp 427 40
imp 428 40
imp 235 429
imp 430 40
imp 431 40
imp 225 432
imp 433 40
imp 434 40
all 435
imp 436 40
imp 437 40
all 438
imp 439 40
imp 440 40
all 441
imp 442 40
imp 443 40
all 444
imp 445 40
imp 446 40
all 447
imp 448 40
imp 449 40
all 450
imp 451 40
imp 452 40
all 453
imp 454 40
imp 455 40
all 456
imp 457 40
imp 214 458
imp 196 459
imp 375 460
all 461
all 462
all 463
imp 464 40
imp 371 465
imp 466 40
imp 467 40
imp 144 468
imp 469 40
imp 470 40
all 471
imp 472 40
imp 473 40
all 474
imp 475 40
= 110 50
= 111 51
= 114 37
= 115 54
imp 480 40
imp 479 481
imp 482 40
imp 483 40
imp 478 484
imp 485 40
imp 486 40
imp 477 487
imp 488 40
imp 476 489
all 490
all 491
all 492
all 493
imp 345 494
imp 340 495
imp 496 40
imp 339 497
imp 498 40
= 115 3
s 10
* 501 54
s 502
= 355 503
imp 504 40
all 505
imp 506 40
* 37 503
+ 508 353
= 51 509
imp 510 40
all 511
imp 512 40
imp 513 40
imp 507 514
imp 515 40
= 174 5
imp 517 40
all 518
imp 519 40
imp 520 322
all 521
all 522
all 523
imp 524 40
imp 516 525
imp 526 40
imp 527 40
imp 144 528
imp 529 40
imp 530 40
all 531
imp 532 40
imp 533 40
all 534
imp 535 40
imp 500 536
= 114 3
= 341 114
imp 539 40
all 540
imp 541 40
s 5
* 543 54
s 544
= 355 545
imp 546 40
all 547
imp 548 40
* 37 545
+ 550 353
= 51 551
imp 552 40
all 553
imp 554 40
imp 555 40
imp 549 556
imp 557 40
v n18
= 174 559
imp 560 40
all 561
imp 562 40
imp 563 460
all 564
all 565
all 566
imp 567 40
imp 558 568
imp 569 40
imp 570 40
imp 144 571
imp 572 40
imp 573 40
all 574
imp 575 40
imp 576 40
all 577
imp 578 40
= 148 50
= 215 51
= 187 37
= 83 54
imp 583 40
imp 582 584
imp 585 40
imp 586 40
imp 581 587
imp 588 40
imp 589 40
imp 580 590
imp 591 40
imp 579 592
all 593
all 594
all 595
all 596
imp 542 597
imp 538 598
imp 599 40
imp 537 600
imp 601 40
+ 10 114
s 603
+ 604 37
+ 110 111
= 605 606
imp 607 40
all 608
imp 609 40
+ 215 54
s 611
+ 612 37
+ 187 51
= 613 614
imp 615 40
all 616
imp 617 40
imp 610 618
imp 602 619
imp 499 620
imp 117 621
imp 113 622
imp 109 623
imp 34 624
imp 12 625
imp 8 626
imp 4 627
all 628
all 629
all 630
all 631
all 632
all 633
all 634
all 635
all 636
all 637
all 638
all 639
all 640
all 641
all 642
all 643
all 644
all 645"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFundMonotonicSignedLinked.target = (.imp Peanlib.PellFundMonotonicPPFormal.fullTarget (.imp PellFundMonotonicPNLinked.target (.imp Peanlib.PellFundMonotonicNPFormal.fullTarget (.imp Peanlib.PellFundMonotonicNNFormal.fullTarget fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellFundMonotonicPPFormal.fullTarget (.imp PellFundMonotonicPNLinked.target (.imp Peanlib.PellFundMonotonicNPFormal.fullTarget (.imp Peanlib.PellFundMonotonicNNFormal.fullTarget fullTarget)))) := terminalExact ▸ PellFundMonotonicSignedLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellFundMonotonicPPFormal.fullTarget)
    Peanlib.PellFundMonotonicPPFormal.fullPA.2.1 h0 Peanlib.PellFundMonotonicPPFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := PellFundMonotonicPNLinked.target)
    PellFundMonotonicPNLinked.paProof.2.1 h1 PellFundMonotonicPNLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.PellFundMonotonicNPFormal.fullTarget)
    Peanlib.PellFundMonotonicNPFormal.fullPA.2.1 h2 Peanlib.PellFundMonotonicNPFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.PellFundMonotonicNNFormal.fullTarget)
    Peanlib.PellFundMonotonicNNFormal.fullPA.2.1 h3 Peanlib.PellFundMonotonicNNFormal.fullDerivation
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFundMonotonicSignedFormal
#print axioms Peanlib.PellFundMonotonicSignedFormal.fullTargetExact
#print axioms Peanlib.PellFundMonotonicSignedFormal.fullDerivation
#print axioms Peanlib.PellFundMonotonicSignedFormal.fullPA
#print axioms Peanlib.PellFundMonotonicSignedFormal.exportedNegative
