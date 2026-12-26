import Replay
import FaulKernelTruncatedOddLinked
import FaulKernelEvenTermTotalLinked
import FaulKernelOddTermTotalLinked
import FaulKernelEvenLastOddLinked
import FaulKernelFullCancelFormal
import FaulKernelEvenSnocLinked
import FaulKernelOddSnocLinked
import FaulKernelOddLastOddLinked
namespace Peanlib.FaulKernelTruncatedOddFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulKernelTruncatedOddLinked.target)))))))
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
imp 14 6
s 4
+ 16 2
= 17 0
imp 18 6
all 19
imp 20 6
v n2
z
= 22 23
imp 21 24
+ 0 2
= 26 4
imp 27 6
all 28
imp 29 6
v n7
v n3
+ 31 32
v n8
= 33 34
s 23
s 36
+ 37 2
v n1
* 36 39
s 40
= 38 41
imp 42 6
all 43
imp 44 6
* 2 41
+ 46 36
= 22 47
imp 48 6
all 49
imp 50 6
imp 51 6
imp 45 52
imp 53 6
s 22
+ 55 2
v n13
= 56 57
imp 58 6
all 59
imp 60 6
s 39
+ 62 2
* 55 32
s 64
= 63 65
imp 66 6
all 67
imp 68 6
* 2 65
+ 70 39
= 0 71
imp 72 6
all 73
imp 74 6
imp 75 6
imp 69 76
imp 77 6
* 55 39
s 79
+ 80 2
s 55
* 82 32
s 83
= 81 84
imp 85 6
all 86
imp 87 6
* 2 84
+ 89 79
= 0 90
imp 91 6
all 92
imp 93 6
imp 94 6
imp 88 95
imp 96 6
imp 78 97
imp 61 98
all 99
all 100
v n11
s 102
* 103 39
s 104
= 17 105
imp 106 6
all 107
imp 108 6
* 2 105
+ 110 4
= 22 111
imp 112 6
all 113
imp 114 6
imp 115 6
imp 109 116
imp 117 6
imp 118 6
imp 101 119
imp 120 6
imp 121 6
imp 54 122
imp 123 6
imp 124 6
all 125
imp 126 6
imp 127 6
all 128
imp 129 6
v n12
= 56 131
imp 132 6
all 133
imp 134 6
imp 135 98
all 136
all 137
v n10
s 139
* 140 39
s 141
= 3 142
imp 143 6
all 144
imp 145 6
* 2 142
+ 147 0
= 22 148
imp 149 6
all 150
imp 151 6
imp 152 6
imp 146 153
imp 154 6
imp 155 6
imp 138 156
imp 157 6
imp 158 6
imp 54 159
imp 160 6
imp 161 6
all 162
imp 163 6
imp 164 6
all 165
imp 166 6
= 56 34
imp 168 6
all 169
imp 170 6
imp 171 98
all 172
all 173
s 32
+ 175 2
v n6
s 177
* 178 39
s 179
= 176 180
imp 181 6
all 182
imp 183 6
* 2 180
+ 185 32
= 22 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 184 191
imp 192 6
imp 193 6
imp 174 194
imp 195 6
imp 196 6
imp 54 197
imp 198 6
imp 199 6
all 200
imp 201 6
imp 202 6
all 203
imp 204 6
* 39 2
* 206 177
= 207 22
imp 208 6
imp 205 209
imp 210 6
imp 211 6
imp 167 212
imp 213 6
imp 214 6
imp 130 215
imp 216 6
imp 217 6
imp 35 218
imp 219 6
imp 220 6
all 221
imp 222 6
imp 223 6
all 224
imp 225 6
imp 226 6
all 227
imp 228 6
imp 229 6
all 230
imp 231 6
imp 30 232
imp 233 6
imp 25 234
imp 235 6
+ 36 2
= 237 41
imp 238 6
all 239
imp 240 6
+ 46 23
= 22 242
imp 243 6
all 244
imp 245 6
imp 246 6
imp 241 247
imp 248 6
s 31
* 250 39
s 251
= 3 252
imp 253 6
all 254
imp 255 6
* 2 252
+ 257 0
= 22 258
imp 259 6
all 260
imp 261 6
imp 262 6
imp 256 263
imp 264 6
= 63 34
imp 266 6
all 267
imp 268 6
* 175 0
s 270
= 56 271
imp 272 6
all 273
imp 274 6
* 2 271
+ 276 22
= 4 277
imp 278 6
all 279
imp 280 6
imp 281 6
imp 275 282
imp 283 6
s 57
+ 285 2
= 286 177
imp 287 6
all 288
imp 289 6
= 2 23
imp 290 291
+ 177 2
= 293 57
imp 294 6
all 295
imp 296 6
v n9
+ 298 32
v n16
= 299 300
v n21
= 56 302
imp 303 6
all 304
imp 305 6
imp 306 98
all 307
all 308
v n19
s 310
* 311 39
s 312
= 17 313
imp 314 6
all 315
imp 316 6
* 2 313
+ 318 4
= 22 319
imp 320 6
all 321
imp 322 6
imp 323 6
imp 317 324
imp 325 6
imp 326 6
imp 309 327
imp 328 6
imp 329 6
imp 54 330
imp 331 6
imp 332 6
all 333
imp 334 6
imp 335 6
all 336
imp 337 6
v n14
= 56 339
imp 340 6
all 341
imp 342 6
imp 343 98
all 344
all 345
s 131
* 347 39
s 348
= 3 349
imp 350 6
all 351
imp 352 6
* 2 349
+ 354 0
= 22 355
imp 356 6
all 357
imp 358 6
imp 359 6
imp 353 360
imp 361 6
imp 362 6
imp 346 363
imp 364 6
imp 365 6
imp 54 366
imp 367 6
imp 368 6
all 369
imp 370 6
imp 371 6
all 372
imp 373 6
* 206 0
= 375 22
imp 376 6
imp 205 377
imp 378 6
imp 379 6
imp 374 380
imp 381 6
imp 382 6
imp 338 383
imp 384 6
imp 385 6
imp 301 386
imp 387 6
imp 388 6
all 389
imp 390 6
imp 391 6
all 392
imp 393 6
imp 394 6
all 395
imp 396 6
imp 397 6
all 398
imp 399 6
imp 297 400
imp 401 6
imp 292 402
imp 403 6
= 177 10
imp 405 6
all 406
imp 407 6
= 22 2
imp 408 409
imp 408 6
imp 411 24
imp 412 6
imp 410 413
imp 414 6
imp 415 6
imp 404 416
imp 417 6
imp 418 6
all 419
imp 420 6
= 17 102
imp 422 6
all 423
imp 424 6
imp 425 291
+ 102 2
= 427 4
imp 428 6
all 429
imp 430 6
+ 339 32
= 432 34
= 56 310
imp 434 6
all 435
imp 436 6
imp 437 98
all 438
all 439
v n17
s 441
* 442 39
s 443
= 3 444
imp 445 6
all 446
imp 447 6
* 2 444
+ 449 0
= 22 450
imp 451 6
all 452
imp 453 6
imp 454 6
imp 448 455
imp 456 6
imp 457 6
imp 440 458
imp 459 6
imp 460 6
imp 54 461
imp 462 6
imp 463 6
all 464
imp 465 6
imp 466 6
all 467
imp 468 6
imp 469 380
imp 470 6
imp 471 6
imp 130 472
imp 473 6
imp 474 6
imp 433 475
imp 476 6
imp 477 6
all 478
imp 479 6
imp 480 6
all 481
imp 482 6
imp 483 6
all 484
imp 485 6
imp 486 6
all 487
imp 488 6
imp 431 489
imp 490 6
imp 426 491
imp 492 6
= 22 206
imp 494 6
imp 493 495
imp 496 6
imp 497 6
imp 421 498
imp 499 6
imp 500 6
all 501
imp 502 6
imp 503 6
all 504
imp 505 6
+ 22 39
s 507
+ 508 2
s 175
* 510 0
s 511
= 509 512
imp 513 6
all 514
imp 515 6
* 2 512
+ 517 507
= 4 518
imp 519 6
all 520
imp 521 6
imp 522 6
imp 516 523
imp 524 6
imp 525 6
imp 506 526
imp 527 6
imp 528 6
imp 284 529
imp 530 6
imp 531 6
all 532
imp 533 6
imp 534 6
all 535
imp 536 6
imp 269 537
all 538
imp 539 6
imp 265 540
imp 541 6
imp 542 6
imp 249 543
imp 544 6
imp 545 6
all 546
imp 547 6
imp 548 6
all 549
imp 550 6
= 176 252
imp 552 6
all 553
imp 554 6
+ 257 32
= 22 556
imp 557 6
all 558
imp 559 6
imp 560 6
imp 555 561
imp 562 6
imp 411 409
imp 408 24
imp 565 6
imp 564 566
imp 567 6
imp 568 6
imp 404 569
imp 570 6
imp 571 6
all 572
imp 573 6
imp 574 498
imp 575 6
imp 576 6
all 577
imp 578 6
imp 579 6
all 580
imp 581 6
imp 582 526
imp 583 6
imp 584 6
imp 284 585
imp 586 6
imp 587 6
all 588
imp 589 6
imp 590 6
all 591
imp 592 6
imp 269 593
all 594
imp 595 6
imp 563 596
imp 597 6
imp 598 6
imp 249 599
imp 600 6
imp 601 6
all 602
imp 603 6
imp 604 6
all 605
imp 606 6
+ 2 22
= 39 608
imp 607 609
imp 551 610
imp 236 611
imp 15 612
imp 9 613
all 614
all 615
all 616
all 617
all 618"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulKernelTruncatedOddLinked.target = (.imp FaulKernelEvenTermTotalLinked.target (.imp FaulKernelOddTermTotalLinked.target (.imp FaulKernelEvenLastOddLinked.target (.imp Peanlib.FaulKernelFullCancelFormal.fullTarget (.imp FaulKernelEvenSnocLinked.target (.imp FaulKernelOddSnocLinked.target (.imp FaulKernelOddLastOddLinked.target fullTarget))))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulKernelEvenTermTotalLinked.target (.imp FaulKernelOddTermTotalLinked.target (.imp FaulKernelEvenLastOddLinked.target (.imp Peanlib.FaulKernelFullCancelFormal.fullTarget (.imp FaulKernelEvenSnocLinked.target (.imp FaulKernelOddSnocLinked.target (.imp FaulKernelOddLastOddLinked.target fullTarget))))))) := terminalExact ▸ FaulKernelTruncatedOddLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulKernelEvenTermTotalLinked.target)
    FaulKernelEvenTermTotalLinked.paProof.2.1 h0 FaulKernelEvenTermTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulKernelOddTermTotalLinked.target)
    FaulKernelOddTermTotalLinked.paProof.2.1 h1 FaulKernelOddTermTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := FaulKernelEvenLastOddLinked.target)
    FaulKernelEvenLastOddLinked.paProof.2.1 h2 FaulKernelEvenLastOddLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulKernelFullCancelFormal.fullTarget)
    Peanlib.FaulKernelFullCancelFormal.fullPA.2.1 h3 Peanlib.FaulKernelFullCancelFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := FaulKernelEvenSnocLinked.target)
    FaulKernelEvenSnocLinked.paProof.2.1 h4 FaulKernelEvenSnocLinked.paProof.2.2
  have h6 := Derives.app (m := .pa) (a := FaulKernelOddSnocLinked.target)
    FaulKernelOddSnocLinked.paProof.2.1 h5 FaulKernelOddSnocLinked.paProof.2.2
  have h7 := Derives.app (m := .pa) (a := FaulKernelOddLastOddLinked.target)
    FaulKernelOddLastOddLinked.paProof.2.1 h6 FaulKernelOddLastOddLinked.paProof.2.2
  exact h7
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulKernelTruncatedOddFormal
#print axioms Peanlib.FaulKernelTruncatedOddFormal.fullTargetExact
#print axioms Peanlib.FaulKernelTruncatedOddFormal.fullDerivation
#print axioms Peanlib.FaulKernelTruncatedOddFormal.fullPA
#print axioms Peanlib.FaulKernelTruncatedOddFormal.exportedNegative
