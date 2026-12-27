import Replay
import FaulOddPrefixOneLinked
import FaulUniformPeelLinked
import FaulUniformZeroLinked
import FaulOddEqualCellFormal
namespace Peanlib.FaulOddPrefixOneFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulOddPrefixOneLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n8
= 12 13
imp 14 6
all 15
imp 16 6
v n1
s 18
+ 19 2
v n11
* 11 21
s 22
= 20 23
imp 24 6
all 25
imp 26 6
v n12
* 2 23
+ 29 18
= 28 30
imp 31 6
all 32
imp 33 6
imp 34 6
imp 27 35
imp 36 6
v n4
s 38
v n17
* 39 40
s 41
= 12 42
imp 43 6
all 44
imp 45 6
v n18
* 2 42
+ 48 10
= 47 49
imp 50 6
all 51
imp 52 6
imp 53 6
imp 46 54
imp 55 6
v n15
* 39 57
s 58
= 20 59
imp 60 6
all 61
imp 62 6
v n16
* 2 59
+ 65 18
= 64 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 63 71
imp 72 6
+ 2 2
= 38 74
imp 75 6
all 76
imp 77 6
= 10 18
imp 78 79
imp 78 6
= 10 2
imp 81 82
imp 83 6
imp 80 84
imp 85 6
imp 86 6
imp 73 87
imp 88 6
imp 89 6
imp 56 90
imp 91 6
imp 92 6
all 93
imp 94 6
imp 95 6
all 96
imp 97 6
imp 37 98
imp 17 99
all 100
all 101
v n9
* 11 103
s 104
= 20 105
imp 106 6
all 107
imp 108 6
v n10
* 2 105
+ 111 18
= 110 112
imp 113 6
all 114
imp 115 6
imp 116 6
imp 109 117
imp 118 6
= 12 59
imp 120 6
all 121
imp 122 6
+ 65 10
= 64 124
imp 125 6
all 126
imp 127 6
imp 128 6
imp 123 129
imp 130 6
= 20 42
imp 132 6
all 133
imp 134 6
+ 48 18
= 47 136
imp 137 6
all 138
imp 139 6
imp 140 6
imp 135 141
imp 142 6
imp 143 87
imp 144 6
imp 145 6
imp 131 146
imp 147 6
imp 148 6
all 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 119 154
imp 17 155
all 156
all 157
* 1 18
s 159
= 3 160
imp 161 6
all 162
imp 163 6
* 2 160
+ 165 0
= 10 166
imp 167 6
all 168
imp 169 6
imp 170 6
imp 164 171
imp 172 6
s 4
+ 174 2
s 1
* 176 18
s 177
= 175 178
imp 179 6
all 180
imp 181 6
* 2 178
+ 183 4
= 10 184
imp 185 6
all 186
imp 187 6
imp 188 6
imp 182 189
imp 190 6
= 20 1
imp 192 6
all 193
imp 194 6
v n3
s 196
* 197 38
s 198
= 12 199
imp 200 6
all 201
imp 202 6
v n5
* 2 199
+ 205 10
= 204 206
imp 207 6
all 208
imp 209 6
imp 210 6
imp 203 211
imp 212 6
s 204
v n20
* 214 215
s 216
= 12 217
imp 218 6
all 219
imp 220 6
v n21
* 2 217
+ 223 10
= 222 224
imp 225 6
all 226
imp 227 6
imp 228 6
imp 221 229
imp 230 6
s 28
+ 232 2
= 233 204
imp 234 6
all 235
imp 236 6
= 2 0
imp 237 238
+ 204 2
= 240 28
imp 241 6
all 242
imp 243 6
+ 13 196
= 245 57
+ 176 2
= 247 160
imp 248 6
all 249
imp 250 6
+ 165 1
= 10 252
imp 253 6
all 254
imp 255 6
imp 256 6
imp 251 257
imp 258 6
= 12 215
imp 260 6
all 261
imp 262 6
* 11 196
s 264
= 20 265
imp 266 6
all 267
imp 268 6
* 2 265
+ 270 18
= 38 271
imp 272 6
all 273
imp 274 6
imp 275 6
imp 269 276
imp 277 6
* 11 18
s 279
+ 280 2
s 11
* 282 196
s 283
= 281 284
imp 285 6
all 286
imp 287 6
* 2 284
+ 289 279
= 38 290
imp 291 6
all 292
imp 293 6
imp 294 6
imp 288 295
imp 296 6
imp 278 297
imp 263 298
all 299
all 300
+ 214 2
s 47
* 303 18
s 304
= 302 305
imp 306 6
all 307
imp 308 6
* 2 305
+ 310 204
= 10 311
imp 312 6
all 313
imp 314 6
imp 315 6
imp 309 316
imp 317 6
imp 318 6
imp 301 319
imp 320 6
imp 321 6
imp 259 322
imp 323 6
imp 324 6
all 325
imp 326 6
imp 327 6
all 328
imp 329 6
v n13
= 12 331
imp 332 6
all 333
imp 334 6
imp 335 298
all 336
all 337
+ 39 2
s 21
* 340 18
s 341
= 339 342
imp 343 6
all 344
imp 345 6
* 2 342
+ 347 38
= 10 348
imp 349 6
all 350
imp 351 6
imp 352 6
imp 346 353
imp 354 6
imp 355 6
imp 338 356
imp 357 6
imp 358 6
imp 259 359
imp 360 6
imp 361 6
all 362
imp 363 6
imp 364 6
all 365
imp 366 6
imp 17 298
all 368
all 369
+ 197 2
* 174 18
s 372
= 371 373
imp 374 6
all 375
imp 376 6
* 2 373
+ 378 196
= 10 379
imp 380 6
all 381
imp 382 6
imp 383 6
imp 377 384
imp 385 6
imp 386 6
imp 370 387
imp 388 6
imp 389 6
imp 259 390
imp 391 6
imp 392 6
all 393
imp 394 6
imp 395 6
all 396
imp 397 6
* 18 2
* 399 38
= 400 10
imp 401 6
imp 398 402
imp 403 6
imp 404 6
imp 367 405
imp 406 6
imp 407 6
imp 330 408
imp 409 6
imp 410 6
imp 246 411
imp 412 6
imp 413 6
all 414
imp 415 6
imp 416 6
all 417
imp 418 6
imp 419 6
all 420
imp 421 6
imp 422 6
all 423
imp 424 6
imp 244 425
imp 426 6
imp 239 427
imp 428 6
= 10 399
imp 430 6
imp 429 431
imp 432 6
imp 433 6
imp 231 434
imp 435 6
imp 436 6
all 437
imp 438 6
imp 439 6
all 440
imp 441 6
+ 10 18
s 443
+ 444 2
s 197
* 446 38
s 447
= 445 448
imp 449 6
all 450
imp 451 6
* 2 448
+ 453 443
= 204 454
imp 455 6
all 456
imp 457 6
imp 458 6
imp 452 459
imp 460 6
imp 461 6
imp 442 462
imp 463 6
imp 464 6
imp 213 465
imp 466 6
imp 467 6
all 468
imp 469 6
imp 470 6
all 471
imp 472 6
imp 195 473
all 474
imp 475 6
imp 191 476
imp 477 6
imp 478 6
imp 173 479
imp 480 6
imp 481 6
all 482
imp 483 6
imp 484 6
all 485
imp 486 6
= 302 178
imp 488 6
all 489
imp 490 6
+ 183 204
= 10 492
imp 493 6
all 494
imp 495 6
imp 496 6
imp 491 497
imp 498 6
* 214 47
s 500
= 12 501
imp 502 6
all 503
imp 504 6
v n19
* 2 501
+ 507 10
= 506 508
imp 509 6
all 510
imp 511 6
imp 512 6
imp 505 513
imp 514 6
imp 515 434
imp 516 6
imp 517 6
all 518
imp 519 6
imp 520 6
all 521
imp 522 6
imp 523 462
imp 524 6
imp 525 6
imp 213 526
imp 527 6
imp 528 6
all 529
imp 530 6
imp 531 6
all 532
imp 533 6
imp 195 534
all 535
imp 536 6
imp 499 537
imp 538 6
imp 539 6
imp 173 540
imp 541 6
imp 542 6
all 543
imp 544 6
imp 545 6
all 546
imp 547 6
= 339 178
imp 549 6
all 550
imp 551 6
+ 183 38
= 10 553
imp 554 6
all 555
imp 556 6
imp 557 6
imp 552 558
imp 559 6
* 214 64
s 561
= 12 562
imp 563 6
all 564
imp 565 6
* 2 562
+ 567 10
= 40 568
imp 569 6
all 570
imp 571 6
imp 572 6
imp 566 573
imp 574 6
imp 575 434
imp 576 6
imp 577 6
all 578
imp 579 6
imp 580 6
all 581
imp 582 6
imp 583 462
imp 584 6
imp 585 6
imp 213 586
imp 587 6
imp 588 6
all 589
imp 590 6
imp 591 6
all 592
imp 593 6
imp 195 594
all 595
imp 596 6
imp 560 597
imp 598 6
imp 599 6
imp 173 600
imp 601 6
imp 602 6
all 603
imp 604 6
imp 605 6
all 606
imp 607 6
= 371 178
imp 609 6
all 610
imp 611 6
+ 183 196
= 10 613
imp 614 6
all 615
imp 616 6
imp 617 6
imp 612 618
imp 619 6
v n14
* 214 621
s 622
= 12 623
imp 624 6
all 625
imp 626 6
* 2 623
+ 628 10
= 57 629
imp 630 6
all 631
imp 632 6
imp 633 6
imp 627 634
imp 635 6
imp 636 434
imp 637 6
imp 638 6
all 639
imp 640 6
imp 641 6
all 642
imp 643 6
imp 644 462
imp 645 6
imp 646 6
imp 213 647
imp 648 6
imp 649 6
all 650
imp 651 6
imp 652 6
all 653
imp 654 6
imp 195 655
all 656
imp 657 6
imp 620 658
imp 659 6
imp 660 6
imp 173 661
imp 662 6
imp 663 6
all 664
imp 665 6
imp 666 6
all 667
imp 668 6
+ 196 2
+ 443 0
= 670 671
imp 669 672
imp 608 673
imp 548 674
imp 487 675
imp 158 676
imp 102 677
imp 9 678
all 679
all 680
all 681
all 682
all 683
all 684
all 685
all 686
all 687
all 688
all 689
all 690
all 691
all 692"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulOddPrefixOneLinked.target = (.imp FaulUniformPeelLinked.target (.imp FaulUniformZeroLinked.target (.imp Peanlib.FaulOddEqualCellFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformPeelLinked.target (.imp FaulUniformZeroLinked.target (.imp Peanlib.FaulOddEqualCellFormal.fullTarget fullTarget))) := terminalExact ▸ FaulOddPrefixOneLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformPeelLinked.target)
    FaulUniformPeelLinked.paProof.2.1 h0 FaulUniformPeelLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulUniformZeroLinked.target)
    FaulUniformZeroLinked.paProof.2.1 h1 FaulUniformZeroLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulOddEqualCellFormal.fullTarget)
    Peanlib.FaulOddEqualCellFormal.fullPA.2.1 h2 Peanlib.FaulOddEqualCellFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulOddPrefixOneFormal
#print axioms Peanlib.FaulOddPrefixOneFormal.fullTargetExact
#print axioms Peanlib.FaulOddPrefixOneFormal.fullDerivation
#print axioms Peanlib.FaulOddPrefixOneFormal.fullPA
#print axioms Peanlib.FaulOddPrefixOneFormal.exportedNegative
