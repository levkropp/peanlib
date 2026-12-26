import Replay
import SiegelPower
import SiegelDivision
import SiegelFinite
import SiegelRadixextend
import SiegelRadixrelabel
import SiegelRadixrestrict
import SiegelRadixencode
import SiegelRadixbound
import SiegelRadixdecode
import SiegelRadixvalue
import SiegelRadixdigits
import SiegelRadixdigitbound
import SiegelRowtermtotal
import SiegelRowsumtotal
import SiegelRowsumbound
import SiegelRootsearch
import SiegelRoottotal
import SiegelCountbound
import SiegelImagetotal
import SiegelImagetab
import SiegelImagemap
import SiegelImagepigeon
import SiegelImagecollision
import SiegelCollisionextract
import SiegelCollision
import SiegelTerminal
open Peanis
namespace SiegelFormal
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

noncomputable def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
noncomputable def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n

noncomputable def powerTarget : Form := discharge 1 SiegelPower.target
theorem powerDerivation : Derives .pa [] powerTarget :=
  Derives.app (by rfl) (SiegelPower.paProof.2.2) (Replay.paProof.2.2)
noncomputable def finiteTarget : Form := discharge 1 SiegelFinite.target
theorem finiteDerivation : Derives .pa [] finiteTarget :=
  Derives.app (by rfl) (SiegelFinite.paProof.2.2) (Replay.paProof.2.2)
noncomputable def radixextendTarget : Form := discharge 1 SiegelRadixextend.target
theorem radixextendDerivation : Derives .pa [] radixextendTarget :=
  Derives.app (by rfl) (SiegelRadixextend.paProof.2.2) (Replay.paProof.2.2)
noncomputable def radixencodeTarget : Form := discharge 1 SiegelRadixencode.target
theorem radixencodeDerivation : Derives .pa [] radixencodeTarget :=
  Derives.app (by rfl) (SiegelRadixencode.paProof.2.2) (radixextendDerivation)
noncomputable def radixboundTarget : Form := discharge 1 SiegelRadixbound.target
theorem radixboundDerivation : Derives .pa [] radixboundTarget :=
  Derives.app (by rfl) (SiegelRadixbound.paProof.2.2) (SiegelRadixrestrict.paProof.2.2)
noncomputable def radixdecodeTarget : Form := discharge 3 SiegelRadixdecode.target
theorem radixdecodeDerivation : Derives .pa [] radixdecodeTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (SiegelRadixdecode.paProof.2.2) (Replay.paProof.2.2)) (radixextendDerivation)) (SiegelRadixrelabel.paProof.2.2)
noncomputable def radixvalueTarget : Form := discharge 1 SiegelRadixvalue.target
theorem radixvalueDerivation : Derives .pa [] radixvalueTarget :=
  Derives.app (by rfl) (SiegelRadixvalue.paProof.2.2) (SiegelRadixrestrict.paProof.2.2)
noncomputable def radixdigitsTarget : Form := discharge 2 SiegelRadixdigits.target
theorem radixdigitsDerivation : Derives .pa [] radixdigitsTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (SiegelRadixdigits.paProof.2.2) (SiegelDivision.paProof.2.2)) (SiegelRadixrestrict.paProof.2.2)
noncomputable def rowsumtotalTarget : Form := discharge 2 SiegelRowsumtotal.target
theorem rowsumtotalDerivation : Derives .pa [] rowsumtotalTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (SiegelRowsumtotal.paProof.2.2) (SiegelRowtermtotal.paProof.2.2)) (Replay.paProof.2.2)
noncomputable def rootsearchTarget : Form := discharge 1 SiegelRootsearch.target
theorem rootsearchDerivation : Derives .pa [] rootsearchTarget :=
  Derives.app (by rfl) (SiegelRootsearch.paProof.2.2) (powerDerivation)
noncomputable def roottotalTarget : Form := discharge 3 SiegelRoottotal.target
theorem roottotalDerivation : Derives .pa [] roottotalTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (SiegelRoottotal.paProof.2.2) (powerDerivation)) (rootsearchDerivation)) (Replay.paProof.2.2)
noncomputable def countboundTarget : Form := discharge 1 SiegelCountbound.target
theorem countboundDerivation : Derives .pa [] countboundTarget :=
  Derives.app (by rfl) (SiegelCountbound.paProof.2.2) (Replay.paProof.2.2)
noncomputable def imagetotalTarget : Form := discharge 7 SiegelImagetotal.target
theorem imagetotalDerivation : Derives .pa [] imagetotalTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (SiegelImagetotal.paProof.2.2) (radixdecodeDerivation)) (SiegelRadixdigitbound.paProof.2.2)) (Replay.paProof.2.2)) (rowsumtotalDerivation)) (radixencodeDerivation)) (SiegelRowsumbound.paProof.2.2)) (radixboundDerivation)
noncomputable def imagetabTarget : Form := discharge 1 SiegelImagetab.target
theorem imagetabDerivation : Derives .pa [] imagetabTarget :=
  Derives.app (by rfl) (SiegelImagetab.paProof.2.2) (Replay.paProof.2.2)
noncomputable def imagemapTarget : Form := discharge 2 SiegelImagemap.target
theorem imagemapDerivation : Derives .pa [] imagemapTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (SiegelImagemap.paProof.2.2) (imagetabDerivation)) (imagetotalDerivation)
noncomputable def imagepigeonTarget : Form := discharge 1 SiegelImagepigeon.target
theorem imagepigeonDerivation : Derives .pa [] imagepigeonTarget :=
  Derives.app (by rfl) (SiegelImagepigeon.paProof.2.2) (finiteDerivation)
noncomputable def imagecollisionTarget : Form := discharge 3 SiegelImagecollision.target
theorem imagecollisionDerivation : Derives .pa [] imagecollisionTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (SiegelImagecollision.paProof.2.2) (SiegelRadixdigitbound.paProof.2.2)) (radixvalueDerivation)) (radixdigitsDerivation)
noncomputable def collisionextractTarget : Form := discharge 1 SiegelCollisionextract.target
theorem collisionextractDerivation : Derives .pa [] collisionextractTarget :=
  Derives.app (by rfl) (SiegelCollisionextract.paProof.2.2) (imagecollisionDerivation)
noncomputable def collisionTarget : Form := discharge 3 SiegelCollision.target
theorem collisionDerivation : Derives .pa [] collisionTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (SiegelCollision.paProof.2.2) (imagemapDerivation)) (imagepigeonDerivation)) (collisionextractDerivation)
noncomputable def fullTarget : Form := discharge 4 SiegelTerminal.target
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (SiegelTerminal.paProof.2.2) (powerDerivation)) (roottotalDerivation)) (collisionDerivation)) (countboundDerivation)
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
v n2
= 11 12
imp 13 6
all 14
imp 15 6
v n1
= 3 17
imp 18 6
all 19
imp 20 6
v n4
s 22
+ 23 2
v n7
= 24 25
imp 26 6
all 27
imp 28 6
v n6
= 11 30
imp 31 6
all 32
imp 33 6
s 12
+ 35 2
* 22 30
+ 37 4
s 38
v n10
* 39 40
s 41
= 36 42
imp 43 6
all 44
imp 45 6
v n11
* 2 42
+ 48 12
= 47 49
imp 50 6
all 51
imp 52 6
imp 53 6
imp 46 54
imp 55 6
s 17
+ 57 2
v n8
* 39 59
s 60
= 58 61
imp 62 6
all 63
imp 64 6
v n9
* 2 61
+ 67 17
= 66 68
imp 69 6
all 70
imp 71 6
imp 72 6
imp 65 73
imp 74 6
+ 12 17
+ 76 2
v n5
= 77 78
imp 79 6
all 80
imp 81 6
* 17 2
= 83 0
imp 84 6
imp 82 85
imp 86 6
imp 75 87
imp 56 88
imp 34 89
imp 29 90
all 91
all 92
all 93
all 94
+ 78 12
= 96 22
s 1
+ 98 2
* 1 17
s 100
= 99 101
imp 102 6
all 103
imp 104 6
* 2 101
+ 106 1
= 12 107
imp 108 6
all 109
imp 110 6
imp 111 6
imp 105 112
imp 113 6
= 36 40
imp 115 6
all 116
imp 117 6
* 35 4
s 119
= 58 120
imp 121 6
all 122
imp 123 6
* 2 120
+ 125 17
= 22 126
imp 127 6
all 128
imp 129 6
imp 130 6
imp 124 131
imp 132 6
* 66 59
* 17 134
s 135
+ 136 2
s 35
* 138 4
s 139
= 137 140
imp 141 6
all 142
imp 143 6
* 2 140
+ 145 135
= 22 146
imp 147 6
all 148
imp 149 6
imp 150 6
imp 144 151
imp 152 6
imp 133 153
imp 118 154
all 155
all 156
s 59
* 158 17
s 159
= 24 160
imp 161 6
all 162
imp 163 6
* 2 160
+ 165 22
= 12 166
imp 167 6
all 168
imp 169 6
imp 170 6
imp 164 171
imp 172 6
imp 173 6
imp 157 174
imp 175 6
imp 176 6
imp 114 177
imp 178 6
imp 179 6
all 180
imp 181 6
imp 182 6
all 183
imp 184 6
= 36 66
imp 186 6
all 187
imp 188 6
* 17 25
s 190
+ 191 2
= 192 140
imp 193 6
all 194
imp 195 6
+ 145 190
= 22 197
imp 198 6
all 199
imp 200 6
imp 201 6
imp 196 202
imp 203 6
imp 133 204
imp 189 205
all 206
all 207
s 25
* 209 17
s 210
= 24 211
imp 212 6
all 213
imp 214 6
* 2 211
+ 216 22
= 12 217
imp 218 6
all 219
imp 220 6
imp 221 6
imp 215 222
imp 223 6
imp 224 6
imp 208 225
imp 226 6
imp 227 6
imp 114 228
imp 229 6
imp 230 6
all 231
imp 232 6
imp 233 6
all 234
imp 235 6
* 17 209
s 237
+ 238 2
= 239 140
imp 240 6
all 241
imp 242 6
+ 145 237
= 22 244
imp 245 6
all 246
imp 247 6
imp 248 6
imp 243 249
imp 250 6
imp 133 251
imp 189 252
all 253
all 254
= 11 211
imp 256 6
all 257
imp 258 6
+ 216 4
= 12 260
imp 261 6
all 262
imp 263 6
imp 264 6
imp 259 265
imp 266 6
imp 267 6
imp 255 268
imp 269 6
imp 270 6
imp 114 271
imp 272 6
imp 273 6
all 274
imp 275 6
imp 276 6
all 277
imp 278 6
+ 12 2
= 280 22
imp 281 6
all 282
imp 283 6
= 24 17
imp 285 6
all 286
imp 287 6
imp 288 6
imp 284 289
imp 290 6
imp 291 6
imp 279 292
imp 293 6
imp 294 6
imp 236 295
imp 296 6
imp 297 6
all 298
imp 299 6
imp 300 6
all 301
imp 302 6
= 36 47
imp 304 6
all 305
imp 306 6
* 35 78
s 308
= 58 309
imp 310 6
all 311
imp 312 6
* 2 309
+ 314 17
= 30 315
imp 316 6
all 317
imp 318 6
imp 319 6
imp 313 320
imp 321 6
= 58 209
imp 323 6
all 324
imp 325 6
imp 322 326
imp 307 327
all 328
all 329
imp 133 326
imp 307 331
all 332
all 333
v n12
= 11 335
imp 336 6
all 337
imp 338 6
* 10 30
s 340
= 36 341
imp 342 6
all 343
imp 344 6
* 2 341
+ 346 12
= 25 347
imp 348 6
all 349
imp 350 6
imp 351 6
imp 345 352
imp 353 6
* 10 22
s 355
= 58 356
imp 357 6
all 358
imp 359 6
* 2 356
+ 361 17
= 78 362
imp 363 6
all 364
imp 365 6
imp 366 6
imp 360 367
imp 368 6
= 17 2
imp 370 6
imp 371 6
imp 369 372
imp 373 6
imp 374 6
imp 354 375
imp 376 6
imp 377 6
imp 339 378
imp 379 6
imp 380 6
all 381
imp 382 6
imp 383 6
all 384
imp 385 6
imp 386 6
all 387
imp 388 6
= 58 47
imp 390 6
all 391
imp 392 6
= 3 101
imp 394 6
all 395
imp 396 6
+ 106 0
= 12 398
imp 399 6
all 400
imp 401 6
imp 402 6
imp 397 403
imp 404 6
v n13
s 406
* 407 17
s 408
= 11 409
imp 410 6
all 411
imp 412 6
* 2 409
+ 414 4
= 12 415
imp 416 6
all 417
imp 418 6
imp 419 6
imp 413 420
imp 421 6
v n14
= 58 423
imp 424 6
all 425
imp 426 6
= 36 356
imp 428 6
all 429
imp 430 6
+ 361 12
= 78 432
imp 433 6
all 434
imp 435 6
imp 436 6
imp 431 437
imp 438 6
v n20
* 47 440
+ 441 25
s 442
v n24
* 443 444
s 445
= 24 446
imp 447 6
all 448
imp 449 6
v n25
* 2 446
+ 452 22
= 451 453
imp 454 6
all 455
imp 456 6
imp 457 6
imp 450 458
imp 459 6
v n22
* 443 461
s 462
= 11 463
imp 464 6
all 465
imp 466 6
v n23
* 2 463
+ 469 4
= 468 470
imp 471 6
all 472
imp 473 6
imp 474 6
imp 467 475
imp 476 6
* 209 423
s 478
= 36 479
imp 480 6
all 481
imp 482 6
v n15
* 2 479
+ 485 12
= 484 486
imp 487 6
all 488
imp 489 6
imp 490 6
imp 483 491
imp 492 6
v n16
= 280 494
imp 495 6
all 496
imp 497 6
+ 17 2
= 499 484
imp 498 500
+ 494 2
= 502 12
imp 503 6
all 504
imp 505 6
= 2 0
imp 506 507
imp 508 6
imp 501 509
imp 510 6
* 4 17
* 12 2
+ 512 513
= 22 514
imp 515 6
imp 511 516
imp 517 6
imp 518 6
imp 493 519
imp 520 6
imp 521 6
imp 477 522
imp 523 6
imp 524 6
imp 460 525
imp 526 6
imp 527 6
all 528
imp 529 6
imp 530 6
all 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
s 76
+ 540 2
s 10
* 542 22
s 543
= 541 544
imp 545 6
all 546
imp 547 6
* 2 544
+ 549 76
= 78 550
imp 551 6
all 552
imp 553 6
imp 554 6
imp 548 555
imp 556 6
imp 557 6
imp 539 558
imp 559 6
imp 560 6
imp 439 561
imp 562 6
imp 563 6
all 564
imp 565 6
imp 566 6
all 567
imp 568 6
imp 427 569
all 570
imp 571 6
imp 422 572
imp 573 6
imp 574 6
imp 405 575
imp 576 6
imp 577 6
all 578
imp 579 6
imp 580 6
all 581
imp 582 6
* 209 335
s 584
= 36 585
imp 586 6
all 587
imp 588 6
* 2 585
+ 590 12
= 406 591
imp 592 6
all 593
imp 594 6
imp 595 6
imp 589 596
imp 597 6
imp 598 519
imp 599 6
imp 600 6
imp 477 601
imp 602 6
imp 603 6
imp 460 604
imp 605 6
imp 606 6
all 607
imp 608 6
imp 609 6
all 610
imp 611 6
imp 612 6
all 613
imp 614 6
imp 615 6
all 616
imp 617 6
imp 618 558
imp 619 6
imp 620 6
imp 439 621
imp 622 6
imp 623 6
all 624
imp 625 6
imp 626 6
all 627
imp 628 6
imp 427 629
all 630
imp 631 6
imp 422 632
imp 633 6
imp 634 6
imp 405 635
imp 636 6
imp 637 6
all 638
imp 639 6
imp 640 6
all 641
imp 642 6
imp 643 6
imp 583 644
imp 645 6
imp 646 6
all 647
imp 648 6
imp 393 649
all 650
imp 651 6
imp 389 652
imp 653 6
imp 654 6
imp 334 655
imp 656 6
imp 657 6
imp 330 658
imp 659 6
imp 660 6
all 661
imp 662 6
imp 663 6
all 664
imp 665 6
imp 666 6
all 667
imp 668 6
imp 669 6
all 670
imp 671 6
imp 672 6
imp 303 673
imp 674 6
imp 675 6
imp 185 676
imp 677 6
imp 678 6
imp 97 679
imp 680 6
imp 681 6
imp 9 682
imp 683 6
imp 684 6
all 685
imp 686 6
imp 687 6
all 688
imp 689 6
imp 690 6
all 691
imp 692 6
imp 95 693
imp 21 694
imp 16 695
imp 9 696
all 697
all 698
all 699
all 700
all 701
all 702
all 703"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨by decide, by decide, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h => nomatch h))
end SiegelFormal
#print axioms SiegelFormal.powerDerivation
#print axioms SiegelFormal.finiteDerivation
#print axioms SiegelFormal.radixextendDerivation
#print axioms SiegelFormal.radixencodeDerivation
#print axioms SiegelFormal.radixboundDerivation
#print axioms SiegelFormal.radixdecodeDerivation
#print axioms SiegelFormal.radixvalueDerivation
#print axioms SiegelFormal.radixdigitsDerivation
#print axioms SiegelFormal.rowsumtotalDerivation
#print axioms SiegelFormal.rootsearchDerivation
#print axioms SiegelFormal.roottotalDerivation
#print axioms SiegelFormal.countboundDerivation
#print axioms SiegelFormal.imagetotalDerivation
#print axioms SiegelFormal.imagetabDerivation
#print axioms SiegelFormal.imagemapDerivation
#print axioms SiegelFormal.imagepigeonDerivation
#print axioms SiegelFormal.imagecollisionDerivation
#print axioms SiegelFormal.collisionextractDerivation
#print axioms SiegelFormal.collisionDerivation
#print axioms SiegelFormal.fullDerivation
#print axioms SiegelFormal.fullTargetExact
#print axioms SiegelFormal.fullPA
#print axioms SiegelFormal.exportedNegative
