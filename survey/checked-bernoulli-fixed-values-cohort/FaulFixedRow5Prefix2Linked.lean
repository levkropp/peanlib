import Replay

namespace FaulFixedRow5Prefix2Linked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n5
s 22
+ 23 2
s 1
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 4
+ 42 2
= 43 25
imp 44 8
all 45
imp 46 8
s 12
+ 48 2
v n3
s 50
v n4
* 51 52
s 53
= 49 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 22 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n12
* 23 68
s 69
= 49 70
imp 71 8
all 72
imp 73 8
v n13
* 2 70
+ 76 12
= 75 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 74 82
imp 83 8
v n11
s 85
+ 86 2
= 87 22
imp 88 8
all 89
imp 90 8
= 2 0
imp 91 92
+ 22 2
= 94 85
imp 95 8
all 96
imp 97 8
v n8
+ 99 50
v n14
= 100 101
+ 25 2
= 103 6
imp 104 8
all 105
imp 106 8
+ 13 1
= 12 108
imp 109 8
all 110
imp 111 8
imp 112 8
imp 107 113
imp 114 8
v n19
= 49 116
imp 117 8
all 118
imp 119 8
* 48 50
s 121
= 43 122
imp 123 8
all 124
imp 125 8
* 2 122
+ 127 4
= 52 128
imp 129 8
all 130
imp 131 8
imp 132 8
imp 126 133
imp 134 8
* 48 4
s 136
+ 137 2
s 48
* 139 50
s 140
= 138 141
imp 142 8
all 143
imp 144 8
* 2 141
+ 146 136
= 52 147
imp 148 8
all 149
imp 150 8
imp 151 8
imp 145 152
imp 153 8
imp 135 154
imp 120 155
all 156
all 157
v n17
s 159
* 160 4
s 161
= 24 162
imp 163 8
all 164
imp 165 8
* 2 162
+ 167 22
= 12 168
imp 169 8
all 170
imp 171 8
imp 172 8
imp 166 173
imp 174 8
imp 175 8
imp 158 176
imp 177 8
imp 178 8
imp 115 179
imp 180 8
imp 181 8
all 182
imp 183 8
imp 184 8
all 185
imp 186 8
= 49 75
imp 188 8
all 189
imp 190 8
imp 191 155
all 192
all 193
s 52
+ 195 2
* 86 4
s 197
= 196 198
imp 199 8
all 200
imp 201 8
* 2 198
+ 203 52
= 12 204
imp 205 8
all 206
imp 207 8
imp 208 8
imp 202 209
imp 210 8
imp 211 8
imp 194 212
imp 213 8
imp 214 8
imp 115 215
imp 216 8
imp 217 8
all 218
imp 219 8
imp 220 8
all 221
imp 222 8
= 49 99
imp 224 8
all 225
imp 226 8
imp 227 155
all 228
all 229
+ 51 2
v n6
s 232
* 233 4
s 234
= 231 235
imp 236 8
all 237
imp 238 8
* 2 235
+ 240 50
= 12 241
imp 242 8
all 243
imp 244 8
imp 245 8
imp 239 246
imp 247 8
imp 248 8
imp 230 249
imp 250 8
imp 251 8
imp 115 252
imp 253 8
imp 254 8
all 255
imp 256 8
imp 257 8
all 258
imp 259 8
* 4 2
* 261 52
= 262 12
imp 263 8
imp 260 264
imp 265 8
imp 266 8
imp 223 267
imp 268 8
imp 269 8
imp 187 270
imp 271 8
imp 272 8
imp 102 273
imp 274 8
imp 275 8
all 276
imp 277 8
imp 278 8
all 279
imp 280 8
imp 281 8
all 282
imp 283 8
imp 284 8
all 285
imp 286 8
imp 98 287
imp 288 8
imp 93 289
imp 290 8
= 12 261
imp 292 8
imp 291 293
imp 294 8
imp 295 8
imp 84 296
imp 297 8
imp 298 8
all 299
imp 300 8
imp 301 8
all 302
imp 303 8
+ 12 4
s 305
+ 306 2
s 51
* 308 52
s 309
= 307 310
imp 311 8
all 312
imp 313 8
* 2 310
+ 315 305
= 22 316
imp 317 8
all 318
imp 319 8
imp 320 8
imp 314 321
imp 322 8
imp 323 8
imp 304 324
imp 325 8
imp 326 8
imp 67 327
imp 328 8
imp 329 8
all 330
imp 331 8
imp 332 8
all 333
imp 334 8
imp 47 335
all 336
imp 337 8
imp 41 338
imp 339 8
imp 340 8
imp 21 341
imp 342 8
imp 343 8
all 344
imp 345 8
imp 346 8
all 347
imp 348 8
* 1 22
s 350
= 49 351
imp 352 8
all 353
imp 354 8
* 2 351
+ 356 12
= 232 357
imp 358 8
all 359
imp 360 8
imp 361 8
imp 355 362
imp 363 8
* 25 22
s 365
= 43 366
imp 367 8
all 368
imp 369 8
* 2 366
+ 371 4
= 232 372
imp 373 8
all 374
imp 375 8
imp 376 8
imp 370 377
imp 378 8
* 50 2
+ 4 380
= 12 381
imp 379 382
imp 364 383
imp 349 384
all 385
all 386
all 387
all 388
all 389
all 390
= 231 28
imp 392 8
all 393
imp 394 8
+ 33 50
= 12 396
imp 397 8
all 398
imp 399 8
imp 400 8
imp 395 401
imp 402 8
* 23 85
s 404
= 49 405
imp 406 8
all 407
imp 408 8
* 2 405
+ 410 12
= 68 411
imp 412 8
all 413
imp 414 8
imp 415 8
imp 409 416
imp 417 8
s 26
s 419
s 420
+ 421 2
= 422 22
imp 423 8
all 424
imp 425 8
imp 426 92
= 94 420
imp 428 8
all 429
imp 430 8
= 100 420
= 49 420
imp 433 8
all 434
imp 435 8
imp 436 155
all 437
all 438
* 421 4
s 440
= 24 441
imp 442 8
all 443
imp 444 8
* 2 441
+ 446 22
= 12 447
imp 448 8
all 449
imp 450 8
imp 451 8
imp 445 452
imp 453 8
imp 454 8
imp 439 455
imp 456 8
imp 457 8
imp 115 458
imp 459 8
imp 460 8
all 461
imp 462 8
imp 463 8
all 464
imp 465 8
imp 466 270
imp 467 8
imp 468 8
imp 432 469
imp 470 8
imp 471 8
all 472
imp 473 8
imp 474 8
all 475
imp 476 8
imp 477 8
all 478
imp 479 8
imp 480 8
all 481
imp 482 8
imp 431 483
imp 484 8
imp 427 485
imp 486 8
imp 487 293
imp 488 8
imp 489 8
imp 418 490
imp 491 8
imp 492 8
all 493
imp 494 8
imp 495 8
all 496
imp 497 8
imp 498 324
imp 499 8
imp 500 8
imp 67 501
imp 502 8
imp 503 8
all 504
imp 505 8
imp 506 8
all 507
imp 508 8
imp 47 509
all 510
imp 511 8
imp 403 512
imp 513 8
imp 514 8
imp 21 515
imp 516 8
imp 517 8
all 518
imp 519 8
imp 520 8
all 521
imp 522 8
* 1 52
s 524
= 231 525
imp 526 8
all 527
imp 528 8
* 2 525
+ 530 50
= 22 531
imp 532 8
all 533
imp 534 8
imp 535 8
imp 529 536
imp 537 8
* 25 52
s 539
= 49 540
imp 541 8
all 542
imp 543 8
* 2 540
+ 545 12
= 22 546
imp 547 8
all 548
imp 549 8
imp 550 8
imp 544 551
imp 552 8
* 1 12
+ 0 554
* 420 4
+ 555 556
= 2 557
imp 553 558
imp 538 559
imp 523 560
all 561
all 562
all 563
all 564
all 565
imp 391 566"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
* 0 1
= 36 0
all 37
s 0
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
+ 39 1
* 39 5
s 68
= 67 69
bot
imp 70 71
all 72
imp 73 71
* 1 69
+ 75 0
= 17 76
imp 77 71
all 78
imp 79 71
imp 80 71
imp 74 81
imp 82 71
v n5
s 84
+ 85 1
s 39
s 87
* 88 5
s 89
= 86 90
imp 91 71
all 92
imp 93 71
* 1 90
+ 95 84
= 17 96
imp 97 71
all 98
imp 99 71
imp 100 71
imp 94 101
imp 102 71
= 7 87
imp 104 71
all 105
imp 106 71
s 17
+ 108 1
v n3
s 110
v n4
* 111 112
s 113
= 109 114
imp 115 71
all 116
imp 117 71
* 1 114
+ 119 17
= 84 120
imp 121 71
all 122
imp 123 71
imp 124 71
imp 118 125
imp 126 71
v n12
* 85 128
s 129
= 109 130
imp 131 71
all 132
imp 133 71
v n13
* 1 130
+ 136 17
= 135 137
imp 138 71
all 139
imp 140 71
imp 141 71
imp 134 142
imp 143 71
v n11
s 145
+ 146 1
= 147 84
imp 148 71
all 149
imp 150 71
= 1 0
imp 151 152
+ 84 1
= 154 145
imp 155 71
all 156
imp 157 71
v n8
+ 159 110
v n14
= 160 161
+ 87 1
= 163 69
imp 164 71
all 165
imp 166 71
+ 75 39
= 17 168
imp 169 71
all 170
imp 171 71
imp 172 71
imp 167 173
imp 174 71
v n19
= 109 176
imp 177 71
all 178
imp 179 71
* 108 110
s 181
= 7 182
imp 183 71
all 184
imp 185 71
* 1 182
+ 187 5
= 112 188
imp 189 71
all 190
imp 191 71
imp 192 71
imp 186 193
imp 194 71
* 108 5
s 196
+ 197 1
s 108
* 199 110
s 200
= 198 201
imp 202 71
all 203
imp 204 71
* 1 201
+ 206 196
= 112 207
imp 208 71
all 209
imp 210 71
imp 211 71
imp 205 212
imp 213 71
imp 195 214
imp 180 215
all 216
all 217
v n17
s 219
* 220 5
s 221
= 86 222
imp 223 71
all 224
imp 225 71
* 1 222
+ 227 84
= 17 228
imp 229 71
all 230
imp 231 71
imp 232 71
imp 226 233
imp 234 71
imp 235 71
imp 218 236
imp 237 71
imp 238 71
imp 175 239
imp 240 71
imp 241 71
all 242
imp 243 71
imp 244 71
all 245
imp 246 71
= 109 135
imp 248 71
all 249
imp 250 71
imp 251 215
all 252
all 253
s 112
+ 255 1
* 146 5
s 257
= 256 258
imp 259 71
all 260
imp 261 71
* 1 258
+ 263 112
= 17 264
imp 265 71
all 266
imp 267 71
imp 268 71
imp 262 269
imp 270 71
imp 271 71
imp 254 272
imp 273 71
imp 274 71
imp 175 275
imp 276 71
imp 277 71
all 278
imp 279 71
imp 280 71
all 281
imp 282 71
= 109 159
imp 284 71
all 285
imp 286 71
imp 287 215
all 288
all 289
+ 111 1
v n6
s 292
* 293 5
s 294
= 291 295
imp 296 71
all 297
imp 298 71
* 1 295
+ 300 110
= 17 301
imp 302 71
all 303
imp 304 71
imp 305 71
imp 299 306
imp 307 71
imp 308 71
imp 290 309
imp 310 71
imp 311 71
imp 175 312
imp 313 71
imp 314 71
all 315
imp 316 71
imp 317 71
all 318
imp 319 71
* 44 112
= 321 17
imp 322 71
imp 320 323
imp 324 71
imp 325 71
imp 283 326
imp 327 71
imp 328 71
imp 247 329
imp 330 71
imp 331 71
imp 162 332
imp 333 71
imp 334 71
all 335
imp 336 71
imp 337 71
all 338
imp 339 71
imp 340 71
all 341
imp 342 71
imp 343 71
all 344
imp 345 71
imp 158 346
imp 347 71
imp 153 348
imp 349 71
= 17 44
imp 351 71
imp 350 352
imp 353 71
imp 354 71
imp 144 355
imp 356 71
imp 357 71
all 358
imp 359 71
imp 360 71
all 361
imp 362 71
s 18
+ 364 1
s 111
* 366 112
s 367
= 365 368
imp 369 71
all 370
imp 371 71
* 1 368
+ 373 18
= 84 374
imp 375 71
all 376
imp 377 71
imp 378 71
imp 372 379
imp 380 71
imp 381 71
imp 363 382
imp 383 71
imp 384 71
imp 127 385
imp 386 71
imp 387 71
all 388
imp 389 71
imp 390 71
all 391
imp 392 71
imp 107 393
all 394
imp 395 71
imp 103 396
imp 397 71
imp 398 71
imp 83 399
imp 400 71
imp 401 71
all 402
imp 403 71
imp 404 71
all 405
imp 406 71
* 39 84
s 408
= 109 409
imp 410 71
all 411
imp 412 71
* 1 409
+ 414 17
= 292 415
imp 416 71
all 417
imp 418 71
imp 419 71
imp 413 420
imp 421 71
* 87 84
s 423
= 7 424
imp 425 71
all 426
imp 427 71
* 1 424
+ 429 5
= 292 430
imp 431 71
all 432
imp 433 71
imp 434 71
imp 428 435
imp 436 71
* 110 1
+ 5 438
= 17 439
imp 437 440
imp 422 441
imp 407 442
all 443
all 444
all 445
all 446
all 447
all 448
imp 449 449
= 5 1
s 88
s 452
* 453 5
+ 17 454
* 39 17
+ 0 456
+ 457 454
* 453 17
+ 110 459
= 460 1
+ 5 17
+ 5 462
+ 5 463
+ 5 464
+ 5 465
* 39 110
+ 0 467
+ 468 459
= 1 469
= 469 1
+ 5 5
+ 5 472
+ 5 473
+ 5 474
+ 17 475
+ 17 17
+ 17 477
+ 17 478
+ 17 479
+ 110 480
= 481 1
+ 17 474
+ 5 483
+ 110 479
+ 17 485
= 486 25
= 485 1
+ 17 473
+ 5 489
+ 110 478
+ 17 491
= 492 25
= 491 1
+ 17 472
+ 5 495
+ 110 477
+ 17 497
= 498 25
= 497 1
+ 5 18
+ 110 17
+ 17 502
= 503 25
+ 110 1
+ 1 110
= 505 506
hyp
spec 15 17 508
spec 507 5 509
refl 501
law 511
subst 504 18 462 510 512
+ 110 25
+ 17 505
= 514 515
+ 112 8
+ 112 1
+ 5 518
= 517 519
all 520
spec 34 17 508
spec 521 5 522
spec 516 5 523
subst 500 501 463 513 524
refl 496
law 526
subst 499 495 463 525 527
spec 516 472 523
subst 494 496 464 528 529
refl 490
law 531
subst 493 489 464 530 532
spec 516 473 523
subst 488 490 465 533 534
refl 484
law 536
subst 487 483 465 535 537
spec 516 474 523
subst 482 484 466 538 539
= 460 505
= 459 1
+ 39 39
+ 39 543
+ 39 544
+ 39 545
* 546 5
* 546 17
= 548 1
* 545 5
+ 68 550
* 545 17
+ 456 552
= 553 1
+ 5 550
+ 17 552
= 556 25
= 552 1
* 544 5
+ 68 559
* 544 17
+ 456 561
= 562 1
+ 5 559
+ 17 561
= 565 25
= 561 1
* 543 5
+ 68 568
* 543 17
+ 456 570
= 571 1
+ 5 568
+ 17 570
= 574 25
= 570 1
+ 68 68
+ 456 456
= 578 1
+ 5 68
+ 17 456
= 581 25
spec 41 5 508
refl 580
law 584
subst 582 68 5 583 585
+ 1 456
= 578 587
refl 577
law 589
subst 588 68 5 583 590
subst 579 580 472 586 591
* 543 1
+ 40 40
= 593 594
+ 39 5
* 596 1
+ 40 44
= 597 598
all 599
spec 65 39 508
spec 600 39 601
spec 595 5 602
subst 576 577 472 592 603
refl 573
law 605
subst 575 568 472 604 606
+ 1 570
= 571 608
refl 569
law 610
subst 609 68 5 583 611
subst 572 573 473 607 612
* 544 1
+ 40 593
= 614 615
spec 600 543 601
spec 616 5 617
subst 567 569 473 613 618
refl 564
law 620
subst 566 559 473 619 621
+ 1 561
= 562 623
refl 560
law 625
subst 624 68 5 583 626
subst 563 564 474 622 627
* 545 1
+ 40 614
= 629 630
spec 600 544 601
spec 631 5 632
subst 558 560 474 628 633
refl 555
law 635
subst 557 550 474 634 636
+ 1 552
= 553 638
refl 551
law 640
subst 639 68 5 583 641
subst 554 555 475 637 642
* 546 1
+ 40 629
= 644 645
spec 600 545 601
spec 646 5 647
subst 549 551 475 643 648
* 1 17
= 459 650
= 453 1
+ 545 39
= 653 1
+ 544 39
+ 39 655
= 656 67
= 655 1
+ 543 39
+ 39 659
= 660 67
+ 543 1
+ 39 67
= 662 663
+ 596 1
+ 39 8
= 665 666
all 667
spec 23 39 508
spec 668 39 669
spec 664 39 670
refl 660
law 672
subst 661 659 544 671 673
+ 544 1
+ 39 662
= 675 676
spec 668 543 669
spec 677 39 678
subst 658 660 545 674 679
refl 656
law 681
subst 657 655 545 680 682
+ 545 1
+ 39 675
= 684 685
spec 668 544 669
spec 686 39 687
subst 654 656 546 683 688
s 545
= 1 653
+ 545 0
s 692
s 1
= 693 694
add0 545
law 696
refl 693
law 698
subst 695 692 545 697 699
addS 545 0
law 701
subst 654 693 690 700 702
refl 653
law 704
subst 691 653 690 703 705
= 453 694
= 452 1
s 544
= 1 655
+ 544 0
s 711
= 712 694
add0 544
law 714
refl 712
law 716
subst 713 711 544 715 717
addS 544 0
law 719
subst 658 712 709 718 720
refl 655
law 722
subst 710 655 709 721 723
= 452 694
= 88 1
s 543
= 1 659
= 659 1
+ 543 0
s 730
= 731 694
add0 543
law 733
refl 731
law 735
subst 732 730 543 734 736
addS 543 0
law 738
subst 729 731 727 737 739
refl 659
law 741
subst 728 659 727 740 742
= 88 694
= 1 543
= 543 1
+ 39 0
s 747
= 748 694
add0 39
law 750
refl 748
law 752
subst 749 747 39 751 753
addS 39 0
law 755
subst 746 748 87 754 756
refl 543
law 758
subst 745 543 87 757 759
refl 88
law 761
subst 744 87 543 760 762
subst 726 727 659 743 763
subst 726 659 544 671 764
refl 452
law 766
subst 725 88 544 765 767
subst 708 709 655 724 768
subst 708 655 545 680 769
refl 453
law 771
subst 707 452 545 770 772
subst 652 690 653 706 773
subst 652 653 546 689 774
refl 454
law 776
subst 651 453 546 775 777
subst 542 547 475 649 778
refl 455
law 780
subst 541 454 475 779 781
+ 1 459
= 469 783
= 468 1
+ 0 17
spec 3 17 508
= 468 2
spec 41 17 508
refl 457
law 790
subst 788 456 17 789 791
subst 785 786 17 787 792
refl 458
law 794
subst 784 457 17 793 795
subst 471 455 476 782 796
subst 471 476 466 540 797
subst 470 458 466 798 795
subst 461 476 466 540 782
subst 461 466 458 799 800
* 87 112
s 802
= 109 803
imp 804 71
all 805
imp 806 71
* 1 803
+ 808 17
= 84 809
imp 810 71
all 811
imp 812 71
imp 813 71
imp 807 814
imp 815 71
* 39 112
s 817
= 291 818
imp 819 71
all 820
imp 821 71
* 1 818
+ 823 110
= 84 824
imp 825 71
all 826
imp 827 71
imp 828 71
imp 822 829
imp 830 71
= 291 90
imp 832 71
all 833
imp 834 71
+ 95 110
= 17 836
imp 837 71
all 838
imp 839 71
imp 840 71
imp 835 841
imp 842 71
* 85 145
s 844
= 109 845
imp 846 71
all 847
imp 848 71
* 1 845
+ 850 17
= 128 851
imp 852 71
all 853
imp 854 71
imp 855 71
imp 849 856
imp 857 71
s 453
+ 859 1
= 860 84
imp 861 71
all 862
imp 863 71
imp 864 152
= 154 453
imp 866 71
all 867
imp 868 71
= 160 453
= 109 453
imp 871 71
all 872
imp 873 71
imp 874 215
all 875
all 876
* 859 5
s 878
= 86 879
imp 880 71
all 881
imp 882 71
* 1 879
+ 884 84
= 17 885
imp 886 71
all 887
imp 888 71
imp 889 71
imp 883 890
imp 891 71
imp 892 71
imp 877 893
imp 894 71
imp 895 71
imp 175 896
imp 897 71
imp 898 71
all 899
imp 900 71
imp 901 71
all 902
imp 903 71
imp 904 329
imp 905 71
imp 906 71
imp 870 907
imp 908 71
imp 909 71
all 910
imp 911 71
imp 912 71
all 913
imp 914 71
imp 915 71
all 916
imp 917 71
imp 918 71
all 919
imp 920 71
imp 869 921
imp 922 71
imp 865 923
imp 924 71
imp 925 352
imp 926 71
imp 927 71
imp 858 928
imp 929 71
imp 930 71
all 931
imp 932 71
imp 933 71
all 934
imp 935 71
imp 936 382
imp 937 71
imp 938 71
imp 127 939
imp 940 71
imp 941 71
all 942
imp 943 71
imp 944 71
all 945
imp 946 71
imp 107 947
all 948
imp 949 71
imp 843 950
imp 951 71
imp 952 71
imp 83 953
imp 954 71
imp 955 71
all 956
imp 957 71
imp 958 71
all 959
imp 960 71
= 256 90
imp 962 71
all 963
imp 964 71
+ 95 112
= 17 966
imp 967 71
all 968
imp 969 71
imp 970 71
imp 965 971
imp 972 71
imp 144 928
imp 974 71
imp 975 71
all 976
imp 977 71
imp 978 71
all 979
imp 980 71
imp 981 382
imp 982 71
imp 983 71
imp 127 984
imp 985 71
imp 986 71
all 987
imp 988 71
imp 989 71
all 990
imp 991 71
imp 107 992
all 993
imp 994 71
imp 973 995
imp 996 71
imp 997 71
imp 83 998
imp 999 71
imp 1000 71
all 1001
imp 1002 71
imp 1003 71
all 1004
imp 1005 71
= 256 409
imp 1007 71
all 1008
imp 1009 71
+ 414 112
= 292 1011
imp 1012 71
all 1013
imp 1014 71
imp 1015 71
imp 1010 1016
imp 1017 71
* 453 1
+ 110 1019
= 5 1020
imp 437 1021
imp 1018 1022
imp 1006 1023
* 85 135
s 1025
= 109 1026
imp 1027 71
all 1028
imp 1029 71
* 1 1026
+ 1031 17
= 161 1032
imp 1033 71
all 1034
imp 1035 71
imp 1036 71
imp 1030 1037
imp 1038 71
imp 1039 928
imp 1040 71
imp 1041 71
all 1042
imp 1043 71
imp 1044 71
all 1045
imp 1046 71
imp 1047 382
imp 1048 71
imp 1049 71
imp 127 1050
imp 1051 71
imp 1052 71
all 1053
imp 1054 71
imp 1055 71
all 1056
imp 1057 71
imp 107 1058
all 1059
imp 1060 71
imp 103 1061
imp 1062 71
imp 1063 71
imp 83 1064
imp 1065 71
imp 1066 71
all 1067
imp 1068 71
imp 1069 71
all 1070
imp 1071 71
* 39 292
s 1073
= 109 1074
imp 1075 71
all 1076
imp 1077 71
v n7
* 1 1074
+ 1080 17
= 1079 1081
imp 1082 71
all 1083
imp 1084 71
imp 1085 71
imp 1078 1086
imp 1087 71
* 87 292
s 1089
= 7 1090
imp 1091 71
all 1092
imp 1093 71
* 1 1090
+ 1095 5
= 1079 1096
imp 1097 71
all 1098
imp 1099 71
imp 1100 71
imp 1094 1101
imp 1102 71
+ 5 1019
= 17 1104
imp 1103 1105
imp 1088 1106
imp 1072 1107
all 1108
* 85 161
s 1110
= 109 1111
imp 1112 71
all 1113
imp 1114 71
v n15
* 1 1111
+ 1117 17
= 1116 1118
imp 1119 71
all 1120
imp 1121 71
imp 1122 71
imp 1115 1123
imp 1124 71
imp 1125 928
imp 1126 71
imp 1127 71
all 1128
imp 1129 71
imp 1130 71
all 1131
imp 1132 71
imp 1133 382
imp 1134 71
imp 1135 71
imp 127 1136
imp 1137 71
imp 1138 71
all 1139
imp 1140 71
imp 1141 71
all 1142
imp 1143 71
imp 107 1144
all 1145
imp 1146 71
imp 103 1147
imp 1148 71
imp 1149 71
imp 83 1150
imp 1151 71
imp 1152 71
all 1153
imp 1154 71
imp 1155 71
all 1156
imp 1157 71
* 39 1079
s 1159
= 109 1160
imp 1161 71
all 1162
imp 1163 71
* 1 1160
+ 1165 17
= 159 1166
imp 1167 71
all 1168
imp 1169 71
imp 1170 71
imp 1164 1171
imp 1172 71
* 87 1079
s 1174
= 7 1175
imp 1176 71
all 1177
imp 1178 71
* 1 1175
+ 1180 5
= 159 1181
imp 1182 71
all 1183
imp 1184 71
imp 1185 71
imp 1179 1186
imp 1187 71
imp 1188 1105
imp 1173 1189
imp 1158 1190
all 1191
all 1192
* 85 1116
s 1194
= 109 1195
imp 1196 71
all 1197
imp 1198 71
v n16
* 1 1195
+ 1201 17
= 1200 1202
imp 1203 71
all 1204
imp 1205 71
imp 1206 71
imp 1199 1207
imp 1208 71
imp 1209 355
imp 1210 71
imp 1211 71
all 1212
imp 1213 71
imp 1214 71
all 1215
imp 1216 71
imp 1217 382
imp 1218 71
imp 1219 71
imp 127 1220
imp 1221 71
imp 1222 71
all 1223
imp 1224 71
imp 1225 71
all 1226
imp 1227 71
imp 107 1228
all 1229
imp 1230 71
imp 103 1231
imp 1232 71
imp 1233 71
imp 83 1234
imp 1235 71
imp 1236 71
all 1237
imp 1238 71
imp 1239 71
all 1240
imp 1241 71
* 39 159
s 1243
= 109 1244
imp 1245 71
all 1246
imp 1247 71
v n9
* 1 1244
+ 1250 17
= 1249 1251
imp 1252 71
all 1253
imp 1254 71
imp 1255 71
imp 1248 1256
imp 1257 71
* 87 159
s 1259
= 7 1260
imp 1261 71
all 1262
imp 1263 71
* 1 1260
+ 1265 5
= 1249 1266
imp 1267 71
all 1268
imp 1269 71
imp 1270 71
imp 1264 1271
imp 1272 71
imp 1273 440
imp 1258 1274
imp 1242 1275
all 1276
all 1277
all 1278
= 219 137
imp 1280 71
all 1281
imp 1282 71
imp 1283 71
imp 134 1284
imp 1285 71
imp 1286 355
imp 1287 71
imp 1288 71
all 1289
imp 1290 71
imp 1291 71
all 1292
imp 1293 71
imp 1294 382
imp 1295 71
imp 1296 71
imp 127 1297
imp 1298 71
imp 1299 71
all 1300
imp 1301 71
imp 1302 71
all 1303
imp 1304 71
imp 107 1305
all 1306
imp 1307 71
imp 103 1308
imp 1309 71
imp 1310 71
imp 83 1311
imp 1312 71
imp 1313 71
all 1314
imp 1315 71
imp 1316 71
all 1317
imp 1318 71
v n10
= 1320 415
imp 1321 71
all 1322
imp 1323 71
imp 1324 71
imp 413 1325
imp 1326 71
= 1320 430
imp 1328 71
all 1329
imp 1330 71
imp 1331 71
imp 428 1332
imp 1333 71
imp 1334 440
imp 1327 1335
imp 1319 1336
all 1337
all 1338
all 1339
all 1340
mp 449 508 508
spec 448 112 1342
spec 1341 110 1343
spec 1279 453 1344
spec 1193 1 1345
spec 1109 17 1346
spec 1024 5 1347
mp 961 1348 508
mp 831 1349 508
mp 816 1350 508
subst 451 455 458 801 1351
intro 1352
intro 1353
intro 1354
gen 1355
gen 1356
gen 1357
gen 1358
gen 1359
intro 1360
intro 1361
intro 508
mp 450 1362 1363
intro 1364
* 502 5
= 1366 1
* 1 18
* 5 502
= 1369 1
+ 650 49
* 5 110
* 5 17
+ 1372 1373
= 1374 1
+ 55 49
* 110 5
+ 1377 1373
+ 1377 1
= 1378 1379
spec 51 1 508
spec 50 5 1381
refl 1376
law 1383
subst 1380 49 44 1382 1384
+ 1 1373
= 1374 1386
spec 50 17 1381
refl 1371
law 1389
subst 1387 650 55 1388 1390
subst 1375 1376 62 1385 1391
* 5 505
+ 1372 44
= 1393 1394
spec 59 1 508
spec 58 17 1396
spec 1395 5 1397
subst 1370 1371 62 1392 1398
* 502 1
* 1 502
= 1400 1401
spec 51 18 508
spec 1402 1 1403
subst 1367 1368 62 1399 1404
gen 1405
gen 1406
gen 1407
mp 66 1365 1408
intro 1409
+ 5 694
* 17 1411
* 17 694
+ 54 1413
= 1412 1414
imp 57 1415
all 1416
+ 1 0
* 5 1418
* 5 0
+ 44 1420
= 1419 1421
ind 57
+ 5 0
* 17 1424
= 1425 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 1429 1430
* 17 0
= 1 1432
mul0 5
law 1434
refl 1420
law 1436
subst 1433 1420 0 1435 1437
refl 1428
law 1439
subst 1431 0 1420 1438 1440
= 1 1429
add0 44
law 1443
subst 1442 1428 44 1444 1440
subst 1427 1428 1421 1441 1445
= 1425 55
add0 1
law 1448
refl 1419
law 1450
subst 1447 1418 1 1449 1451
subst 1426 44 1421 1446 1452
mp 1422 1423 1453
+ 17 6
* 110 1455
= 1456 1
* 17 9
* 110 364
= 1459 1
+ 53 17
* 110 18
+ 1462 110
= 1463 1
+ 56 17
* 110 17
+ 1466 1377
+ 1467 110
= 1468 1
+ 55 17
+ 54 1470
+ 1377 110
+ 1466 1472
+ 1466 1
= 1473 1474
* 110 6
= 1 1476
mulS 17 1
law 1478
refl 1413
law 1480
subst 1477 1413 1470 1479 1481
refl 1471
law 1483
subst 1475 1470 1413 1482 1484
+ 1467 1
+ 1466 1379
= 1486 1487
* 112 110
+ 1489 5
+ 1490 1
+ 1489 8
= 1491 1492
all 1493
spec 23 54 508
spec 1494 55 1495
spec 1488 17 1496
subst 1469 1471 1414 1485 1497
= 1463 506
refl 1461
law 1500
subst 1499 53 56 508 1501
subst 1464 1465 1414 1498 1502
mulS 17 8
law 1504
subst 1460 1461 1414 1503 1505
= 1456 438
addS 5 1
law 1508
refl 1412
law 1510
subst 1507 1411 9 1509 1511
subst 1457 1458 1414 1506 1512
intro 1513
gen 1514
mp 1417 1454 1515
gen 1516
gen 1517
mp 60 1410 1518
intro 1519
* 5 694
* 694 5
= 1521 1522
imp 50 1523
all 1524
* 1 0
= 1526 36
ind 50
= 1420 1
* 0 5
= 1 1530
spec 37 1 508
refl 36
law 1533
subst 1531 36 0 1532 1534
mul0 1
law 1536
subst 1529 0 36 1535 1537
mp 1527 1528 1538
* 17 6
= 1540 1
+ 44 5
+ 54 17
= 1543 1
+ 49 5
* 6 17
= 1 1546
spec 47 1 508
spec 46 5 1548
refl 1522
law 1550
subst 1547 1522 1545 1549 1551
+ 1 17
= 1543 1553
refl 1542
law 1555
subst 1554 44 49 508 1556
subst 1544 1545 1522 1552 1557
mulS 5 1
law 1559
subst 1541 1542 1522 1558 1560
intro 1561
gen 1562
mp 1525 1539 1563
gen 1564
mp 52 1520 1565
intro 1566
* 6 694
+ 1521 694
= 1568 1569
imp 46 1570
all 1571
* 694 0
+ 1526 0
= 1573 1574
ind 46
* 6 0
= 1577 1
= 0 1
+ 1420 0
= 1 1580
add0 1526
law 1582
refl 1574
law 1584
subst 1581 1574 1526 1583 1585
= 1 1420
refl 1526
law 1588
subst 1587 1526 0 1537 1589
subst 1579 1526 1574 1586 1590
mul0 694
law 1592
subst 1578 0 1574 1591 1593
mp 1575 1576 1594
* 108 6
= 1596 1
+ 43 6
+ 196 108
= 1599 1
+ 45 6
+ 54 5
+ 1602 108
= 1603 1
+ 45 5
s 1605
+ 1602 17
s 1607
= 1608 1
+ 1542 1
s 1610
+ 1543 5
s 1612
= 1613 1
+ 1542 694
+ 1543 6
+ 1 6
= 1616 1617
= 1 1540
refl 1521
law 1620
subst 1619 1521 1542 1560 1621
refl 1615
law 1623
subst 1618 1542 1521 1622 1624
= 1 1616
addS 1542 1
law 1627
subst 1626 1615 1611 1628 1624
subst 1614 1615 1569 1625 1629
= 1608 694
+ 1602 1
+ 1430 5
= 1632 1633
+ 1466 5
+ 1635 1
+ 1474 5
= 1636 1637
all 1638
spec 29 44 508
spec 1639 1 1640
spec 1634 5 1641
refl 1606
law 1643
subst 1631 1605 1610 1642 1644
subst 1609 1611 1569 1630 1645
addS 45 5
law 1647
subst 1604 1606 1569 1646 1648
+ 1 108
= 1599 1650
refl 1598
law 1652
subst 1651 43 45 508 1653
subst 1600 1601 1569 1649 1654
mulS 6 1
law 1656
subst 1597 1598 1569 1655 1657
intro 1658
gen 1659
mp 1572 1595 1660
gen 1661
mp 48 1567 1662
intro 1663
* 39 694
= 1665 694
imp 41 1666
all 1667
* 39 0
= 1669 0
ind 41
mul0 39
law 1672
mp 1670 1671 1673
* 39 6
= 1675 1
+ 40 39
+ 68 39
= 1678 1
+ 40 0
s 1680
+ 68 0
s 1682
= 1683 1
s 40
= 69 694
refl 1685
law 1687
subst 1686 40 1 508 1688
= 1683 694
add0 40
law 1691
refl 1681
law 1693
subst 1690 1680 40 1692 1694
subst 1684 1685 694 1689 1695
addS 40 0
law 1697
subst 1679 1681 694 1696 1698
mulS 39 1
law 1700
subst 1676 1677 694 1699 1701
intro 1702
gen 1703
mp 1668 1674 1704
mp 42 1664 1705
intro 1706
* 0 694
= 1708 0
imp 37 1709
all 1710
* 0 0
= 1712 0
ind 37
mul0 0
law 1715
mp 1713 1714 1716
* 0 6
= 1718 1
+ 36 0
+ 1530 0
= 1721 1
add0 36
law 1723
subst 1722 36 0 508 1724
mulS 0 1
law 1726
subst 1719 1720 0 1725 1727
intro 1728
gen 1729
mp 1711 1717 1730
mp 38 1707 1731
intro 1732
+ 110 18
= 1734 1
+ 502 5
= 1736 1
+ 462 1
+ 17 110
+ 1739 1
= 1740 515
+ 110 5
+ 1742 1
+ 110 8
= 1743 1744
all 1745
spec 23 5 508
spec 1746 17 1747
spec 1741 1 1748
= 1736 13
refl 19
law 1751
subst 1750 18 462 510 1752
subst 1737 1738 31 1749 1753
= 1 1736
+ 502 1
= 1756 514
+ 112 5
+ 1758 1
= 1759 517
all 1760
spec 23 17 508
spec 1761 5 1762
spec 1757 1 1763
subst 1755 19 20 1764 1752
subst 1735 19 31 1754 1765
gen 1766
gen 1767
gen 1768
mp 35 1733 1769
intro 1770
+ 17 13
+ 1742 17
= 1 1773
spec 1761 1 1762
spec 1745 5 1775
refl 26
law 1777
subst 1774 26 1772 1776 1778
= 1734 505
= 25 1553
spec 15 5 508
spec 1781 1 1782
refl 20
law 1784
subst 1780 8 13 1783 1785
subst 1735 1772 26 1779 1786
subst 1737 20 26 1787 1764
gen 1788
gen 1789
gen 1790
mp 30 1771 1791
intro 1792
+ 18 694
+ 17 1411
= 1794 1795
imp 21 1796
all 1797
+ 8 0
+ 5 1418
= 1799 1800
ind 21
+ 18 0
= 1803 1
= 18 25
= 1 1424
refl 1418
law 1807
subst 1806 1418 1 1449 1808
refl 8
law 1810
subst 1805 1 1418 1809 1811
add0 8
law 1813
subst 1804 8 1800 1812 1814
mp 1801 1802 1815
+ 502 6
= 1817 1
s 19
s 1736
= 1820 1
s 20
s 1734
= 1823 1
+ 17 9
+ 110 364
= 1826 505
= 1 1455
refl 1411
law 1829
subst 1828 1411 9 1509 1830
refl 1825
law 1832
subst 1827 9 1411 1831 1833
= 1 1826
addS 17 8
law 1836
subst 1835 1825 1822 1837 1833
subst 1824 1825 1795 1834 1838
= 1820 694
refl 1819
law 1841
subst 1840 19 20 508 1842
subst 1821 1822 1795 1839 1843
addS 18 1
law 1845
subst 1818 1819 1795 1844 1846
intro 1847
gen 1848
mp 1798 1816 1849
gen 1850
gen 1851
mp 24 1793 1852
intro 1853
+ 694 5
= 1411 1855
imp 14 1856
all 1857
= 1418 2
ind 14
= 1424 1
+ 0 5
= 1 1862
spec 3 1 508
refl 2
law 1865
subst 1863 2 1 1864 1866
subst 1861 1 2 1867 1449
mp 1859 1860 1868
= 1455 1
= 364 1
s 13
+ 6 17
= 1 1873
spec 11 1 508
spec 10 5 1875
refl 1855
law 1877
subst 1874 1855 1872 1876 1878
= 364 694
refl 9
law 1881
subst 1880 8 13 508 1882
subst 1871 1872 1855 1879 1883
subst 1870 9 1855 1884 1509
intro 1885
gen 1886
mp 1858 1869 1887
gen 1888
mp 16 1854 1889
intro 1890
+ 6 694
s 1411
= 1892 1893
imp 10 1894
all 1895
+ 694 0
s 1418
= 1897 1898
ind 10
+ 6 0
= 1901 1
= 6 694
refl 694
law 1904
subst 1903 1 1418 1809 1905
add0 694
law 1907
subst 1902 694 1898 1906 1908
mp 1899 1900 1909
+ 108 6
= 1911 1
s 7
+ 108 5
s 1914
= 1915 1
s 9
s 364
= 1918 694
refl 1917
law 1920
subst 1919 9 1411 1831 1921
= 1915 694
refl 1913
law 1924
subst 1923 7 9 508 1925
subst 1916 1917 1893 1922 1926
addS 6 1
law 1928
subst 1912 1913 1893 1927 1929
intro 1930
gen 1931
mp 1896 1910 1932
gen 1933
mp 12 1891 1934
intro 1935
+ 0 694
= 1937 694
imp 3 1938
all 1939
+ 0 0
= 1941 0
ind 3
add0 0
law 1944
mp 1942 1943 1945
+ 0 6
= 1947 1
s 2
s 1862
= 1950 694
refl 1949
law 1952
subst 1951 2 1 508 1953
addS 0 1
law 1955
subst 1948 1949 694 1954 1956
intro 1957
gen 1958
mp 1940 1946 1959
mp 4 1936 1960"
run_cmd PeanisMeta.Checked.install ``target ``certificate `FaulFixedRow5Prefix2Linked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n3)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ n2) + n13) = n8) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = n2) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n2) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n5)) → False)) → False) → False)) → False) → (n3 = (n4 + (n2 * n5)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (n4 = ((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n3)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0)))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ ((((∃ n13 : Nat, (((Nat.succ n2) + n13) = n8)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = n2) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n2)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n5)))) → (n3 = (n4 + (n2 * n5)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0)))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (n4 = ((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end FaulFixedRow5Prefix2Linked
