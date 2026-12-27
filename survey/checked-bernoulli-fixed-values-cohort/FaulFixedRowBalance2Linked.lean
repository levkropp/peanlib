import Replay

namespace FaulFixedRowBalance2Linked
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
v n3
s 22
+ 23 2
v n4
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
v n5
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
* 23 25
s 51
= 50 52
imp 53 8
all 54
imp 55 8
* 2 52
+ 57 12
= 44 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 56 63
imp 64 8
s 44
v n11
* 66 67
s 68
= 50 69
imp 70 8
all 71
imp 72 8
v n12
* 2 69
+ 75 12
= 74 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 73 81
imp 82 8
v n10
s 84
+ 85 2
= 86 44
imp 87 8
all 88
imp 89 8
= 2 0
imp 90 91
+ 44 2
= 93 84
imp 94 8
all 95
imp 96 8
v n8
+ 98 22
v n13
= 99 100
s 1
+ 102 2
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
v n18
= 50 116
imp 117 8
all 118
imp 119 8
* 49 22
s 121
= 43 122
imp 123 8
all 124
imp 125 8
* 2 122
+ 127 4
= 25 128
imp 129 8
all 130
imp 131 8
imp 132 8
imp 126 133
imp 134 8
* 49 4
s 136
+ 137 2
s 49
* 139 22
s 140
= 138 141
imp 142 8
all 143
imp 144 8
* 2 141
+ 146 136
= 25 147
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
+ 66 2
v n16
s 160
* 161 4
s 162
= 159 163
imp 164 8
all 165
imp 166 8
* 2 163
+ 168 44
= 12 169
imp 170 8
all 171
imp 172 8
imp 173 8
imp 167 174
imp 175 8
imp 176 8
imp 158 177
imp 178 8
imp 179 8
imp 115 180
imp 181 8
imp 182 8
all 183
imp 184 8
imp 185 8
all 186
imp 187 8
= 50 100
imp 189 8
all 190
imp 191 8
imp 192 155
all 193
all 194
+ 26 2
s 67
* 197 4
s 198
= 196 199
imp 200 8
all 201
imp 202 8
* 2 199
+ 204 25
= 12 205
imp 206 8
all 207
imp 208 8
imp 209 8
imp 203 210
imp 211 8
imp 212 8
imp 195 213
imp 214 8
imp 215 8
imp 115 216
imp 217 8
imp 218 8
all 219
imp 220 8
imp 221 8
all 222
imp 223 8
= 50 98
imp 225 8
all 226
imp 227 8
imp 228 155
all 229
all 230
v n6
s 232
* 233 4
s 234
= 24 235
imp 236 8
all 237
imp 238 8
* 2 235
+ 240 22
= 12 241
imp 242 8
all 243
imp 244 8
imp 245 8
imp 239 246
imp 247 8
imp 248 8
imp 231 249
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
* 261 25
= 262 12
imp 263 8
imp 260 264
imp 265 8
imp 266 8
imp 224 267
imp 268 8
imp 269 8
imp 188 270
imp 271 8
imp 272 8
imp 101 273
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
imp 97 287
imp 288 8
imp 92 289
imp 290 8
= 12 261
imp 292 8
imp 291 293
imp 294 8
imp 295 8
imp 83 296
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
s 23
* 308 25
s 309
= 307 310
imp 311 8
all 312
imp 313 8
* 2 310
+ 315 305
= 44 316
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
imp 65 327
imp 328 8
imp 329 8
all 330
imp 331 8
imp 332 8
all 333
imp 334 8
imp 48 335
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
imp 349 8
all 350
imp 351 8
all 352
all 353
all 354
all 355
s 102
* 357 4
s 358
= 24 359
imp 360 8
all 361
imp 362 8
* 2 359
+ 364 22
= 12 365
imp 366 8
all 367
imp 368 8
imp 369 8
imp 363 370
imp 371 8
= 43 102
imp 373 8
all 374
imp 375 8
+ 357 2
= 377 44
imp 378 8
all 379
imp 380 8
imp 381 91
= 93 102
imp 383 8
all 384
imp 385 8
= 99 102
= 50 102
imp 388 8
all 389
imp 390 8
imp 391 155
all 392
all 393
= 159 359
imp 395 8
all 396
imp 397 8
+ 364 44
= 12 399
imp 400 8
all 401
imp 402 8
imp 403 8
imp 398 404
imp 405 8
imp 406 8
imp 394 407
imp 408 8
imp 409 8
imp 115 410
imp 411 8
imp 412 8
all 413
imp 414 8
imp 415 8
all 416
imp 417 8
imp 418 270
imp 419 8
imp 420 8
imp 387 421
imp 422 8
imp 423 8
all 424
imp 425 8
imp 426 8
all 427
imp 428 8
imp 429 8
all 430
imp 431 8
imp 432 8
all 433
imp 434 8
imp 386 435
imp 436 8
imp 382 437
imp 438 8
imp 439 293
imp 440 8
imp 441 8
imp 83 442
imp 443 8
imp 444 8
all 445
imp 446 8
imp 447 8
all 448
imp 449 8
imp 450 324
imp 451 8
imp 452 8
imp 65 453
imp 454 8
imp 455 8
all 456
imp 457 8
imp 458 8
all 459
imp 460 8
imp 376 461
all 462
imp 463 8
imp 372 464
imp 465 8
imp 466 8
imp 21 467
imp 468 8
imp 469 8
all 470
imp 471 8
imp 472 8
all 473
imp 474 8
* 1 25
s 476
= 24 477
imp 478 8
all 479
imp 480 8
* 2 477
+ 482 22
= 44 483
imp 484 8
all 485
imp 486 8
imp 487 8
imp 481 488
imp 489 8
* 102 25
s 491
= 50 492
imp 493 8
all 494
imp 495 8
* 2 492
+ 497 12
= 44 498
imp 499 8
all 500
imp 501 8
imp 502 8
imp 496 503
imp 504 8
* 1 12
+ 0 506
* 102 4
+ 507 508
= 2 509
imp 505 510
imp 490 511
imp 475 512
all 513
all 514
all 515
all 516
all 517
+ 22 2
s 357
s 520
= 519 521
imp 522 8
all 523
imp 524 8
* 66 4
s 526
= 196 527
imp 528 8
all 529
imp 530 8
* 2 527
+ 532 25
= 12 533
imp 534 8
all 535
imp 536 8
imp 537 8
imp 531 538
imp 539 8
= 43 232
imp 541 8
all 542
imp 543 8
* 66 116
s 545
= 50 546
imp 547 8
all 548
imp 549 8
v n19
* 2 546
+ 552 12
= 551 553
imp 554 8
all 555
imp 556 8
imp 557 8
imp 550 558
imp 559 8
imp 560 296
imp 561 8
imp 562 8
all 563
imp 564 8
imp 565 8
all 566
imp 567 8
imp 568 324
imp 569 8
imp 570 8
imp 65 571
imp 572 8
imp 573 8
all 574
imp 575 8
imp 576 8
all 577
imp 578 8
imp 544 579
all 580
imp 581 8
imp 540 582
imp 583 8
imp 584 8
imp 21 585
imp 586 8
imp 587 8
all 588
imp 589 8
imp 590 8
all 591
imp 592 8
= 24 527
imp 594 8
all 595
imp 596 8
+ 532 22
= 12 598
imp 599 8
all 600
imp 601 8
imp 602 8
imp 597 603
imp 604 8
* 66 160
s 606
= 50 607
imp 608 8
all 609
imp 610 8
v n17
* 2 607
+ 613 12
= 612 614
imp 615 8
all 616
imp 617 8
imp 618 8
imp 611 619
imp 620 8
imp 621 296
imp 622 8
imp 623 8
all 624
imp 625 8
imp 626 8
all 627
imp 628 8
imp 629 324
imp 630 8
imp 631 8
imp 65 632
imp 633 8
imp 634 8
all 635
imp 636 8
imp 637 8
all 638
imp 639 8
imp 544 640
all 641
imp 642 8
imp 605 643
imp 644 8
imp 645 8
imp 21 646
imp 647 8
imp 648 8
all 649
imp 650 8
imp 651 8
all 652
imp 653 8
v n7
* 12 655
+ 2 656
= 4 657
imp 654 658
imp 593 659
imp 525 660
all 661
all 662
all 663
* 1 98
s 665
= 196 666
imp 667 8
all 668
imp 669 8
v n9
* 2 666
+ 672 25
= 671 673
imp 674 8
all 675
imp 676 8
imp 677 8
imp 670 678
imp 679 8
* 102 98
s 681
= 24 682
imp 683 8
all 684
imp 685 8
* 2 682
+ 687 22
= 671 688
imp 689 8
all 690
imp 691 8
imp 692 8
imp 686 693
imp 694 8
* 1 232
s 696
= 50 697
imp 698 8
all 699
imp 700 8
* 2 697
+ 702 12
= 655 703
imp 704 8
all 705
imp 706 8
imp 707 8
imp 701 708
imp 709 8
* 102 232
s 711
= 43 712
imp 713 8
all 714
imp 715 8
* 2 712
+ 717 4
= 655 718
imp 719 8
all 720
imp 721 8
imp 722 8
imp 716 723
imp 724 8
* 1 22
+ 0 726
* 102 12
+ 727 728
+ 0 5
* 102 2
+ 730 731
+ 732 491
= 729 733
imp 725 734
imp 710 735
imp 695 736
imp 680 737
imp 664 738
all 739
all 740
all 741
all 742
all 743
all 744
all 745
all 746
all 747
imp 518 748
imp 356 749"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n2
v n1
+ 0 1
v n0
+ 2 3
+ 1 3
+ 0 5
= 4 6
all 7
all 8
all 9
z
s 11
+ 12 3
* 12 1
s 14
= 13 15
bot
imp 16 17
all 18
imp 19 17
* 3 15
+ 21 11
= 0 22
imp 23 17
all 24
imp 25 17
imp 26 17
imp 20 27
imp 28 17
v n3
s 30
+ 31 3
v n4
s 33
* 34 1
s 35
= 32 36
imp 37 17
all 38
imp 39 17
* 3 36
+ 41 30
= 0 42
imp 43 17
all 44
imp 45 17
imp 46 17
imp 40 47
imp 48 17
s 1
+ 50 3
v n5
= 51 52
imp 53 17
all 54
imp 55 17
s 0
+ 57 3
* 31 33
s 59
= 58 60
imp 61 17
all 62
imp 63 17
* 3 60
+ 65 0
= 52 66
imp 67 17
all 68
imp 69 17
imp 70 17
imp 64 71
imp 72 17
s 52
v n11
* 74 75
s 76
= 58 77
imp 78 17
all 79
imp 80 17
v n12
* 3 77
+ 83 0
= 82 84
imp 85 17
all 86
imp 87 17
imp 88 17
imp 81 89
imp 90 17
v n10
s 92
+ 93 3
= 94 52
imp 95 17
all 96
imp 97 17
= 3 11
imp 98 99
+ 52 3
= 101 92
imp 102 17
all 103
imp 104 17
v n8
+ 106 30
v n13
= 107 108
s 12
+ 110 3
= 111 15
imp 112 17
all 113
imp 114 17
+ 21 12
= 0 116
imp 117 17
all 118
imp 119 17
imp 120 17
imp 115 121
imp 122 17
v n18
= 58 124
imp 125 17
all 126
imp 127 17
* 57 30
s 129
= 51 130
imp 131 17
all 132
imp 133 17
* 3 130
+ 135 1
= 33 136
imp 137 17
all 138
imp 139 17
imp 140 17
imp 134 141
imp 142 17
* 57 1
s 144
+ 145 3
s 57
* 147 30
s 148
= 146 149
imp 150 17
all 151
imp 152 17
* 3 149
+ 154 144
= 33 155
imp 156 17
all 157
imp 158 17
imp 159 17
imp 153 160
imp 161 17
imp 143 162
imp 128 163
all 164
all 165
+ 74 3
v n16
s 168
* 169 1
s 170
= 167 171
imp 172 17
all 173
imp 174 17
* 3 171
+ 176 52
= 0 177
imp 178 17
all 179
imp 180 17
imp 181 17
imp 175 182
imp 183 17
imp 184 17
imp 166 185
imp 186 17
imp 187 17
imp 123 188
imp 189 17
imp 190 17
all 191
imp 192 17
imp 193 17
all 194
imp 195 17
= 58 108
imp 197 17
all 198
imp 199 17
imp 200 163
all 201
all 202
+ 34 3
s 75
* 205 1
s 206
= 204 207
imp 208 17
all 209
imp 210 17
* 3 207
+ 212 33
= 0 213
imp 214 17
all 215
imp 216 17
imp 217 17
imp 211 218
imp 219 17
imp 220 17
imp 203 221
imp 222 17
imp 223 17
imp 123 224
imp 225 17
imp 226 17
all 227
imp 228 17
imp 229 17
all 230
imp 231 17
= 58 106
imp 233 17
all 234
imp 235 17
imp 236 163
all 237
all 238
v n6
s 240
* 241 1
s 242
= 32 243
imp 244 17
all 245
imp 246 17
* 3 243
+ 248 30
= 0 249
imp 250 17
all 251
imp 252 17
imp 253 17
imp 247 254
imp 255 17
imp 256 17
imp 239 257
imp 258 17
imp 259 17
imp 123 260
imp 261 17
imp 262 17
all 263
imp 264 17
imp 265 17
all 266
imp 267 17
* 1 3
* 269 33
= 270 0
imp 271 17
imp 268 272
imp 273 17
imp 274 17
imp 232 275
imp 276 17
imp 277 17
imp 196 278
imp 279 17
imp 280 17
imp 109 281
imp 282 17
imp 283 17
all 284
imp 285 17
imp 286 17
all 287
imp 288 17
imp 289 17
all 290
imp 291 17
imp 292 17
all 293
imp 294 17
imp 105 295
imp 296 17
imp 100 297
imp 298 17
= 0 269
imp 300 17
imp 299 301
imp 302 17
imp 303 17
imp 91 304
imp 305 17
imp 306 17
all 307
imp 308 17
imp 309 17
all 310
imp 311 17
s 2
+ 313 3
s 31
* 315 33
s 316
= 314 317
imp 318 17
all 319
imp 320 17
* 3 317
+ 322 2
= 52 323
imp 324 17
all 325
imp 326 17
imp 327 17
imp 321 328
imp 329 17
imp 330 17
imp 312 331
imp 332 17
imp 333 17
imp 73 334
imp 335 17
imp 336 17
all 337
imp 338 17
imp 339 17
all 340
imp 341 17
imp 56 342
all 343
imp 344 17
imp 49 345
imp 346 17
imp 347 17
imp 29 348
imp 349 17
imp 350 17
all 351
imp 352 17
imp 353 17
all 354
imp 355 17
imp 356 17
all 357
imp 358 17
all 359
all 360
all 361
all 362
imp 363 363
s 110
* 365 1
s 366
= 32 367
imp 368 17
all 369
imp 370 17
* 3 367
+ 372 30
= 0 373
imp 374 17
all 375
imp 376 17
imp 377 17
imp 371 378
imp 379 17
= 51 110
imp 381 17
all 382
imp 383 17
+ 365 3
= 385 52
imp 386 17
all 387
imp 388 17
imp 389 99
= 101 110
imp 391 17
all 392
imp 393 17
= 107 110
= 58 110
imp 396 17
all 397
imp 398 17
imp 399 163
all 400
all 401
= 167 367
imp 403 17
all 404
imp 405 17
+ 372 52
= 0 407
imp 408 17
all 409
imp 410 17
imp 411 17
imp 406 412
imp 413 17
imp 414 17
imp 402 415
imp 416 17
imp 417 17
imp 123 418
imp 419 17
imp 420 17
all 421
imp 422 17
imp 423 17
all 424
imp 425 17
imp 426 278
imp 427 17
imp 428 17
imp 395 429
imp 430 17
imp 431 17
all 432
imp 433 17
imp 434 17
all 435
imp 436 17
imp 437 17
all 438
imp 439 17
imp 440 17
all 441
imp 442 17
imp 394 443
imp 444 17
imp 390 445
imp 446 17
imp 447 301
imp 448 17
imp 449 17
imp 91 450
imp 451 17
imp 452 17
all 453
imp 454 17
imp 455 17
all 456
imp 457 17
imp 458 331
imp 459 17
imp 460 17
imp 73 461
imp 462 17
imp 463 17
all 464
imp 465 17
imp 466 17
all 467
imp 468 17
imp 384 469
all 470
imp 471 17
imp 380 472
imp 473 17
imp 474 17
imp 29 475
imp 476 17
imp 477 17
all 478
imp 479 17
imp 480 17
all 481
imp 482 17
* 12 33
s 484
= 32 485
imp 486 17
all 487
imp 488 17
* 3 485
+ 490 30
= 52 491
imp 492 17
all 493
imp 494 17
imp 495 17
imp 489 496
imp 497 17
* 110 33
s 499
= 58 500
imp 501 17
all 502
imp 503 17
* 3 500
+ 505 0
= 52 506
imp 507 17
all 508
imp 509 17
imp 510 17
imp 504 511
imp 512 17
* 12 0
+ 11 514
* 110 1
+ 515 516
= 3 517
imp 513 518
imp 498 519
imp 483 520
all 521
all 522
all 523
all 524
all 525
imp 526 526
* 74 168
s 528
= 58 529
imp 530 17
all 531
imp 532 17
v n17
* 3 529
+ 535 0
= 534 536
imp 537 17
all 538
imp 539 17
imp 540 17
imp 533 541
imp 542 17
imp 543 450
imp 544 17
imp 545 17
all 546
imp 547 17
imp 548 17
all 549
imp 550 17
imp 551 331
imp 552 17
imp 553 17
imp 73 554
imp 555 17
imp 556 17
all 557
imp 558 17
imp 559 17
all 560
imp 561 17
imp 384 562
all 563
imp 564 17
imp 380 565
imp 566 17
imp 567 17
imp 29 568
imp 569 17
imp 570 17
all 571
imp 572 17
imp 573 17
all 574
imp 575 17
imp 576 17
all 577
* 74 534
s 579
= 58 580
imp 581 17
all 582
imp 583 17
* 3 580
+ 585 0
= 124 586
imp 587 17
all 588
imp 589 17
imp 590 17
imp 584 591
imp 592 17
imp 593 450
imp 594 17
imp 595 17
all 596
imp 597 17
imp 598 17
all 599
imp 600 17
imp 601 331
imp 602 17
imp 603 17
imp 73 604
imp 605 17
imp 606 17
all 607
imp 608 17
imp 609 17
all 610
imp 611 17
imp 56 612
all 613
imp 614 17
imp 49 615
imp 616 17
imp 617 17
imp 29 618
imp 619 17
imp 620 17
all 621
imp 622 17
imp 623 17
all 624
imp 625 17
imp 626 17
all 627
imp 628 17
* 74 124
s 630
= 58 631
imp 632 17
all 633
imp 634 17
v n19
* 3 631
+ 637 0
= 636 638
imp 639 17
all 640
imp 641 17
imp 642 17
imp 635 643
imp 644 17
imp 645 304
imp 646 17
imp 647 17
all 648
imp 649 17
imp 650 17
all 651
imp 652 17
imp 653 331
imp 654 17
imp 655 17
imp 73 656
imp 657 17
imp 658 17
all 659
imp 660 17
imp 661 17
all 662
imp 663 17
imp 56 664
all 665
imp 666 17
imp 49 667
imp 668 17
imp 669 17
imp 29 670
imp 671 17
imp 672 17
all 673
imp 674 17
imp 675 17
all 676
imp 677 17
imp 678 17
all 679
imp 680 17
all 681
v n20
= 683 84
imp 684 17
all 685
imp 686 17
imp 687 17
imp 81 688
imp 689 17
imp 690 304
imp 691 17
imp 692 17
all 693
imp 694 17
imp 695 17
all 696
imp 697 17
imp 698 331
imp 699 17
imp 700 17
imp 73 701
imp 702 17
imp 703 17
all 704
imp 705 17
imp 706 17
all 707
imp 708 17
imp 56 709
all 710
imp 711 17
imp 49 712
imp 713 17
imp 714 17
imp 29 715
imp 716 17
imp 717 17
all 718
imp 719 17
imp 720 17
all 721
imp 722 17
imp 723 17
all 724
imp 725 17
all 726
all 727
v n7
hyp
mp 363 730 730
spec 362 106 731
spec 728 729 732
spec 682 110 733
spec 629 110 734
+ 11 484
* 110 30
+ 736 737
* 110 52
+ 517 739
= 738 740
v n15
* 74 742
s 743
= 58 744
imp 745 17
all 746
imp 747 17
* 3 744
+ 749 0
= 168 750
imp 751 17
all 752
imp 753 17
imp 754 17
imp 748 755
imp 756 17
imp 757 450
imp 758 17
imp 759 17
all 760
imp 761 17
imp 762 17
all 763
imp 764 17
imp 765 331
imp 766 17
imp 767 17
imp 73 768
imp 769 17
imp 770 17
all 771
imp 772 17
imp 773 17
all 774
imp 775 17
imp 384 776
all 777
imp 778 17
imp 380 779
imp 780 17
imp 781 17
imp 29 782
imp 783 17
imp 784 17
all 785
imp 786 17
imp 787 17
all 788
imp 789 17
imp 790 17
all 791
imp 56 562
all 793
imp 794 17
imp 49 795
imp 796 17
imp 797 17
imp 29 798
imp 799 17
imp 800 17
all 801
imp 802 17
imp 803 17
all 804
imp 805 17
imp 806 17
all 807
imp 808 17
imp 593 304
imp 810 17
imp 811 17
all 812
imp 813 17
imp 814 17
all 815
imp 816 17
imp 817 331
imp 818 17
imp 819 17
imp 73 820
imp 821 17
imp 822 17
all 823
imp 824 17
imp 825 17
all 826
imp 827 17
imp 56 828
all 829
imp 830 17
imp 49 831
imp 832 17
imp 833 17
imp 29 834
imp 835 17
imp 836 17
all 837
imp 838 17
imp 839 17
all 840
imp 841 17
imp 842 17
all 843
imp 844 17
all 845
= 636 84
imp 847 17
all 848
imp 849 17
imp 850 17
imp 81 851
imp 852 17
imp 853 304
imp 854 17
imp 855 17
all 856
imp 857 17
imp 858 17
all 859
imp 860 17
imp 861 331
imp 862 17
imp 863 17
imp 73 864
imp 865 17
imp 866 17
all 867
imp 868 17
imp 869 17
all 870
imp 871 17
imp 56 872
all 873
imp 874 17
imp 49 875
imp 876 17
imp 877 17
imp 29 878
imp 879 17
imp 880 17
all 881
imp 882 17
imp 883 17
all 884
imp 885 17
imp 886 17
all 887
imp 888 17
all 889
all 890
spec 362 729 731
spec 891 240 892
spec 846 110 893
spec 809 110 894
* 12 52
+ 11 896
+ 897 499
* 12 30
+ 11 899
* 110 0
+ 900 901
* 110 240
+ 902 903
= 898 904
* 12 240
+ 11 906
+ 907 739
= 908 3
= 0 3
+ 3 903
* 110 729
+ 3 912
+ 738 912
= 913 914
= 3 1
* 110 106
s 917
= 32 918
imp 919 17
all 920
imp 921 17
v n9
* 3 918
+ 924 30
= 923 925
imp 926 17
all 927
imp 928 17
imp 929 17
imp 922 930
imp 931 17
* 12 106
s 933
= 204 934
imp 935 17
all 936
imp 937 17
* 3 934
+ 939 33
= 923 940
imp 941 17
all 942
imp 943 17
imp 944 17
imp 938 945
imp 946 17
* 12 923
s 948
= 167 949
imp 950 17
all 951
imp 952 17
* 3 949
+ 954 52
= 92 955
imp 956 17
all 957
imp 958 17
imp 959 17
imp 953 960
imp 961 17
* 110 923
s 963
= 204 964
imp 965 17
all 966
imp 967 17
* 3 964
+ 969 33
= 92 970
imp 971 17
all 972
imp 973 17
imp 974 17
imp 968 975
imp 976 17
= 3 738
imp 977 978
imp 962 979
imp 576 980
imp 384 612
all 982
imp 983 17
imp 380 984
imp 985 17
imp 986 17
imp 29 987
imp 988 17
imp 989 17
all 990
imp 991 17
imp 992 17
all 993
imp 994 17
+ 241 3
* 12 92
s 997
= 996 998
imp 999 17
all 1000
imp 1001 17
* 3 998
+ 1003 240
= 75 1004
imp 1005 17
all 1006
imp 1007 17
imp 1008 17
imp 1002 1009
imp 1010 17
* 110 92
s 1012
= 58 1013
imp 1014 17
all 1015
imp 1016 17
* 3 1013
+ 1018 0
= 75 1019
imp 1020 17
all 1021
imp 1022 17
imp 1023 17
imp 1017 1024
imp 1025 17
+ 897 516
= 3 1027
imp 1026 1028
imp 1011 1029
imp 995 1030
all 1031
imp 645 450
imp 1033 17
imp 1034 17
all 1035
imp 1036 17
imp 1037 17
all 1038
imp 1039 17
imp 1040 331
imp 1041 17
imp 1042 17
imp 73 1043
imp 1044 17
imp 1045 17
all 1046
imp 1047 17
imp 1048 17
all 1049
imp 1050 17
imp 384 1051
all 1052
imp 1053 17
imp 380 1054
imp 1055 17
imp 1056 17
imp 29 1057
imp 1058 17
imp 1059 17
all 1060
imp 1061 17
imp 1062 17
all 1063
imp 1064 17
* 12 75
s 1066
= 32 1067
imp 1068 17
all 1069
imp 1070 17
* 3 1067
+ 1072 30
= 82 1073
imp 1074 17
all 1075
imp 1076 17
imp 1077 17
imp 1071 1078
imp 1079 17
* 110 75
s 1081
= 58 1082
imp 1083 17
all 1084
imp 1085 17
* 3 1082
+ 1087 0
= 82 1088
imp 1089 17
all 1090
imp 1091 17
imp 1092 17
imp 1086 1093
imp 1094 17
imp 1095 518
imp 1080 1096
imp 1065 1097
all 1098
all 1099
imp 690 450
imp 1101 17
imp 1102 17
all 1103
imp 1104 17
imp 1105 17
all 1106
imp 1107 17
imp 1108 331
imp 1109 17
imp 1110 17
imp 73 1111
imp 1112 17
imp 1113 17
all 1114
imp 1115 17
imp 1116 17
all 1117
imp 1118 17
imp 384 1119
all 1120
imp 1121 17
imp 380 1122
imp 1123 17
imp 1124 17
imp 29 1125
imp 1126 17
imp 1127 17
all 1128
imp 1129 17
imp 1130 17
all 1131
imp 1132 17
= 108 491
imp 1134 17
all 1135
imp 1136 17
imp 1137 17
imp 489 1138
imp 1139 17
= 108 506
imp 1141 17
all 1142
imp 1143 17
imp 1144 17
imp 504 1145
imp 1146 17
imp 1147 518
imp 1140 1148
imp 1133 1149
all 1150
all 1151
all 1152
mp 526 730 730
spec 525 106 1154
spec 1153 729 1155
spec 1100 30 1156
spec 1032 0 1157
spec 981 3 1158
mp 790 1159 730
mp 947 1160 730
mp 932 1161 730
refl 3
law 1163
subst 916 3 902 1162 1164
refl 904
law 1166
subst 915 902 3 1165 1167
= 204 367
imp 1169 17
all 1170
imp 1171 17
+ 372 33
= 0 1173
imp 1174 17
all 1175
imp 1176 17
imp 1177 17
imp 1172 1178
imp 1179 17
imp 1180 984
imp 1181 17
imp 1182 17
imp 29 1183
imp 1184 17
imp 1185 17
all 1186
imp 1187 17
imp 1188 17
all 1189
imp 1190 17
s 365
s 1192
= 111 1193
imp 1194 17
all 1195
imp 1196 17
imp 414 1054
imp 1198 17
imp 1199 17
imp 29 1200
imp 1201 17
imp 1202 17
all 1203
imp 1204 17
imp 1205 17
all 1206
imp 1207 17
= 0 913
imp 576 1209
imp 1208 1210
imp 1197 1211
* 74 636
s 1213
= 58 1214
imp 1215 17
all 1216
imp 1217 17
* 3 1214
+ 1219 0
= 683 1220
imp 1221 17
all 1222
imp 1223 17
imp 1224 17
imp 1218 1225
imp 1226 17
imp 1227 450
imp 1228 17
imp 1229 17
all 1230
imp 1231 17
imp 1232 17
all 1233
imp 1234 17
imp 1235 331
imp 1236 17
imp 1237 17
imp 73 1238
imp 1239 17
imp 1240 17
all 1241
imp 1242 17
imp 1243 17
all 1244
imp 1245 17
imp 384 1246
all 1247
imp 1248 17
imp 1180 1249
imp 1250 17
imp 1251 17
imp 29 1252
imp 1253 17
imp 1254 17
all 1255
imp 1256 17
imp 1257 17
all 1258
imp 1259 17
+ 3 917
= 1 1261
imp 995 1262
imp 1260 1263
imp 1197 1264
all 1265
+ 30 3
= 1267 1193
imp 1268 17
all 1269
imp 1270 17
* 74 1
s 1272
= 204 1273
imp 1274 17
all 1275
imp 1276 17
* 3 1273
+ 1278 33
= 0 1279
imp 1280 17
all 1281
imp 1282 17
imp 1283 17
imp 1277 1284
imp 1285 17
= 51 240
imp 1287 17
all 1288
imp 1289 17
* 74 683
s 1291
= 58 1292
imp 1293 17
all 1294
imp 1295 17
v n21
* 3 1292
+ 1298 0
= 1297 1299
imp 1300 17
all 1301
imp 1302 17
imp 1303 17
imp 1296 1304
imp 1305 17
imp 1306 304
imp 1307 17
imp 1308 17
all 1309
imp 1310 17
imp 1311 17
all 1312
imp 1313 17
imp 1314 331
imp 1315 17
imp 1316 17
imp 73 1317
imp 1318 17
imp 1319 17
all 1320
imp 1321 17
imp 1322 17
all 1323
imp 1324 17
imp 1290 1325
all 1326
imp 1327 17
imp 1286 1328
imp 1329 17
imp 1330 17
imp 29 1331
imp 1332 17
imp 1333 17
all 1334
imp 1335 17
imp 1336 17
all 1337
imp 1338 17
= 32 1273
imp 1340 17
all 1341
imp 1342 17
+ 1278 30
= 0 1344
imp 1345 17
all 1346
imp 1347 17
imp 1348 17
imp 1343 1349
imp 1350 17
imp 1290 664
all 1352
imp 1353 17
imp 1351 1354
imp 1355 17
imp 1356 17
imp 29 1357
imp 1358 17
imp 1359 17
all 1360
imp 1361 17
imp 1362 17
all 1363
imp 1364 17
* 0 923
+ 3 1366
= 1 1367
imp 1365 1368
imp 1339 1369
imp 1271 1370
all 1371
all 1372
spec 1373 110 730
spec 1266 1 1374
spec 1212 3 1375
+ 110 365
= 1377 1193
spec 1195 365 730
= 1377 3
+ 12 12
+ 12 1381
+ 12 1382
+ 12 1383
= 3 1193
= 1193 3
+ 1383 12
= 1387 3
+ 1382 12
+ 12 1389
= 1390 13
= 1389 3
+ 1381 12
+ 12 1393
= 1394 13
+ 1381 3
+ 12 13
= 1396 1397
+ 12 1
+ 1399 3
+ 12 5
= 1400 1401
all 1402
spec 9 12 730
spec 1403 12 1404
spec 1398 12 1405
refl 1394
law 1407
subst 1395 1393 1382 1406 1408
+ 1382 3
+ 12 1396
= 1410 1411
spec 1403 1381 1404
spec 1412 12 1413
subst 1392 1394 1383 1409 1414
refl 1390
law 1416
subst 1391 1389 1383 1415 1417
+ 1383 3
+ 12 1410
= 1419 1420
spec 1403 1382 1404
spec 1421 12 1422
subst 1388 1390 1384 1418 1423
s 1383
= 3 1387
+ 1383 11
s 1427
s 3
= 1428 1429
add0 1383
law 1431
refl 1428
law 1433
subst 1430 1427 1383 1432 1434
addS 1383 11
law 1436
subst 1388 1428 1425 1435 1437
refl 1387
law 1439
subst 1426 1387 1425 1438 1440
= 1193 1429
= 1192 3
s 1382
= 3 1389
+ 1382 11
s 1446
= 1447 1429
add0 1382
law 1449
refl 1447
law 1451
subst 1448 1446 1382 1450 1452
addS 1382 11
law 1454
subst 1392 1447 1444 1453 1455
refl 1389
law 1457
subst 1445 1389 1444 1456 1458
= 1192 1429
= 365 3
s 1381
= 3 1393
= 1393 3
+ 1381 11
s 1465
= 1466 1429
add0 1381
law 1468
refl 1466
law 1470
subst 1467 1465 1381 1469 1471
addS 1381 11
law 1473
subst 1464 1466 1462 1472 1474
refl 1393
law 1476
subst 1463 1393 1462 1475 1477
= 365 1429
= 3 1381
= 1381 3
+ 12 11
s 1482
= 1483 1429
add0 12
law 1485
refl 1483
law 1487
subst 1484 1482 12 1486 1488
addS 12 11
law 1490
subst 1481 1483 110 1489 1491
refl 1381
law 1493
subst 1480 1381 110 1492 1494
refl 365
law 1496
subst 1479 110 1381 1495 1497
subst 1461 1462 1393 1478 1498
subst 1461 1393 1382 1406 1499
refl 1192
law 1501
subst 1460 365 1382 1500 1502
subst 1443 1444 1389 1459 1503
subst 1443 1389 1383 1415 1504
refl 1193
law 1506
subst 1442 1192 1383 1505 1507
subst 1386 1425 1387 1441 1508
subst 1386 1387 1384 1424 1509
subst 1385 1193 1384 1510 1507
+ 1381 1382
spec 1398 1382 1405
+ 1381 365
= 1514 1396
refl 1514
law 1516
subst 1515 365 1382 1500 1517
+ 3 365
= 1377 1519
refl 1377
law 1521
subst 1520 110 1381 1495 1522
subst 1380 1514 1512 1518 1523
subst 1380 1512 1384 1513 1524
subst 1380 1384 1193 1511 1525
mp 1378 1379 1526
intro 1527
mp 1197 1376 1528
mp 1191 1529 730
mp 790 1530 730
subst 910 911 904 1168 1531
= 3 0
= 167 1013
imp 1534 17
all 1535
imp 1536 17
+ 1018 52
= 75 1538
imp 1539 17
all 1540
imp 1541 17
imp 1542 17
imp 1537 1543
imp 1544 17
s 729
+ 1546 3
= 1547 1067
imp 1548 17
all 1549
imp 1550 17
+ 1072 729
= 82 1552
imp 1553 17
all 1554
imp 1555 17
imp 1556 17
imp 1551 1557
imp 1558 17
= 996 1082
imp 1560 17
all 1561
imp 1562 17
+ 1087 240
= 82 1564
imp 1565 17
all 1566
imp 1567 17
imp 1568 17
imp 1563 1569
imp 1570 17
= 3 908
imp 1571 1572
imp 1559 1573
imp 1065 1574
imp 380 1249
imp 1576 17
imp 1577 17
imp 29 1578
imp 1579 17
imp 1580 17
all 1581
imp 1582 17
imp 1583 17
all 1584
imp 1585 17
s 106
+ 1587 3
* 12 82
s 1589
= 1588 1590
imp 1591 17
all 1592
imp 1593 17
* 3 1590
+ 1595 106
= 108 1596
imp 1597 17
all 1598
imp 1599 17
imp 1600 17
imp 1594 1601
imp 1602 17
* 110 82
s 1604
= 58 1605
imp 1606 17
all 1607
imp 1608 17
* 3 1605
+ 1610 0
= 108 1611
imp 1612 17
all 1613
imp 1614 17
imp 1615 17
imp 1609 1616
imp 1617 17
* 12 729
+ 11 1619
+ 1620 516
= 3 1621
imp 1618 1622
imp 1603 1623
imp 1586 1624
all 1625
imp 1306 450
imp 1627 17
imp 1628 17
all 1629
imp 1630 17
imp 1631 17
all 1632
imp 1633 17
imp 1634 331
imp 1635 17
imp 1636 17
imp 73 1637
imp 1638 17
imp 1639 17
all 1640
imp 1641 17
imp 1642 17
all 1643
imp 1644 17
imp 384 1645
all 1646
imp 1647 17
imp 380 1648
imp 1649 17
imp 1650 17
imp 29 1651
imp 1652 17
imp 1653 17
all 1654
imp 1655 17
imp 1656 17
all 1657
imp 1658 17
* 12 108
s 1660
= 32 1661
imp 1662 17
all 1663
imp 1664 17
v n14
* 3 1661
+ 1667 30
= 1666 1668
imp 1669 17
all 1670
imp 1671 17
imp 1672 17
imp 1665 1673
imp 1674 17
* 110 108
s 1676
= 58 1677
imp 1678 17
all 1679
imp 1680 17
* 3 1677
+ 1682 0
= 1666 1683
imp 1684 17
all 1685
imp 1686 17
imp 1687 17
imp 1681 1688
imp 1689 17
imp 1690 518
imp 1675 1691
imp 1659 1692
all 1693
all 1694
v n22
= 1696 84
imp 1697 17
all 1698
imp 1699 17
imp 1700 17
imp 81 1701
imp 1702 17
imp 1703 450
imp 1704 17
imp 1705 17
all 1706
imp 1707 17
imp 1708 17
all 1709
imp 1710 17
imp 1711 331
imp 1712 17
imp 1713 17
imp 73 1714
imp 1715 17
imp 1716 17
all 1717
imp 1718 17
imp 1719 17
all 1720
imp 1721 17
imp 384 1722
all 1723
imp 1724 17
imp 380 1725
imp 1726 17
imp 1727 17
imp 29 1728
imp 1729 17
imp 1730 17
all 1731
imp 1732 17
imp 1733 17
all 1734
imp 1735 17
= 742 491
imp 1737 17
all 1738
imp 1739 17
imp 1740 17
imp 489 1741
imp 1742 17
= 742 506
imp 1744 17
all 1745
imp 1746 17
imp 1747 17
imp 504 1748
imp 1749 17
imp 1750 518
imp 1743 1751
imp 1736 1752
all 1753
all 1754
all 1755
spec 525 92 1154
spec 1756 923 1757
spec 1695 52 1758
spec 1626 33 1759
spec 1575 1 1760
mp 1191 1761 730
mp 1011 1762 730
mp 1545 1763 730
refl 1
law 1765
subst 1533 1 898 1764 1766
subst 909 1 904 1532 1767
mp 905 730 1768
intro 1769
gen 1770
mp 792 895 1771
intro 1772
dne 1773
mp 741 730 1774
intro 1775
gen 1776
mp 578 735 1777
intro 1778
dne 1779
intro 1780
intro 1781
intro 1782
intro 1783
intro 1784
gen 1785
gen 1786
gen 1787
gen 1788
gen 1789
gen 1790
gen 1791
gen 1792
gen 1793
intro 1794
intro 1795
intro 1796
intro 730
mp 527 1797 1798
intro 1799
mp 364 1800 1798
intro 1801
+ 2 1429
+ 1 1429
+ 0 1804
= 1803 1805
imp 7 1806
all 1807
+ 5 11
+ 3 11
+ 1 1810
= 1809 1811
ind 7
+ 2 11
= 1814 3
+ 0 3
= 2 1816
+ 1 11
= 3 1818
add0 3
law 1820
refl 1810
law 1822
subst 1819 1810 3 1821 1823
refl 5
law 1825
subst 1817 3 1810 1824 1826
add0 5
law 1828
subst 1815 5 1811 1827 1829
mp 1812 1813 1830
+ 30 0
+ 1832 50
= 1833 3
s 4
+ 1832 1
s 1836
= 1837 3
s 6
+ 30 2
s 1840
= 1841 3
s 5
+ 0 1843
+ 30 313
= 1845 1267
+ 0 50
= 3 1847
addS 1 3
law 1849
refl 1804
law 1851
subst 1848 1804 1843 1850 1852
refl 1844
law 1854
subst 1846 1843 1804 1853 1855
= 3 1845
addS 0 5
law 1858
subst 1857 1844 1839 1859 1855
subst 1842 1844 1805 1856 1860
= 1837 1429
refl 1835
law 1863
subst 1862 4 6 730 1864
subst 1838 1839 1805 1861 1865
addS 2 3
law 1867
subst 1834 1835 1805 1866 1868
intro 1869
gen 1870
mp 1808 1831 1871
gen 1872
gen 1873
mp 10 1802 1874"
run_cmd PeanisMeta.Checked.install ``target ``certificate `FaulFixedRowBalance2Linked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = (Nat.succ (Nat.succ 0))) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (n4 = ((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ 0)) * n3))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n10)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n9) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n14) * n1))) + n17)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n9) + n19) = n14) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n14 + n19) = n9) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n14 + n19) = n9) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n9) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n14) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n14) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n16 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n9) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n3))) → False)) → False) → (((∀ n19 : Nat, ((n2 = ((n19 * (Nat.succ ((Nat.succ n14) * n3))) + n17)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n9) + n19) = n14) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n14 + n19) = n9) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n14 + n19) = n9) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n9) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n14) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n14) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n16 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n10 = (n11 + (n9 * n4))))))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n8)) → False)) → False) → False)) → False) → (((0 + ((Nat.succ 0) * n5)) + ((Nat.succ (Nat.succ 0)) * n6)) = (((0 + ((Nat.succ 0) * n7)) + ((Nat.succ (Nat.succ 0)) * n8)) + ((Nat.succ (Nat.succ 0)) * n4))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9)))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0)))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = (Nat.succ (Nat.succ 0)))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = (Nat.succ (Nat.succ 0))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ (Nat.succ 0)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (n4 = ((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ 0)) * n3))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n10)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n9)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n14) * n1))) + n17)))) ∧ ((((∃ n19 : Nat, (((Nat.succ n9) + n19) = n14)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n14 + n19) = n9)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n14 + n19) = n9) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n9) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n14)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n14) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n16 = (n17 * n18)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n9)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n3)))) ∧ (∃ n19 : Nat, (n2 = ((n19 * (Nat.succ ((Nat.succ n14) * n3))) + n17)))) ∧ ((((∃ n19 : Nat, (((Nat.succ n9) + n19) = n14)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n14 + n19) = n9)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n14 + n19) = n9) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n9) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n14)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n14) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n16 = (n17 * n18)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → (n10 = (n11 + (n9 * n4))))))))) → (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n5)))) → (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n6)))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n8)))) → (((0 + ((Nat.succ 0) * n5)) + ((Nat.succ (Nat.succ 0)) * n6)) = (((0 + ((Nat.succ 0) * n7)) + ((Nat.succ (Nat.succ 0)) * n8)) + ((Nat.succ (Nat.succ 0)) * n4))))))))))))))))))) :=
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
end FaulFixedRowBalance2Linked
