import Replay

namespace CarmEulerLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
* 6 2
v n5
= 82 83
imp 84 10
all 85
imp 86 10
= 82 4
imp 88 10
all 89
imp 90 10
z
s 92
= 2 93
imp 91 94
imp 87 95
all 96
+ 93 2
* 93 6
s 99
= 98 100
imp 101 10
all 102
imp 103 10
* 2 100
+ 105 92
= 14 106
imp 107 10
all 108
imp 109 10
imp 110 10
imp 104 111
imp 112 10
= 25 40
imp 114 10
all 115
imp 116 10
v n9
= 82 118
imp 119 10
all 120
imp 121 10
= 82 0
imp 123 10
all 124
imp 125 10
imp 126 94
imp 122 127
all 128
s 31
+ 130 2
s 24
* 132 0
s 133
= 131 134
imp 135 10
all 136
imp 137 10
* 2 134
+ 139 31
= 4 140
imp 141 10
all 142
imp 143 10
imp 144 10
imp 138 145
imp 146 10
imp 129 147
imp 129 10
= 32 134
imp 150 10
all 151
imp 152 10
+ 139 6
= 4 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 153 159
imp 160 10
imp 149 161
imp 162 10
imp 148 163
imp 164 10
imp 64 165
imp 117 166
all 167
all 168
+ 5 2
s 26
* 171 6
s 172
= 170 173
imp 174 10
all 175
imp 176 10
* 2 173
+ 178 4
= 14 179
imp 180 10
all 181
imp 182 10
imp 183 10
imp 177 184
imp 185 10
imp 186 10
imp 169 187
imp 188 10
imp 189 10
imp 113 190
imp 191 10
imp 192 10
all 193
imp 194 10
imp 195 10
all 196
imp 197 10
s 93
+ 199 2
= 200 100
imp 201 10
all 202
imp 203 10
+ 105 93
= 14 205
imp 206 10
all 207
imp 208 10
imp 209 10
imp 204 210
imp 211 10
* 6 33
s 213
+ 214 2
= 215 134
imp 216 10
all 217
imp 218 10
+ 139 213
= 4 220
imp 221 10
all 222
imp 223 10
imp 224 10
imp 219 225
imp 226 10
imp 64 227
imp 30 228
all 229
all 230
imp 23 10
imp 231 232
imp 233 10
imp 234 10
imp 212 235
imp 236 10
imp 237 10
all 238
imp 239 10
imp 240 10
all 241
imp 242 10
* 83 6
+ 14 244
* 83 2
+ 93 246
= 245 247
imp 248 10
all 249
imp 250 10
imp 251 10
all 252
imp 253 10
imp 243 254
imp 198 255
imp 97 256
all 257
all 258
all 259
all 260
* 40 6
+ 4 262
* 40 2
+ 93 264
= 263 265
imp 266 10
all 267
imp 268 10
imp 269 10
all 270
imp 271 10
= 25 118
imp 273 10
all 274
imp 275 10
v n10
* 6 277
s 278
+ 279 2
= 280 134
imp 281 10
all 282
imp 283 10
+ 139 278
= 4 285
imp 286 10
all 287
imp 288 10
imp 289 10
imp 284 290
imp 291 10
imp 64 292
imp 276 293
all 294
all 295
s 83
+ 297 2
s 33
* 299 6
s 300
= 298 301
imp 302 10
all 303
imp 304 10
* 2 301
+ 306 83
= 14 307
imp 308 10
all 309
imp 310 10
imp 311 10
imp 305 312
imp 313 10
imp 314 10
imp 296 315
imp 316 10
imp 317 10
imp 212 318
imp 319 10
imp 320 10
all 321
imp 322 10
imp 323 10
all 324
imp 325 10
imp 117 293
all 327
all 328
imp 329 187
imp 330 10
imp 331 10
imp 212 332
imp 333 10
imp 334 10
all 335
imp 336 10
imp 337 10
all 338
imp 339 10
+ 40 118
= 25 341
imp 342 10
all 343
imp 344 10
imp 345 293
all 346
all 347
+ 26 33
s 349
* 350 6
s 351
= 3 352
imp 353 10
all 354
imp 355 10
* 2 352
+ 357 0
= 14 358
imp 359 10
all 360
imp 361 10
imp 362 10
imp 356 363
imp 364 10
imp 365 10
imp 348 366
imp 367 10
imp 368 10
imp 212 369
imp 370 10
imp 371 10
all 372
imp 373 10
imp 374 10
all 375
imp 376 10
+ 14 262
+ 0 264
= 378 379
imp 380 10
all 381
imp 382 10
imp 383 10
all 384
imp 385 10
imp 377 386
imp 340 387
imp 326 388
imp 272 389
all 390
all 391
all 392
all 393
all 394
all 395
all 396
* 33 6
+ 0 398
* 33 2
+ 93 400
= 399 401
imp 402 10
all 403
imp 404 10
imp 405 10
all 406
imp 407 10
* 6 118
s 409
+ 410 2
= 411 134
imp 412 10
all 413
imp 414 10
+ 139 409
= 4 416
imp 417 10
all 418
imp 419 10
imp 420 10
imp 415 421
imp 422 10
imp 64 423
imp 117 424
all 425
all 426
imp 427 187
imp 428 10
imp 429 10
imp 212 430
imp 431 10
imp 432 10
all 433
imp 434 10
imp 435 10
all 436
imp 437 10
= 25 33
imp 439 10
all 440
imp 441 10
imp 442 424
all 443
all 444
* 297 6
s 446
= 3 447
imp 448 10
all 449
imp 450 10
* 2 447
+ 452 0
= 14 453
imp 454 10
all 455
imp 456 10
imp 457 10
imp 451 458
imp 459 10
imp 460 10
imp 445 461
imp 462 10
imp 463 10
imp 212 464
imp 465 10
imp 466 10
all 467
imp 468 10
imp 469 10
all 470
imp 471 10
* 26 277
+ 118 473
= 25 474
imp 475 10
all 476
imp 477 10
v n11
* 6 479
s 480
+ 481 2
= 482 134
imp 483 10
all 484
imp 485 10
+ 139 480
= 4 487
imp 488 10
all 489
imp 490 10
imp 491 10
imp 486 492
imp 493 10
imp 64 494
imp 478 495
all 496
all 497
* 4 40
+ 33 499
s 500
* 501 6
s 502
= 3 503
imp 504 10
all 505
imp 506 10
* 2 503
+ 508 0
= 14 509
imp 510 10
all 511
imp 512 10
imp 513 10
imp 507 514
imp 515 10
imp 516 10
imp 498 517
imp 518 10
imp 519 10
imp 212 520
imp 521 10
imp 522 10
all 523
imp 524 10
imp 525 10
all 526
imp 527 10
* 118 6
+ 14 529
* 118 2
+ 4 531
= 530 532
imp 533 10
all 534
imp 535 10
imp 536 10
all 537
imp 538 10
imp 528 539
all 540
all 541
imp 472 542
imp 438 543
imp 408 544
all 545
all 546
all 547
all 548
all 549
all 550
= 82 40
imp 552 10
all 553
imp 554 10
imp 555 94
imp 122 556
all 557
v n12
= 25 559
imp 560 10
all 561
imp 562 10
v n13
= 82 564
imp 565 10
all 566
imp 567 10
imp 568 127
all 569
imp 570 147
imp 570 10
imp 572 161
imp 573 10
imp 571 574
imp 575 10
imp 64 576
imp 563 577
all 578
all 579
s 40
+ 581 2
s 277
* 583 6
s 584
= 582 585
imp 586 10
all 587
imp 588 10
* 2 585
+ 590 40
= 14 591
imp 592 10
all 593
imp 594 10
imp 595 10
imp 589 596
imp 597 10
imp 598 10
imp 580 599
imp 600 10
imp 601 10
imp 113 602
imp 603 10
imp 604 10
all 605
imp 606 10
imp 607 10
all 608
imp 609 10
= 83 92
= 0 4
imp 611 612
= 98 26
imp 614 10
all 615
imp 616 10
= 170 26
imp 618 10
all 619
imp 620 10
* 26 2
+ 622 4
= 623 83
imp 624 10
all 625
imp 626 10
imp 627 10
imp 621 628
imp 629 10
imp 617 630
imp 631 10
imp 613 632
imp 633 10
= 25 277
imp 635 10
all 636
imp 637 10
imp 638 495
all 639
all 640
* 581 6
s 642
= 298 643
imp 644 10
all 645
imp 646 10
* 2 643
+ 648 83
= 14 649
imp 650 10
all 651
imp 652 10
imp 653 10
imp 647 654
imp 655 10
imp 656 10
imp 641 657
imp 658 10
imp 659 10
imp 212 660
imp 661 10
imp 662 10
all 663
imp 664 10
imp 665 10
all 666
imp 667 10
imp 276 495
all 669
all 670
= 170 301
imp 672 10
all 673
imp 674 10
+ 306 4
= 14 676
imp 677 10
all 678
imp 679 10
imp 680 10
imp 675 681
imp 682 10
imp 683 10
imp 671 684
imp 685 10
imp 686 10
imp 212 687
imp 688 10
imp 689 10
all 690
imp 691 10
imp 692 10
all 693
imp 694 10
imp 117 495
all 696
all 697
= 3 173
imp 699 10
all 700
imp 701 10
+ 178 0
= 14 703
imp 704 10
all 705
imp 706 10
imp 707 10
imp 702 708
imp 709 10
imp 710 10
imp 698 711
imp 712 10
imp 713 10
imp 212 714
imp 715 10
imp 716 10
all 717
imp 718 10
imp 719 10
all 720
imp 721 10
+ 0 529
+ 14 531
= 723 724
imp 725 10
all 726
imp 727 10
imp 728 10
all 729
imp 730 10
imp 722 731
imp 695 732
imp 668 733
imp 634 734
imp 610 735
imp 558 736
all 737
all 738
all 739
all 740
all 741
all 742
all 743
all 744
imp 745 10
imp 551 746
imp 747 10
imp 748 10
imp 397 749
imp 750 10
imp 751 10
imp 261 752
imp 753 10
imp 754 10
imp 81 755
imp 756 10"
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
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
* 183 720
s 747
= 7 748
imp 749 89
all 750
imp 751 89
v n9
* 1 748
+ 754 5
= 753 755
imp 756 89
all 757
imp 758 89
imp 759 89
imp 752 760
imp 761 89
imp 762 558
imp 541 763
all 764
all 765
= 184 127
imp 767 89
all 768
imp 769 89
= 394 673
imp 771 89
all 772
imp 773 89
imp 774 89
imp 671 775
imp 776 89
imp 777 558
imp 770 778
imp 766 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
= 1 51
imp 446 788
imp 398 789
all 790
= 1 5
imp 791 792
imp 791 89
imp 794 788
imp 795 89
imp 793 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 409 801
all 802
= 59 549
imp 804 89
all 805
imp 806 89
imp 807 789
all 808
imp 809 792
imp 809 89
imp 811 788
imp 812 89
imp 810 813
imp 814 89
imp 355 815
imp 541 816
all 817
all 818
imp 819 89
all 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 803 825
all 826
all 827
= 59 542
imp 829 89
all 830
imp 831 89
imp 832 789
all 833
imp 834 792
imp 834 89
imp 836 788
imp 837 89
imp 835 838
imp 839 89
imp 355 840
imp 541 841
all 842
all 843
imp 844 89
all 845
imp 846 89
imp 847 89
all 848
imp 849 89
all 850
= 394 0
= 1 161
imp 852 853
= 246 542
imp 855 89
all 856
imp 857 89
= 7 542
imp 859 89
all 860
imp 861 89
* 542 1
+ 863 5
* 394 127
= 864 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 862 870
imp 871 89
imp 858 872
imp 873 89
imp 854 874
imp 875 89
imp 298 788
imp 807 877
all 878
imp 879 119
imp 879 89
= 5 51
imp 881 882
imp 883 89
imp 880 884
imp 885 89
imp 886 89
imp 876 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 409 895
all 896
= 549 0
* 542 17
= 1 899
imp 898 900
= 246 720
imp 902 89
all 903
imp 904 89
= 7 720
imp 906 89
all 907
imp 908 89
* 720 1
+ 910 5
* 549 127
= 911 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 909 917
imp 918 89
imp 905 919
imp 920 89
imp 901 921
imp 922 89
= 59 753
imp 924 89
all 925
imp 926 89
imp 927 877
all 928
imp 929 119
imp 929 89
imp 931 882
imp 932 89
imp 930 933
imp 934 89
imp 935 89
imp 923 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 355 941
imp 541 942
all 943
all 944
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 897 951
all 952
all 953
all 954
+ 69 1
= 956 127
imp 957 89
imp 453 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 259 966
all 967
all 968
= 17 0
= 1 127
imp 970 971
+ 268 5
= 973 142
imp 974 89
all 975
imp 976 89
imp 977 89
imp 453 978
imp 979 89
imp 523 980
imp 981 89
imp 972 982
imp 983 89
imp 960 984
all 985
all 986
all 987
all 988
= 5 0
= 1 17
imp 990 991
+ 70 5
= 993 127
imp 994 89
all 995
imp 996 89
imp 997 89
imp 409 998
imp 999 89
imp 255 1000
imp 1001 89
imp 992 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
all 1007
all 1008
= 542 0
* 394 17
= 1 1011
imp 1010 1012
= 246 549
imp 1014 89
all 1015
imp 1016 89
= 7 549
imp 1018 89
all 1019
imp 1020 89
* 549 1
+ 1022 5
* 542 127
= 1023 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1021 1029
imp 1030 89
imp 1017 1031
imp 1032 89
imp 1013 1033
imp 1034 89
= 59 720
imp 1036 89
all 1037
imp 1038 89
imp 1039 877
all 1040
imp 1041 119
imp 1041 89
imp 1043 882
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 89
imp 1035 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 355 1053
imp 713 1054
all 1055
all 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
all 1063
all 1064
= 142 0
= 1 163
imp 1066 1067
= 246 394
imp 1069 89
all 1070
imp 1071 89
= 7 394
imp 1073 89
all 1074
imp 1075 89
* 394 1
+ 1077 5
= 1078 161
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1076 1083
imp 1084 89
imp 1072 1085
imp 1086 89
imp 1068 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 409 1092
all 1093
* 394 5
= 1 1095
imp 1010 1096
= 1023 899
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1021 1102
imp 1103 89
imp 1017 1104
imp 1105 89
imp 1097 1106
imp 1107 89
imp 355 1108
imp 541 1109
all 1110
all 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1094 1118
all 1119
all 1120
all 1121
* 142 5
= 1 1123
imp 852 1124
= 864 1011
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 862 1130
imp 1131 89
imp 858 1132
imp 1133 89
imp 1125 1134
imp 1135 89
imp 355 1136
imp 713 1137
all 1138
all 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
all 1146
all 1147
s 51
+ 1149 1
* 51 5
s 1151
= 1150 1152
imp 1153 89
all 1154
imp 1155 89
* 1 1152
+ 1157 51
= 17 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1156 1163
imp 1164 89
= 7 0
imp 1166 89
all 1167
imp 1168 89
* 313 542
s 1170
= 7 1171
imp 1172 89
all 1173
imp 1174 89
* 1 1171
+ 1176 5
= 549 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
+ 437 1
s 313
* 1186 142
s 1187
= 1185 1188
imp 1189 89
all 1190
imp 1191 89
* 1 1188
+ 1193 69
= 394 1194
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
imp 1192 1199
imp 1200 89
imp 1201 89
imp 1184 1202
imp 1203 89
imp 1204 89
imp 499 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1169 1213
all 1214
imp 1215 89
imp 1165 1216
imp 1217 89
imp 1218 89
imp 1165 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
all 1227
all 1228
* 593 5
s 1230
= 592 1231
imp 1232 89
all 1233
imp 1234 89
* 1 1231
+ 1236 142
= 17 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1235 1242
imp 1243 89
* 313 753
s 1245
= 7 1246
imp 1247 89
all 1248
imp 1249 89
v n10
* 1 1246
+ 1252 5
= 1251 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1250 1258
imp 1259 89
imp 1260 1202
imp 1261 89
imp 1262 89
imp 499 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 862 1271
all 1272
imp 1273 89
imp 1244 1274
imp 1275 89
imp 1276 89
imp 1165 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
* 142 127
s 1286
+ 1287 1
s 593
* 1289 5
s 1290
= 1288 1291
imp 1292 89
all 1293
imp 1294 89
* 1 1291
+ 1296 1286
= 17 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 1295 1302
imp 1303 89
s 542
= 7 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 1271
all 1310
imp 1311 89
imp 1304 1312
imp 1313 89
imp 1314 89
imp 1165 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 654 1323
imp 1285 1324
all 1325
all 1326
all 1327
all 1328
all 1329
* 313 720
s 1331
= 7 1332
imp 1333 89
all 1334
imp 1335 89
* 1 1332
+ 1337 5
= 753 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1336 1343
imp 1344 89
imp 1345 1202
imp 1346 89
imp 1347 89
imp 499 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1076 1356
all 1357
imp 1358 89
imp 709 1359
imp 1360 89
imp 1361 89
imp 1165 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
all 1373
all 1374
all 1375
+ 127 1123
* 142 1
+ 17 1378
= 1377 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
+ 17 1123
+ 127 1378
= 1387 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1386 1395
all 1396
all 1397
all 1398
imp 231 89
all 1400
imp 1401 89
imp 1402 206
all 1403
= 268 18
imp 1405 89
all 1406
imp 1407 89
= 268 5
imp 1409 89
all 1410
imp 1411 89
imp 1408 1412
imp 272 1413
all 1414
all 1415
all 1416
imp 1408 272
imp 1412 1418
all 1419
all 1420
all 1421
+ 17 163
+ 0 268
= 1423 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
= 70 5
imp 1432 89
all 1433
imp 1434 89
imp 1431 1435
all 1436
all 1437
+ 17 142
+ 1439 1095
+ 17 127
+ 1441 1077
= 1440 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
+ 142 1095
+ 127 1077
= 1450 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1449 1458
all 1459
all 1460
all 1461
all 1462
imp 1458 1449
all 1464
all 1465
all 1466
all 1467
imp 1435 1431
all 1469
all 1470
+ 127 17
+ 1472 1378
= 1377 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 1412
imp 1412 1480
imp 1482 89
imp 1481 1483
imp 1484 89
all 1485
all 1486
all 1487
= 1378 5
imp 1489 89
all 1490
imp 1491 89
imp 1458 1492
imp 1492 1458
imp 1494 89
imp 1493 1495
imp 1496 89
imp 120 1497
all 1498
all 1499
all 1500
all 1501
* 127 394
* 542 5
+ 1503 1504
* 127 142
+ 1506 863
= 1505 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
= 863 163
imp 1515 89
all 1516
imp 1517 89
imp 1518 1435
all 1519
+ 394 69
+ 142 70
= 1521 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1520 1529
imp 1514 1530
all 1531
all 1532
all 1533
all 1534
all 1535
imp 298 298
imp 102 1537
all 1538
imp 1539 89
imp 92 1540
imp 1541 89
imp 1542 89
imp 102 1543
imp 1544 89
all 1545
imp 446 298
imp 527 1547
all 1548
imp 1549 89
imp 298 1550
imp 1551 89
imp 1552 89
imp 446 1553
imp 1554 89
imp 527 298
imp 446 1556
all 1557
imp 1558 89
imp 446 1559
imp 1560 89
imp 1561 89
imp 298 1562
imp 1563 89
imp 1555 1564
all 1565
all 1566
all 1567
+ 127 1095
+ 17 1077
= 1569 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
= 1450 1570
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1577 1584
imp 1458 1585
all 1586
all 1587
all 1588
all 1589
= 1378 127
imp 1591 89
all 1592
imp 1593 89
imp 1386 1577
imp 1594 1595
all 1596
all 1597
all 1598
all 1599
imp 398 298
imp 527 1601
all 1602
imp 1603 89
imp 527 1604
imp 1605 89
imp 1606 89
imp 446 1607
imp 1608 89
imp 446 1601
all 1610
imp 1611 89
imp 527 1612
imp 1613 89
imp 1614 89
imp 298 1615
imp 1616 89
imp 1609 1617
imp 1458 1618
all 1619
all 1620
all 1621
all 1622
imp 970 990
= 7 142
imp 1625 89
all 1626
imp 1627 89
+ 378 1
= 1629 142
imp 1630 89
imp 1628 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 523 1636
imp 1637 89
imp 1624 1638
imp 1639 89
imp 960 1640
all 1641
all 1642
all 1643
all 1644
imp 990 206
imp 255 963
imp 1647 89
imp 1646 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
all 1653
all 1654
= 695 394
imp 1656 89
all 1657
imp 1658 89
+ 1286 17
= 1660 394
imp 1661 89
imp 1659 1662
imp 1663 89
+ 1123 1
= 1665 394
imp 1666 89
imp 1076 1667
imp 1668 89
= 127 5
= 17 1
imp 1671 89
imp 1670 1672
imp 1673 89
imp 1669 1674
imp 1664 1675
all 1676
all 1677
all 1678
all 1679
all 1680
all 1681
imp 984 960
imp 1640 1683
imp 523 1684
all 1685
all 1686
all 1687
all 1688
imp 984 957
imp 1640 1690
all 1691
all 1692
all 1693
all 1694
+ 142 268
= 1423 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1004 1703
all 1704
all 1705
all 1706
= 127 0
= 5 17
imp 1708 1709
= 184 142
imp 1711 89
all 1712
imp 1713 89
+ 1378 17
= 1715 127
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1714 1720
imp 1721 89
imp 389 1722
imp 1723 89
imp 1710 1724
imp 1725 89
imp 398 1556
all 1727
imp 1728 89
imp 446 1729
imp 1730 89
imp 1731 89
imp 527 1732
imp 1733 89
imp 1617 1734
imp 1726 1735
all 1736
all 1737
all 1738
all 1739
imp 1555 89
all 1741
imp 1742 89
imp 405 1743
all 1744
all 1745
all 1746
all 1743
all 1748
imp 1435 1412
imp 272 1750
all 1751
all 1752
all 1753
* 378 1
= 1755 163
imp 1756 89
all 1757
imp 1758 89
imp 1435 1759
all 1760
all 1761
all 1762
imp 970 89
imp 1759 1435
imp 1764 1765
all 1766
all 1767
all 1768
= 268 394
imp 1770 89
all 1771
imp 1772 89
= 268 142
imp 1774 89
all 1775
imp 1776 89
imp 398 527
imp 832 1778
all 1779
imp 1780 89
imp 1777 1781
imp 1782 89
imp 1783 89
imp 1773 1784
imp 1785 89
* 17 394
= 59 1787
imp 1788 89
all 1789
imp 1790 89
* 17 142
= 59 1792
imp 1793 89
all 1794
imp 1795 89
* 17 127
= 59 1797
imp 1798 89
all 1799
imp 1800 89
imp 1796 1801
imp 1791 1802
imp 1786 1803
all 1804
all 1805
all 1806
all 1807
all 1808
imp 119 1435
all 1810
all 1811
imp 446 877
all 1813
= 55 17
imp 1815 89
all 1816
imp 1817 89
= 59 51
imp 1819 89
all 1820
imp 1821 89
imp 298 1822
imp 446 1823
all 1824
imp 1825 89
imp 97 1826
imp 1827 89
imp 1828 89
imp 1818 1829
imp 1830 89
imp 1814 1831
all 1832
all 1833
imp 298 789
all 1835
= 59 378
imp 1837 89
all 1838
imp 1839 89
imp 1840 446
imp 446 1840
imp 1842 89
imp 1841 1843
imp 1844 89
imp 1836 1845
all 1846
all 1847
all 1848
imp 398 877
all 1850
+ 1792 1095
+ 1797 1077
= 1852 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 1458
imp 1851 1861
all 1862
all 1863
all 1864
all 1865
= 695 1152
imp 1867 89
all 1868
imp 1869 89
+ 1157 127
= 17 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1870 1876
imp 1877 89
* 313 549
s 1879
= 7 1880
imp 1881 89
all 1882
imp 1883 89
* 1 1880
+ 1885 5
= 720 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1884 1891
imp 1892 89
imp 1893 1202
imp 1894 89
imp 1895 89
imp 499 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1169 1904
all 1905
imp 1906 89
imp 1878 1907
imp 1908 89
imp 1909 89
imp 1165 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 788
all 1919
all 1920
all 1921
imp 207 123
imp 1435 1923
all 1924
all 1925
= 48 5
imp 1927 89
all 1928
imp 1929 89
imp 1930 206
all 1931
imp 298 119
imp 1435 1933
all 1934
all 1935
imp 1822 788
all 1937
imp 298 1937
all 1939
imp 89 89
imp 1940 1941
imp 1941 1940
imp 1943 89
imp 1942 1944
imp 1945 89
all 1946
s 591
* 1948 5
s 1949
= 695 1950
imp 1951 89
all 1952
imp 1953 89
* 1 1950
+ 1955 127
= 17 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1954 1961
imp 1962 89
= 7 593
imp 1964 89
all 1965
imp 1966 89
imp 1967 1356
all 1968
imp 1969 89
imp 1963 1970
imp 1971 89
imp 1972 89
imp 1165 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
* 1305 5
s 1982
= 592 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 142
= 17 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
* 313 1251
s 1997
= 7 1998
imp 1999 89
all 2000
imp 2001 89
v n11
* 1 1998
+ 2004 5
= 2003 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 2002 2010
imp 2011 89
imp 2012 1202
imp 2013 89
imp 2014 89
imp 499 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 1021 2023
all 2024
imp 2025 89
imp 1996 2026
imp 2027 89
imp 2028 89
imp 1165 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
* 591 394
s 2038
= 7 2039
imp 2040 89
all 2041
imp 2042 89
* 1 2039
+ 2044 5
= 542 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2043 2050
imp 2051 89
= 17 59
imp 2053 89
imp 2052 2054
imp 2055 89
imp 2056 89
imp 2037 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 1981 2065
all 2066
all 2067
all 2068
all 2069
imp 1814 1836
all 2071
all 2072
imp 527 877
all 2074
imp 1814 2075
imp 272 2076
all 2077
all 2078
all 2079
imp 527 788
imp 298 2081
all 2082
imp 1840 298
imp 298 1840
imp 2085 89
imp 2084 2086
imp 2087 89
imp 2083 2088
all 2089
all 2090
all 2091
= 59 1286
imp 2093 89
all 2094
imp 2095 89
imp 2096 877
all 2097
imp 1814 89
imp 2075 2099
imp 2100 89
imp 2098 2101
imp 2101 2098
imp 2103 89
imp 2102 2104
imp 2105 89
all 2106
all 2107
all 2108
imp 527 789
all 2110
imp 2111 792
imp 2111 89
imp 2113 788
imp 2114 89
imp 2112 2115
imp 2116 89
imp 2117 2075
all 2118
all 2119
all 2120
imp 832 877
all 2122
imp 1370 2123
all 2124
imp 393 2125
all 2126
imp 844 2127
all 2128
all 2129
all 2130
imp 1659 991
+ 394 1
= 2133 127
imp 2134 89
all 2135
imp 2136 89
= 1 183
imp 2137 2138
imp 2139 89
imp 2132 2140
imp 2141 89
* 6 542
s 2143
= 184 2144
imp 2145 89
all 2146
imp 2147 89
* 1 2144
+ 2149 17
= 549 2150
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 2148 2155
imp 2156 89
imp 2157 89
imp 2142 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 409 2166
all 2167
= 695 549
imp 2169 89
all 2170
imp 2171 89
imp 2172 991
+ 549 1
= 2174 127
imp 2175 89
all 2176
imp 2177 89
imp 2178 2138
imp 2179 89
imp 2173 2180
imp 2181 89
* 6 720
s 2183
= 184 2184
imp 2185 89
all 2186
imp 2187 89
* 1 2184
+ 2189 17
= 753 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2188 2195
imp 2196 89
imp 2197 89
imp 2182 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 355 2203
imp 541 2204
all 2205
all 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2168 2213
all 2214
all 2215
all 2216
all 2217
imp 201 89
imp 2219 219
all 2220
all 2221
imp 770 792
= 1 6
imp 132 2224
imp 2225 89
imp 2223 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
all 2231
all 2232
= 695 142
imp 2234 89
all 2235
imp 2236 89
imp 2237 1709
= 5 183
imp 147 2239
imp 2240 89
imp 2238 2241
imp 2242 89
imp 2237 991
imp 147 2138
imp 2245 89
imp 2244 2246
imp 2247 89
imp 2248 119
imp 2243 2249
all 2250
all 2251
all 2252
all 2253
= 695 542
imp 2255 89
all 2256
imp 2257 89
imp 2172 1709
imp 2178 2239
imp 2260 89
imp 2259 2261
imp 2262 89
imp 654 762
imp 2263 2264
imp 2258 2265
all 2266
all 2267
all 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
all 2275
all 2276
all 2277
all 2278
= 592 549
imp 2280 89
all 2281
imp 2282 89
= 5 127
imp 2283 2284
= 2174 142
imp 2286 89
all 2287
imp 2288 89
= 5 313
imp 2289 2290
imp 2291 89
imp 2285 2292
imp 2293 89
imp 2258 991
+ 542 1
= 2296 127
imp 2297 89
all 2298
imp 2299 89
imp 2300 2138
imp 2301 89
imp 2295 2302
imp 2303 89
imp 2304 89
imp 762 2305
imp 2306 89
imp 2307 89
imp 2294 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 409 2319
all 2320
= 592 753
imp 2322 89
all 2323
imp 2324 89
imp 2325 2284
+ 753 1
= 2327 142
imp 2328 89
all 2329
imp 2330 89
imp 2331 2290
imp 2332 89
imp 2326 2333
imp 2334 89
* 183 1251
s 2336
= 7 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 5
= 2003 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
= 695 720
imp 2351 89
all 2352
imp 2353 89
imp 2354 991
+ 720 1
= 2356 127
imp 2357 89
all 2358
imp 2359 89
imp 2360 2138
imp 2361 89
imp 2355 2362
imp 2363 89
imp 2364 89
imp 2350 2365
imp 2366 89
imp 2367 89
imp 2335 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 355 2376
imp 541 2377
all 2378
all 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2321 2386
all 2387
all 2388
all 2389
all 2390
all 2391
imp 792 89
imp 453 119
imp 136 209
imp 2395 89
imp 2394 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2393 2401
all 2402
all 2403
imp 991 89
imp 2228 2405
all 2406
all 2407
all 2408
= 695 5
imp 2410 89
all 2411
imp 2412 89
imp 2413 188
imp 188 2413
imp 2415 89
imp 2414 2416
imp 2417 89
imp 2243 2418
imp 665 2419
all 2420
all 2421
all 2422
all 2423
imp 2237 2239
= 17 127
imp 2426 990
= 592 127
imp 2428 89
all 2429
imp 2430 89
imp 2431 1709
imp 2432 89
imp 2427 2433
imp 2434 89
imp 2435 89
imp 2425 2436
imp 2437 89
imp 2237 2138
imp 2426 206
imp 2431 991
imp 2441 89
imp 2440 2442
imp 2443 89
imp 2444 89
imp 2439 2445
imp 2446 89
imp 2447 119
imp 2438 2448
all 2449
all 2450
all 2451
all 2452
= 6 208
imp 453 2454
= 6 0
imp 991 2456
= 6 1
imp 2413 2458
imp 2459 89
imp 2457 2460
imp 2461 89
imp 2462 89
imp 2455 2463
imp 2464 89
imp 2228 2465
all 2466
all 2467
all 2468
imp 1714 792
= 143 17
imp 2471 89
all 2472
imp 2473 89
imp 2474 2224
imp 2475 89
imp 2470 2476
imp 2477 89
imp 2478 37
imp 2248 2479
all 2480
all 2481
all 2482
all 2483
* 591 720
s 2485
= 695 2486
imp 2487 89
all 2488
imp 2489 89
* 1 2486
+ 2491 127
= 753 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2490 2497
imp 2498 89
= 592 542
imp 2500 89
all 2501
imp 2502 89
imp 2503 2284
= 2296 142
imp 2505 89
all 2506
imp 2507 89
imp 2508 2290
imp 2509 89
imp 2504 2510
imp 2511 89
imp 2350 2142
imp 2512 2513
imp 2499 2514
imp 2283 2515
all 2516
all 2517
all 2518
all 2519
= 184 593
imp 2521 89
all 2522
imp 2523 89
imp 762 1967
imp 2524 2525
all 2526
all 2527
= 695 1305
imp 2529 89
all 2530
imp 2531 89
= 184 1305
imp 2533 89
all 2534
imp 2535 89
* 183 753
s 2537
= 7 2538
imp 2539 89
all 2540
imp 2541 89
* 1 2538
+ 2543 5
= 1251 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2542 2549
imp 2550 89
imp 2551 37
imp 1260 2552
imp 2536 2553
imp 2532 2554
all 2555
all 2556
all 2557
imp 2558 89
imp 2528 2559
imp 2560 89
imp 558 1076
imp 541 2562
all 2563
all 2564
imp 729 37
imp 1893 2566
imp 713 2567
imp 2258 2568
all 2569
all 2570
all 2571
imp 2572 89
imp 2565 2573
imp 2574 89
imp 2561 2575
imp 2520 2576
imp 294 2577
imp 405 2578
all 2579
all 2580
all 2581
all 2582
all 2583
all 2584
all 2585
imp 558 1967
imp 2524 2587
all 2588
all 2589
imp 2536 2567
imp 2532 2591
all 2592
all 2593
all 2594
imp 2595 89
imp 2590 2596
imp 2597 89
= 184 549
imp 2599 89
all 2600
imp 2601 89
imp 355 1021
imp 2602 2603
all 2604
all 2605
= 184 720
imp 2607 89
all 2608
imp 2609 89
imp 777 37
imp 654 2611
imp 2610 2612
imp 2354 2613
all 2614
all 2615
all 2616
imp 2617 89
imp 2606 2618
imp 2619 89
* 591 542
s 2621
= 695 2622
imp 2623 89
all 2624
imp 2625 89
* 1 2622
+ 2627 127
= 549 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2626 2633
imp 2634 89
= 695 2039
imp 2636 89
all 2637
imp 2638 89
+ 2044 127
= 542 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
= 592 720
imp 2648 89
all 2649
imp 2650 89
imp 2651 2284
= 2356 142
imp 2653 89
all 2654
imp 2655 89
imp 2656 2290
imp 2657 89
imp 2652 2658
imp 2659 89
imp 2350 2182
imp 2660 2661
imp 2647 2662
imp 2325 2663
all 2664
all 2665
all 2666
all 2667
imp 2668 89
imp 2635 2669
imp 2670 89
imp 2671 89
imp 2620 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2598 2680
imp 777 2681
imp 294 2682
imp 405 2683
all 2684
all 2685
all 2686
all 2687
all 2688
= 184 753
imp 2690 89
all 2691
imp 2692 89
= 7 411
imp 2694 89
all 2695
imp 2696 89
* 1 411
+ 2698 5
= 542 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 2697 2704
imp 2705 89
imp 2706 729
imp 2693 2707
all 2708
all 2709
s 753
* 2711 5
s 2712
= 592 2713
imp 2714 89
all 2715
imp 2716 89
* 1 2713
+ 2718 142
= 17 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2717 2724
imp 2725 89
= 7 1251
imp 2727 89
all 2728
imp 2729 89
imp 2730 2023
all 2731
imp 2732 89
imp 2726 2733
imp 2734 89
imp 2735 89
imp 1165 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
= 695 2713
imp 2745 89
all 2746
imp 2747 89
+ 2718 127
= 17 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2748 2754
imp 2755 89
imp 2730 1356
all 2757
imp 2758 89
imp 2756 2759
imp 2760 89
imp 2761 89
imp 1165 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 119
imp 2744 2771
imp 2710 2772
all 2773
all 2774
all 2775
all 2776
all 2777
all 2778
all 2779
= 143 753
imp 2781 89
all 2782
imp 2783 89
* 591 549
s 2785
= 695 2786
imp 2787 89
all 2788
imp 2789 89
* 1 2786
+ 2791 127
= 720 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 2790 2797
imp 2798 89
v n12
= 695 2800
imp 2801 89
all 2802
imp 2803 89
imp 1345 2350
imp 2263 2805
imp 2804 2806
all 2807
all 2808
all 2809
s 2003
s 2811
* 2812 5
s 2813
= 592 2814
imp 2815 89
all 2816
imp 2817 89
* 1 2814
+ 2819 142
= 17 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2818 2825
imp 2826 89
s 2800
= 7 2828
imp 2829 89
all 2830
imp 2831 89
* 313 2800
s 2833
= 7 2834
imp 2835 89
all 2836
imp 2837 89
v n13
* 1 2834
+ 2840 5
= 2839 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2838 2846
imp 2847 89
imp 2848 1202
imp 2849 89
imp 2850 89
imp 499 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2832 2859
all 2860
imp 2861 89
imp 2827 2862
imp 2863 89
imp 2864 89
imp 1165 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
* 2811 5
s 2874
= 695 2875
imp 2876 89
all 2877
imp 2878 89
* 1 2875
+ 2880 127
= 17 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2879 2886
imp 2887 89
= 7 2800
imp 2889 89
all 2890
imp 2891 89
imp 2892 2023
all 2893
imp 2894 89
imp 2888 2895
imp 2896 89
imp 2897 89
imp 1165 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
= 5 70
imp 2906 2907
imp 2873 2908
imp 2810 2909
imp 2799 2910
imp 2784 2911
all 2912
all 2913
all 2914
all 2915
all 2916
all 2917
all 2918
all 2919
all 2920
v n14
* 183 2922
s 2923
= 7 2924
imp 2925 89
all 2926
imp 2927 89
v n15
* 1 2924
+ 2930 5
= 2929 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2928 2936
imp 2937 89
imp 1345 2938
imp 2243 2939
imp 1659 2940
all 2941
all 2942
all 2943
* 183 2003
s 2945
= 7 2946
imp 2947 89
all 2948
imp 2949 89
* 1 2946
+ 2951 5
= 2800 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2950 2957
imp 2958 89
imp 2959 2142
imp 2512 2960
imp 2799 2961
imp 2503 2962
all 2963
all 2964
all 2965
all 2966
imp 2706 1628
imp 1714 2968
all 2969
all 2970
imp 558 37
imp 1184 2972
imp 541 2973
imp 1659 2974
all 2975
all 2976
all 2977
imp 2978 89
imp 2971 2979
imp 2980 89
= 695 593
imp 2982 89
all 2983
imp 2984 89
= 184 1998
imp 2986 89
all 2987
imp 2988 89
+ 2004 17
= 2003 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2989 2995
imp 2996 89
imp 2848 2938
imp 2997 2998
imp 2985 2999
all 3000
all 3001
all 3002
= 184 1171
imp 3004 89
all 3005
imp 3006 89
+ 1176 17
= 549 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3007 3013
imp 3014 89
imp 2848 762
imp 3015 3016
imp 1659 3017
all 3018
all 3019
all 3020
imp 3003 3021
imp 2981 3022
imp 2967 3023
imp 2944 3024
all 3025
all 3026
all 3027
all 3028
all 3029
all 3030
all 3031
all 3032
all 3033
all 3034
all 3035
all 3036
= 184 2003
imp 3038 89
all 3039
imp 3040 89
= 7 2003
imp 3042 89
all 3043
imp 3044 89
imp 2706 3045
imp 3041 3046
all 3047
all 3048
= 184 2800
imp 3050 89
all 3051
imp 3052 89
imp 3053 2973
imp 2804 3054
all 3055
all 3056
all 3057
imp 3058 89
imp 3049 3059
imp 3060 89
imp 3015 2805
imp 2804 3062
all 3063
all 3064
all 3065
= 592 2875
imp 3067 89
all 3068
imp 3069 89
+ 2880 142
= 17 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3070 3076
imp 3077 89
imp 2892 2859
all 3079
imp 3080 89
imp 3078 3081
imp 3082 89
imp 3083 89
imp 1165 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 2906 119
imp 3092 3093
imp 3066 3094
imp 3061 3095
all 3096
all 3097
all 3098
all 3099
all 3100
all 3101
all 3102
all 3103
all 3104
+ 1441 1
= 3106 5
imp 3107 89
all 3108
imp 3109 89
imp 201 3110
imp 1386 3111
all 3112
all 3113
all 3114
+ 5 127
= 184 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 123
imp 1386 3121
all 3122
all 3123
all 3124
imp 770 2394
imp 1386 3126
all 3127
all 3128
all 3129
imp 398 2081
all 3131
imp 355 862
imp 713 3133
all 3134
all 3135
imp 2602 2612
imp 2172 3137
all 3138
all 3139
all 3140
imp 3141 89
imp 3136 3142
imp 3143 89
imp 1140 3144
imp 3132 3145
imp 389 3146
all 3147
all 3148
all 3149
all 3150
imp 970 2284
+ 268 17
= 3153 142
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 770 3158
imp 3159 89
imp 523 3160
imp 3161 89
imp 3152 3162
imp 3163 89
imp 984 119
imp 3164 3165
all 3166
all 3167
all 3168
all 3169
= 184 1251
imp 3171 89
all 3172
imp 3173 89
= 753 0
* 720 5
= 1 3176
imp 3175 3177
= 246 1251
imp 3179 89
all 3180
imp 3181 89
* 1251 1
+ 3183 5
* 753 17
= 3184 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 2730 3190
imp 3191 89
imp 3182 3192
imp 3193 89
imp 3178 3194
imp 3195 89
imp 355 3196
imp 3174 3197
all 3198
all 3199
= 59 2003
imp 3201 89
all 3202
imp 3203 89
imp 3204 789
all 3205
imp 3206 792
imp 3206 89
imp 3208 788
imp 3209 89
imp 3207 3210
imp 3211 89
imp 729 3212
imp 3174 3213
all 3214
all 3215
= 1251 0
= 1 3185
imp 3217 3218
= 246 2003
imp 3220 89
all 3221
imp 3222 89
* 2003 1
+ 3224 5
* 1251 127
= 3225 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3045 3231
imp 3232 89
imp 3223 3233
imp 3234 89
imp 3219 3235
imp 3236 89
= 59 2800
imp 3238 89
all 3239
imp 3240 89
imp 3241 877
all 3242
imp 3243 119
imp 3243 89
imp 3245 882
imp 3246 89
imp 3244 3247
imp 3248 89
imp 3249 89
imp 3237 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 2706 3255
imp 3174 3256
all 3257
all 3258
= 695 2003
imp 3260 89
all 3261
imp 3262 89
imp 1184 762
imp 499 3264
imp 3263 3265
all 3266
all 3267
all 3268
imp 3259 3269
imp 3216 3270
imp 3200 3271
imp 905 3272
all 3273
all 3274
all 3275
all 3276
all 3277
all 3278
all 3279
all 3280
= 184 0
imp 3282 89
all 3283
imp 3284 89
* 5 542
s 3286
+ 3287 1
s 183
* 3289 127
s 3290
= 3288 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 3286
= 142 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
imp 355 3304
imp 3285 3305
all 3306
all 3307
imp 1878 89
imp 3308 3309
imp 3310 89
imp 3311 89
imp 1165 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 788
all 3321
all 3322
= 246 1152
imp 3324 89
all 3325
imp 3326 89
+ 1157 0
= 17 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3327 3333
imp 3334 89
s 6
+ 3336 1
= 3337 3291
imp 3338 89
all 3339
imp 3340 89
+ 3296 6
= 142 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 809 3349
= 7 3291
imp 3351 89
all 3352
imp 3353 89
+ 3296 5
= 142 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3354 3360
imp 3361 89
imp 811 3362
imp 3363 89
imp 3350 3364
imp 3365 89
imp 355 3366
imp 3285 3367
all 3368
all 3369
imp 3370 3309
imp 3371 89
imp 3372 89
imp 3335 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 206
all 3382
all 3383
imp 1039 789
all 3385
imp 3386 3349
imp 3386 89
imp 3388 3362
imp 3389 89
imp 3387 3390
imp 3391 89
imp 355 3392
imp 2536 3393
all 3394
all 3395
imp 1963 89
imp 3396 3397
imp 3398 89
imp 3399 89
imp 3335 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 927 789
all 3409
imp 3410 3349
imp 3410 89
imp 3412 3362
imp 3413 89
imp 3411 3414
imp 3415 89
imp 355 3416
imp 2602 3417
all 3418
all 3419
= 695 1231
imp 3421 89
all 3422
imp 3423 89
+ 1236 127
= 17 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3424 3430
imp 3431 89
imp 3432 89
imp 3420 3433
imp 3434 89
imp 3435 89
imp 3335 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3132 209
imp 3132 89
imp 3446 119
imp 3447 89
imp 3445 3448
imp 3449 89
imp 3450 89
imp 3444 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3408 3456
all 3457
all 3458
all 3459
imp 1244 89
imp 3420 3461
imp 3462 89
imp 3463 89
imp 3335 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3444 119
imp 3472 3473
all 3474
all 3475
all 3476
all 3477
imp 834 3349
imp 836 3362
imp 3480 89
imp 3479 3481
imp 3482 89
imp 355 3483
imp 3285 3484
all 3485
all 3486
imp 3335 89
imp 3487 3488
imp 3489 89
imp 3490 89
imp 3335 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
all 3499
+ 17 268
= 1423 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
all 3508
all 3509
imp 713 3393
all 3511
all 3512
imp 709 89
imp 3513 3514
imp 3515 89
imp 3516 89
imp 3335 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 2113 3408
imp 3525 3526
all 3527
all 3528
all 3529
+ 1186 1
= 3531 1950
imp 3532 89
all 3533
imp 3534 89
+ 1955 313
= 17 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3535 3541
imp 3542 89
imp 3543 89
imp 3396 3544
imp 3545 89
imp 3546 89
imp 3335 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 2111 3555
imp 3525 3556
all 3557
all 3558
all 3559
imp 3525 89
all 3561
imp 3562 89
all 3563
all 3564
* 5 394
s 3566
+ 3567 1
= 3568 3291
imp 3569 89
all 3570
imp 3571 89
+ 3296 3566
= 142 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3572 3578
imp 3579 89
imp 355 3580
imp 3285 3581
all 3582
all 3583
imp 1165 89
imp 3584 3585
imp 3586 89
imp 3587 89
imp 1165 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
all 3596
* 5 549
s 3598
+ 3599 1
= 3600 3291
imp 3601 89
all 3602
imp 3603 89
+ 3296 3598
= 142 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
imp 355 3612
imp 713 3613
all 3614
all 3615
imp 3616 3514
imp 3617 89
imp 3618 89
imp 1165 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 2536 3613
all 3628
all 3629
s 1503
+ 3631 1
= 3632 1950
imp 3633 89
all 3634
imp 3635 89
+ 1955 1503
= 17 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3636 3642
imp 3643 89
imp 3644 89
imp 3630 3645
imp 3646 89
imp 3647 89
imp 1165 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3627 3656
all 3657
all 3658
all 3659
imp 3627 89
all 3661
imp 3662 89
all 3663
all 3664
imp 446 2081
all 3666
imp 3667 2083
imp 1386 3668
all 3669
all 3670
all 3671
= 1 69
imp 1708 3673
+ 1378 5
= 3675 378
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 1628 3680
imp 3681 89
imp 389 3682
imp 3683 89
imp 3674 3684
imp 3685 89
imp 791 1851
imp 1851 791
imp 3688 89
imp 3687 3689
imp 3690 89
imp 3686 3691
imp 3132 3692
all 3693
all 3694
all 3695
all 3696
imp 398 788
imp 832 3698
all 3699
imp 832 2081
all 3701
imp 3702 89
imp 3702 1709
imp 3703 882
imp 3705 89
imp 3704 3706
imp 3707 89
= 1 1286
imp 852 3709
* 394 142
= 864 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 862 3716
imp 3717 89
imp 858 3718
imp 3719 89
imp 3710 3720
imp 3721 89
imp 3722 887
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 788 89
imp 882 3728
imp 3729 89
imp 3727 3730
imp 3708 3731
imp 3703 3732
imp 3700 3733
all 3734
all 3735
all 3736
all 3737
all 3738
imp 3630 3397
imp 3740 89
imp 3741 89
imp 1165 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
* 5 720
s 3751
+ 3752 1
= 3753 3291
imp 3754 89
all 3755
imp 3756 89
+ 3296 3751
= 142 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3757 3763
imp 3764 89
imp 355 3765
imp 2602 3766
all 3767
all 3768
imp 3769 3433
imp 3770 89
imp 3771 89
imp 1165 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
* 1 127
= 5 3781
imp 3782 89
imp 3780 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3750 3788
all 3789
all 3790
all 3791
imp 3769 3461
imp 3793 89
imp 3794 89
imp 1165 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3780 119
imp 3803 3804
all 3805
all 3806
all 3807
all 3808
s 549
= 184 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 3417
all 3815
all 3816
= 695 1291
imp 3818 89
all 3819
imp 3820 89
+ 1296 127
= 17 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3821 3827
imp 3828 89
imp 3829 89
imp 3817 3830
imp 3831 89
imp 3832 89
imp 3335 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3132 2224
imp 3446 792
imp 3843 89
imp 3842 3844
imp 3845 89
imp 3841 3846
imp 3472 3847
all 3848
all 3849
all 3850
all 3851
imp 3814 3766
all 3853
all 3854
imp 3855 3830
imp 3856 89
imp 3857 89
imp 1165 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
* 5 127
= 1 3867
imp 3866 3868
imp 3803 3869
all 3870
all 3871
all 3872
all 3873
+ 161 1095
+ 378 1077
= 3875 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 1458 3883
all 3884
all 3885
all 3886
all 3887
imp 1458 1860
all 3889
all 3890
all 3891
all 3892
+ 394 1504
+ 142 863
= 3894 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
+ 127 1504
+ 17 863
= 3903 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
+ 865 1504
+ 161 863
= 3912 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3911 3920
imp 3902 3921
all 3922
all 3923
all 3924
all 3925
all 3926
+ 17 1504
+ 865 863
= 3928 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3727 3936
imp 3708 3937
imp 3702 3938
imp 3700 3939
all 3940
all 3941
all 3942
all 3943
all 3944
imp 832 788
imp 807 3946
all 3947
imp 3410 792
imp 3412 788
imp 3950 89
imp 3949 3951
imp 3952 89
imp 2706 3953
imp 2610 3954
all 3955
all 3956
= 720 0
* 549 17
= 1 3959
imp 3958 3960
= 246 753
imp 3962 89
all 3963
imp 3964 89
= 7 753
imp 3966 89
all 3967
imp 3968 89
* 753 1
+ 3970 5
* 720 127
= 3971 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3969 3977
imp 3978 89
imp 3965 3979
imp 3980 89
imp 3961 3981
imp 3982 89
= 59 1251
imp 3984 89
all 3985
imp 3986 89
imp 3987 877
all 3988
imp 3989 119
imp 3989 89
imp 3991 882
imp 3992 89
imp 3990 3993
imp 3994 89
imp 3995 89
imp 3983 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 355 4001
imp 2610 4002
all 4003
all 4004
= 8 549
imp 4006 89
all 4007
imp 4008 89
v n16
= 59 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 789
all 4015
imp 4016 3349
imp 4016 89
imp 4018 3362
imp 4019 89
imp 4017 4020
imp 4021 89
imp 355 4022
imp 2693 4023
all 4024
all 4025
+ 1305 1
* 3810 5
s 4028
= 4027 4029
imp 4030 89
all 4031
imp 4032 89
* 1 4029
+ 4034 542
= 17 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4033 4040
imp 4041 89
imp 4042 89
imp 4026 4043
imp 4044 89
imp 4045 89
imp 3335 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
+ 593 1
= 4055 4029
imp 4056 89
all 4057
imp 4058 89
+ 4034 394
= 17 4060
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 4059 4065
imp 4066 89
* 313 2839
s 4068
= 7 4069
imp 4070 89
all 4071
imp 4072 89
* 1 4069
+ 4074 5
= 2922 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4073 4080
imp 4081 89
imp 4082 1202
imp 4083 89
imp 4084 89
imp 499 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 909 4093
all 4094
imp 4095 89
imp 4067 4096
imp 4097 89
imp 4098 89
imp 1165 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
= 592 4029
imp 4108 89
all 4109
imp 4110 89
+ 4034 142
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4111 4117
imp 4118 89
* 313 2003
s 4120
= 7 4121
imp 4122 89
all 4123
imp 4124 89
* 1 4121
+ 4126 5
= 2800 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4125 4132
imp 4133 89
imp 4134 1202
imp 4135 89
imp 4136 89
imp 499 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 909 4145
all 4146
imp 4147 89
imp 4119 4148
imp 4149 89
imp 4150 89
imp 1165 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
* 5 2922
s 4160
+ 4161 1
= 4162 3291
imp 4163 89
all 4164
imp 4165 89
+ 3296 4160
= 142 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 4166 4172
imp 4173 89
imp 355 4174
imp 2610 4175
all 4176
all 4177
= 695 1983
imp 4179 89
all 4180
imp 4181 89
+ 1988 127
= 17 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4182 4188
imp 4189 89
imp 4190 89
imp 4178 4191
imp 4192 89
imp 4193 89
imp 1165 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
* 2800 5
+ 127 4203
* 2800 1
+ 1792 4205
= 4204 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4202 4213
imp 4159 4214
imp 4107 4215
imp 4054 4216
all 4217
all 4218
all 4219
all 4220
imp 4009 4221
all 4222
imp 4005 4223
imp 3957 4224
imp 3948 4225
all 4226
all 4227
all 4228
all 4229
all 4230
all 4231
imp 2610 3417
all 4233
all 4234
imp 1996 89
imp 4235 4236
imp 4237 89
imp 4238 89
imp 3335 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
+ 17 1095
+ 51 1077
= 4248 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 3627 4256
imp 4247 4257
imp 3132 4258
imp 389 4259
all 4260
all 4261
all 4262
all 4263
all 4259
all 4265
all 4266
all 4267
* 5 753
s 4269
+ 4270 1
= 4271 3291
imp 4272 89
all 4273
imp 4274 89
+ 3296 4269
= 142 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4275 4281
imp 4282 89
imp 355 4283
imp 713 4284
all 4285
all 4286
imp 4287 3514
imp 4288 89
imp 4289 89
imp 1165 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
+ 720 542
= 184 4299
imp 4300 89
all 4301
imp 4302 89
imp 4303 4284
all 4304
all 4305
s 865
+ 4307 1
+ 542 142
s 4309
* 4310 5
s 4311
= 4308 4312
imp 4313 89
all 4314
imp 4315 89
* 1 4312
+ 4317 865
= 17 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4316 4323
imp 4324 89
imp 4325 89
imp 4306 4326
imp 4327 89
imp 4328 89
imp 1165 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4298 4337
all 4338
all 4339
imp 3627 4340
all 4341
all 4342
all 4343
+ 142 3176
+ 51 910
= 4345 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
* 5 1251
s 4354
+ 4355 1
= 4356 3291
imp 4357 89
all 4358
imp 4359 89
+ 3296 4354
= 142 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4360 4366
imp 4367 89
imp 355 4368
imp 2693 4369
all 4370
all 4371
imp 4067 89
imp 4372 4373
imp 4374 89
imp 4375 89
imp 1165 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 2610 4369
all 4385
all 4386
imp 4387 4236
imp 4388 89
imp 4389 89
imp 1165 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
+ 720 753
= 184 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 4369
all 4404
all 4405
+ 542 549
s 4407
* 4408 5
s 4409
= 695 4410
imp 4411 89
all 4412
imp 4413 89
* 1 4410
+ 4415 127
= 17 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4414 4421
imp 4422 89
imp 4423 89
imp 4406 4424
imp 4425 89
imp 4426 89
imp 1165 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
+ 17 3176
+ 127 910
= 4436 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4435 4444
imp 4398 4445
imp 4384 4446
imp 4353 4447
all 4448
all 4449
all 4450
all 4451
all 4452
all 4453
all 4454
* 549 5
+ 127 4456
+ 51 1022
= 4457 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 2610 4284
all 4466
all 4467
imp 4468 4236
imp 4469 89
imp 4470 89
imp 1165 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 2602 4284
all 4480
all 4481
imp 4482 3433
imp 4483 89
imp 4484 89
imp 1165 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
* 542 1251
+ 753 4494
= 184 4495
imp 4496 89
all 4497
imp 4498 89
* 5 2003
s 4500
+ 4501 1
= 4502 3291
imp 4503 89
all 4504
imp 4505 89
+ 3296 4500
= 142 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4506 4512
imp 4513 89
imp 355 4514
imp 4499 4515
all 4516
all 4517
* 142 720
+ 549 4519
s 4520
* 4521 5
s 4522
= 695 4523
imp 4524 89
all 4525
imp 4526 89
* 1 4523
+ 4528 127
= 17 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4527 4534
imp 4535 89
imp 4536 89
imp 4518 4537
imp 4538 89
imp 4539 89
imp 1165 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
* 753 5
+ 17 4549
+ 142 3970
= 4550 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4548 4558
all 4559
all 4560
imp 4493 4561
imp 4479 4562
imp 4465 4563
all 4564
all 4565
all 4566
all 4567
all 4568
all 4569
imp 1039 788
imp 927 4571
all 4572
= 59 2839
imp 4574 89
all 4575
imp 4576 89
imp 4577 789
all 4578
imp 4579 3349
imp 4579 89
imp 4581 3362
imp 4582 89
imp 4580 4583
imp 4584 89
imp 355 4585
imp 3053 4586
all 4587
all 4588
s 720
+ 4590 1
s 1251
* 4592 5
s 4593
= 4591 4594
imp 4595 89
all 4596
imp 4597 89
* 1 4594
+ 4599 720
= 17 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4598 4605
imp 4606 89
imp 4607 89
imp 4589 4608
imp 4609 89
imp 4610 89
imp 3335 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
= 127 142
imp 852 4620
+ 863 142
= 4622 394
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 2503 4627
imp 4628 89
imp 858 4629
imp 4630 89
imp 4621 4631
imp 4632 89
imp 3174 4515
all 4634
all 4635
* 4590 5
s 4637
= 4055 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 394
= 17 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
imp 4651 89
imp 4636 4652
imp 4653 89
imp 4654 89
imp 1165 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 2693 4515
all 4664
all 4665
imp 4119 89
imp 4666 4667
imp 4668 89
imp 4669 89
imp 1165 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 2610 4515
all 4679
all 4680
imp 4681 4191
imp 4682 89
imp 4683 89
imp 1165 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
+ 127 4549
+ 17 3970
= 4693 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4692 4701
imp 4678 4702
imp 4663 4703
imp 4633 4704
imp 4619 4705
imp 4573 4706
all 4707
all 4708
all 4709
all 4710
all 4711
all 4712
all 4713
all 4714
imp 4715 89
imp 4570 4716
imp 4717 89
imp 4718 89
imp 4455 4719
imp 4720 89
imp 4721 89
imp 4268 4722
imp 4723 89
hyp
mp 746 4725 4725
mp 4268 4725 4725
mp 4455 4725 4725
mp 4570 4725 4725
mp 4715 4729 4725
intro 4730
mp 4718 4728 4731
intro 4732
mp 4721 4727 4733
intro 4734
mp 4724 4726 4735
intro 4736
intro 4737
imp 1010 206
+ 4456 1
= 4740 542
imp 4741 89
imp 909 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 1017 4747
imp 4748 89
imp 4739 4749
imp 4750 89
imp 4751 89
all 4752
= 956 549
imp 4754 89
imp 453 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 255 4760
imp 4761 89
imp 1646 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
spec 1654 142 4725
spec 4767 394 4768
* 1251 5
+ 142 4770
+ 127 3183
= 4771 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
* 394 2003
+ 753 4780
= 184 4781
imp 4782 89
all 4783
imp 4784 89
* 5 2800
s 4786
+ 4787 1
= 4788 3291
imp 4789 89
all 4790
imp 4791 89
+ 3296 4786
= 142 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4792 4798
imp 4799 89
imp 355 4800
imp 4785 4801
all 4802
all 4803
* 127 753
+ 549 4805
s 4806
* 4807 5
s 4808
= 4055 4809
imp 4810 89
all 4811
imp 4812 89
* 1 4809
+ 4814 394
= 17 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4813 4820
imp 4821 89
imp 4822 89
imp 4804 4823
imp 4824 89
imp 4825 89
imp 1165 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
* 542 2800
+ 1251 4835
= 184 4836
imp 4837 89
all 4838
imp 4839 89
* 5 2839
s 4841
+ 4842 1
= 4843 3291
imp 4844 89
all 4845
imp 4846 89
+ 3296 4841
= 142 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4847 4853
imp 4854 89
imp 355 4855
imp 4840 4856
all 4857
all 4858
* 142 1251
+ 720 4860
s 4861
* 4862 5
s 4863
= 695 4864
imp 4865 89
all 4866
imp 4867 89
* 1 4864
+ 4869 127
= 17 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4868 4875
imp 4876 89
imp 4877 89
imp 4859 4878
imp 4879 89
imp 4880 89
imp 1165 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
* 2003 5
+ 17 4890
+ 142 3224
= 4891 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4889 4899
* 542 2839
+ 2003 4901
= 184 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 4175
all 4907
all 4908
* 142 2003
+ 753 4910
s 4911
* 4912 5
s 4913
= 695 4914
imp 4915 89
all 4916
imp 4917 89
* 1 4914
+ 4919 127
= 17 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4918 4925
imp 4926 89
imp 4927 89
imp 4909 4928
imp 4929 89
imp 4930 89
imp 1165 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
+ 17 4203
+ 394 4205
= 4940 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4939 4948
all 4949
imp 2693 4801
all 4951
all 4952
imp 4953 4667
imp 4954 89
imp 4955 89
imp 1165 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 3041 4801
all 4965
all 4966
= 4027 2713
imp 4968 89
all 4969
imp 4970 89
+ 2718 542
= 17 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4971 4977
imp 4978 89
imp 4979 89
imp 4967 4980
imp 4981 89
imp 4982 89
imp 1165 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
+ 394 4770
+ 51 3183
= 4992 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
+ 542 4890
+ 51 3224
= 5001 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 3053 4856
all 5010
all 5011
+ 3810 1
= 5013 4594
imp 5014 89
all 5015
imp 5016 89
+ 4599 549
= 17 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5017 5023
imp 5024 89
imp 5025 89
imp 5012 5026
imp 5027 89
imp 5028 89
imp 1165 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 3174 4856
all 5038
all 5039
= 695 4638
imp 5041 89
all 5042
imp 5043 89
+ 4643 127
= 17 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5044 5050
imp 5051 89
imp 5052 89
imp 5040 5053
imp 5054 89
imp 5055 89
imp 1165 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
* 542 2922
+ 2800 5065
= 184 5066
imp 5067 89
all 5068
imp 5069 89
* 5 2929
s 5071
+ 5072 1
= 5073 3291
imp 5074 89
all 5075
imp 5076 89
+ 3296 5071
= 142 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5077 5083
imp 5084 89
imp 355 5085
imp 5070 5086
all 5087
all 5088
* 142 2800
+ 1251 5090
s 5091
* 5092 5
s 5093
= 695 5094
imp 5095 89
all 5096
imp 5097 89
* 1 5094
+ 5099 127
= 17 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5098 5105
imp 5106 89
imp 5107 89
imp 5089 5108
imp 5109 89
imp 5110 89
imp 1165 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
* 2839 5
+ 17 5120
* 2839 1
+ 142 5122
= 5121 5123
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5119 5130
all 5131
all 5132
imp 5064 5133
imp 5037 5134
imp 5009 5135
+ 51 4205
= 4204 5137
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
= 184 2839
imp 5145 89
all 5146
imp 5147 89
imp 5148 4175
all 5149
all 5150
imp 3078 89
imp 5151 5152
imp 5153 89
imp 5154 89
imp 1165 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 3041 4175
all 5164
all 5165
imp 2756 89
imp 5166 5167
imp 5168 89
imp 5169 89
imp 1165 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
* 542 2929
+ 2839 5179
= 184 5180
imp 5181 89
all 5182
imp 5183 89
* 5 4010
s 5185
+ 5186 1
= 5187 3291
imp 5188 89
all 5189
imp 5190 89
+ 3296 5185
= 142 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 5191 5197
imp 5198 89
imp 355 5199
imp 5184 5200
all 5201
all 5202
* 142 2839
+ 2003 5204
s 5205
* 5206 5
s 5207
= 695 5208
imp 5209 89
all 5210
imp 5211 89
* 1 5208
+ 5213 127
= 17 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5212 5219
imp 5220 89
imp 5221 89
imp 5203 5222
imp 5223 89
imp 5224 89
imp 1165 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
* 2922 5
+ 17 5234
* 2922 1
+ 142 5236
= 5235 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5233 5244
all 5245
all 5246
imp 5178 5247
imp 5163 5248
imp 5144 5249
all 5250
+ 127 5120
+ 51 5122
= 5252 5253
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
= 184 2922
imp 5261 89
all 5262
imp 5263 89
imp 5264 5086
all 5265
all 5266
* 2828 5
s 5268
= 592 5269
imp 5270 89
all 5271
imp 5272 89
* 1 5269
+ 5274 142
= 17 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 5273 5280
imp 5281 89
imp 5282 89
imp 5267 5283
imp 5284 89
imp 5285 89
imp 1165 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 2602 5086
all 5295
all 5296
imp 5297 3433
imp 5298 89
imp 5299 89
imp 1165 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
* 542 4010
+ 753 5309
= 184 5310
imp 5311 89
all 5312
imp 5313 89
v n17
* 5 5315
s 5316
+ 5317 1
= 5318 3291
imp 5319 89
all 5320
imp 5321 89
+ 3296 5316
= 142 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5322 5328
imp 5329 89
imp 355 5330
imp 5314 5331
all 5332
all 5333
* 142 2922
+ 549 5335
s 5336
* 5337 5
s 5338
= 695 5339
imp 5340 89
all 5341
imp 5342 89
* 1 5339
+ 5344 127
= 17 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5343 5350
imp 5351 89
imp 5352 89
imp 5334 5353
imp 5354 89
imp 5355 89
imp 1165 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
* 2929 5
+ 17 5365
* 2929 1
+ 142 5367
= 5366 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5364 5375
all 5376
all 5377
imp 5308 5378
imp 5294 5379
imp 5260 5380
all 5381
all 5382
+ 127 5234
+ 51 5236
= 5384 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 2610 5200
all 5393
all 5394
imp 5395 4236
imp 5396 89
imp 5397 89
imp 1165 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 2602 5200
all 5407
all 5408
imp 5409 3433
imp 5410 89
imp 5411 89
imp 1165 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
v n18
* 5 5421
s 5422
+ 5423 1
= 5424 3291
imp 5425 89
all 5426
imp 5427 89
+ 3296 5422
= 142 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5428 5434
imp 5435 89
imp 355 5436
imp 4499 5437
all 5438
all 5439
imp 5440 4537
imp 5441 89
imp 5442 89
imp 1165 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
* 4010 5
+ 17 5452
* 4010 1
+ 142 5454
= 5453 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5451 5462
all 5463
all 5464
imp 5420 5465
imp 5406 5466
imp 5392 5467
all 5468
all 5469
all 5470
+ 127 5365
+ 51 5367
= 5472 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
* 5315 5
+ 17 5481
* 5315 1
+ 142 5483
= 5482 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 4548 5491
all 5492
all 5493
imp 4493 5494
imp 4479 5495
imp 5480 5496
all 5497
all 5498
all 5499
all 5500
spec 4569 720 4725
spec 5501 549 5502
spec 5471 542 5503
spec 5383 142 5504
spec 5251 127 5505
spec 5136 5 5506
= 59 2922
imp 5508 89
all 5509
imp 5510 89
imp 5511 789
all 5512
imp 5513 3349
imp 5513 89
imp 5515 3362
imp 5516 89
imp 5514 5517
imp 5518 89
imp 355 5519
imp 5148 5520
all 5521
all 5522
+ 2711 1
= 5524 2875
imp 5525 89
all 5526
imp 5527 89
+ 2880 753
= 17 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5528 5534
imp 5535 89
imp 5536 89
imp 5523 5537
imp 5538 89
imp 5539 89
imp 3335 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 927 788
imp 3987 5549
all 5550
imp 3987 788
imp 3204 5552
all 5553
= 59 2929
imp 5555 89
all 5556
imp 5557 89
imp 5558 789
all 5559
imp 5560 3349
imp 5560 89
imp 5562 3362
imp 5563 89
imp 5561 5564
imp 5565 89
imp 355 5566
imp 5264 5567
all 5568
all 5569
+ 4592 1
= 5571 5269
imp 5572 89
all 5573
imp 5574 89
+ 5274 1251
= 17 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5575 5581
imp 5582 89
imp 5583 89
imp 5570 5584
imp 5585 89
imp 5586 89
imp 3335 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
= 695 4594
imp 5596 89
all 5597
imp 5598 89
+ 4599 127
= 17 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5599 5605
imp 5606 89
imp 5607 89
imp 5012 5608
imp 5609 89
imp 5610 89
imp 1165 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
= 4891 5002
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5619 5626
imp 5595 5627
imp 5554 5628
imp 3204 788
imp 3241 5630
all 5631
= 184 2929
imp 5633 89
all 5634
imp 5635 89
imp 5636 4023
all 5637
all 5638
s 2839
* 5640 5
s 5641
= 592 5642
imp 5643 89
all 5644
imp 5645 89
* 1 5642
+ 5647 142
= 17 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5646 5653
imp 5654 89
imp 5655 89
imp 5639 5656
imp 5657 89
imp 5658 89
imp 3335 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 713 4175
all 5668
all 5669
imp 5670 3514
imp 5671 89
imp 5672 89
imp 1165 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
= 4940 5137
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5681 5688
imp 5667 5689
imp 5632 5690
all 5691
imp 4577 2081
all 5693
= 184 4010
imp 5695 89
all 5696
imp 5697 89
= 59 5315
imp 5699 89
all 5700
imp 5701 89
imp 5702 789
all 5703
imp 5704 3349
imp 5704 89
imp 5706 3362
imp 5707 89
imp 5705 5708
imp 5709 89
imp 355 5710
imp 5698 5711
all 5712
all 5713
s 2922
* 5715 5
s 5716
= 592 5717
imp 5718 89
all 5719
imp 5720 89
* 1 5717
+ 5722 142
= 17 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5721 5728
imp 5729 89
imp 5730 89
imp 5714 5731
imp 5732 89
imp 5733 89
imp 3335 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
= 5121 5253
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 3627 5749
imp 5742 5750
imp 5694 5751
all 5752
all 5753
spec 4267 720 4725
spec 5754 549 5755
spec 5692 542 5756
spec 5629 127 5757
mp 5551 5758 4725
mp 5548 5759 4725
mp 4991 5760 4725
mp 5000 5507 5761
mp 4991 5762 4725
mp 4964 5763 4725
spec 4950 1 5764
spec 4900 17 5765
imp 541 4856
all 5767
all 5768
* 313 5
s 5770
= 4027 5771
imp 5772 89
all 5773
imp 5774 89
* 1 5771
+ 5776 542
= 17 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 5775 5782
imp 5783 89
imp 5784 89
imp 5769 5785
imp 5786 89
imp 5787 89
imp 1165 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
* 1 542
+ 142 5797
= 542 1
+ 4456 394
= 5800 1
+ 5797 142
+ 394 3598
= 1 5803
+ 1 394
= 2133 5805
spec 15 142 4725
spec 5806 5797 5807
refl 5798
law 5809
subst 5804 5798 5802 5808 5810
= 5800 5805
* 1 549
= 1022 5813
spec 66 542 4725
spec 5814 1 5815
refl 4622
law 5817
subst 5812 863 5797 5816 5818
subst 5801 5802 5798 5811 5819
= 1 5800
= 142 394
imp 1010 5822
= 4055 549
imp 5824 89
all 5825
imp 5826 89
+ 1022 394
= 5828 542
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5827 5833
imp 5834 89
imp 1017 5835
imp 5836 89
imp 5823 5837
imp 5838 89
imp 898 990
* 720 17
+ 5841 1
= 5842 549
imp 5843 89
imp 3969 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 905 5849
imp 5850 89
imp 5840 5851
imp 5852 89
= 1 542
imp 898 5854
= 911 549
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 909 5860
imp 5861 89
imp 905 5862
imp 5863 89
imp 5855 5864
imp 5865 89
imp 5866 4741
imp 5853 5867
imp 3958 990
+ 3185 1
= 5870 720
imp 5871 89
imp 2730 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 3965 5877
imp 5878 89
imp 5869 5879
imp 5880 89
= 1 549
imp 3958 5882
= 3971 720
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 3969 5888
imp 5889 89
imp 3965 5890
imp 5891 89
imp 5883 5892
imp 5893 89
+ 3176 1
= 5895 549
imp 5894 5896
imp 5881 5897
all 5898
= 1629 753
imp 5900 89
imp 1628 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 523 5906
imp 5907 89
imp 1624 5908
imp 5909 89
= 1 720
imp 970 5911
= 973 753
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 453 5917
imp 5918 89
imp 523 5919
imp 5920 89
imp 5912 5921
imp 5922 89
= 956 720
imp 5923 5924
imp 5910 5925
all 5926
all 5927
spec 1694 394 4725
spec 5928 542 5929
spec 5899 1 5930
spec 5868 142 5931
mp 4751 5932 4725
mp 5839 5933 4725
subst 5821 4622 394 5934 5818
subst 5799 4622 5798 5820 5935
subst 5796 394 5798 5936 4725
mp 4834 5766 5937
mp 4779 4725 5938
intro 5939
gen 5940
mp 4753 4769 5941
intro 5942
dne 5943
intro 5944
intro 5945
intro 5946
intro 5947
intro 5948
intro 5949
gen 5950
gen 5951
gen 5952
gen 5953
gen 5954
gen 5955
gen 5956
gen 5957
mp 4715 4738 5958
intro 5959
* 1305 1251
+ 753 5961
= 184 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 4515
all 5967
all 5968
+ 549 2485
s 5970
* 5971 5
s 5972
= 695 5973
imp 5974 89
all 5975
imp 5976 89
* 1 5973
+ 5978 127
= 17 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5977 5984
imp 5985 89
imp 5986 89
imp 5969 5987
imp 5988 89
imp 5989 89
imp 1165 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 4558
all 5999
imp 4560 6000
all 6001
* 0 753
+ 720 6003
= 184 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 4369
all 6009
all 6010
* 0 549
+ 542 6012
s 6013
* 6014 5
s 6015
= 695 6016
imp 6017 89
all 6018
imp 6019 89
* 1 6016
+ 6021 127
= 17 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6020 6027
imp 6028 89
imp 6029 89
imp 6011 6030
imp 6031 89
imp 6032 89
imp 1165 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 4444
all 6042
ind 4560
refl 5
law 6045
imp 4387 4191
imp 6047 89
imp 6048 89
imp 1165 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 4666 4373
imp 6058 89
imp 6059 89
imp 1165 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
= 695 4029
imp 6069 89
all 6070
imp 6071 89
+ 4034 127
= 17 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6072 6078
imp 6079 89
imp 6080 89
imp 4666 6081
imp 6082 89
imp 6083 89
imp 1165 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 1671
imp 6068 6093
imp 3174 4801
all 6095
all 6096
= 592 4638
imp 6098 89
all 6099
imp 6100 89
+ 4643 142
= 17 6102
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
imp 6101 6107
imp 6108 89
imp 6109 89
imp 6097 6110
imp 6111 89
imp 6112 89
imp 1165 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6097 5053
imp 6122 89
imp 6123 89
imp 1165 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 119
imp 6121 6133
all 6134
imp 2602 4856
all 6136
all 6137
imp 6138 3461
imp 6139 89
imp 6140 89
imp 1165 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6138 3433
imp 6150 89
imp 6151 89
imp 1165 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 119
imp 6149 6161
all 6162
all 6163
spec 3808 394 4725
spec 6164 127 6165
spec 6135 5 6166
spec 6094 1 6167
mp 4398 6168 4725
imp 541 4515
all 6170
all 6171
= 592 5771
imp 6173 89
all 6174
imp 6175 89
+ 5776 142
= 17 6177
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 6176 6182
imp 6183 89
imp 6184 89
imp 6172 6185
imp 6186 89
imp 6187 89
imp 1165 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
* 0 142
+ 127 6197
* 0 394
+ 142 6199
= 6200 1
+ 127 0
add0 127
law 6203
= 6200 143
spec 49 142 4725
refl 6198
law 6207
subst 6205 6197 0 6206 6208
subst 6201 6202 127 6204 6209
subst 6196 6198 127 6210 4725
mp 6057 6169 6211
= 4550 4694
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
spec 3509 542 4725
spec 6219 5 6220
subst 4558 5 1 6212 6221
subst 4701 5 5 6046 6222
intro 6223
gen 6224
mp 6043 6044 6225
* 549 2003
+ 1251 6227
= 184 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 4801
all 6233
all 6234
* 394 753
+ 720 6236
s 6237
* 6238 5
s 6239
= 695 6240
imp 6241 89
all 6242
imp 6243 89
* 1 6240
+ 6245 127
= 17 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6244 6251
imp 6252 89
imp 6253 89
imp 6235 6254
imp 6255 89
imp 6256 89
imp 1165 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 713 4856
all 6268
all 6269
imp 6270 3514
imp 6271 89
imp 6272 89
imp 1165 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
+ 142 3566
spec 3664 542 4725
spec 6284 6285 6286
+ 127 4770
+ 394 3183
= 6288 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
+ 17 4770
= 6297 6289
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
+ 17 3183
= 6288 6305
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
+ 142 4890
+ 127 3224
= 6313 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
+ 127 4890
+ 17 3224
= 6322 6323
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
= 6313 6323
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6330 6337
imp 6321 6338
+ 394 4203
+ 127 4205
= 6340 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
+ 17 4205
= 4204 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
= 6340 6349
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6356 6363
imp 6348 6364
all 6365
+ 142 5120
+ 127 5122
= 6367 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
+ 17 5122
= 5252 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
= 6367 6376
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6383 6390
imp 6375 6391
all 6392
all 6393
spec 1589 720 4725
spec 6394 5 6395
spec 6366 1 6396
spec 6339 127 6397
+ 6228 2003
= 184 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 4801
all 6404
all 6405
+ 6237 753
s 6407
* 6408 5
s 6409
= 592 6410
imp 6411 89
all 6412
imp 6413 89
* 1 6410
+ 6415 142
= 17 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
imp 6414 6421
imp 6422 89
imp 6423 89
imp 6406 6424
imp 6425 89
imp 6426 89
imp 1165 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
= 5013 2713
imp 6436 89
all 6437
imp 6438 89
+ 2718 549
= 17 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6439 6445
imp 6446 89
imp 6447 89
imp 4967 6448
imp 6449 89
imp 6450 89
imp 1165 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
+ 542 4770
= 6460 4993
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
+ 549 4890
= 6468 5002
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 5012 4608
imp 6476 89
imp 6477 89
imp 1165 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
* 720 2800
+ 2003 6487
= 184 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 4856
all 6493
all 6494
s 4495
* 6496 5
s 6497
= 592 6498
imp 6499 89
all 6500
imp 6501 89
* 1 6498
+ 6503 142
= 17 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6502 6509
imp 6510 89
imp 6511 89
imp 6495 6512
imp 6513 89
imp 6514 89
imp 1165 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
+ 6488 2800
= 184 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 4856
all 6529
all 6530
+ 4495 1251
s 6532
* 6533 5
s 6534
= 695 6535
imp 6536 89
all 6537
imp 6538 89
* 1 6535
+ 6540 127
= 17 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6539 6546
imp 6547 89
imp 6548 89
imp 6531 6549
imp 6550 89
imp 6551 89
imp 1165 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
= 4891 6314
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6560 6567
imp 6523 6568
imp 6486 6569
imp 6475 6570
+ 720 4203
= 6572 5137
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 5151 5537
imp 6580 89
imp 6581 89
imp 1165 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
* 753 2839
+ 2800 6591
= 184 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 4175
all 6597
all 6598
s 6228
* 6600 5
s 6601
= 592 6602
imp 6603 89
all 6604
imp 6605 89
* 1 6602
+ 6607 142
= 17 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6606 6613
imp 6614 89
imp 6615 89
imp 6599 6616
imp 6617 89
imp 6618 89
imp 1165 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
+ 6592 2839
= 184 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 4175
all 6633
all 6634
s 6399
* 6636 5
s 6637
= 695 6638
imp 6639 89
all 6640
imp 6641 89
* 1 6638
+ 6643 127
= 17 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6642 6649
imp 6650 89
imp 6651 89
imp 6635 6652
imp 6653 89
imp 6654 89
imp 1165 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
= 4940 6341
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6663 6670
imp 6627 6671
imp 6590 6672
imp 6579 6673
all 6674
= 6367 5253
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
= 4055 5269
imp 6683 89
all 6684
imp 6685 89
+ 5274 394
= 17 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6686 6692
imp 6693 89
imp 6694 89
imp 5267 6695
imp 6696 89
imp 6697 89
imp 1165 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
* 1251 2922
+ 2839 6707
= 184 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 5086
all 6713
all 6714
s 6488
* 6716 5
s 6717
= 592 6718
imp 6719 89
all 6720
imp 6721 89
* 1 6718
+ 6723 142
= 17 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6722 6729
imp 6730 89
imp 6731 89
imp 6715 6732
imp 6733 89
imp 6734 89
imp 1165 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
+ 6708 2922
= 184 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 5086
all 6749
all 6750
s 6524
* 6752 5
s 6753
= 695 6754
imp 6755 89
all 6756
imp 6757 89
* 1 6754
+ 6759 127
= 17 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6758 6765
imp 6766 89
imp 6767 89
imp 6751 6768
imp 6769 89
imp 6770 89
imp 1165 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
= 5121 6368
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6779 6786
imp 6743 6787
imp 6706 6788
imp 6682 6789
all 6790
all 6791
+ 142 5234
= 6793 5385
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 5636 5200
all 6801
all 6802
= 4055 5642
imp 6804 89
all 6805
imp 6806 89
+ 5647 394
= 17 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6807 6813
imp 6814 89
imp 6815 89
imp 6803 6816
imp 6817 89
imp 6818 89
imp 1165 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
+ 720 2929
= 184 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 5200
all 6833
all 6834
+ 542 2839
s 6836
* 6837 5
s 6838
= 695 6839
imp 6840 89
all 6841
imp 6842 89
* 1 6839
+ 6844 127
= 17 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6843 6850
imp 6851 89
imp 6852 89
imp 6835 6853
imp 6854 89
imp 6855 89
imp 1165 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
+ 127 5236
= 5235 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6864 6872
imp 5406 6873
imp 6827 6874
imp 6800 6875
all 6876
all 6877
all 6878
* 17 542
+ 394 6880
+ 142 5365
= 6882 5473
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 2693 5331
all 6890
all 6891
imp 6892 4373
imp 6893 89
imp 6894 89
imp 1165 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 2610 5331
all 6904
all 6905
imp 6906 4236
imp 6907 89
imp 6908 89
imp 1165 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 4403 5331
all 6918
all 6919
imp 6920 4424
imp 6921 89
imp 6922 89
imp 1165 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
+ 127 5367
= 5366 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6931 6939
imp 6917 6940
imp 6903 6941
imp 6889 6942
all 6943
all 6944
all 6945
all 6946
+ 142 5452
+ 51 5454
= 6948 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
+ 127 5454
= 5453 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 4435 6964
imp 4398 6965
imp 4384 6966
imp 6956 6967
all 6968
all 6969
all 6970
all 6971
all 6972
spec 4454 720 4725
spec 6973 549 6974
spec 6947 542 6975
spec 6879 6881 6976
spec 6792 142 6977
spec 6675 1 6978
spec 6571 5 6979
mp 6467 6980 4725
mp 6459 6981 4725
mp 6265 6982 4725
= 4055 5771
imp 6984 89
all 6985
imp 6986 89
+ 5776 394
= 17 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6987 6993
imp 6994 89
imp 6995 89
imp 5769 6996
imp 6997 89
imp 6998 89
imp 1165 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
+ 394 543
+ 6881 542
+ 542 1879
= 7010 1
+ 394 542
+ 6880 7012
* 127 549
+ 542 7014
+ 7015 549
= 1 7016
= 7016 1
+ 6880 394
+ 7019 542
+ 7014 542
+ 7021 1
+ 7014 2296
= 7022 7023
+ 4519 5
+ 7025 1
+ 4519 8
= 7026 7027
all 7028
spec 23 6880 4725
spec 7029 394 7030
spec 7024 542 7031
+ 1 549
= 7016 7033
+ 1 542
= 2296 7035
spec 15 394 4725
spec 7036 6880 7037
refl 7009
law 7039
subst 7034 6881 7019 7038 7040
subst 7018 7020 7013 7032 7041
subst 7017 7009 7013 7042 7040
+ 6880 542
+ 394 7044
+ 7014 1
+ 542 7046
= 7047 7023
+ 549 8
+ 5 2174
= 7049 7050
all 7051
spec 34 394 4725
spec 7052 6880 7053
spec 7048 542 7054
= 7010 2296
= 1879 1
+ 51 17
* 7058 542
+ 51 127
* 7060 549
= 7061 1
+ 542 6880
= 2174 7033
spec 15 542 4725
spec 7064 6880 7065
* 51 542
+ 7067 6880
* 51 549
+ 7069 7014
+ 1 7014
= 7070 7071
spec 56 542 4725
refl 7068
law 7074
subst 7072 7067 542 7073 7075
* 7060 1
+ 55 268
= 7077 7078
+ 51 5
* 7080 1
+ 55 59
= 7081 7082
all 7083
spec 80 51 4725
spec 7084 17 7085
spec 7079 542 7086
subst 7062 7068 7063 7076 7087
subst 7062 7063 7044 7066 7088
= 1879 5813
= 313 1
+ 17 51
+ 1 127
= 128 7093
spec 15 17 4725
spec 7094 51 7095
+ 127 51
= 1 7097
= 7097 1
+ 17 0
s 7100
s 6202
= 7102 208
add0 17
law 7104
refl 7101
law 7106
subst 7103 7100 17 7105 7107
addS 17 0
law 7109
subst 7099 7101 183 7108 7110
refl 7092
law 7112
subst 7098 7092 183 7111 7113
subst 7091 7092 7058 7096 7114
refl 543
law 7116
subst 7090 183 7058 7115 7117
subst 7057 7059 7044 7089 7118
refl 7008
law 7120
subst 7056 543 7044 7119 7121
subst 7011 7045 7013 7055 7122
subst 7011 7013 7009 7043 7123
subst 7007 7008 7009 7124 4725
mp 6435 6983 7125
mp 6312 6398 7126
= 695 6498
imp 7128 89
all 7129
imp 7130 89
+ 6503 127
= 17 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7131 7137
imp 7138 89
imp 7139 89
imp 6495 7140
imp 7141 89
imp 7142 89
imp 1165 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
+ 542 3224
= 4891 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7151 7159
spec 7160 1 4725
mp 6265 7161 4725
mp 6304 7127 7162
mp 6296 4725 7163
intro 7164
gen 7165
mp 6267 6287 7166
intro 7167
dne 7168
intro 7169
gen 7170
intro 7171
gen 7172
mp 6002 6226 7173
intro 7174
intro 7175
intro 7176
gen 7177
gen 7178
gen 7179
gen 7180
gen 7181
gen 7182
mp 4570 5960 7183
intro 7184
* 5 51
spec 53 5 4725
* 142 51
+ 7188 3970
= 4550 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
* 5 17
* 142 394
s 7198
+ 7199 1
= 7200 4410
imp 7201 89
all 7202
imp 7203 89
+ 4415 7198
= 17 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7204 7210
imp 7211 89
imp 7212 89
imp 4406 7213
imp 7214 89
imp 7215 89
imp 1165 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
+ 753 1251
= 184 7225
imp 7226 89
all 7227
imp 7228 89
imp 7229 4515
all 7230
all 7231
+ 549 720
s 7233
* 7234 5
s 7235
= 592 7236
imp 7237 89
all 7238
imp 7239 89
* 1 7236
+ 7241 142
= 17 7242
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 7240 7247
imp 7248 89
imp 7249 89
imp 7232 7250
imp 7251 89
imp 7252 89
imp 1165 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
= 695 7236
imp 7262 89
all 7263
imp 7264 89
+ 7241 127
= 17 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7265 7271
imp 7272 89
imp 7273 89
imp 7232 7274
imp 7275 89
imp 7276 89
imp 1165 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 119
imp 7261 7286
+ 1251 2003
= 184 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 4801
all 7293
all 7294
s 4399
* 7296 5
s 7297
= 592 7298
imp 7299 89
all 7300
imp 7301 89
* 1 7298
+ 7303 142
= 17 7304
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 7302 7309
imp 7310 89
imp 7311 89
imp 7295 7312
imp 7313 89
imp 7314 89
imp 1165 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
= 695 7298
imp 7324 89
all 7325
imp 7326 89
+ 7303 127
= 17 7328
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 7327 7333
imp 7334 89
imp 7335 89
imp 7295 7336
imp 7337 89
imp 7338 89
imp 1165 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 119
imp 7323 7348
all 7349
+ 127 142
spec 6164 7351 6165
spec 7350 1 7352
spec 7287 7197 7353
mp 4435 7354 4725
imp 4636 5053
imp 7356 89
imp 7357 89
imp 1165 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
= 4308 7236
imp 7367 89
all 7368
imp 7369 89
+ 7241 865
= 17 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7370 7376
imp 7377 89
imp 7378 89
imp 7232 7379
imp 7380 89
imp 7381 89
imp 1165 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7366 7390
imp 713 4801
all 7392
all 7393
imp 7394 3514
imp 7395 89
imp 7396 89
imp 1165 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
+ 1251 542
= 184 7406
imp 7407 89
all 7408
imp 7409 89
imp 7410 4801
all 7411
all 7412
s 1024
+ 7414 1
+ 720 142
s 7416
* 7417 5
s 7418
= 7415 7419
imp 7420 89
all 7421
imp 7422 89
* 1 7419
+ 7424 1024
= 17 7425
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
imp 7423 7430
imp 7431 89
imp 7432 89
imp 7413 7433
imp 7434 89
imp 7435 89
imp 1165 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
imp 7405 7444
all 7445
+ 2003 542
= 184 7447
imp 7448 89
all 7449
imp 7450 89
imp 7451 4856
all 7452
all 7453
+ 753 142
s 7455
* 7456 5
s 7457
= 4308 7458
imp 7459 89
all 7460
imp 7461 89
* 1 7458
+ 7463 865
= 17 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7462 7469
imp 7470 89
imp 7471 89
imp 7454 7472
imp 7473 89
imp 7474 89
imp 1165 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 6281 7483
all 7484
all 7485
imp 6092 7486
imp 4303 4175
all 7488
all 7489
imp 7490 4326
imp 7491 89
imp 7492 89
imp 1165 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 5681 7501
all 7502
all 7503
imp 7405 7504
all 7505
spec 4343 394 4725
spec 7506 127 7507
spec 7487 5 7508
mp 4398 7509 4725
spec 7446 142 7510
spec 7391 17 7511
mp 4384 7512 4725
mp 7224 7355 7513
refl 1
law 7515
subst 792 1 7197 7514 7516
+ 394 4549
+ 51 3970
= 7518 7519
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
+ 1787 4549
* 17 51
+ 7528 3970
= 7527 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7526 7536
= 6460 4772
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
+ 6880 4770
+ 1797 3183
= 7545 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7544 7553
all 7554
+ 1792 4890
+ 1797 3224
= 7556 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 6321 7564
all 7565
all 7566
spec 3892 542 4725
spec 7567 17 7568
spec 7555 51 7569
spec 7537 5 7570
mp 4353 7571 4725
subst 7196 7197 1 7517 7572
subst 4701 7186 5 7187 7573
intro 7574
intro 7575
intro 7576
intro 7577
gen 7578
gen 7579
gen 7580
gen 7581
gen 7582
gen 7583
gen 7584
mp 4455 7185 7585
intro 7586
imp 2536 4284
all 7588
all 7589
imp 7590 3397
imp 7591 89
imp 7592 89
imp 1165 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
+ 720 1305
= 184 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 4284
all 7607
all 7608
+ 542 591
s 7610
* 7611 5
s 7612
= 4308 7613
imp 7614 89
all 7615
imp 7616 89
* 1 7613
+ 7618 865
= 17 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7617 7624
imp 7625 89
imp 7626 89
imp 7609 7627
imp 7628 89
imp 7629 89
imp 1165 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7601 7638
all 7639
imp 4339 7640
all 7641
imp 3285 3766
all 7643
all 7644
imp 7645 3309
imp 7646 89
imp 7647 89
imp 1165 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
+ 549 0
= 184 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 3766
all 7662
all 7663
+ 394 0
s 7665
* 7666 5
s 7667
= 1288 7668
imp 7669 89
all 7670
imp 7671 89
* 1 7668
+ 7673 1286
= 17 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7672 7679
imp 7680 89
imp 7681 89
imp 7664 7682
imp 7683 89
imp 7684 89
imp 1165 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7656 7693
all 7694
ind 4339
+ 720 0
= 184 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 4284
all 7702
all 7703
+ 542 0
s 7705
* 7706 5
s 7707
= 695 7708
imp 7709 89
all 7710
imp 7711 89
* 1 7708
+ 7713 127
= 17 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7712 7719
imp 7720 89
imp 7721 89
imp 7704 7722
imp 7723 89
imp 7724 89
imp 1165 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
= 70 17
imp 3285 4284
all 7735
all 7736
imp 7737 3309
imp 7738 89
imp 7739 89
imp 1165 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 788
spec 3322 127 4725
spec 7749 1 7750
mp 7656 7751 4725
subst 792 1 51 7752 7516
subst 7734 51 1 7753 7187
refl 59
law 7755
subst 3673 59 5 7754 7756
imp 541 4284
all 7758
all 7759
imp 7760 6996
imp 7761 89
imp 7762 89
imp 1165 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
= 1 6202
refl 7100
law 7773
subst 7772 7100 17 7105 7774
subst 7771 17 7100 7775 4725
subst 7733 5 59 7757 7776
intro 7777
gen 7778
mp 7695 7696 7779
imp 2602 4369
all 7781
all 7782
imp 7783 3433
imp 7784 89
imp 7785 89
imp 1165 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
* 1 394
= 5 7795
imp 7796 89
imp 7794 7797
imp 7798 89
imp 7799 89
all 7800
imp 3814 4369
all 7802
all 7803
imp 7804 3830
imp 7805 89
imp 7806 89
imp 1165 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
= 5 5797
imp 7816 89
imp 4692 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7815 7822
imp 2536 4515
all 7824
all 7825
imp 7826 3397
imp 7827 89
imp 7828 89
imp 1165 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 2602 4801
all 7838
all 7839
imp 7840 3433
imp 7841 89
imp 7842 89
imp 1165 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
= 5 5813
imp 7852 89
imp 7851 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7837 7858
all 7859
spec 3791 142 4725
spec 7860 5 7861
spec 7823 1 7862
mp 7601 7863 4725
+ 753 3810
= 184 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 4369
all 7870
all 7871
* 542 142
s 7873
+ 7874 1
+ 549 593
s 7876
* 7877 5
s 7878
= 7875 7879
imp 7880 89
all 7881
imp 7882 89
* 1 7879
+ 7884 7873
= 17 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7883 7890
imp 7891 89
imp 7892 89
imp 7872 7893
imp 7894 89
imp 7895 89
imp 1165 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
+ 1251 4590
= 184 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 4515
all 7910
all 7911
s 7602
* 7913 5
s 7914
= 695 7915
imp 7916 89
all 7917
imp 7918 89
* 1 7915
+ 7920 127
= 17 7921
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 7919 7926
imp 7927 89
imp 7928 89
imp 7912 7929
imp 7930 89
imp 7931 89
imp 1165 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
* 268 394
* 1123 542
= 7942 1
* 127 7795
* 142 3286
= 7945 1378
subst 991 5 7795 4725 6046
refl 7944
law 7948
subst 7946 7795 5 7947 7949
* 1 1503
= 1 7945
= 7945 1
* 3781 394
* 5 142
* 7955 1
* 5 1378
= 7956 7957
spec 86 1 4725
spec 85 127 7959
spec 7958 394 7960
= 7942 5797
* 1 142
= 1378 7963
spec 66 127 4725
spec 7964 1 7965
refl 7941
law 7967
subst 7962 268 3781 7966 7968
= 1 7942
* 1123 1
* 142 59
= 7971 7972
* 1095 1
* 394 59
= 7974 7975
all 7976
spec 86 127 4725
spec 7977 1 7978
spec 7973 394 7979
subst 7970 7941 7944 7980 7968
subst 7953 7941 7954 7969 7981
subst 7953 7954 7951 7961 7982
subst 7952 7944 7951 7983 7949
subst 7943 7954 7951 7961 7969
subst 7943 7951 7944 7984 7985
subst 7943 7944 163 7950 7986
* 549 142
* 7988 753
s 7989
+ 7990 1
= 7991 5771
imp 7992 89
all 7993
imp 7994 89
+ 5776 7989
= 17 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 7995 8001
imp 8002 89
imp 8003 89
imp 6172 8004
imp 8005 89
imp 8006 89
imp 1165 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
s 148
+ 142 183
+ 394 127
s 8018
= 8019 1
+ 51 1439
+ 394 313
= 1 8022
= 8022 1
+ 142 7058
+ 394 7060
= 8026 1
+ 51 148
+ 51 8018
= 8029 246
spec 5806 17 5807
refl 8028
law 8032
subst 8030 148 1439 8031 8033
+ 394 246
+ 51 2133
= 8035 8036
+ 542 8
+ 5 2296
= 8038 8039
all 8040
spec 34 142 4725
spec 8041 51 8042
spec 8037 17 8043
subst 8027 8028 8021 8034 8044
= 8022 2133
refl 8017
law 8047
subst 8046 183 7058 7115 8048
subst 8024 8025 8021 8045 8049
subst 8023 8017 8021 8050 8048
+ 1439 51
+ 127 394
+ 8053 51
= 8054 1
+ 51 142
+ 17 8056
+ 127 246
+ 51 128
= 8058 8059
+ 142 8
+ 5 143
= 8061 8062
all 8063
spec 34 17 4725
spec 8064 51 8065
spec 8060 142 8066
+ 142 51
+ 17 8068
+ 394 51
+ 127 8070
= 8071 128
spec 5806 51 5807
refl 8069
law 8074
subst 8072 8068 8056 8073 8075
+ 8053 1
+ 127 2133
= 8077 8078
+ 142 5
+ 8080 1
= 8081 8061
all 8082
spec 23 17 4725
spec 8083 142 8084
spec 8079 51 8085
subst 8055 8069 8057 8076 8086
subst 8055 8057 8021 8067 8087
s 1439
= 1 8054
+ 1439 0
s 8091
+ 8053 0
s 8093
= 8094 208
add0 1439
law 8096
refl 8092
law 8098
subst 8095 8091 1439 8097 8099
addS 1439 0
law 8101
subst 8055 8092 8089 8100 8102
refl 8052
law 8104
subst 8090 8052 8089 8103 8105
= 8019 208
refl 8016
law 8108
subst 8107 148 1439 8031 8109
subst 8020 8089 8052 8106 8110
subst 8020 8052 8021 8088 8111
subst 8020 8021 8017 8051 8112
+ 753 549
= 184 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 4369
all 8119
all 8120
+ 549 394
s 8122
* 8123 5
s 8124
= 7415 8125
imp 8126 89
all 8127
imp 8128 89
* 1 8125
+ 8130 1024
= 17 8131
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
imp 8129 8136
imp 8137 89
imp 8138 89
imp 8121 8139
imp 8140 89
imp 8141 89
imp 1165 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
+ 1251 720
= 184 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 4515
all 8156
all 8157
s 4299
* 8159 5
s 8160
= 695 8161
imp 8162 89
all 8163
imp 8164 89
* 1 8161
+ 8166 127
= 17 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8165 8172
imp 8173 89
imp 8174 89
imp 8158 8175
imp 8176 89
imp 8177 89
imp 1165 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
s 8151
= 184 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 4515
all 8192
all 8193
s 4805
+ 8195 1
s 8159
* 8197 5
s 8198
= 8196 8199
imp 8200 89
all 8201
imp 8202 89
* 1 8199
+ 8204 4805
= 17 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8203 8210
imp 8211 89
imp 8212 89
imp 8194 8213
imp 8214 89
imp 8215 89
imp 1165 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8186 8224
imp 2536 4801
all 8226
all 8227
* 127 1251
s 8229
+ 8230 1
= 8231 1950
imp 8232 89
all 8233
imp 8234 89
+ 1955 8229
= 17 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 8235 8241
imp 8242 89
imp 8243 89
imp 8228 8244
imp 8245 89
imp 8246 89
imp 1165 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 7405 8255
all 8256
spec 3659 394 4725
spec 8257 148 8258
spec 8225 268 8259
s 912
+ 8261 1
= 8262 8161
imp 8263 89
all 8264
imp 8265 89
+ 8166 912
= 17 8267
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 8266 8272
imp 8273 89
imp 8274 89
imp 8158 8275
imp 8276 89
imp 8277 89
imp 1165 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
imp 4692 8286
spec 8287 1 4725
mp 7794 8288 4725
mp 8150 8260 8289
subst 8015 8016 8017 8113 8290
subst 7940 7941 163 7987 8291
intro 8292
mp 7796 4725 4725
intro 8294
intro 8295
mp 7798 4725 8296
intro 8297
dne 8298
mp 7796 8293 8299
intro 8300
mp 7794 4725 4725
intro 8302
intro 8303
mp 7798 4725 8304
intro 8305
dne 8306
mp 7794 8301 8307
intro 8308
mp 7799 8309 4725
mp 7904 4725 8310
intro 8311
gen 8312
mp 7801 7864 8313
intro 8314
dne 8315
intro 8316
gen 8317
intro 8318
gen 8319
mp 7642 7780 8320
intro 8321
gen 8322
gen 8323
gen 8324
mp 4344 7587 8325
intro 8326
imp 1708 89
imp 3987 789
all 8329
imp 8330 3349
imp 8330 89
imp 8332 3362
imp 8333 89
imp 8331 8334
imp 8335 89
imp 355 8336
imp 2693 8337
all 8338
all 8339
imp 8340 4373
imp 8341 89
imp 8342 89
imp 3335 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
+ 51 863
= 3928 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 3780 8359
imp 8351 8360
imp 3700 8361
imp 1072 8362
imp 3206 3349
imp 3208 3362
imp 8365 89
imp 8364 8366
imp 8367 89
imp 355 8368
imp 3174 8369
all 8370
all 8371
imp 8372 6110
imp 8373 89
imp 8374 89
imp 3335 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
+ 17 4456
= 8384 4458
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 4298 8391
imp 8383 8392
imp 3948 8393
imp 858 8394
all 8395
imp 1039 2081
all 8397
imp 3241 789
all 8399
imp 8400 3349
imp 8400 89
imp 8402 3362
imp 8403 89
imp 8401 8404
imp 8405 89
imp 355 8406
imp 3041 8407
all 8408
all 8409
imp 2726 89
imp 8410 8411
imp 8412 89
imp 8413 89
imp 3335 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
= 4436 4346
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 3627 8429
imp 8422 8430
imp 8398 8431
imp 1017 8432
all 8433
all 8434
spec 4263 127 4725
spec 8435 17 8436
spec 8396 5 8437
spec 8363 1 8438
= 0 127
imp 8440 89
= 2 142
imp 8442 89
all 8443
imp 8444 89
= 0 1
imp 8446 89
imp 8447 259
imp 112 8448
spec 225 0 4725
spec 8449 127 8450
spec 112 127 4725
mp 8445 8451 8452
refl 0
law 8454
subst 206 0 127 4725 8455
mp 1708 4725 8456
intro 8457
mp 8441 8453 8458
mp 389 8439 8459
mp 3132 8460 4725
mp 4247 8461 4725
mp 3627 8462 4725
mp 4256 4725 8463
intro 8464
refl 51
law 8466
imp 3285 3613
all 8468
all 8469
imp 8470 3309
imp 8471 89
imp 8472 89
imp 1165 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 7656 788
spec 3322 17 4725
spec 8482 1 8483
imp 541 3766
all 8485
all 8486
imp 8487 6185
imp 8488 89
imp 8489 89
imp 1165 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 102 789
all 8499
imp 8500 3349
imp 8500 89
imp 8502 3362
imp 8503 89
imp 8501 8504
imp 8505 89
imp 355 8506
imp 3285 8507
all 8508
all 8509
imp 8510 3488
imp 8511 89
imp 8512 89
imp 3335 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
= 592 1152
imp 8522 89
all 8523
imp 8524 89
+ 1157 142
= 17 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8525 8531
imp 8532 89
imp 8533 89
imp 8510 8534
imp 8535 89
imp 8536 89
imp 3335 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
= 4055 1152
imp 8546 89
all 8547
imp 8548 89
+ 1157 394
= 17 8550
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 8549 8555
imp 8556 89
imp 8557 89
imp 8510 8558
imp 8559 89
imp 8560 89
imp 3335 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8510 3309
imp 8570 89
imp 8571 89
imp 3335 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 1671
imp 8569 8581
imp 8580 119
imp 8545 8583
all 8584
imp 2602 8507
all 8586
all 8587
imp 8588 3461
imp 8589 89
imp 8590 89
imp 3335 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8588 3433
imp 8600 89
imp 8601 89
imp 3335 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 119
imp 8599 8611
all 8612
all 8613
spec 3477 0 4725
spec 8614 0 8615
spec 8585 5 8616
spec 8582 0 8617
imp 541 3484
all 8619
all 8620
imp 8621 6996
imp 8622 89
imp 8623 89
imp 3335 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
subst 8632 127 0 4725 4725
mp 8545 8618 8633
spec 3499 0 4725
mp 8521 8634 8635
subst 8498 5 0 8636 4725
mp 8481 8484 8637
subst 792 1 51 8638 7516
= 3928 3904
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
spec 3509 127 4725
spec 8646 51 8647
subst 8359 51 1 8639 8648
subst 3911 51 51 8467 8649
mp 4256 4725 8650
intro 8651
mp 8328 8465 8652
intro 8653
dne 8654
intro 8655
intro 8656
intro 8657
gen 8658
gen 8659
gen 8660
gen 8661
mp 4268 8327 8662
intro 8663
imp 355 3953
imp 2610 8665
all 8666
all 8667
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
spec 850 127 4725
= 3903 8352
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
+ 142 4456
= 8682 4458
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 355 3255
imp 3174 8690
all 8691
all 8692
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
all 8697
= 2003 0
imp 8699 1012
= 246 2800
imp 8701 89
all 8702
imp 8703 89
+ 4205 5
= 8705 1024
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 2892 8710
imp 8711 89
imp 8704 8712
imp 8713 89
imp 8700 8714
imp 8715 89
imp 4577 877
all 8717
imp 8718 119
imp 8718 89
imp 8720 882
imp 8721 89
imp 8719 8722
imp 8723 89
imp 8724 89
imp 8716 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 355 8730
imp 3041 8731
all 8732
all 8733
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
spec 1064 394 4725
spec 8740 142 8741
+ 394 3176
= 8743 4346
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
+ 542 4549
= 8751 7519
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
= 1 4770
imp 8699 8759
* 2003 17
= 8705 8761
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 2892 8766
imp 8767 89
imp 8704 8768
imp 8769 89
imp 8760 8770
imp 8771 89
imp 355 8772
imp 3053 8773
all 8774
all 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
= 2800 0
imp 8782 1124
= 246 2839
imp 8784 89
all 8785
imp 8786 89
= 7 2839
imp 8788 89
all 8789
imp 8790 89
+ 5122 5
= 8792 1011
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 8791 8797
imp 8798 89
imp 8787 8799
imp 8800 89
imp 8783 8801
imp 8802 89
imp 355 8803
imp 5148 8804
all 8805
all 8806
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
spec 1147 549 4725
spec 8813 542 8814
+ 549 4770
= 8816 4993
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
+ 720 4890
= 8824 5002
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
= 695 5642
imp 8832 89
all 8833
imp 8834 89
+ 5647 127
= 17 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8835 8841
imp 8842 89
= 7 2922
imp 8844 89
all 8845
imp 8846 89
imp 8847 4145
all 8848
imp 8849 89
imp 8843 8850
imp 8851 89
imp 8852 89
imp 1165 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
all 8862
imp 1076 2859
all 8864
imp 8865 89
imp 709 8866
imp 8867 89
imp 8868 89
imp 1165 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
= 2922 1338
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
imp 1336 8885
imp 8886 89
imp 8887 1202
imp 8888 89
imp 8889 89
imp 499 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 1076 8898
all 8899
imp 8900 89
imp 709 8901
imp 8902 89
imp 8903 89
imp 1165 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
all 8915
spec 1375 394 4725
spec 8916 142 8917
spec 8880 753 8918
+ 753 4203
= 8920 5137
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
= 695 5717
imp 8928 89
all 8929
imp 8930 89
+ 5722 127
= 17 8932
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
imp 8931 8937
imp 8938 89
= 7 2929
imp 8940 89
all 8941
imp 8942 89
imp 8943 2023
all 8944
imp 8945 89
imp 8939 8946
imp 8947 89
imp 8948 89
imp 1165 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
all 8958
imp 1076 4145
all 8960
imp 8961 89
imp 709 8962
imp 8963 89
imp 8964 89
imp 1165 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
= 2839 1338
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
imp 1336 8981
imp 8982 89
imp 8983 1202
imp 8984 89
imp 8985 89
imp 499 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 1076 8994
all 8995
imp 8996 89
imp 709 8997
imp 8998 89
imp 8999 89
imp 1165 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
all 9011
spec 1375 142 4725
spec 9012 127 9013
spec 8976 1251 9014
+ 1251 5120
= 9016 5253
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
+ 51 5120
+ 1251 5122
= 9024 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
+ 51 5234
+ 17 5236
= 9033 9034
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
= 5235 5385
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9041 9048
+ 17 5367
= 5472 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 9057 6939
all 9058
spec 1398 2003 4725
spec 9059 51 9060
spec 9049 720 9061
* 127 51
+ 9063 5120
+ 8229 5122
= 9064 9065
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 5511 877
all 9073
+ 7528 5234
* 17 2003
+ 9076 5236
= 9075 9077
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
+ 2003 5236
= 9033 9085
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 9084 9092
imp 9074 9093
imp 5558 877
all 9095
+ 7528 5365
+ 1797 5367
= 9097 9098
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
+ 51 5365
= 9106 6932
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 9105 9113
imp 9096 9114
all 9115
imp 4014 877
all 9117
+ 1792 5452
+ 1797 5454
= 9119 9120
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
= 6948 6957
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 9127 9134
imp 9118 9135
all 9136
all 9137
spec 1865 2003 4725
spec 9138 51 9139
spec 9116 720 9140
spec 9094 5 9141
imp 8943 2859
all 9143
imp 9144 89
imp 5730 9145
imp 9146 89
imp 9147 89
imp 1165 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
s 2929
* 9157 5
s 9158
= 695 9159
imp 9160 89
all 9161
imp 9162 89
* 1 9159
+ 9164 127
= 17 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9163 9170
imp 9171 89
= 7 4010
imp 9173 89
all 9174
imp 9175 89
imp 9176 4093
all 9177
imp 9178 89
imp 9172 9179
imp 9180 89
imp 9181 89
imp 1165 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 9190 9074
+ 2800 1
= 9192 2800
imp 9193 89
all 9194
imp 9195 89
= 8 2839
imp 9197 89
all 9198
imp 9199 89
* 313 2922
s 9201
= 7 9202
imp 9203 89
all 9204
imp 9205 89
* 1 9202
+ 9207 5
= 2929 9208
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 9206 9213
imp 9214 89
imp 9215 1202
imp 9216 89
imp 9217 89
imp 499 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 1076 9226
all 9227
imp 9228 89
imp 709 9229
imp 9230 89
imp 9231 89
imp 1165 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 9096
all 9241
imp 9200 9242
imp 5560 792
imp 5562 788
imp 9245 89
imp 9244 9246
imp 9247 89
imp 2551 9248
imp 5264 9249
all 9250
all 9251
= 2003 348
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 337 9257
imp 9258 89
imp 4016 792
imp 4018 788
imp 9261 89
imp 9260 9262
imp 9263 89
imp 9259 9264
imp 5636 9265
all 9266
all 9267
= 8 2922
imp 9269 89
all 9270
imp 9271 89
= 4010 1338
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 1336 9277
imp 9278 89
imp 9279 1202
imp 9280 89
imp 9281 89
imp 499 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 1076 9290
all 9291
imp 9292 89
imp 709 9293
imp 9294 89
imp 9295 89
imp 1165 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 9118
all 9305
imp 9272 9306
all 9307
imp 9268 9308
imp 5704 792
imp 5706 788
imp 9311 89
imp 9310 9312
imp 9313 89
imp 355 9314
imp 5698 9315
all 9316
all 9317
= 8 2929
imp 9319 89
all 9320
imp 9321 89
imp 5702 877
all 9323
imp 1370 9324
all 9325
imp 9322 9326
all 9327
imp 9318 9328
all 9329
spec 2130 2003 4725
spec 9330 549 9331
spec 9309 542 9332
mp 9252 9333 4725
spec 9243 2003 9334
spec 107 2003 4725
mp 9196 9335 9336
spec 9191 5 9337
mp 9156 9338 4725
mp 4579 9142 9339
+ 7188 5234
= 9341 9034
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
* 1 753
= 3970 9349
spec 66 720 4725
spec 9350 5 9351
* 2003 142
+ 9353 5236
= 5235 9354
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
= 1 7528
refl 7186
law 9363
subst 9362 7186 5 7187 9364
= 695 2929
imp 9366 89
all 9367
imp 9368 89
imp 9369 3062
all 9370
all 9371
all 9372
imp 2706 8847
imp 5264 9374
all 9375
all 9376
imp 5636 2973
imp 9369 9378
all 9379
all 9380
all 9381
imp 9382 89
imp 9377 9383
imp 9384 89
imp 558 8943
imp 5636 9386
all 9387
all 9388
= 695 4010
imp 9390 89
all 9391
imp 9392 89
imp 5698 2567
imp 9393 9394
all 9395
all 9396
all 9397
imp 9398 89
imp 9389 9399
imp 9400 89
= 184 1880
imp 9402 89
all 9403
imp 9404 89
+ 1885 17
= 720 9406
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
imp 9405 9411
imp 9412 89
imp 1260 2959
imp 9413 9414
imp 9393 9415
all 9416
all 9417
all 9418
= 4055 9159
imp 9420 89
all 9421
imp 9422 89
+ 9164 394
= 17 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 9423 9429
imp 9430 89
imp 9431 9179
imp 9432 89
imp 9433 89
imp 1165 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9176 4145
all 9443
imp 9444 89
imp 9172 9445
imp 9446 89
imp 9447 89
imp 1165 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 9456 1671
imp 9442 9457
imp 9419 9458
imp 9401 9459
imp 729 9176
imp 5698 9461
all 9462
all 9463
= 695 5315
imp 9465 89
all 9466
imp 9467 89
= 184 5315
imp 9469 89
all 9470
imp 9471 89
imp 762 37
imp 1345 9473
imp 9472 9474
imp 9468 9475
all 9476
all 9477
all 9478
imp 9479 89
imp 9464 9480
imp 9481 89
= 184 1332
imp 9483 89
all 9484
imp 9485 89
+ 1337 17
= 753 9487
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 9486 9492
imp 9493 89
* 183 2800
s 9495
= 7 9496
imp 9497 89
all 9498
imp 9499 89
* 1 9496
+ 9501 5
= 2839 9502
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 9500 9507
imp 9508 89
imp 2012 9509
imp 9494 9510
imp 9468 9511
all 9512
all 9513
all 9514
s 4010
* 9516 5
s 9517
= 592 9518
imp 9519 89
all 9520
imp 9521 89
* 1 9518
+ 9523 142
= 17 9524
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 9522 9529
imp 9530 89
= 7 5315
imp 9532 89
all 9533
imp 9534 89
imp 9535 9226
all 9536
imp 9537 89
imp 9531 9538
imp 9539 89
imp 9540 89
imp 1165 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
= 695 9518
imp 9550 89
all 9551
imp 9552 89
+ 9523 127
= 17 9554
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 9553 9559
imp 9560 89
imp 9535 2859
all 9562
imp 9563 89
imp 9561 9564
imp 9565 89
imp 9566 89
imp 1165 9567
imp 9568 89
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
imp 9575 119
imp 9549 9576
imp 9515 9577
imp 9482 9578
all 9579
= 753 2699
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
imp 2697 9585
imp 9586 89
imp 9587 9535
imp 9472 9588
all 9589
all 9590
= 695 5421
imp 9592 89
all 9593
imp 9594 89
= 184 5421
imp 9596 89
all 9597
imp 9598 89
= 1251 1177
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
imp 1175 9604
imp 9605 89
= 1251 551
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 548 9611
imp 9612 89
imp 9613 37
imp 9606 9614
imp 9599 9615
imp 9595 9616
all 9617
all 9618
all 9619
imp 9620 89
imp 9591 9621
imp 9622 89
= 1251 3008
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 3007 9628
imp 9629 89
* 183 2839
s 9631
= 7 9632
imp 9633 89
all 9634
imp 9635 89
* 1 9632
+ 9637 5
= 2922 9638
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
imp 9636 9643
imp 9644 89
imp 4134 9645
imp 9630 9646
imp 9595 9647
all 9648
all 9649
all 9650
s 5315
* 9652 5
s 9653
= 592 9654
imp 9655 89
all 9656
imp 9657 89
* 1 9654
+ 9659 142
= 17 9660
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
imp 9658 9665
imp 9666 89
= 7 5421
imp 9668 89
all 9669
imp 9670 89
* 313 2929
s 9672
= 7 9673
imp 9674 89
all 9675
imp 9676 89
* 1 9673
+ 9678 5
= 4010 9679
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
imp 9677 9684
imp 9685 89
imp 9686 1202
imp 9687 89
imp 9688 89
imp 499 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9671 9697
all 9698
imp 9699 89
imp 9667 9700
imp 9701 89
imp 9702 89
imp 1165 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
= 695 9654
imp 9712 89
all 9713
imp 9714 89
+ 9659 127
= 17 9716
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 9715 9721
imp 9722 89
imp 9671 4093
all 9724
imp 9725 89
imp 9723 9726
imp 9727 89
imp 9728 89
imp 1165 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 119
imp 9711 9738
imp 9651 9739
imp 9623 9740
all 9741
all 9742
imp 2706 9671
imp 9599 9744
all 9745
all 9746
v n19
= 695 9748
imp 9749 89
all 9750
imp 9751 89
= 184 9748
imp 9753 89
all 9754
imp 9755 89
imp 9756 2973
imp 9752 9757
all 9758
all 9759
all 9760
imp 9761 89
imp 9747 9762
imp 9763 89
imp 3015 2998
imp 9752 9765
all 9766
all 9767
all 9768
s 5421
* 9770 5
s 9771
= 592 9772
imp 9773 89
all 9774
imp 9775 89
* 1 9772
+ 9777 142
= 17 9778
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
imp 9776 9783
imp 9784 89
= 7 9748
imp 9786 89
all 9787
imp 9788 89
* 313 4010
s 9790
= 7 9791
imp 9792 89
all 9793
imp 9794 89
* 1 9791
+ 9796 5
= 5315 9797
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
imp 9795 9802
imp 9803 89
imp 9804 1202
imp 9805 89
imp 9806 89
imp 499 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9789 9815
all 9816
imp 9817 89
imp 9785 9818
imp 9819 89
imp 9820 89
imp 1165 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
= 695 9772
imp 9830 89
all 9831
imp 9832 89
+ 9777 127
= 17 9834
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 9833 9839
imp 9840 89
imp 9789 9226
all 9842
imp 9843 89
imp 9841 9844
imp 9845 89
imp 9846 89
imp 1165 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9855 119
imp 9829 9856
imp 9769 9857
imp 9764 9858
all 9859
all 9860
all 9861
imp 2706 9789
imp 9756 9863
all 9864
all 9865
v n20
= 695 9867
imp 9868 89
all 9869
imp 9870 89
= 184 9867
imp 9872 89
all 9873
imp 9874 89
imp 9875 2973
imp 9871 9876
all 9877
all 9878
all 9879
imp 9880 89
imp 9866 9881
imp 9882 89
* 183 2929
s 9884
= 7 9885
imp 9886 89
all 9887
imp 9888 89
* 1 9885
+ 9890 5
= 4010 9891
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
imp 9889 9896
imp 9897 89
imp 8887 9898
imp 3015 9899
imp 9871 9900
all 9901
all 9902
all 9903
s 9748
* 9905 5
s 9906
= 592 9907
imp 9908 89
all 9909
imp 9910 89
* 1 9907
+ 9912 142
= 17 9913
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
imp 9911 9918
imp 9919 89
= 7 9867
imp 9921 89
all 9922
imp 9923 89
* 313 5315
s 9925
= 7 9926
imp 9927 89
all 9928
imp 9929 89
* 1 9926
+ 9931 5
= 5421 9932
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
imp 9930 9937
imp 9938 89
imp 9939 1202
imp 9940 89
imp 9941 89
imp 499 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9924 9950
all 9951
imp 9952 89
imp 9920 9953
imp 9954 89
imp 9955 89
imp 1165 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
= 695 9907
imp 9965 89
all 9966
imp 9967 89
+ 9912 127
= 17 9969
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
imp 9968 9974
imp 9975 89
= 4010 2005
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
imp 2002 9981
imp 9982 89
imp 9983 1202
imp 9984 89
imp 9985 89
imp 499 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 9924 9994
all 9995
imp 9996 89
imp 9976 9997
imp 9998 89
imp 9999 89
imp 1165 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
imp 10008 119
imp 9964 10009
imp 9904 10010
imp 9883 10011
all 10012
all 10013
all 10014
all 10015
imp 2706 9924
imp 9875 10017
all 10018
all 10019
v n21
= 695 10021
imp 10022 89
all 10023
imp 10024 89
= 184 10021
imp 10026 89
all 10027
imp 10028 89
imp 10029 2973
imp 10025 10030
all 10031
all 10032
all 10033
imp 10034 89
imp 10020 10035
imp 10036 89
* 183 4010
s 10038
= 7 10039
imp 10040 89
all 10041
imp 10042 89
* 1 10039
+ 10044 5
= 5315 10045
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
imp 10043 10050
imp 10051 89
imp 1345 10052
imp 3015 10053
imp 10025 10054
all 10055
all 10056
all 10057
s 9867
* 10059 5
s 10060
= 592 10061
imp 10062 89
all 10063
imp 10064 89
* 1 10061
+ 10066 142
= 17 10067
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
imp 10065 10072
imp 10073 89
= 7 10021
imp 10075 89
all 10076
imp 10077 89
* 313 5421
s 10079
= 7 10080
imp 10081 89
all 10082
imp 10083 89
* 1 10080
+ 10085 5
= 9748 10086
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
imp 10084 10091
imp 10092 89
imp 10093 1202
imp 10094 89
imp 10095 89
imp 499 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10078 10104
all 10105
imp 10106 89
imp 10074 10107
imp 10108 89
imp 10109 89
imp 1165 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
= 695 10061
imp 10119 89
all 10120
imp 10121 89
+ 10066 127
= 17 10123
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
imp 10122 10128
imp 10129 89
imp 10078 2023
all 10131
imp 10132 89
imp 10130 10133
imp 10134 89
imp 10135 89
imp 1165 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 119
imp 10118 10145
imp 10058 10146
imp 10037 10147
all 10148
all 10149
all 10150
all 10151
all 10152
imp 2706 10078
imp 10029 10154
all 10155
all 10156
v n22
= 695 10158
imp 10159 89
all 10160
imp 10161 89
= 184 10158
imp 10163 89
all 10164
imp 10165 89
imp 10166 2973
imp 10162 10167
all 10168
all 10169
all 10170
imp 10171 89
imp 10157 10172
imp 10173 89
= 5421 2343
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 2341 10179
imp 10180 89
imp 1345 10181
imp 3015 10182
imp 10162 10183
all 10184
all 10185
all 10186
s 10021
* 10188 5
s 10189
= 592 10190
imp 10191 89
all 10192
imp 10193 89
* 1 10190
+ 10195 142
= 17 10196
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
imp 10194 10201
imp 10202 89
= 7 10158
imp 10204 89
all 10205
imp 10206 89
= 9867 2841
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
imp 2838 10212
imp 10213 89
imp 10214 1202
imp 10215 89
imp 10216 89
imp 499 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10207 10225
all 10226
imp 10227 89
imp 10203 10228
imp 10229 89
imp 10230 89
imp 1165 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
= 695 10190
imp 10240 89
all 10241
imp 10242 89
+ 10195 127
= 17 10244
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 10243 10249
imp 10250 89
imp 10207 2023
all 10252
imp 10253 89
imp 10251 10254
imp 10255 89
imp 10256 89
imp 1165 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 119
imp 10239 10266
imp 10187 10267
imp 10174 10268
all 10269
all 10270
all 10271
all 10272
all 10273
all 10274
imp 2706 10207
imp 10166 10276
all 10277
all 10278
v n23
= 695 10280
imp 10281 89
all 10282
imp 10283 89
= 184 10280
imp 10285 89
all 10286
imp 10287 89
imp 10288 2973
imp 10284 10289
all 10290
all 10291
all 10292
imp 10293 89
imp 10279 10294
imp 10295 89
imp 10284 3062
all 10297
all 10298
all 10299
s 10158
* 10301 5
s 10302
= 592 10303
imp 10304 89
all 10305
imp 10306 89
* 1 10303
+ 10308 142
= 17 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10307 10314
imp 10315 89
= 7 10280
imp 10317 89
all 10318
imp 10319 89
imp 10320 2859
all 10321
imp 10322 89
imp 10316 10323
imp 10324 89
imp 10325 89
imp 1165 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
= 695 10303
imp 10335 89
all 10336
imp 10337 89
+ 10308 127
= 17 10339
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
imp 10338 10344
imp 10345 89
imp 10320 2023
all 10347
imp 10348 89
imp 10346 10349
imp 10350 89
imp 10351 89
imp 1165 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 119
imp 10334 10361
imp 10300 10362
imp 10296 10363
all 10364
all 10365
all 10366
all 10367
all 10368
all 10369
all 10370
spec 3104 2003 4725
spec 10371 549 10372
spec 10275 542 10373
spec 10153 394 10374
spec 10016 142 10375
spec 9862 127 10376
spec 9743 17 10377
spec 9580 5 10378
spec 9460 1 10379
= 2839 0
= 1 4203
imp 10381 10382
= 246 2922
imp 10384 89
all 10385
imp 10386 89
+ 5236 5
* 2839 17
= 10388 10389
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 8847 10394
imp 10395 89
imp 10387 10396
imp 10397 89
imp 10383 10398
imp 10399 89
imp 2706 10400
imp 5264 10401
all 10402
all 10403
imp 3241 788
imp 4577 10405
all 10406
imp 4577 788
imp 5511 10408
all 10409
= 549 348
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 337 10415
imp 10416 89
= 2922 0
= 1 5120
imp 10418 10419
= 246 2929
imp 10421 89
all 10422
imp 10423 89
+ 5367 5
* 2922 17
= 10425 10426
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
imp 8943 10431
imp 10432 89
imp 10424 10433
imp 10434 89
imp 10420 10435
imp 10436 89
imp 10417 10437
imp 5636 10438
all 10439
all 10440
imp 10417 8943
imp 5636 10442
all 10443
all 10444
= 720 647
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 646 10450
imp 10451 89
= 720 673
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 671 10457
imp 10458 89
imp 10459 37
imp 10452 10460
imp 5698 10461
imp 9393 10462
all 10463
all 10464
all 10465
imp 10466 89
imp 10445 10467
imp 10468 89
imp 10441 10469
imp 10410 10470
imp 8787 10471
imp 5511 788
imp 5558 10473
all 10474
= 2929 0
= 1 5234
imp 10476 10477
= 246 4010
imp 10479 89
all 10480
imp 10481 89
+ 5454 5
* 2929 17
= 10483 10484
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 9176 10489
imp 10490 89
imp 10482 10491
imp 10492 89
imp 10478 10493
imp 10494 89
imp 355 10495
imp 5698 10496
all 10497
all 10498
imp 355 9176
imp 5698 10500
all 10501
all 10502
imp 9472 2612
imp 9468 10504
all 10505
all 10506
all 10507
imp 10508 89
imp 10503 10509
imp 10510 89
imp 10499 10511
imp 10475 10512
imp 10387 10513
all 10514
imp 4014 2081
all 10516
= 4010 0
imp 10518 1124
= 246 5315
imp 10520 89
all 10521
imp 10522 89
+ 5483 5
= 10524 1011
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
imp 9535 10529
imp 10530 89
imp 10523 10531
imp 10532 89
imp 10519 10533
imp 10534 89
imp 355 10535
imp 9472 10536
all 10537
all 10538
imp 355 9535
imp 9472 10540
all 10541
all 10542
imp 9599 2612
imp 9595 10544
all 10545
all 10546
all 10547
imp 10548 89
imp 10543 10549
imp 10550 89
imp 10539 10551
imp 10517 10552
imp 10424 10553
all 10554
all 10555
spec 3150 2003 4725
spec 10556 1251 10557
spec 10515 127 10558
spec 10472 17 10559
mp 8704 10560 4725
mp 10407 10561 4725
mp 10404 10562 4725
mp 9385 10380 10563
= 1 10389
imp 10418 10565
* 2922 127
= 10425 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
imp 8943 10572
imp 10573 89
imp 10424 10574
imp 10575 89
imp 10566 10576
imp 10577 89
imp 9118 119
imp 9118 89
imp 10580 882
imp 10581 89
imp 10579 10582
imp 10583 89
imp 10584 89
imp 10578 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 729 10590
imp 5264 10591
all 10592
all 10593
imp 2350 9264
imp 5636 10595
all 10596
all 10597
= 1 10426
imp 10476 10599
* 2929 127
= 10483 10601
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 9176 10606
imp 10607 89
imp 10482 10608
imp 10609 89
imp 10600 10610
imp 10611 89
imp 9324 119
imp 9324 89
imp 10614 882
imp 10615 89
imp 10613 10616
imp 10617 89
imp 10618 89
imp 10612 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 762 10624
imp 5636 10625
all 10626
all 10627
= 720 492
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
imp 490 10633
imp 10634 89
imp 10635 9414
imp 9393 10636
all 10637
all 10638
all 10639
imp 10628 10640
imp 10598 10641
imp 10441 10642
imp 8787 10643
imp 2959 9314
imp 5698 10645
all 10646
all 10647
= 1 10484
imp 10518 10649
* 4010 127
= 10524 10651
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
imp 9535 10656
imp 10657 89
imp 10523 10658
imp 10659 89
imp 10650 10660
imp 10661 89
= 59 5421
imp 10663 89
all 10664
imp 10665 89
imp 10666 877
all 10667
imp 10668 119
imp 10668 89
imp 10670 882
imp 10671 89
imp 10669 10672
imp 10673 89
imp 10674 89
imp 10662 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 2551 10680
imp 5698 10681
all 10682
all 10683
imp 499 9510
imp 9468 10685
all 10686
all 10687
all 10688
imp 10684 10689
imp 10648 10690
imp 10499 10691
imp 10387 10692
all 10693
= 1 5365
imp 10518 10695
* 4010 17
= 10524 10697
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 9535 10702
imp 10703 89
imp 10523 10704
imp 10705 89
imp 10696 10706
imp 10707 89
imp 355 10708
imp 9472 10709
all 10710
all 10711
imp 10666 789
all 10713
imp 10714 792
imp 10714 89
imp 10716 788
imp 10717 89
imp 10715 10718
imp 10719 89
imp 9509 10720
imp 9472 10721
all 10722
all 10723
= 2003 2699
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
imp 2697 10729
imp 10730 89
= 5315 0
= 1 10697
imp 10732 10733
= 246 5421
imp 10735 89
all 10736
imp 10737 89
* 5421 1
+ 10739 5
* 5315 127
= 10740 10741
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 9671 10746
imp 10747 89
imp 10738 10748
imp 10749 89
imp 10734 10750
imp 10751 89
= 59 9748
imp 10753 89
all 10754
imp 10755 89
imp 10756 877
all 10757
imp 10758 119
imp 10758 89
imp 10760 882
imp 10761 89
imp 10759 10762
imp 10763 89
imp 10764 89
imp 10752 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10731 10770
imp 9472 10771
all 10772
all 10773
= 2800 1177
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 1175 10779
imp 10780 89
imp 10781 9645
imp 499 10782
imp 9595 10783
all 10784
all 10785
all 10786
imp 10774 10787
imp 10724 10788
imp 10712 10789
imp 10424 10790
all 10791
all 10792
= 1 5452
imp 10732 10794
* 5315 17
= 10740 10796
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
imp 9671 10801
imp 10802 89
imp 10738 10803
imp 10804 89
imp 10795 10805
imp 10806 89
imp 355 10807
imp 9599 10808
all 10809
all 10810
imp 10756 789
all 10812
imp 10813 792
imp 10813 89
imp 10815 788
imp 10816 89
imp 10814 10817
imp 10818 89
imp 9645 10819
imp 9599 10820
all 10821
all 10822
= 5421 0
= 1 10796
imp 10824 10825
= 246 9748
imp 10827 89
all 10828
imp 10829 89
* 9748 1
+ 10831 5
* 5421 127
= 10832 10833
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 9789 10838
imp 10839 89
imp 10830 10840
imp 10841 89
imp 10826 10842
imp 10843 89
= 59 9867
imp 10845 89
all 10846
imp 10847 89
imp 10848 877
all 10849
imp 10850 119
imp 10850 89
imp 10852 882
imp 10853 89
imp 10851 10854
imp 10855 89
imp 10856 89
imp 10844 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 2706 10862
imp 9599 10863
all 10864
all 10865
imp 1184 2938
imp 499 10867
imp 9752 10868
all 10869
all 10870
all 10871
imp 10866 10872
imp 10823 10873
imp 10811 10874
imp 10482 10875
all 10876
all 10877
all 10878
= 1 5481
imp 10824 10880
* 5421 17
= 10832 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 9789 10887
imp 10888 89
imp 10830 10889
imp 10890 89
imp 10881 10891
imp 10892 89
imp 355 10893
imp 9756 10894
all 10895
all 10896
= 2929 722
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 719 10902
imp 10903 89
imp 10848 789
all 10905
imp 10906 792
imp 10906 89
imp 10908 788
imp 10909 89
imp 10907 10910
imp 10911 89
imp 10904 10912
imp 9756 10913
all 10914
all 10915
= 9748 0
= 1 10882
imp 10917 10918
= 246 9867
imp 10920 89
all 10921
imp 10922 89
* 9867 1
+ 10924 5
* 9748 127
= 10925 10926
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
imp 9924 10931
imp 10932 89
imp 10923 10933
imp 10934 89
imp 10919 10935
imp 10936 89
= 59 10021
imp 10938 89
all 10939
imp 10940 89
imp 10941 877
all 10942
imp 10943 119
imp 10943 89
imp 10945 882
imp 10946 89
imp 10944 10947
imp 10948 89
imp 10949 89
imp 10937 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 2706 10955
imp 9756 10956
all 10957
all 10958
= 4010 755
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
imp 752 10964
imp 10965 89
imp 1184 10966
imp 499 10967
imp 9871 10968
all 10969
all 10970
all 10971
imp 10959 10972
imp 10916 10973
imp 10897 10974
imp 10523 10975
all 10976
all 10977
all 10978
all 10979
* 5421 5
= 1 10981
imp 10917 10982
* 9748 17
= 10925 10984
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
imp 9924 10989
imp 10990 89
imp 10923 10991
imp 10992 89
imp 10983 10993
imp 10994 89
imp 355 10995
imp 9875 10996
all 10997
all 10998
imp 10941 789
all 11000
imp 11001 792
imp 11001 89
imp 11003 788
imp 11004 89
imp 11002 11005
imp 11006 89
imp 729 11007
imp 9875 11008
all 11009
all 11010
= 9867 0
= 1 10984
imp 11012 11013
= 246 10021
imp 11015 89
all 11016
imp 11017 89
* 10021 1
+ 11019 5
* 9867 127
= 11020 11021
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 10078 11026
imp 11027 89
imp 11018 11028
imp 11029 89
imp 11014 11030
imp 11031 89
= 59 10158
imp 11033 89
all 11034
imp 11035 89
imp 11036 877
all 11037
imp 11038 119
imp 11038 89
imp 11040 882
imp 11041 89
imp 11039 11042
imp 11043 89
imp 11044 89
imp 11032 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 2706 11050
imp 9875 11051
all 11052
all 11053
imp 10025 3265
all 11055
all 11056
all 11057
imp 11054 11058
imp 11011 11059
imp 10999 11060
imp 10738 11061
all 11062
all 11063
all 11064
all 11065
all 11066
imp 11012 3177
= 11020 3185
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 10078 11073
imp 11074 89
imp 11018 11075
imp 11076 89
imp 11068 11077
imp 11078 89
imp 355 11079
imp 10029 11080
all 11081
all 11082
imp 11036 789
all 11084
imp 11085 792
imp 11085 89
imp 11087 788
imp 11088 89
imp 11086 11089
imp 11090 89
imp 729 11091
imp 10029 11092
all 11093
all 11094
= 10021 0
imp 11096 3218
= 246 10158
imp 11098 89
all 11099
imp 11100 89
* 10158 1
+ 11102 5
= 11103 3226
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
imp 10207 11108
imp 11109 89
imp 11101 11110
imp 11111 89
imp 11097 11112
imp 11113 89
= 59 10280
imp 11115 89
all 11116
imp 11117 89
imp 11118 877
all 11119
imp 11120 119
imp 11120 89
imp 11122 882
imp 11123 89
imp 11121 11124
imp 11125 89
imp 11126 89
imp 11114 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 2706 11132
imp 10029 11133
all 11134
all 11135
imp 10162 3265
all 11137
all 11138
all 11139
imp 11136 11140
imp 11095 11141
imp 11083 11142
imp 10830 11143
all 11144
all 11145
all 11146
all 11147
all 11148
all 11149
spec 3280 2003 4725
spec 11150 1251 11151
spec 11067 549 11152
spec 10980 542 11153
spec 10879 394 11154
spec 10793 142 11155
spec 10694 127 11156
spec 10644 17 11157
mp 8704 11158 4725
mp 10404 11159 4725
mp 9252 11160 4725
mp 10594 11161 4725
mp 9373 10564 11162
mp 9156 11163 4725
mp 8957 11164 4725
subst 991 5 1 11165 6046
subst 119 5 7186 9365 11166
+ 2811 1
= 11168 5269
imp 11169 89
all 11170
imp 11171 89
+ 5274 2003
= 17 11173
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
imp 11172 11178
imp 11179 89
imp 11180 89
imp 5267 11181
imp 11182 89
imp 11183 89
imp 1165 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
+ 2828 1
= 11193 5717
imp 11194 89
all 11195
imp 11196 89
+ 5722 2800
= 17 11198
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
imp 11197 11203
imp 11204 89
imp 11205 89
imp 5714 11206
imp 11207 89
imp 11208 89
imp 3335 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 10714 3349
imp 10716 3362
imp 11219 89
imp 11218 11220
imp 11221 89
imp 355 11222
imp 9472 11223
all 11224
all 11225
+ 5640 1
= 11227 9159
imp 11228 89
all 11229
imp 11230 89
+ 9164 2839
= 17 11232
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 11231 11237
imp 11238 89
imp 11239 89
imp 11226 11240
imp 11241 89
imp 11242 89
imp 3335 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
= 592 9159
imp 11252 89
all 11253
imp 11254 89
+ 9164 142
= 17 11256
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
imp 11255 11261
imp 11262 89
imp 11263 9445
imp 11264 89
imp 11265 89
imp 1165 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 8843 89
imp 6803 11275
imp 11276 89
imp 11277 89
imp 1165 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
+ 1792 5236
= 5384 11287
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11286 11294
imp 11274 11295
imp 9442 11296
imp 11251 11297
imp 10813 3349
imp 10815 3362
imp 11300 89
imp 11299 11301
imp 11302 89
imp 355 11303
imp 9599 11304
all 11305
all 11306
+ 5715 1
= 11308 9518
imp 11309 89
all 11310
imp 11311 89
+ 9523 2922
= 17 11313
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
imp 11312 11318
imp 11319 89
imp 11320 89
imp 11307 11321
imp 11322 89
imp 11323 89
imp 3335 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
= 4027 9518
imp 11333 89
all 11334
imp 11335 89
+ 9523 542
= 17 11337
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
imp 11336 11342
imp 11343 89
imp 11344 9538
imp 11345 89
imp 11346 89
imp 1165 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 9531 9564
imp 11356 89
imp 11357 89
imp 1165 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 5698 5331
all 11367
all 11368
imp 8939 89
imp 11369 11370
imp 11371 89
imp 11372 89
imp 1165 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
+ 1787 5367
= 5472 11382
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11381 11389
imp 11366 11390
imp 11355 11391
imp 11332 11392
all 11393
imp 10906 3349
imp 10908 3362
imp 11396 89
imp 11395 11397
imp 11398 89
imp 355 11399
imp 9756 11400
all 11401
all 11402
+ 9157 1
= 11404 9654
imp 11405 89
all 11406
imp 11407 89
+ 9659 2929
= 17 11409
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
imp 11408 11414
imp 11415 89
imp 11416 89
imp 11403 11417
imp 11418 89
imp 11419 89
imp 3335 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
= 4055 9654
imp 11429 89
all 11430
imp 11431 89
+ 9659 394
= 17 11433
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
imp 11432 11438
imp 11439 89
imp 11440 9700
imp 11441 89
imp 11442 89
imp 1165 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
all 11449
imp 11450 89
imp 9667 9726
imp 11452 89
imp 11453 89
imp 1165 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 9472 5437
all 11463
all 11464
imp 9172 89
imp 11465 11466
imp 11467 89
imp 11468 89
imp 1165 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
+ 127 5452
+ 1792 5454
= 11478 11479
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11477 11486
imp 11462 11487
imp 11451 11488
imp 11428 11489
all 11490
all 11491
imp 11001 3349
imp 11003 3362
imp 11494 89
imp 11493 11495
imp 11496 89
imp 355 11497
imp 9875 11498
all 11499
all 11500
= 4027 9772
imp 11502 89
all 11503
imp 11504 89
+ 9777 542
= 17 11506
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
imp 11505 11511
imp 11512 89
imp 11513 89
imp 11501 11514
imp 11515 89
imp 11516 89
imp 3335 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
= 4055 9772
imp 11526 89
all 11527
imp 11528 89
+ 9777 394
= 17 11530
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11529 11535
imp 11536 89
imp 11537 9818
imp 11538 89
imp 11539 89
imp 1165 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
imp 9785 9844
imp 11549 89
imp 11550 89
imp 1165 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
* 5 9748
s 11560
+ 11561 1
= 11562 3291
imp 11563 89
all 11564
imp 11565 89
+ 3296 11560
= 142 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11566 11572
imp 11573 89
imp 355 11574
imp 2610 11575
all 11576
all 11577
imp 11578 4191
imp 11579 89
imp 11580 89
imp 1165 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
+ 127 5481
+ 1792 5483
= 11590 11591
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11589 11598
imp 11559 11599
imp 11548 11600
imp 11525 11601
all 11602
all 11603
all 11604
imp 11085 3349
imp 11087 3362
imp 11607 89
imp 11606 11608
imp 11609 89
imp 355 11610
imp 2693 11611
all 11612
all 11613
imp 11614 4043
imp 11615 89
imp 11616 89
imp 3335 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 909 9950
all 11626
imp 11627 89
imp 4067 11628
imp 11629 89
imp 11630 89
imp 1165 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 909 9697
all 11640
imp 11641 89
imp 4119 11642
imp 11643 89
imp 11644 89
imp 1165 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
* 5 9867
s 11654
+ 11655 1
= 11656 3291
imp 11657 89
all 11658
imp 11659 89
+ 3296 11654
= 142 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11660 11666
imp 11667 89
imp 355 11668
imp 2610 11669
all 11670
all 11671
imp 11672 4191
imp 11673 89
imp 11674 89
imp 1165 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
+ 127 10981
+ 1792 10739
= 11684 11685
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11683 11692
imp 11653 11693
imp 11639 11694
imp 11625 11695
all 11696
all 11697
all 11698
all 11699
imp 9200 11700
= 753 348
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
imp 337 11706
imp 11707 89
imp 11708 10624
imp 5636 11709
all 11710
all 11711
imp 11118 789
all 11713
imp 11714 3349
imp 11714 89
imp 11716 3362
imp 11717 89
imp 11715 11718
imp 11719 89
imp 355 11720
imp 2693 11721
all 11722
all 11723
imp 11724 4043
imp 11725 89
imp 11726 89
imp 3335 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 909 10104
all 11736
imp 11737 89
imp 4067 11738
imp 11739 89
imp 11740 89
imp 1165 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
= 5315 4127
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 4125 11754
imp 11755 89
imp 11756 1202
imp 11757 89
imp 11758 89
imp 499 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 909 11767
all 11768
imp 11769 89
imp 4119 11770
imp 11771 89
imp 11772 89
imp 1165 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
* 5 10021
s 11782
+ 11783 1
= 11784 3291
imp 11785 89
all 11786
imp 11787 89
+ 3296 11782
= 142 11789
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 11788 11794
imp 11795 89
imp 355 11796
imp 2610 11797
all 11798
all 11799
imp 11800 4191
imp 11801 89
imp 11802 89
imp 1165 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
* 9748 5
+ 127 11812
+ 1792 10831
= 11813 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 11811 11821
imp 11781 11822
imp 11749 11823
imp 11735 11824
all 11825
all 11826
all 11827
all 11828
imp 9272 11829
all 11830
imp 11712 11831
imp 10598 11832
imp 10410 11833
imp 355 10680
imp 5698 11835
all 11836
all 11837
v n24
= 59 11839
imp 11840 89
all 11841
imp 11842 89
imp 11843 789
all 11844
imp 11845 3349
imp 11845 89
imp 11847 3362
imp 11848 89
imp 11846 11849
imp 11850 89
imp 355 11851
imp 2693 11852
all 11853
all 11854
imp 11855 4043
imp 11856 89
imp 11857 89
imp 3335 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
* 313 9748
s 11867
= 7 11868
imp 11869 89
all 11870
imp 11871 89
* 1 11868
+ 11873 5
= 9867 11874
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 11872 11879
imp 11880 89
imp 11881 1202
imp 11882 89
imp 11883 89
imp 499 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
imp 909 11892
all 11893
imp 11894 89
imp 4067 11895
imp 11896 89
imp 11897 89
imp 1165 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
* 5 10158
s 11907
+ 11908 1
= 11909 3291
imp 11910 89
all 11911
imp 11912 89
+ 3296 11907
= 142 11914
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
imp 11913 11919
imp 11920 89
imp 355 11921
imp 2610 11922
all 11923
all 11924
imp 11925 4191
imp 11926 89
imp 11927 89
imp 1165 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
* 9867 5
+ 127 11937
+ 1792 10924
= 11938 11939
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 11936 11946
imp 4159 11947
imp 11906 11948
imp 11866 11949
all 11950
all 11951
all 11952
all 11953
imp 9322 11954
all 11955
imp 11838 11956
imp 10648 11957
imp 10475 11958
all 11959
imp 5558 788
imp 4014 11961
all 11962
= 2839 2699
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 2697 11968
imp 11969 89
imp 11970 10720
imp 9472 11971
all 11972
all 11973
imp 355 10770
imp 9472 11975
all 11976
all 11977
= 8 4010
imp 11979 89
all 11980
imp 11981 89
v n25
= 59 11983
imp 11984 89
all 11985
imp 11986 89
imp 11987 789
all 11988
imp 11989 3349
imp 11989 89
imp 11991 3362
imp 11992 89
imp 11990 11993
imp 11994 89
imp 355 11995
imp 2693 11996
all 11997
all 11998
imp 11999 4043
imp 12000 89
imp 12001 89
imp 3335 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
= 10021 4075
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
imp 4073 12015
imp 12016 89
imp 12017 1202
imp 12018 89
imp 12019 89
imp 499 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 909 12028
all 12029
imp 12030 89
imp 4067 12031
imp 12032 89
imp 12033 89
imp 1165 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
* 5 10280
s 12043
+ 12044 1
= 12045 3291
imp 12046 89
all 12047
imp 12048 89
+ 3296 12043
= 142 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12049 12055
imp 12056 89
imp 355 12057
imp 2610 12058
all 12059
all 12060
imp 12061 4191
imp 12062 89
imp 12063 89
imp 1165 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
* 10021 5
+ 127 12073
+ 1792 11019
= 12074 12075
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 12072 12082
imp 4159 12083
imp 12042 12084
imp 12010 12085
all 12086
all 12087
all 12088
all 12089
imp 11982 12090
all 12091
imp 11978 12092
imp 11974 12093
imp 11963 12094
all 12095
all 12096
imp 4014 788
imp 5702 12098
all 12099
imp 2706 10819
imp 9599 12101
all 12102
all 12103
imp 355 10862
imp 9599 12105
all 12106
all 12107
= 8 5315
imp 12109 89
all 12110
imp 12111 89
v n26
= 59 12113
imp 12114 89
all 12115
imp 12116 89
imp 12117 789
all 12118
imp 12119 3349
imp 12119 89
imp 12121 3362
imp 12122 89
imp 12120 12123
imp 12124 89
imp 355 12125
imp 2693 12126
all 12127
all 12128
imp 12129 4043
imp 12130 89
imp 12131 89
imp 3335 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
* 5 11839
s 12141
+ 12142 1
= 12143 3291
imp 12144 89
all 12145
imp 12146 89
+ 3296 12141
= 142 12148
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
imp 12147 12153
imp 12154 89
imp 355 12155
imp 2610 12156
all 12157
all 12158
imp 12159 4191
imp 12160 89
imp 12161 89
imp 1165 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
* 10158 5
+ 127 12171
+ 1792 11102
= 12172 12173
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
imp 12170 12180
imp 4159 12181
imp 4107 12182
imp 12140 12183
all 12184
all 12185
all 12186
all 12187
imp 12112 12188
all 12189
imp 12108 12190
imp 12104 12191
imp 12100 12192
all 12193
all 12194
all 12195
imp 10666 3946
all 12197
imp 2706 10912
imp 9756 12199
all 12200
all 12201
imp 10917 3960
= 10925 3972
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
imp 9924 12208
imp 12209 89
imp 10923 12210
imp 12211 89
imp 12203 12212
imp 12213 89
imp 12214 10950
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 355 12219
imp 9756 12220
all 12221
all 12222
= 8 5421
imp 12224 89
all 12225
imp 12226 89
v n27
= 59 12228
imp 12229 89
all 12230
imp 12231 89
imp 12232 789
all 12233
imp 12234 3349
imp 12234 89
imp 12236 3362
imp 12237 89
imp 12235 12238
imp 12239 89
imp 355 12240
imp 2693 12241
all 12242
all 12243
imp 12244 4043
imp 12245 89
imp 12246 89
imp 3335 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
* 10280 5
+ 127 12256
* 10280 1
+ 1792 12258
= 12257 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
imp 4202 12266
imp 4159 12267
imp 4107 12268
imp 12255 12269
all 12270
all 12271
all 12272
all 12273
imp 12227 12274
all 12275
imp 12223 12276
imp 12202 12277
imp 12198 12278
all 12279
all 12280
all 12281
all 12282
spec 4231 2003 4725
spec 12283 1251 12284
spec 12196 549 12285
spec 12097 542 12286
spec 11960 394 12287
spec 11834 142 12288
mp 10407 12289 4725
mp 9252 12290 4725
mp 10594 12291 4725
spec 11701 2003 12292
mp 9196 12293 9336
spec 11605 753 12294
spec 11492 5 12295
spec 11394 1 12296
spec 11298 720 12297
mp 11217 12298 4725
mp 9156 12299 4725
mp 8957 12300 4725
mp 11192 12301 4725
subst 9361 1 7186 11167 12302
subst 9348 3176 3751 9352 12303
mp 9072 9340 12304
mp 9032 9062 12305
mp 9023 4725 12306
intro 12307
gen 12308
mp 8959 9015 12309
intro 12310
dne 12311
mp 8927 4725 12312
intro 12313
gen 12314
mp 8863 8919 12315
intro 12316
dne 12317
mp 8831 4725 12318
intro 12319
gen 12320
mp 8778 4725 12321
intro 12322
dne 12323
mp 8823 4725 12324
intro 12325
gen 12326
mp 8781 8815 12327
intro 12328
dne 12329
mp 8758 4725 12330
intro 12331
gen 12332
mp 8695 4725 12333
intro 12334
dne 12335
mp 8750 4725 12336
intro 12337
gen 12338
mp 8698 8742 12339
intro 12340
dne 12341
mp 8689 4725 12342
intro 12343
gen 12344
mp 8670 4725 12345
intro 12346
dne 12347
mp 8681 4725 12348
intro 12349
gen 12350
mp 8673 8674 12351
intro 12352
dne 12353
intro 12354
intro 12355
intro 12356
intro 12357
gen 12358
gen 12359
gen 12360
gen 12361
mp 4264 8664 12362
intro 12363
= 184 2711
imp 12365 89
all 12366
imp 12367 89
imp 12368 4023
all 12369
all 12370
s 3810
* 12372 5
s 12373
= 4027 12374
imp 12375 89
all 12376
imp 12377 89
* 1 12374
+ 12379 542
= 17 12380
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
imp 12378 12385
imp 12386 89
imp 12387 89
imp 12371 12388
imp 12389 89
imp 12390 89
imp 3335 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
= 4055 12374
imp 12400 89
all 12401
imp 12402 89
+ 12379 394
= 17 12404
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
imp 12403 12409
imp 12410 89
= 7 4590
imp 12412 89
all 12413
imp 12414 89
imp 12415 4093
all 12416
imp 12417 89
imp 12411 12418
imp 12419 89
imp 12420 89
imp 1165 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
= 592 12374
imp 12430 89
all 12431
imp 12432 89
+ 12379 142
= 17 12434
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
imp 12433 12439
imp 12440 89
imp 12415 4145
all 12442
imp 12443 89
imp 12441 12444
imp 12445 89
imp 12446 89
imp 1165 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12455 4214
imp 12429 12456
imp 12399 12457
all 12458
all 12459
all 12460
all 12461
imp 1021 12462
imp 4222 12463
all 12464
= 2 542
imp 12466 89
all 12467
imp 12468 89
imp 3285 5567
all 12470
all 12471
= 4027 1152
imp 12473 89
all 12474
imp 12475 89
+ 1157 542
= 17 12477
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 12476 12482
imp 12483 89
imp 12484 89
imp 12472 12485
imp 12486 89
imp 12487 89
imp 3335 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 1169 2859
all 12497
imp 12498 89
imp 8557 12499
imp 12500 89
imp 12501 89
imp 1165 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
imp 1169 2023
all 12511
imp 12512 89
imp 8533 12513
imp 12514 89
imp 12515 89
imp 1165 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 2610 4856
all 12525
all 12526
imp 12527 4191
imp 12528 89
imp 12529 89
imp 1165 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
+ 1792 3224
= 6322 12539
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12538 12546
imp 12524 12547
imp 12510 12548
imp 12496 12549
all 12550
all 12551
all 12552
all 12553
imp 12469 12554
ind 4222
+ 1503 4205
= 4940 12557
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 1169 4145
all 12565
imp 12566 89
imp 1878 12567
imp 12568 89
imp 12569 89
imp 1165 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 12578 788
= 2839 1886
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
imp 1884 12584
imp 12585 89
imp 12586 1202
imp 12587 89
imp 12588 89
imp 499 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 1169 12597
all 12598
imp 12599 89
imp 1878 12600
imp 12601 89
imp 12602 89
imp 1165 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 12611 788
all 12612
spec 1921 394 4725
spec 12613 142 12614
spec 12579 5 12615
mp 12524 12616 4725
subst 991 5 51 12617 6046
+ 51 4203
+ 1787 4205
= 12619 12620
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
imp 3285 4856
all 12628
all 12629
imp 12630 3309
imp 12631 89
imp 12632 89
imp 1165 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 3285 4175
all 12642
all 12643
imp 12644 3309
imp 12645 89
imp 12646 89
imp 1165 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 788
spec 3322 720 4725
spec 12656 1 12657
imp 541 4175
all 12659
all 12660
imp 12661 6185
imp 12662 89
imp 12663 89
imp 1165 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12472 3488
imp 12673 89
imp 12674 89
imp 3335 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 3285 4023
all 12684
all 12685
= 5013 1152
imp 12687 89
all 12688
imp 12689 89
+ 1157 549
= 17 12691
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
imp 12690 12696
imp 12697 89
imp 12698 89
imp 12686 12699
imp 12700 89
imp 12701 89
imp 3335 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12686 3309
imp 12711 89
imp 12712 89
imp 3335 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
= 142 1
imp 12721 12722
imp 12710 12723
imp 3285 5711
all 12725
all 12726
imp 12727 8534
imp 12728 89
imp 12729 89
imp 3335 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
imp 12727 3309
imp 12739 89
imp 12740 89
imp 3335 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 119
imp 12738 12750
all 12751
imp 2602 11223
all 12753
all 12754
imp 12755 3461
imp 12756 89
imp 12757 89
imp 3335 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 12755 3433
imp 12767 89
imp 12768 89
imp 3335 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12777 119
imp 12766 12778
all 12779
all 12780
spec 3477 753 4725
spec 12781 0 12782
spec 12752 127 12783
spec 12724 0 12784
mp 12496 12785 4725
spec 3499 753 4725
mp 12683 12786 12787
subst 12672 127 0 12788 4725
mp 12641 12658 12789
subst 792 1 51 12790 7516
* 51 17
+ 12792 4205
= 12619 12793
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 1169 4093
all 12801
imp 12802 89
imp 1878 12803
imp 12804 89
imp 12805 89
imp 1165 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
imp 12814 788
= 2929 1886
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 1884 12820
imp 12821 89
imp 12822 1202
imp 12823 89
imp 12824 89
imp 499 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
imp 1169 12833
all 12834
imp 12835 89
imp 1878 12836
imp 12837 89
imp 12838 89
imp 1165 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12847 788
all 12848
spec 1921 549 4725
spec 12849 542 12850
spec 12815 17 12851
mp 12510 12852 4725
refl 17
law 12854
subst 971 17 51 12853 12855
= 12619 6349
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
* 51 51
= 1 12864
spec 56 51 4725
refl 12864
law 12867
subst 12865 12864 51 12866 12868
= 4940 6349
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
spec 3509 753 4725
spec 12876 51 12877
subst 5688 51 51 8467 12878
subst 12863 51 12864 12869 12879
subst 12800 51 17 12856 12880
subst 12627 51 1 12791 12881
subst 12564 51 5 12618 12882
intro 12883
intro 12884
intro 12885
intro 12886
gen 12887
gen 12888
gen 12889
gen 12890
intro 12891
mp 12555 12556 12892
imp 3174 5711
all 12894
all 12895
imp 12896 5053
imp 12897 89
imp 12898 89
imp 3335 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 713 11223
all 12910
all 12911
imp 12912 3514
imp 12913 89
imp 12914 89
imp 3335 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
spec 3564 1251 4725
spec 12926 142 12927
+ 1503 5122
= 6367 12929
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 713 5200
all 12937
all 12938
imp 12939 3514
imp 12940 89
imp 12941 89
imp 1165 12942
imp 12943 89
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
all 12951
imp 713 5331
all 12953
all 12954
imp 12955 3514
imp 12956 89
imp 12957 89
imp 1165 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
spec 3664 1251 4725
spec 12969 1 12970
+ 394 5234
* 142 542
+ 12973 5236
= 12972 12974
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 2892 9950
all 12982
imp 12983 89
imp 3078 12984
imp 12985 89
imp 12986 89
imp 1165 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
* 2711 2800
s 12996
= 7 12997
imp 12998 89
all 12999
imp 13000 89
* 1 12997
+ 13002 5
= 2839 13003
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
imp 13001 13008
imp 13009 89
= 542 59
imp 13011 89
imp 13010 13012
imp 13013 89
imp 13014 89
imp 12995 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
all 13021
s 2711
* 13023 5
s 13024
= 5013 13025
imp 13026 89
all 13027
imp 13028 89
* 1 13025
+ 13030 549
= 17 13031
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
imp 13029 13036
imp 13037 89
= 7 4592
imp 13039 89
all 13040
imp 13041 89
imp 13042 9697
all 13043
imp 13044 89
imp 13038 13045
imp 13046 89
imp 13047 89
imp 1165 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
s 4592
* 13057 5
s 13058
= 695 13059
imp 13060 89
all 13061
imp 13062 89
* 1 13059
+ 13064 127
= 17 13065
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
imp 13063 13070
imp 13071 89
= 7 2811
imp 13073 89
all 13074
imp 13075 89
imp 13076 9815
all 13077
imp 13078 89
imp 13072 13079
imp 13080 89
imp 13081 89
imp 1165 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 8791 10104
all 13091
imp 13092 89
imp 5282 13093
imp 13094 89
imp 13095 89
imp 1165 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
* 4592 2839
s 13105
= 7 13106
imp 13107 89
all 13108
imp 13109 89
* 1 13106
+ 13111 5
= 2922 13112
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
imp 13110 13117
imp 13118 89
imp 13119 2054
imp 13120 89
imp 13121 89
imp 13104 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 13090 13130
imp 1967 9950
all 13132
imp 13133 89
imp 1963 13134
imp 13135 89
imp 13136 89
imp 1165 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 1021 11892
all 13146
imp 13147 89
imp 1996 13148
imp 13149 89
imp 13150 89
imp 1165 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
* 591 2922
s 13160
= 7 13161
imp 13162 89
all 13163
imp 13164 89
* 1 13161
+ 13166 5
= 2929 13167
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
imp 13165 13172
imp 13173 89
imp 13174 2054
imp 13175 89
imp 13176 89
imp 13159 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 13145 13185
all 13186
= 9748 1338
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
imp 1336 13192
imp 13193 89
imp 13194 1202
imp 13195 89
imp 13196 89
imp 499 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 1967 13205
all 13206
imp 13207 89
imp 1963 13208
imp 13209 89
imp 13210 89
imp 1165 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
= 10021 2005
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 2002 13224
imp 13225 89
imp 13226 1202
imp 13227 89
imp 13228 89
imp 499 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 1021 13237
all 13238
imp 13239 89
imp 1996 13240
imp 13241 89
imp 13242 89
imp 1165 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
= 4010 2045
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 2043 13256
imp 13257 89
imp 13258 2054
imp 13259 89
imp 13260 89
imp 13251 13261
imp 13262 89
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
imp 13219 13269
all 13270
all 13271
spec 2069 1251 4725
spec 13272 753 13273
spec 13187 542 13274
spec 13131 142 13275
mp 13056 13276 4725
+ 542 5365
* 394 549
+ 13279 5367
= 13278 13280
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
+ 549 5452
* 542 720
+ 13289 5454
= 13288 13290
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 8847 9950
all 13298
imp 13299 89
imp 5655 13300
imp 13301 89
imp 13302 89
imp 1165 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
* 2811 2800
s 13312
= 7 13313
imp 13314 89
all 13315
imp 13316 89
* 1 13313
+ 13318 5
= 2839 13319
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
imp 13317 13324
imp 13325 89
= 549 59
imp 13327 89
imp 13326 13328
imp 13329 89
imp 13330 89
imp 13311 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
all 13337
= 4591 2814
imp 13339 89
all 13340
imp 13341 89
+ 2819 720
= 17 13343
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
imp 13342 13348
imp 13349 89
imp 2832 9697
all 13351
imp 13352 89
imp 13350 13353
imp 13354 89
imp 13355 89
imp 1165 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
s 2828
* 13365 5
s 13366
= 695 13367
imp 13368 89
all 13369
imp 13370 89
* 1 13367
+ 13372 127
= 17 13373
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
imp 13371 13378
imp 13379 89
= 7 5640
imp 13381 89
all 13382
imp 13383 89
imp 13384 9815
all 13385
imp 13386 89
imp 13380 13387
imp 13388 89
imp 13389 89
imp 1165 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 8943 10104
all 13399
imp 13400 89
imp 5730 13401
imp 13402 89
imp 13403 89
imp 1165 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
* 2828 2839
s 13413
= 7 13414
imp 13415 89
all 13416
imp 13417 89
* 1 13414
+ 13419 5
= 2922 13420
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
imp 13418 13425
imp 13426 89
imp 13427 2054
imp 13428 89
imp 13429 89
imp 13412 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
imp 13398 13438
spec 13187 720 13274
spec 13439 394 13440
mp 13364 13441 4725
+ 720 5481
* 549 753
+ 13444 5483
= 13443 13445
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
all 13450
imp 13451 89
+ 753 10981
* 720 1251
+ 13454 10739
= 13453 13455
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 10666 10405
all 13463
imp 13464 89
= 17 51
imp 13466 3728
imp 13467 89
+ 17 11812
* 753 2003
+ 13470 10831
= 13469 13471
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
refl 549
law 13479
subst 5911 549 59 4725 13480
+ 1286 11812
+ 3185 10831
= 13482 13483
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
= 1 753
refl 720
law 13492
subst 13491 720 378 4725 13493
* 542 394
* 17 13495
+ 13496 10831
= 13482 13497
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
imp 3174 11669
all 13505
all 13506
= 5013 4638
imp 13508 89
all 13509
imp 13510 89
+ 4643 549
= 17 13512
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 13511 13517
imp 13518 89
imp 13519 89
imp 13507 13520
imp 13521 89
imp 13522 89
imp 1165 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
= 5524 4638
imp 13532 89
all 13533
imp 13534 89
+ 4643 753
= 17 13536
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
imp 13535 13541
imp 13542 89
imp 13543 89
imp 13507 13544
imp 13545 89
imp 13546 89
imp 1165 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
all 13553
imp 13554 89
imp 3041 11797
all 13556
all 13557
= 5571 2713
imp 13559 89
all 13560
imp 13561 89
+ 2718 1251
= 17 13563
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
imp 13562 13568
imp 13569 89
imp 13570 89
imp 13558 13571
imp 13572 89
imp 13573 89
imp 1165 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13558 5167
imp 13583 89
imp 13584 89
imp 1165 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
all 13591
imp 13592 89
= 549 1
imp 13593 13594
imp 13582 13595
imp 3053 11922
all 13597
all 13598
= 592 4594
imp 13600 89
all 13601
imp 13602 89
+ 4599 142
= 17 13604
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
imp 13603 13609
imp 13610 89
imp 13611 89
imp 13599 13612
imp 13613 89
imp 13614 89
imp 1165 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13599 5608
imp 13624 89
imp 13625 89
imp 1165 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
all 13632
imp 13633 89
imp 13634 119
imp 13623 13635
all 13636
imp 2602 12058
all 13638
all 13639
imp 13640 3461
imp 13641 89
imp 13642 89
imp 1165 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
imp 13640 3433
imp 13652 89
imp 13653 89
imp 1165 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 13662 119
imp 13651 13663
all 13664
all 13665
spec 3808 2929 4725
spec 13666 394 13667
spec 13637 542 13668
spec 13596 142 13669
imp 541 11797
all 13671
all 13672
= 5571 5771
imp 13674 89
all 13675
imp 13676 89
+ 5776 1251
= 17 13678
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
imp 13677 13683
imp 13684 89
imp 13685 89
imp 13673 13686
imp 13687 89
imp 13688 89
imp 1165 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
= 753 593
imp 13464 13698
= 753 394
imp 13465 13700
imp 13701 89
imp 13699 13702
= 184 9157
imp 13704 89
all 13705
imp 13706 89
imp 13707 11611
all 13708
all 13709
s 5640
* 13711 5
s 13712
= 11193 13713
imp 13714 89
all 13715
imp 13716 89
* 1 13713
+ 13718 2800
= 17 13719
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
imp 13717 13724
imp 13725 89
imp 13726 89
imp 13710 13727
imp 13728 89
imp 13729 89
imp 3335 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
imp 5636 11611
all 13739
all 13740
= 4591 5642
imp 13742 89
all 13743
imp 13744 89
+ 5647 720
= 17 13746
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
imp 13745 13751
imp 13752 89
imp 13753 89
imp 13741 13754
imp 13755 89
imp 13756 89
imp 3335 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
all 13763
imp 13764 89
imp 5698 11721
all 13766
all 13767
= 5524 5717
imp 13769 89
all 13770
imp 13771 89
+ 5722 753
= 17 13773
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 13772 13778
imp 13779 89
imp 13780 89
imp 13768 13781
imp 13782 89
imp 13783 89
imp 3335 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
= 184 9516
imp 13793 89
all 13794
imp 13795 89
imp 13796 11721
all 13797
all 13798
s 5715
* 13800 5
s 13801
= 695 13802
imp 13803 89
all 13804
imp 13805 89
* 1 13802
+ 13807 127
= 17 13808
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
imp 13806 13813
imp 13814 89
imp 13815 89
imp 13799 13816
imp 13817 89
imp 13818 89
imp 3335 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
all 13825
imp 13826 89
imp 10756 10408
all 13828
= 1 1305
imp 13829 13830
imp 13829 89
imp 13832 5854
imp 13833 89
imp 13831 13834
imp 13835 89
imp 13827 13836
imp 13792 13837
imp 9472 11852
all 13839
all 13840
imp 11263 89
imp 13841 13842
imp 13843 89
imp 13844 89
imp 3335 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
= 184 9652
imp 13854 89
all 13855
imp 13856 89
imp 13857 11852
all 13858
all 13859
s 9157
* 13861 5
s 13862
= 695 13863
imp 13864 89
all 13865
imp 13866 89
* 1 13863
+ 13868 127
= 17 13869
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
imp 13867 13874
imp 13875 89
imp 13876 89
imp 13860 13877
imp 13878 89
imp 13879 89
imp 3335 13880
imp 13881 89
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 10848 10473
all 13889
imp 13890 2224
imp 13890 89
imp 13892 792
imp 13893 89
imp 13891 13894
imp 13895 89
imp 13888 13896
imp 13853 13897
all 13898
imp 2602 11996
all 13900
all 13901
imp 13902 3461
imp 13903 89
imp 13904 89
imp 3335 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 3814 11996
all 13914
all 13915
imp 13916 3830
imp 13917 89
imp 13918 89
imp 3335 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 10941 2081
all 13928
imp 13929 2224
imp 13929 89
imp 13931 792
imp 13932 89
imp 13930 13933
imp 13934 89
imp 13927 13935
imp 13913 13936
all 13937
all 13938
spec 3851 4010 4725
spec 13939 1251 13940
spec 13899 394 13941
spec 13838 753 13942
mp 13765 13943 4725
mp 13738 13944 4725
mp 13701 4725 4725
intro 13946
intro 13947
mp 13703 13945 13948
intro 13949
dne 13950
mp 13465 13951 4725
subst 13697 753 394 13952 4725
mp 13555 13670 13953
mp 13531 13954 4725
refl 542
law 13956
subst 5882 542 142 13955 13957
* 549 899
+ 13959 10831
= 13482 13960
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
subst 971 17 51 4725 12855
+ 161 11812
* 542 51
* 549 13970
+ 13971 10831
= 13969 13972
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
all 13977
imp 13978 89
subst 792 1 51 4725 7516
+ 7188 11812
+ 17 10831
= 13981 13982
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
* 142 9063
= 3711 1
* 394 7188
= 1 13992
= 13992 1
= 1077 7795
spec 66 142 4725
spec 13995 127 13996
= 13992 1077
spec 53 127 4725
refl 13990
law 14000
subst 13998 9063 127 13999 14001
subst 13994 1286 1506 13997 14002
subst 13993 13990 1506 14003 14001
subst 13991 1506 13990 14004 13997
* 549 542
+ 14006 10831
= 13469 14007
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
= 4027 5642
imp 14015 89
all 14016
imp 14017 89
+ 5647 542
= 17 14019
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
imp 14018 14024
imp 14025 89
imp 8847 11892
all 14027
imp 14028 89
imp 14026 14029
imp 14030 89
imp 14031 89
imp 1165 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
= 5013 5717
imp 14041 89
all 14042
imp 14043 89
+ 5722 549
= 17 14045
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
imp 14044 14050
imp 14051 89
* 313 9867
s 14053
= 7 14054
imp 14055 89
all 14056
imp 14057 89
* 1 14054
+ 14059 5
= 10021 14060
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
imp 14058 14065
imp 14066 89
imp 14067 1202
imp 14068 89
imp 14069 89
imp 499 14070
imp 14071 89
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
imp 8943 14078
all 14079
imp 14080 89
imp 14052 14081
imp 14082 89
imp 14083 89
imp 1165 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
= 4055 5717
imp 14093 89
all 14094
imp 14095 89
+ 5722 394
= 17 14097
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
imp 14096 14102
imp 14103 89
imp 14104 13401
imp 14105 89
imp 14106 89
imp 1165 14107
imp 14108 89
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
all 14113
imp 14114 89
+ 142 11812
+ 6880 10831
= 14116 14117
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 13593 14124
imp 14115 14125
imp 14092 14126
imp 13792 14127
= 5571 9159
imp 14129 89
all 14130
imp 14131 89
+ 9164 1251
= 17 14133
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
imp 14132 14138
imp 14139 89
imp 14140 89
imp 13841 14141
imp 14142 89
imp 14143 89
imp 3335 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
= 4591 9159
imp 14153 89
all 14154
imp 14155 89
+ 9164 720
= 17 14157
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
imp 14156 14162
imp 14163 89
* 313 10021
s 14165
= 7 14166
imp 14167 89
all 14168
imp 14169 89
* 1 14166
+ 14171 5
= 10158 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 14170 14177
imp 14178 89
imp 14179 1202
imp 14180 89
imp 14181 89
imp 499 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 9176 14190
all 14191
imp 14192 89
imp 14164 14193
imp 14194 89
imp 14195 89
imp 1165 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
imp 9176 11892
all 14205
imp 14206 89
imp 11263 14207
imp 14208 89
imp 14209 89
imp 1165 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
* 17 549
+ 14219 10924
= 11938 14220
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 13634 14227
imp 14218 14228
imp 14204 14229
imp 14152 14230
all 14231
imp 9599 11996
all 14233
all 14234
= 11168 9518
imp 14236 89
all 14237
imp 14238 89
+ 9523 2003
= 17 14240
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
imp 14239 14245
imp 14246 89
imp 14247 89
imp 14235 14248
imp 14249 89
imp 14250 89
imp 3335 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
= 4055 9518
imp 14260 89
all 14261
imp 14262 89
+ 9523 394
= 17 14264
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 14263 14269
imp 14270 89
* 313 10158
s 14272
= 7 14273
imp 14274 89
all 14275
imp 14276 89
* 1 14273
+ 14278 5
= 10280 14279
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 14277 14284
imp 14285 89
imp 14286 1202
imp 14287 89
imp 14288 89
imp 499 14289
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
imp 9535 14297
all 14298
imp 14299 89
imp 14271 14300
imp 14301 89
imp 14302 89
imp 1165 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 9535 14078
all 14312
imp 14313 89
imp 9531 14314
imp 14315 89
imp 14316 89
imp 1165 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 5148 12058
all 14326
all 14327
imp 2888 89
imp 14328 14329
imp 14330 89
imp 14331 89
imp 1165 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 14340 12082
imp 14325 14341
imp 14311 14342
imp 14259 14343
all 14344
all 14345
imp 9756 12126
all 14347
all 14348
= 4027 9654
imp 14350 89
all 14351
imp 14352 89
+ 9659 542
= 17 14354
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
imp 14353 14359
imp 14360 89
imp 14361 89
imp 14349 14362
imp 14363 89
imp 14364 89
imp 3335 14365
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
imp 14370 89
all 14371
imp 14372 89
* 313 10280
s 14374
= 7 14375
imp 14376 89
all 14377
imp 14378 89
* 1 14375
+ 14380 5
= 11839 14381
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
imp 14379 14386
imp 14387 89
imp 14388 1202
imp 14389 89
imp 14390 89
imp 499 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 9671 14399
all 14400
imp 14401 89
imp 11440 14402
imp 14403 89
imp 14404 89
imp 1165 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
imp 9671 14190
all 14414
imp 14415 89
imp 9667 14416
imp 14417 89
imp 14418 89
imp 1165 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 14427 12181
imp 14413 14428
imp 14373 14429
all 14430
all 14431
all 14432
+ 2003 1
= 14434 5315
imp 14435 89
all 14436
imp 14437 89
= 11168 5315
imp 14439 89
all 14440
imp 14441 89
= 14434 2811
imp 14443 89
all 14444
imp 14445 89
= 9192 2828
imp 14447 89
all 14448
imp 14449 89
= 11193 5
imp 14451 89
all 14452
imp 14453 89
= 9192 5
imp 14455 89
all 14456
imp 14457 89
imp 14454 14458
imp 14450 14459
+ 2839 1
= 14461 17
imp 14462 89
all 14463
imp 14464 89
= 14461 5
imp 14466 89
all 14467
imp 14468 89
imp 123 14469
imp 14465 14470
all 14471
spec 140 1251 4725
spec 14472 4592 14473
spec 14460 4010 14474
spec 117 1251 4725
mp 14446 14475 14476
mp 14442 14477 4725
mp 14438 4725 14478
spec 14433 394 14479
spec 14346 127 14480
spec 14232 5 14481
spec 14128 142 14482
mp 13765 14483 4725
mp 14040 14484 4725
mp 13311 14485 4725
mp 13531 14486 4725
subst 14014 5 7186 9365 14487
subst 13989 1286 13990 14005 14488
subst 13979 51 1 13980 14489
subst 13967 51 17 13968 14490
subst 13504 142 542 13958 14491
subst 13490 378 720 13494 14492
subst 13478 59 549 13481 14493
intro 14494
mp 788 4725 4725
intro 14496
intro 14497
mp 13467 4725 14498
intro 14499
dne 14500
mp 788 14495 14501
intro 14502
mp 13466 4725 4725
intro 14504
intro 14505
mp 13467 4725 14506
intro 14507
dne 14508
mp 13466 14503 14509
intro 14510
* 4010 2003
= 1 14512
imp 10732 14513
* 5315 2800
= 10740 14515
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 9671 14520
imp 14521 89
imp 10738 14522
imp 14523 89
imp 14514 14524
imp 14525 89
imp 14526 10765
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
= 17 1251
imp 13464 14532
imp 13465 13466
imp 14534 89
imp 14533 14535
imp 14536 89
imp 5702 788
imp 10666 14538
all 14539
imp 10666 788
imp 10756 14541
all 14542
= 127 2003
imp 13829 14544
= 127 51
imp 13832 14546
imp 14547 89
imp 14545 14548
imp 14549 89
= 1 14515
imp 10824 14551
* 5421 2839
= 10832 14553
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
imp 9789 14558
imp 14559 89
imp 10830 14560
imp 14561 89
imp 14552 14562
imp 14563 89
imp 14564 10857
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14546 3728
imp 14570 89
imp 14569 14571
imp 14550 14572
imp 13832 14573
imp 14543 14574
imp 10756 788
imp 10848 14576
all 14577
= 5 2800
imp 13890 14579
imp 13892 882
imp 14581 89
imp 14580 14582
imp 14583 89
= 1 14553
imp 10917 14585
* 9748 2922
= 10925 14587
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
imp 9924 14592
imp 14593 89
imp 10923 14594
imp 14595 89
imp 14586 14596
imp 14597 89
imp 14598 10950
imp 14599 89
imp 14600 89
all 14601
imp 14602 89
imp 14603 3730
imp 14584 14604
imp 13892 14605
imp 14578 14606
all 14607
imp 10848 788
imp 10941 14609
all 14610
imp 13929 1709
imp 13931 882
imp 14613 89
imp 14612 14614
imp 14615 89
= 1 10926
imp 11012 14617
* 9867 142
= 11020 14619
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
imp 10078 14624
imp 14625 89
imp 11018 14626
imp 14627 89
imp 14618 14628
imp 14629 89
imp 14630 11045
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 3730
imp 14616 14636
imp 13931 14637
imp 14611 14638
all 14639
all 14640
imp 11036 3698
all 14642
imp 11036 2081
all 14644
imp 14645 89
imp 14645 1709
imp 14646 882
imp 14648 89
imp 14647 14649
imp 14650 89
imp 11096 3709
= 11103 3711
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
imp 10207 14657
imp 14658 89
imp 11101 14659
imp 14660 89
imp 14652 14661
imp 14662 89
imp 14663 11127
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 14668 3730
imp 14651 14669
imp 14646 14670
imp 14643 14671
all 14672
all 14673
all 14674
spec 3738 4010 4725
spec 14675 2929 14676
spec 14641 1251 14677
spec 14608 17 14678
spec 14575 1 14679
mp 14540 14680 4725
mp 13465 14681 4725
* 2811 2922
s 14683
= 695 14684
imp 14685 89
all 14686
imp 14687 89
* 1 14684
+ 14689 127
= 2929 14690
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
imp 14688 14695
imp 14696 89
= 11193 5421
imp 14698 89
all 14699
imp 14700 89
* 2828 2929
s 14702
= 7 14703
imp 14704 89
all 14705
imp 14706 89
* 1 14703
+ 14708 5
= 4010 14709
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
imp 14707 14714
imp 14715 89
= 1 2003
imp 13829 14717
imp 13832 788
imp 14719 89
imp 14718 14720
imp 14721 89
imp 14716 14722
imp 14701 14723
imp 10052 10912
imp 9756 14725
all 14726
spec 14727 1251 4725
spec 14724 17 14728
mp 14442 14729 4725
mp 14697 14730 4725
mp 14537 14682 14731
imp 13427 14569
imp 14701 14733
imp 2938 10955
imp 9756 14735
all 14736
spec 14737 1251 4725
spec 14734 1 14738
mp 14442 14739 4725
mp 13326 14740 4725
mp 14531 14732 14741
mp 13468 14511 14742
mp 13462 4725 14743
intro 14744
* 142 2929
= 184 4592
imp 14747 89
all 14748
imp 14749 89
imp 14750 11669
all 14751
all 14752
s 4590
* 14754 5
s 14755
= 5524 14756
imp 14757 89
all 14758
imp 14759 89
* 1 14756
+ 14761 753
= 17 14762
imp 14763 89
all 14764
imp 14765 89
imp 14766 89
imp 14760 14767
imp 14768 89
imp 14769 89
imp 14753 14770
imp 14771 89
imp 14772 89
imp 1165 14773
imp 14774 89
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
all 14779
imp 14780 89
= 4591 2713
imp 14782 89
all 14783
imp 14784 89
+ 2718 720
= 17 14786
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
imp 14785 14791
imp 14792 89
imp 14793 89
imp 13558 14794
imp 14795 89
imp 14796 89
imp 1165 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
= 184 2811
imp 14806 89
all 14807
imp 14808 89
imp 14809 11797
all 14810
all 14811
= 695 13025
imp 14813 89
all 14814
imp 14815 89
+ 13030 127
= 17 14817
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 14816 14822
imp 14823 89
imp 14824 89
imp 14812 14825
imp 14826 89
imp 14827 89
imp 1165 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
* 394 4010
= 1 14837
imp 14836 14838
imp 14805 14839
= 184 2828
imp 14841 89
all 14842
imp 14843 89
imp 14844 11922
all 14845
all 14846
imp 13072 89
imp 14847 14848
imp 14849 89
imp 14850 89
imp 1165 14851
imp 14852 89
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
= 1 5316
imp 14859 14860
imp 13623 14861
all 14862
imp 3814 12058
all 14864
all 14865
imp 14866 3830
imp 14867 89
imp 14868 89
imp 1165 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
= 1 5422
imp 14877 14878
imp 13651 14879
all 14880
all 14881
spec 3873 2929 4725
spec 14882 394 14883
spec 14863 142 14884
spec 14840 542 14885
mp 13531 14886 4725
mp 13699 4725 4725
intro 14888
intro 14889
mp 13703 13945 14890
intro 14891
dne 14892
mp 13464 14893 4725
subst 13697 753 593 14894 4725
mp 14781 14887 14895
subst 5882 542 14746 14896 13957
= 13482 13982
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
* 1286 10484
* 14746 378
* 3711 10651
= 14907 1
* 127 14746
* 17 14909
* 14837 1286
= 1 14911
= 14911 1
* 14746 1797
* 14837 1506
= 14915 1
* 127 2929
* 17 14917
* 142 14918
* 142 4010
* 127 14920
* 394 14921
= 14922 1
* 142 14917
* 17 14924
* 394 14920
* 127 14926
= 14927 268
= 14926 1
* 1506 2929
* 7198 1
* 142 1077
= 14931 14932
spec 7977 142 7978
spec 14933 2929 14934
* 1286 2929
* 3711 4010
* 1 4010
= 14937 14938
refl 14936
law 14940
subst 14939 1286 1506 13997 14941
= 1 14937
* 3711 1
* 394 1378
= 14944 14945
* 1504 1
* 542 59
= 14947 14948
all 14949
spec 86 142 4725
spec 14950 127 14951
spec 14946 2929 14952
subst 14943 14936 14924 14953 14941
subst 14929 14936 14930 14942 14954
subst 14929 14930 14909 14935 14955
refl 14925
law 14957
subst 14928 14924 14909 14956 14958
* 1792 14917
* 1503 1
* 127 1077
= 14961 14962
all 7973
spec 86 17 4725
spec 14964 142 14965
spec 14963 14917 14966
* 161 14917
* 865 14920
* 1 14920
= 14969 14970
spec 13995 17 13996
refl 14968
law 14973
subst 14971 161 1792 14972 14974
= 1 14969
* 865 1
* 394 268
= 14977 14978
spec 14950 17 14951
spec 14979 14917 14980
subst 14976 14968 14919 14981 14974
subst 14923 14968 14960 14975 14982
subst 14923 14960 14925 14967 14983
subst 14923 14925 14910 14959 14984
* 2929 1797
* 142 14986
* 4010 1506
* 394 14988
= 14989 1077
= 14988 1
* 17 10601
* 4010 142
* 127 14993
= 14994 268
= 5454 14938
spec 66 2929 4725
spec 14996 127 14997
refl 14992
law 14999
subst 14995 10601 14917 14998 15000
* 17 2929
* 15002 127
* 127 4010
* 15004 1
* 127 5454
= 15005 15006
spec 14964 2929 14965
spec 15007 127 15008
* 10484 127
* 10651 142
= 15011 7963
spec 14996 17 14997
refl 15010
law 15014
subst 15012 10484 15002 15013 15015
= 1 15011
* 10651 1
* 4010 268
= 15018 15019
* 5481 1
* 5315 59
= 15021 15022
all 15023
spec 86 2929 4725
spec 15024 17 15025
spec 15020 127 15026
subst 15017 15010 14986 15027 15015
subst 14991 15010 15003 15016 15028
subst 14991 15003 14992 15009 15029
subst 14991 14992 14918 15001 15030
refl 14987
law 15032
subst 14990 14986 14918 15031 15033
* 14837 1
* 394 5454
= 15035 15036
spec 14950 2929 14951
spec 15037 1797 15038
subst 14916 14987 14919 15034 15039
subst 14916 14919 14910 14985 15040
= 14911 15035
spec 7964 17 7965
refl 14906
law 15044
subst 15042 378 1797 15043 15045
subst 14913 14914 14910 15041 15046
subst 14912 14906 14910 15047 15045
* 1506 15002
* 7198 15004
= 15050 1
* 17 14746
* 127 15052
* 127 14837
* 142 15054
= 15055 1
* 1797 14746
* 1506 1
* 127 1378
= 15058 15059
spec 14964 127 14965
spec 15060 14746 15061
* 378 14746
* 1286 14837
* 1 14837
= 15064 15065
refl 15063
law 15067
subst 15066 378 1797 15043 15068
= 1 15064
* 1286 1
* 142 268
= 15071 15072
spec 7977 17 7978
spec 15073 14746 15074
subst 15070 15063 15053 15075 15068
subst 15056 15063 15057 15069 15076
subst 15056 15057 14910 15062 15077
* 142 15002
* 127 15079
* 394 15004
* 142 15081
= 15082 1378
= 15081 1
* 1792 2929
spec 14963 2929 14966
* 161 2929
* 865 4010
= 15088 14938
refl 15087
law 15090
subst 15089 161 1792 14972 15091
= 1 15088
spec 14979 2929 14980
subst 15093 15087 15079 15094 15091
subst 15084 15087 15085 15092 15095
subst 15084 15085 15052 15086 15096
refl 15080
law 15098
subst 15083 15079 15052 15097 15099
spec 14933 15002 14934
subst 15051 15080 15053 15100 15101
subst 15051 15053 14910 15078 15102
* 1506 10484
* 7198 10651
= 15105 14931
refl 15104
law 15107
subst 15106 10484 15002 15013 15108
* 1 10651
= 14907 15110
refl 14905
law 15112
subst 15111 1286 1506 13997 15113
subst 14908 15104 15049 15109 15114
subst 14908 15049 14910 15103 15115
subst 14908 14910 14906 15048 15116
* 5421 394
* 14006 15118
+ 15119 10831
= 13469 15120
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
+ 17 10981
* 5315 142
+ 15129 10739
= 15128 15130
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
+ 13495 10739
= 11684 15138
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
= 14116 14007
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
= 11813 13982
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
* 14006 17
+ 15160 10831
= 13482 15161
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
imp 15159 15168
imp 15152 15169
+ 394 11937
* 720 549
+ 15172 10924
= 15171 15173
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
+ 17 10924
= 11938 15181
imp 15182 89
all 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
+ 865 11937
* 15172 17
+ 15190 10924
= 15189 15191
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
all 15196
imp 15197 89
imp 15188 15198
imp 15180 15199
all 15200
+ 542 12073
+ 142 11019
= 15202 15203
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
+ 17 11019
= 12074 15211
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
+ 1024 12073
+ 161 11019
= 15219 15220
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15218 15227
imp 15210 15228
all 15229
all 15230
+ 394 12171
+ 142 11102
= 15232 15233
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
all 15238
imp 15239 89
+ 17 11102
= 12172 15241
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
+ 865 12171
+ 161 11102
= 15249 15250
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
all 15255
imp 15256 89
imp 15248 15257
imp 15240 15258
all 15259
all 15260
all 15261
spec 3926 4010 4725
spec 15262 5 15263
spec 15231 1286 15264
spec 15201 1 15265
spec 15170 10484 15266
mp 15145 15267 14487
+ 15118 10831
= 13469 15269
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
imp 14569 15276
imp 14550 15277
imp 13829 15278
imp 14543 15279
+ 17 11937
+ 10926 10924
= 15281 15282
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
imp 14603 15289
imp 14584 15290
imp 13890 15291
imp 14578 15292
all 15293
+ 17 12073
+ 11021 11019
= 15295 15296
imp 15297 89
all 15298
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
imp 14635 15303
imp 14616 15304
imp 13929 15305
imp 14611 15306
all 15307
all 15308
+ 17 12171
+ 865 11102
= 15310 15311
imp 15312 89
all 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
imp 14668 15318
imp 14651 15319
imp 14645 15320
imp 14643 15321
all 15322
all 15323
all 15324
spec 3944 4010 4725
spec 15325 2929 15326
spec 15309 1251 15327
spec 15294 17 15328
spec 15280 1 15329
mp 14540 15330 4725
mp 13464 15331 4725
mp 14537 15332 14731
mp 14531 15333 14741
mp 15137 15268 15334
subst 15127 59 59 7756 15335
subst 14904 14905 14906 15117 15336
subst 13504 14746 542 14897 15337
subst 13490 378 720 13494 15338
subst 13478 59 549 13481 15339
mp 13462 4725 15340
intro 15341
mp 13465 14745 15342
intro 15343
dne 15344
intro 15345
mp 13327 4725 4725
intro 15347
intro 15348
mp 13329 4725 15349
intro 15350
dne 15351
mp 13327 15346 15352
intro 15353
mp 13326 4725 4725
intro 15355
intro 15356
mp 13329 4725 15357
intro 15358
dne 15359
mp 13326 15354 15360
intro 15361
mp 13330 4725 4725
intro 15363
intro 15364
mp 13332 4725 15365
intro 15366
dne 15367
mp 13330 15362 15368
intro 15369
mp 13311 4725 4725
intro 15371
intro 15372
mp 13332 4725 15373
intro 15374
dne 15375
mp 13311 15370 15376
intro 15377
mp 13333 15378 4725
mp 13462 4725 15379
intro 15380
gen 15381
mp 13335 4725 15382
intro 15383
dne 15384
mp 13452 4725 15385
intro 15386
gen 15387
mp 13338 13442 15388
intro 15389
dne 15390
intro 15391
mp 13011 4725 4725
intro 15393
intro 15394
mp 13013 4725 15395
intro 15396
dne 15397
mp 13011 15392 15398
intro 15399
mp 13010 4725 4725
intro 15401
intro 15402
mp 13013 4725 15403
intro 15404
dne 15405
mp 13010 15400 15406
intro 15407
mp 13014 4725 4725
intro 15409
intro 15410
mp 13016 4725 15411
intro 15412
dne 15413
mp 13014 15408 15414
intro 15415
mp 12995 4725 4725
intro 15417
intro 15418
mp 13016 4725 15419
intro 15420
dne 15421
mp 12995 15416 15422
intro 15423
mp 13017 15424 4725
mp 13297 4725 15425
intro 15426
gen 15427
mp 13019 4725 15428
intro 15429
dne 15430
mp 13287 4725 15431
intro 15432
gen 15433
mp 13022 13277 15434
intro 15435
dne 15436
mp 12981 4725 15437
intro 15438
gen 15439
mp 12952 12971 15440
intro 15441
dne 15442
mp 12936 4725 15443
intro 15444
gen 15445
mp 12909 12928 15446
intro 15447
dne 15448
intro 15449
intro 15450
intro 15451
intro 15452
gen 15453
gen 15454
gen 15455
gen 15456
intro 15457
intro 15458
gen 15459
mp 12465 12893 15460
intro 15461
intro 15462
intro 15463
gen 15464
gen 15465
gen 15466
gen 15467
gen 15468
gen 15469
mp 4232 12364 15470
intro 15471
+ 7873 1022
= 4457 15473
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
+ 17 910
= 4345 15481
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
= 3711 1077
imp 807 3698
all 15490
imp 15491 2426
imp 15491 89
imp 15493 13466
imp 15494 89
imp 15492 15495
mp 15492 4725 4725
intro 15497
intro 15498
mp 15496 4725 15499
intro 15500
dne 15501
mp 15491 15502 4725
subst 971 17 127 15503 12855
refl 1286
law 15505
subst 15489 127 17 15504 15506
+ 14006 910
= 4436 15508
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
all 15513
imp 15514 89
mp 880 4725 4725
intro 15516
intro 15517
mp 885 4725 15518
intro 15519
dne 15520
imp 15491 879
imp 879 15491
imp 15523 89
imp 15522 15524
imp 807 788
imp 1039 15526
all 15527
= 1 3711
imp 1010 15529
= 1023 13495
imp 15531 89
all 15532
imp 15533 89
imp 15534 89
imp 1021 15535
imp 15536 89
imp 1017 15537
imp 15538 89
imp 15530 15539
imp 15540 89
imp 1039 3946
all 15542
imp 15543 1041
imp 1041 15543
imp 15545 89
imp 15544 15546
imp 15547 89
imp 15541 15548
imp 15528 15549
= 1 1504
imp 898 15551
= 911 3959
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
imp 909 15557
imp 15558 89
imp 905 15559
imp 15560 89
imp 15552 15561
imp 15562 89
imp 3410 929
imp 929 3410
imp 15565 89
imp 15564 15566
imp 15567 89
imp 15563 15568
imp 4573 15569
all 15570
imp 3987 2081
all 15572
imp 3958 3673
= 3971 378
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
imp 3969 15579
imp 15580 89
imp 3965 15581
imp 15582 89
imp 15574 15583
imp 15584 89
imp 8330 3989
imp 3989 8330
imp 15587 89
imp 15586 15588
imp 15589 89
imp 15585 15590
imp 15573 15591
all 15592
all 15593
spec 3696 394 4725
spec 15594 142 15595
spec 15571 127 15596
spec 15550 1 15597
mp 3948 15598 4725
mp 3722 15599 4725
mp 15522 4725 4725
intro 15601
intro 15602
mp 15525 15600 15603
intro 15604
dne 15605
mp 15491 15606 4725
mp 879 15521 15607
subst 991 5 1 15608 6046
imp 15541 15515
= 1 13495
imp 990 15611
= 993 14006
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
imp 409 15617
imp 15618 89
imp 255 15619
imp 15620 89
imp 15612 15621
imp 15622 89
+ 15172 268
= 1423 15624
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 15623 15631
all 15632
spec 1706 1286 4725
spec 15633 394 15634
spec 15610 1 15635
mp 3722 15636 4725
subst 15515 1 5 15609 15637
subst 15488 1286 161 15507 15638
intro 15639
mp 886 4725 4725
intro 15641
intro 15642
mp 3723 4725 15643
intro 15644
dne 15645
mp 886 15640 15646
intro 15647
mp 3722 4725 4725
intro 15649
intro 15650
mp 3723 4725 15651
intro 15652
dne 15653
mp 3722 15648 15654
intro 15655
mp 3724 15656 4725
mp 15480 4725 15657
intro 15658
gen 15659
mp 3726 4725 15660
intro 15661
dne 15662
intro 15663
intro 15664
intro 15665
intro 15666
gen 15667
gen 15668
gen 15669
gen 15670
gen 15671
mp 3945 15472 15672
intro 15673
+ 1286 1504
= 15675 3913
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
all 15680
imp 15681 89
+ 1286 863
= 3912 15683
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
+ 7873 4456
+ 3711 1022
= 15691 15692
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
+ 3711 4456
+ 17 1022
= 15700 15701
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
all 15706
imp 15707 89
= 15691 15701
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 15708 15715
imp 15699 15716
* 549 394
+ 15718 3176
= 15719 4437
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
+ 127 3176
= 15727 15481
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
= 15719 15481
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
all 15739
imp 15740 89
imp 15734 15741
imp 15726 15742
all 15743
+ 142 4549
+ 127 3970
= 15745 15746
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
= 15745 4694
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 4701 15760
imp 15753 15761
all 15762
all 15763
spec 1589 142 4725
spec 15764 163 15765
spec 15744 69 15766
spec 15717 70 15767
+ 542 4456
+ 394 1022
= 15769 15770
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
+ 899 4456
+ 1011 1022
= 15778 15779
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
all 15784
imp 15785 89
imp 15777 15786
+ 549 3176
= 15788 4437
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
+ 3959 3176
+ 378 910
= 15796 15797
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 15795 15804
all 15805
+ 161 4549
+ 378 3970
= 15807 15808
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 15753 15815
all 15816
all 15817
spec 3887 142 4725
spec 15818 127 15819
spec 15806 17 15820
spec 15787 5 15821
mp 3902 15822 4725
mp 15690 15768 15823
+ 127 1022
= 8682 15825
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
all 15830
imp 15831 89
+ 1792 4456
+ 1797 1022
= 15833 15834
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 15832 15841
= 8743 4437
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
+ 1787 3176
+ 1797 910
= 15850 15851
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
imp 15849 15858
all 15859
+ 1792 4549
+ 1797 3970
= 15861 15862
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 15753 15869
all 15870
all 15871
spec 3892 142 4725
spec 15872 5 15873
spec 15860 1 15874
spec 15842 17 15875
mp 3911 15876 4725
mp 15682 15824 15877
intro 15878
intro 15879
gen 15880
gen 15881
gen 15882
gen 15883
gen 15884
mp 3927 15674 15885
intro 15886
+ 12973 4456
+ 7198 1022
= 15888 15889
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
all 15894
imp 15895 89
* 542 378
+ 1503 15897
= 15898 1507
imp 15899 89
all 15900
imp 15901 89
spec 15894 69 4725
* 394 69
+ 1792 15904
* 394 70
+ 1797 15906
= 15905 15907
spec 15900 70 4725
= 15898 1
* 17 1450
+ 394 899
* 127 15912
= 15913 1
* 17 1451
+ 142 1504
* 127 15916
= 15917 1
* 1 1787
+ 15919 1797
* 542 163
+ 1506 15921
= 1 15922
= 15922 1
+ 1797 15919
+ 1506 1
+ 1 1506
= 15926 15927
spec 15 1797 4725
spec 15928 15919 15929
= 15922 15926
= 15921 1
* 1 17
* 394 15933
* 542 3867
= 15935 1
* 1 1011
* 5 1024
= 15938 59
= 863 5797
spec 66 394 4725
spec 15940 17 15941
refl 15937
law 15943
subst 15939 1011 1787 15942 15944
* 7795 17
* 3286 1
* 5 863
= 15947 15948
spec 85 394 7959
spec 15949 17 15950
* 1077 17
* 1504 127
= 15953 3781
spec 15940 1 15941
refl 15952
law 15956
subst 15954 1077 7795 15955 15957
= 1 15953
* 4456 1
* 549 59
= 15960 15961
all 15962
spec 86 394 4725
spec 15963 1 15964
spec 14949 17 15965
subst 15959 15952 15934 15966 15957
subst 15936 15952 15946 15958 15967
subst 15936 15946 15937 15951 15968
subst 15936 15937 15919 15945 15969
= 15921 863
= 268 3781
spec 66 17 4725
spec 15972 1 15973
refl 15906
law 15975
subst 15971 70 15933 15974 15976
subst 15932 15934 15919 15970 15977
refl 15907
law 15979
subst 15931 15906 15919 15978 15980
subst 15924 15925 15920 15930 15981
subst 15923 15907 15920 15982 15980
+ 7795 127
* 17 15984
+ 3286 142
* 127 15986
= 15987 1
* 17 7795
+ 15989 1797
* 127 3286
+ 15991 1506
= 15992 15927
= 15991 1
* 15933 394
* 3867 1
* 5 268
= 15996 15997
spec 85 17 7959
spec 15998 394 15999
* 70 394
* 163 542
= 16002 5797
refl 16001
law 16004
subst 16003 70 15933 15974 16005
= 1 16002
* 163 1
* 127 59
= 16008 16009
spec 14964 1 14965
spec 16010 394 16011
subst 16007 16001 15989 16012 16005
subst 15994 16001 15995 16006 16013
subst 15994 15995 15919 16000 16014
refl 15990
law 16016
subst 15993 15989 15919 16015 16017
+ 3286 1
* 127 16019
+ 15991 268
= 16020 16021
* 142 8
+ 1123 1378
= 16023 16024
all 16025
spec 74 17 4725
spec 16026 7795 16027
spec 16022 127 16028
subst 15988 15990 15920 16018 16029
= 15917 268
= 15916 1
+ 127 7795
+ 1 142
= 143 16034
spec 15 127 4725
spec 16035 7795 16036
= 15916 143
refl 1451
law 16039
subst 16038 1077 7795 15955 16040
subst 16032 16033 15984 16037 16041
refl 15915
law 16043
subst 16031 1451 15984 16042 16044
subst 15918 15985 15920 16030 16045
subst 15918 15920 15907 15983 16046
= 15913 268
refl 15911
law 16049
subst 16048 1450 1451 4725 16050
subst 15914 15915 15907 16047 16051
* 5 1787
+ 16053 1792
= 1 15913
+ 3566 142
* 17 16056
* 127 7019
= 16058 1
* 17 3566
+ 16060 1792
* 127 6880
+ 16062 1503
+ 1 1503
= 16063 16064
= 16062 1
* 7197 394
* 1797 1
* 17 268
= 16068 16069
all 16010
spec 86 5 4725
spec 16071 17 16072
spec 16070 394 16073
* 69 394
* 378 542
= 16076 5797
spec 15972 5 15973
refl 16075
law 16079
subst 16077 69 7197 16078 16080
= 1 16076
* 127 70
= 1755 16083
spec 14964 5 14965
spec 16084 394 16085
subst 16082 16075 16060 16086 16080
subst 16066 16075 16067 16081 16087
subst 16066 16067 16053 16074 16088
refl 16061
law 16090
subst 16065 16060 16053 16089 16091
+ 6880 1
* 127 16093
+ 16062 268
= 16094 16095
spec 16026 3566 16027
spec 16096 142 16097
subst 16059 16061 16054 16092 16098
= 15912 1
spec 5806 3566 5807
= 15912 2133
spec 15940 5 15941
refl 1450
law 16104
subst 16102 1095 3566 16103 16105
subst 16100 6285 16056 16101 16106
subst 16048 1450 16056 16107 16050
subst 15914 16057 16054 16099 16108
subst 16055 15911 16054 16109 16050
+ 1792 16053
+ 1503 1
= 16112 16064
spec 15 1792 4725
spec 16113 16053 16114
= 15898 16112
= 15897 1
* 394 7197
* 542 1797
= 16119 1
* 5 1011
* 17 1024
= 16122 70
refl 16121
law 16124
subst 16123 1011 1787 15942 16125
* 3566 17
* 6880 1
* 17 863
= 16128 16129
spec 16071 394 16072
spec 16130 17 16131
* 1095 17
* 899 127
= 16134 3781
refl 16133
law 16136
subst 16135 1095 3566 16103 16137
= 1 16134
* 899 1
* 542 70
= 16140 16141
spec 15963 5 15964
spec 16142 17 16143
subst 16139 16133 16118 16144 16137
subst 16120 16133 16127 16138 16145
subst 16120 16127 16121 16132 16146
subst 16120 16121 16053 16126 16147
= 15897 863
refl 15904
law 16150
subst 16149 69 7197 16078 16151
subst 16117 16118 16053 16148 16152
refl 15905
law 16154
subst 16116 15904 16053 16153 16155
subst 15910 16111 16054 16115 16156
subst 15910 16054 15911 16110 16157
subst 15910 15911 15907 16052 16158
mp 15908 15909 16159
intro 16160
mp 15902 15903 16161
intro 16162
mp 15896 4725 16163
intro 16164
gen 16165
mp 1454 4725 16166
intro 16167
dne 16168
mp 1514 4725 16169
intro 16170
gen 16171
mp 1457 4725 16172
intro 16173
dne 16174
intro 16175
gen 16176
gen 16177
gen 16178
gen 16179
mp 3893 15887 16180
intro 16181
+ 865 15897
= 16183 15683
imp 16184 89
all 16185
imp 16186 89
spec 15697 69 4725
+ 161 15904
+ 378 15906
= 16189 16190
spec 16185 70 4725
= 16183 1
* 1450 17
* 15912 127
= 16195 1
* 1451 17
* 15916 127
= 16198 1
+ 1286 15921
= 1 16200
= 16200 1
+ 1 15921
= 16200 16203
refl 16190
law 16205
subst 16204 378 1797 15043 16206
subst 16202 15907 15925 15981 16207
subst 16202 15925 15920 15930 16208
subst 16201 16190 15920 16209 16206
* 15984 17
* 15986 127
= 16212 1
+ 15946 378
* 3286 127
+ 16215 1286
= 16216 1
+ 15919 378
* 127 542
* 5 16219
+ 16220 1286
+ 16220 1
= 16221 16222
refl 16218
law 16224
subst 16223 378 1797 15043 16225
+ 1 1286
= 16216 16227
= 16215 1
subst 16229 15937 15919 15945 15951
refl 16214
law 16231
subst 16228 15946 15919 16230 16232
subst 16217 16218 15920 16226 16233
* 15986 1
+ 15947 1378
= 16235 16236
+ 14219 5
* 16238 1
* 14219 1
+ 16240 59
= 16239 16241
all 16242
spec 80 7795 4725
spec 16243 127 16244
spec 16237 17 16245
subst 16213 16214 15920 16234 16246
= 16198 3781
refl 16197
law 16249
subst 16248 1451 15984 16042 16250
subst 16199 16211 15920 16247 16251
subst 16199 15920 16190 16210 16252
= 16195 3781
refl 16194
law 16255
subst 16254 1450 1451 4725 16256
subst 16196 16197 16190 16253 16257
= 1 16195
* 16056 17
* 7019 127
= 16261 1
+ 16127 161
* 6880 127
+ 16264 865
= 16265 1
+ 16053 161
* 17 16219
+ 16268 865
+ 16268 1
= 16269 16270
refl 16267
law 16272
subst 16271 161 1792 14972 16273
+ 1 865
= 16265 16275
= 16264 1
subst 16277 16121 16053 16126 16132
refl 16263
law 16279
subst 16276 16127 16053 16278 16280
subst 16266 16267 16054 16274 16281
* 7019 1
+ 16128 1077
= 16283 16284
+ 7014 5
* 16286 1
* 7014 1
+ 16288 59
= 16287 16289
all 16290
spec 80 3566 4725
spec 16291 142 16292
spec 16285 17 16293
subst 16262 16263 16054 16282 16294
subst 16254 1450 16056 16107 16256
subst 16196 16260 16054 16295 16296
subst 16259 16194 16054 16297 16256
+ 1 15897
= 16183 16299
refl 16189
law 16301
subst 16300 161 1792 14972 16302
subst 16193 15905 16111 16156 16303
subst 16193 16111 16054 16115 16304
subst 16193 16054 16194 16298 16305
subst 16193 16194 16190 16258 16306
mp 16191 16192 16307
intro 16308
mp 16187 16188 16309
intro 16310
mp 15699 4725 16311
intro 16312
gen 16313
mp 1454 4725 16314
intro 16315
dne 16316
mp 15690 4725 16317
intro 16318
gen 16319
mp 1457 4725 16320
intro 16321
dne 16322
intro 16323
gen 16324
gen 16325
gen 16326
gen 16327
mp 3888 16182 16328
intro 16329
s 12973
+ 16331 1
= 16332 1291
imp 16333 89
all 16334
imp 16335 89
+ 1296 12973
= 17 16337
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
imp 16336 16342
imp 16343 89
imp 16344 89
imp 3855 16345
imp 16346 89
imp 16347 89
imp 1165 16348
imp 16349 89
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
= 184 4590
imp 16357 89
all 16358
imp 16359 89
imp 16360 4284
all 16361
all 16362
s 1305
* 16364 5
s 16365
= 592 16366
imp 16367 89
all 16368
imp 16369 89
* 1 16366
+ 16371 142
= 17 16372
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
imp 16370 16377
imp 16378 89
imp 16379 89
imp 16363 16380
imp 16381 89
imp 16382 89
imp 1165 16383
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
= 695 16366
imp 16392 89
all 16393
imp 16394 89
+ 16371 127
= 17 16396
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
imp 16395 16401
imp 16402 89
imp 16403 89
imp 16363 16404
imp 16405 89
imp 16406 89
imp 1165 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
all 16413
imp 16414 89
imp 16415 119
imp 16391 16416
imp 12368 4369
all 16418
all 16419
imp 12441 89
imp 16420 16421
imp 16422 89
imp 16423 89
imp 1165 16424
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
all 16430
imp 16431 89
= 695 12374
imp 16433 89
all 16434
imp 16435 89
+ 12379 127
= 17 16437
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
imp 16436 16442
imp 16443 89
imp 16444 89
imp 16420 16445
imp 16446 89
imp 16447 89
imp 1165 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
all 16454
imp 16455 89
imp 16456 119
imp 16432 16457
all 16458
imp 2602 4515
all 16460
all 16461
imp 16462 3461
imp 16463 89
imp 16464 89
imp 1165 16465
imp 16466 89
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
imp 16462 3433
imp 16474 89
imp 16475 89
imp 1165 16476
imp 16477 89
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
all 16482
imp 16483 89
imp 16484 119
imp 16473 16485
all 16486
all 16487
spec 3808 127 4725
spec 16488 183 16489
spec 16459 1 16490
spec 16417 3867 16491
mp 3866 16492 4725
imp 4468 4191
imp 16494 89
imp 16495 89
imp 1165 16496
imp 16497 89
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
all 16502
imp 16503 89
s 7014
+ 16505 1
= 16506 16366
imp 16507 89
all 16508
imp 16509 89
+ 16371 7014
= 17 16511
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
imp 16510 16516
imp 16517 89
imp 16518 89
imp 16363 16519
imp 16520 89
imp 16521 89
imp 1165 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
imp 16504 16530
imp 713 4369
all 16532
all 16533
imp 16534 3514
imp 16535 89
imp 16536 89
imp 1165 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 2536 4369
all 16546
all 16547
* 127 720
s 16549
+ 16550 1
= 16551 1950
imp 16552 89
all 16553
imp 16554 89
+ 1955 16549
= 17 16556
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
imp 16555 16561
imp 16562 89
imp 16563 89
imp 16548 16564
imp 16565 89
imp 16566 89
imp 1165 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16545 16575
all 16576
spec 3659 127 4725
spec 16577 17 16578
spec 16531 5 16579
mp 3803 16580 4725
mp 16356 16493 16581
intro 16582
intro 16583
gen 16584
gen 16585
gen 16586
gen 16587
mp 3874 16330 16588
intro 16589
+ 1948 1
= 16591 1291
imp 16592 89
all 16593
imp 16594 89
+ 1296 591
= 17 16596
imp 16597 89
all 16598
imp 16599 89
imp 16600 89
imp 16595 16601
imp 16602 89
imp 16603 89
imp 3817 16604
imp 16605 89
imp 16606 89
imp 3335 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 16360 8337
all 16616
all 16617
imp 16618 16380
imp 16619 89
imp 16620 89
imp 3335 16621
imp 16622 89
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
imp 16618 16404
imp 16630 89
imp 16631 89
imp 3335 16632
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
all 16638
imp 16639 89
imp 16640 119
imp 16629 16641
imp 12368 8369
all 16643
all 16644
imp 16645 16421
imp 16646 89
imp 16647 89
imp 3335 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
all 16654
imp 16655 89
imp 16645 16445
imp 16657 89
imp 16658 89
imp 3335 16659
imp 16660 89
imp 16661 89
all 16662
imp 16663 89
imp 16664 89
all 16665
imp 16666 89
imp 16667 119
imp 16656 16668
all 16669
imp 2602 8407
all 16671
all 16672
imp 16673 3461
imp 16674 89
imp 16675 89
imp 3335 16676
imp 16677 89
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
all 16682
imp 16683 89
imp 16673 3433
imp 16685 89
imp 16686 89
imp 3335 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16695 119
imp 16684 16696
all 16697
all 16698
spec 3477 127 4725
spec 16699 183 16700
spec 16670 1 16701
spec 16642 6 16702
mp 3841 16703 4725
imp 2610 8337
all 16705
all 16706
imp 16707 4191
imp 16708 89
imp 16709 89
imp 3335 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
= 3531 16366
imp 16719 89
all 16720
imp 16721 89
+ 16371 313
= 17 16723
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
imp 16722 16728
imp 16729 89
imp 16730 89
imp 16618 16731
imp 16732 89
imp 16733 89
imp 3335 16734
imp 16735 89
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
all 16740
imp 16741 89
imp 3700 16742
imp 16718 16743
imp 713 8369
all 16745
all 16746
imp 16747 3514
imp 16748 89
imp 16749 89
imp 3335 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 2536 8369
all 16759
all 16760
imp 16761 3544
imp 16762 89
imp 16763 89
imp 3335 16764
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
imp 809 16772
imp 16758 16773
all 16774
spec 3559 127 4725
spec 16775 17 16776
spec 16744 5 16777
mp 3472 16778 4725
mp 3132 16779 4725
mp 16615 16704 16780
intro 16781
mp 3842 4725 16782
= 592 1291
imp 16784 89
all 16785
imp 16786 89
+ 1296 142
= 17 16788
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
imp 16787 16793
imp 16794 89
imp 16795 89
imp 3817 16796
imp 16797 89
imp 16798 89
imp 3335 16799
imp 16800 89
imp 16801 89
all 16802
imp 16803 89
imp 16804 89
all 16805
imp 16806 89
spec 16642 5 16702
mp 3841 16808 4725
imp 3700 89
imp 16810 16640
imp 16718 16811
imp 16761 3397
imp 16813 89
imp 16814 89
imp 3335 16815
imp 16816 89
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
imp 811 16823
imp 16758 16824
all 16825
spec 3529 127 4725
spec 16826 17 16827
spec 16812 5 16828
mp 3472 16829 4725
mp 3446 16830 4725
mp 16807 16809 16831
intro 16832
mp 3843 16783 16833
intro 16834
intro 16835
intro 16836
gen 16837
gen 16838
gen 16839
gen 16840
mp 3852 16590 16841
intro 16842
imp 3855 16796
imp 16844 89
imp 16845 89
imp 1165 16846
imp 16847 89
imp 16848 89
all 16849
imp 16850 89
imp 16851 89
all 16852
imp 16853 89
imp 3866 119
imp 16854 16855
all 16856
all 16857
imp 3807 16858
all 16859
imp 8470 8534
imp 16861 89
imp 16862 89
imp 1165 16863
imp 16864 89
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
all 16869
imp 16870 89
imp 8481 119
imp 16871 16872
all 16873
all 16874
ind 3807
mp 8481 8484 4725
subst 792 1 51 16877 7516
spec 8482 5 8483
mp 16871 16879 4725
subst 1671 51 1 16878 16880
intro 16881
intro 16882
gen 16883
gen 16884
mp 16875 16876 16885
= 17 7963
imp 16887 89
imp 16504 16888
imp 16889 89
imp 16890 89
all 16891
imp 4372 6081
imp 16893 89
imp 16894 89
imp 1165 16895
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 16900 89
all 16901
imp 16902 89
imp 16903 7797
imp 16904 89
imp 16905 89
all 16906
imp 16907 89
imp 16415 16908
imp 16548 3397
imp 16910 89
imp 16911 89
imp 1165 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
imp 16484 7817
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
imp 16920 16925
all 16926
spec 3791 127 4725
spec 16927 17 16928
spec 16909 5 16929
mp 16854 16930 4725
= 17 7795
imp 16932 89
imp 16903 16933
imp 16934 89
imp 16935 89
all 16936
imp 7366 7817
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 16456 16942
spec 7860 127 7861
spec 16943 5 16944
mp 16391 16945 4725
= 127 17
= 6880 1
mp 16932 4725 4725
intro 16949
intro 16950
mp 16934 4725 16951
intro 16952
dne 16953
subst 971 17 7795 16954 12855
= 6880 5797
imp 4372 4667
imp 16957 89
imp 16958 89
imp 1165 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
all 16965
imp 16966 89
imp 7366 1671
imp 4663 16968
imp 4967 8411
imp 16970 89
imp 16971 89
imp 1165 16972
imp 16973 89
imp 16974 89
all 16975
imp 16976 89
imp 16977 89
all 16978
imp 16979 89
imp 4967 5167
imp 16981 89
imp 16982 89
imp 1165 16983
imp 16984 89
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 16991 119
imp 16980 16992
all 16993
spec 16994 5 4725
spec 16969 1 16995
= 127 3566
imp 16997 89
imp 16967 16998
mp 16967 4725 4725
intro 17000
intro 17001
mp 16999 4725 17002
intro 17003
dne 17004
mp 16967 16996 17005
mp 16903 4725 4725
intro 17007
intro 17008
mp 16934 4725 17009
intro 17010
dne 17011
mp 16903 17006 17012
refl 3566
law 17014
subst 16956 5 1 17013 17015
subst 16948 7795 17 16955 17016
mp 16997 4725 4725
intro 17018
intro 17019
mp 16999 4725 17020
intro 17021
dne 17022
subst 12722 3566 17 17017 17023
mp 16947 4725 17024
intro 17025
gen 17026
mp 16937 16946 17027
intro 17028
dne 17029
mp 37 4725 17030
intro 17031
gen 17032
mp 16892 16931 17033
intro 17034
dne 17035
intro 17036
intro 17037
gen 17038
gen 17039
intro 17040
gen 17041
mp 16860 16886 17042
gen 17043
mp 3809 16843 17044
intro 17045
imp 16892 89
= 127 7795
imp 17048 89
imp 16903 17049
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
* 593 17
s 17055
= 7 17056
imp 17057 89
all 17058
imp 17059 89
* 1 17056
+ 17061 5
= 127 17062
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
imp 17060 17067
imp 17068 89
imp 17069 89
all 17070
= 394 348
imp 17072 89
all 17073
imp 17074 89
imp 17075 89
imp 337 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
all 17081
spec 365 5 4725
spec 17082 1 17083
spec 363 127 17084
= 142 5797
imp 17086 89
imp 7366 17087
imp 17088 89
imp 17089 89
all 17090
imp 17091 89
spec 17090 1 4725
= 142 1158
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
imp 1156 17098
imp 17099 89
= 542 348
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
imp 337 17105
imp 17106 89
= 542 4276
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
imp 4275 17112
imp 17113 89
imp 17107 17114
imp 2610 17115
all 17116
all 17117
= 184 1983
imp 17119 89
all 17120
imp 17121 89
+ 1988 17
= 142 17123
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
imp 17122 17128
imp 17129 89
imp 17130 89
imp 17118 17131
imp 17132 89
imp 17133 89
imp 17100 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
spec 16901 17 4725
s 12792
= 1150 17141
imp 17142 89
all 17143
imp 17144 89
* 1 17141
+ 17146 51
= 127 17147
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
imp 17145 17152
imp 17153 89
* 3289 142
s 17155
= 3753 17156
imp 17157 89
all 17158
imp 17159 89
* 1 17156
+ 17161 3751
= 394 17162
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
imp 17160 17167
imp 17168 89
imp 777 17169
imp 2602 17170
all 17171
all 17172
imp 17173 17070
imp 17174 89
imp 17175 89
imp 17154 17176
imp 17177 89
spec 17137 5 4725
mp 17154 4725 4725
= 695 4590
imp 17181 89
all 17182
imp 17183 89
= 7 414
imp 17185 89
all 17186
imp 17187 89
* 1 414
+ 17189 5
= 542 17190
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
imp 17188 17195
imp 17196 89
* 1186 394
s 17198
= 4271 17199
imp 17200 89
all 17201
imp 17202 89
* 1 17199
+ 17204 4269
= 542 17205
imp 17206 89
all 17207
imp 17208 89
imp 17209 89
imp 17203 17210
imp 17211 89
imp 17197 17212
imp 17184 17213
* 3289 542
s 17215
= 4356 17216
imp 17217 89
all 17218
imp 17219 89
* 1 17216
+ 17221 4354
= 549 17222
imp 17223 89
all 17224
imp 17225 89
imp 17226 89
imp 17220 17227
imp 17228 89
imp 558 17229
imp 12368 17230
all 17231
spec 17232 5 4725
spec 17214 1 17233
= 2174 3810
imp 17235 89
all 17236
imp 17237 89
= 2356 5
imp 17239 89
all 17240
imp 17241 89
imp 17242 2413
imp 2354 17243
= 592 17
imp 17245 89
all 17246
imp 17247 89
= 592 5
imp 17249 89
all 17250
imp 17251 89
imp 123 17252
imp 17248 17253
all 17254
spec 140 6 4725
spec 17255 542 17256
spec 17244 1305 17257
mp 2602 17258 4725
spec 117 542 4725
mp 17238 17259 17260
mp 3814 17234 17261
mp 777 17262 4725
intro 17263
intro 17264
gen 17265
gen 17266
mp 17173 4725 17267
mp 17069 17268 4725
intro 17269
mp 17175 17180 17270
intro 17271
mp 17178 17179 17272
intro 17273
mp 17139 17140 17274
intro 17275
mp 16903 4725 17276
* 1289 17
s 17278
= 3288 17279
imp 17280 89
all 17281
imp 17282 89
* 1 17279
+ 17284 3286
= 127 17285
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
imp 17283 17290
imp 17291 89
= 592 17279
imp 17293 89
all 17294
imp 17295 89
+ 17284 142
= 127 17297
imp 17298 89
all 17299
imp 17300 89
imp 17301 89
imp 17296 17302
imp 17303 89
* 16364 127
s 17305
= 4055 17306
imp 17307 89
all 17308
imp 17309 89
* 1 17306
+ 17311 394
= 142 17312
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
imp 17310 17317
imp 17318 89
= 7 17306
imp 17320 89
all 17321
imp 17322 89
+ 17311 5
= 142 17324
imp 17325 89
all 17326
imp 17327 89
imp 17328 89
imp 17323 17329
imp 17330 89
imp 17331 12722
imp 17319 17332
* 12372 142
s 17334
= 184 17335
imp 17336 89
all 17337
imp 17338 89
* 1 17335
+ 17340 17
= 394 17341
imp 17342 89
all 17343
imp 17344 89
imp 17345 89
imp 17339 17346
imp 17347 89
= 7 17335
imp 17349 89
all 17350
imp 17351 89
+ 17340 5
= 394 17353
imp 17354 89
all 17355
imp 17356 89
imp 17357 89
imp 17352 17358
imp 17359 89
imp 17360 119
imp 17348 17361
all 17362
= 184 414
imp 17364 89
all 17365
imp 17366 89
+ 17189 17
= 542 17368
imp 17369 89
all 17370
imp 17371 89
imp 17372 89
imp 17367 17373
imp 17374 89
imp 17197 119
imp 17375 17376
all 17377
all 17378
= 549 492
imp 17380 89
all 17381
imp 17382 89
imp 17383 89
imp 490 17384
imp 17385 89
= 549 647
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
imp 646 17391
imp 17392 89
imp 17393 119
imp 17386 17394
all 17395
all 17396
all 17397
spec 660 17 4725
spec 17398 5 17399
spec 17379 591 17400
spec 17363 127 17401
spec 17333 7795 17402
mp 17304 17403 4725
= 4055 593
imp 17405 89
all 17406
imp 17407 89
= 4027 1305
imp 17409 89
all 17410
imp 17411 89
* 1305 127
s 17413
= 7 17414
imp 17415 89
all 17416
imp 17417 89
* 1 17414
+ 17419 5
= 142 17420
imp 17421 89
all 17422
imp 17423 89
imp 17424 89
imp 17418 17425
imp 17426 89
= 3600 17306
imp 17428 89
all 17429
imp 17430 89
+ 17311 3598
= 142 17432
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
imp 17431 17437
imp 17438 89
imp 17427 17439
imp 17412 17440
imp 3814 17170
all 17442
spec 17443 142 4725
spec 17441 1 17444
spec 107 591 4725
mp 17408 17445 17446
mp 17069 17447 4725
mp 17292 17404 17448
mp 17048 17277 17449
intro 17450
mp 17051 17093 17451
intro 17452
mp 17092 4725 17453
intro 17454
gen 17455
mp 17071 17085 17456
intro 17457
dne 17458
intro 17459
mp 1963 4725 4725
intro 17461
intro 17462
mp 3740 4725 17463
intro 17464
dne 17465
mp 1963 17460 17466
intro 17467
mp 3630 4725 4725
intro 17469
intro 17470
mp 3740 4725 17471
intro 17472
dne 17473
mp 3630 17468 17474
intro 17475
mp 3741 4725 4725
intro 17477
intro 17478
mp 3743 4725 17479
intro 17480
dne 17481
mp 3741 17476 17482
intro 17483
mp 1165 4725 4725
intro 17485
intro 17486
mp 3743 4725 17487
intro 17488
dne 17489
mp 1165 17484 17490
intro 17491
mp 3744 17492 4725
mp 17054 4725 17493
intro 17494
gen 17495
mp 3746 4725 17496
intro 17497
dne 17498
mp 17047 4725 17499
intro 17500
gen 17501
mp 3749 4725 17502
intro 17503
dne 17504
intro 17505
gen 17506
gen 17507
gen 17508
mp 3792 17046 17509
intro 17510
imp 882 89
imp 13466 17512
imp 17513 89
mp 15494 4725 4725
intro 17515
intro 17516
mp 15496 4725 17517
intro 17518
dne 17519
mp 15493 17520 4725
mp 13466 4725 17521
mp 883 4725 4725
intro 17523
intro 17524
mp 885 4725 17525
intro 17526
dne 17527
mp 15523 4725 4725
intro 17529
intro 17530
mp 15525 15600 17531
intro 17532
dne 17533
mp 879 17534 4725
mp 15491 4725 17535
intro 17536
mp 881 17528 17537
mp 882 17522 17538
intro 17539
intro 17540
mp 886 17541 15646
intro 17542
mp 3722 17543 15654
intro 17544
mp 3724 17545 4725
mp 17514 4725 17546
intro 17547
gen 17548
mp 3726 4725 17549
intro 17550
dne 17551
intro 17552
intro 17553
intro 17554
intro 17555
gen 17556
gen 17557
gen 17558
gen 17559
gen 17560
mp 3739 17511 17561
intro 17562
imp 298 3698
all 17564
spec 2072 1 4725
spec 2071 127 17566
imp 2096 3698
all 17568
+ 1286 1095
= 17570 1570
imp 17571 89
all 17572
imp 17573 89
imp 17574 89
all 17575
imp 17576 89
+ 3711 1504
= 17578 3904
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
= 59 3711
imp 17586 89
all 17587
imp 17588 89
imp 17589 3946
all 17590
imp 298 3946
all 17592
imp 17591 17593
imp 17585 17594
= 4457 15701
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
imp 446 15526
all 17603
imp 298 15526
all 17605
imp 17604 17606
imp 17602 17607
all 17608
spec 3671 127 4725
spec 17609 69 17610
spec 17595 1 17611
+ 1286 1077
= 4248 17613
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
all 17618
imp 17619 89
+ 127 863
= 3928 17621
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
all 17626
imp 17627 89
imp 3911 17628
= 8384 15825
imp 17630 89
all 17631
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 17602 17636
all 17637
spec 1398 127 4725
spec 17638 1 17639
spec 17629 69 17640
= 1 378
imp 1066 17642
= 1078 1286
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
imp 1076 17648
imp 17649 89
imp 1072 17650
imp 17651 89
imp 17643 17652
imp 17653 89
+ 3711 863
= 3928 17655
imp 17656 89
all 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
imp 17654 17662
imp 990 3709
= 993 3711
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
imp 409 17669
imp 17670 89
imp 255 17671
imp 17672 89
imp 17664 17673
imp 17674 89
+ 13495 268
= 1423 17676
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
imp 17675 17683
all 17684
spec 1706 69 4725
spec 17685 127 17686
spec 17663 1 17687
mp 3686 17688 4725
mp 17620 17641 17689
mp 17577 17612 17690
imp 527 3698
all 17692
imp 446 3698
all 17694
imp 17695 89
imp 17693 17696
imp 17697 89
imp 17569 17698
imp 17698 17569
imp 17700 89
imp 17699 17701
imp 17589 877
all 17703
imp 2075 89
imp 1851 17705
imp 17706 89
imp 17704 17707
imp 17707 17704
imp 17709 89
imp 17708 17710
imp 17711 89
= 59 1024
imp 17713 89
all 17714
imp 17715 89
imp 17716 877
all 17717
imp 2123 2099
imp 17719 89
imp 17718 17720
imp 17720 17718
imp 17722 89
imp 17721 17723
imp 17724 89
all 17725
spec 2108 17 4725
spec 17726 5 17727
spec 17712 127 17728
mp 17700 4725 4725
intro 17730
intro 17731
mp 17702 17729 17732
intro 17733
dne 17734
imp 2123 17593
spec 2072 127 4725
spec 17736 17 17737
mp 3132 17738 4725
mp 17693 4725 17739
spec 17736 5 17737
mp 791 17741 4725
mp 17695 17740 17742
intro 17743
mp 17698 17735 17744
mp 17569 17691 17745
mp 17565 17567 17746
intro 17747
mp 3687 4725 17748
imp 2075 2083
spec 2072 5 4725
spec 17750 127 17751
= 70 378
imp 17753 89
all 17754
imp 17755 89
= 268 1286
imp 17757 89
all 17758
imp 17759 89
imp 17704 2075
imp 17760 17761
= 1378 17
imp 17763 89
all 17764
imp 17765 89
imp 1814 1851
imp 17766 17767
all 17768
spec 2079 5 4725
spec 17769 69 17770
spec 17762 127 17771
= 7197 69
spec 17754 17 4725
refl 69
law 17775
subst 17642 69 7197 16078 17776
mp 17773 17774 17777
intro 17778
mp 17756 17772 17779
imp 446 3946
all 17781
imp 17782 17593
imp 3911 17783
spec 17609 1 17610
spec 17784 69 17785
mp 17620 17786 17689
spec 17736 1 17737
mp 1851 17788 4725
mp 17565 17787 17789
mp 17569 17780 17790
mp 17695 17752 17791
intro 17792
mp 3688 17749 17793
intro 17794
intro 17795
intro 17796
gen 17797
gen 17798
gen 17799
gen 17800
mp 3697 17563 17801
intro 17802
spec 17692 1 4725
+ 142 69
+ 0 70
= 17805 17806
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
spec 1437 1 4725
spec 1436 17 17814
+ 127 69
= 17816 17806
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
+ 127 70
= 17805 17824
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
all 17829
imp 17830 89
+ 394 163
= 17832 1696
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
+ 142 163
= 17840 3501
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
= 17832 3501
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
all 17852
imp 17853 89
imp 17847 17854
imp 17839 17855
+ 542 1123
= 17857 1388
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
all 17862
imp 17863 89
= 17857 1379
imp 17865 89
all 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 1386 17871
imp 17864 17872
all 17873
spec 1589 1 4725
spec 1588 17 17875
spec 17874 5 17876
spec 17856 0 17877
= 17816 1522
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
imp 17847 1703
spec 1398 1 4725
spec 1397 5 17887
spec 17886 17 17888
+ 142 1077
= 1569 17890
imp 17891 89
all 17892
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
= 70 394
imp 17898 89
all 17899
imp 17900 89
= 15916 3904
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
all 17906
imp 17907 89
imp 17908 17847
imp 17901 17909
= 268 542
imp 17911 89
all 17912
imp 17913 89
imp 17602 1386
imp 17914 17915
all 17916
spec 1599 1 4725
spec 1598 127 17918
spec 17917 5 17919
spec 17910 17 17920
mp 527 17921 4725
= 3894 3904
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
+ 394 863
= 3928 17930
imp 17931 89
all 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
imp 17929 17937
spec 17638 17 17639
spec 17938 5 17939
mp 1458 17940 4725
mp 17897 17922 17941
mp 17885 17889 17942
mp 17831 17878 17943
spec 1470 1 4725
spec 1469 5 17945
mp 298 17946 4725
mp 17823 17944 17947
mp 17813 17815 17948
mp 446 17804 17949
mp 527 17950 4725
intro 17951
intro 17952
gen 17953
intro 17954
intro 17955
gen 17956
gen 17957
gen 17958
mp 3672 17803 17959
intro 17960
imp 3750 89
all 17962
imp 17963 89
imp 3663 17964
all 17965
imp 3320 89
all 17967
imp 17968 89
ind 3663
spec 17967 51 4725
spec 3596 1 4725
mp 3596 17971 17972
intro 17973
mp 17969 17970 17974
imp 3866 89
all 17976
imp 17977 89
spec 17976 15933 4725
s 16219
+ 17980 1
= 17981 1291
imp 17982 89
all 17983
imp 17984 89
+ 1296 16219
= 17 17986
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
imp 17985 17991
imp 17992 89
imp 17993 89
imp 3855 17994
imp 17995 89
imp 17996 89
imp 1165 17997
imp 17998 89
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
all 18003
imp 18004 89
imp 3780 18005
= 16506 1950
imp 18007 89
all 18008
imp 18009 89
+ 1955 7014
= 17 18011
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
imp 18010 18016
imp 18017 89
imp 18018 89
imp 7590 18019
imp 18020 89
imp 18021 89
imp 1165 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
imp 4298 18030
all 18031
spec 3659 17 4725
spec 18032 5 18033
spec 18006 1 18034
mp 3627 18035 4725
mp 3656 17979 18036
intro 18037
mp 17978 4725 18038
intro 18039
gen 18040
mp 3662 4725 18041
intro 18042
dne 18043
intro 18044
gen 18045
mp 17966 17975 18046
gen 18047
mp 3665 17961 18048
intro 18049
s 13279
+ 18051 1
= 18052 16366
imp 18053 89
all 18054
imp 18055 89
+ 16371 13279
= 17 18057
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
imp 18056 18062
imp 18063 89
imp 18064 89
imp 16363 18065
imp 18066 89
imp 18067 89
imp 1165 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
imp 2706 355
imp 16360 18077
all 18078
all 18079
imp 18080 89
imp 18064 18081
imp 18082 89
imp 18083 89
all 18084
imp 18085 89
imp 18086 89
all 18087
imp 558 355
imp 12368 18089
all 18090
all 18091
imp 18092 89
imp 16444 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
= 753 722
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
imp 719 18106
imp 18107 89
imp 18108 355
imp 713 18109
all 18110
all 18111
imp 18112 89
imp 709 18113
imp 18114 89
imp 18115 89
all 18116
imp 18117 89
imp 18118 89
all 18119
imp 18120 89
all 18121
all 18122
spec 745 5 4725
spec 18123 1 18124
spec 743 313 18125
spec 18101 1792 18126
s 13289
+ 18128 1
= 18129 12374
imp 18130 89
all 18131
imp 18132 89
+ 12379 13289
= 17 18134
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
imp 18133 18139
imp 18140 89
imp 18141 89
imp 16420 18142
imp 18143 89
imp 18144 89
imp 1165 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
all 18151
imp 18152 89
imp 14750 4515
all 18154
all 18155
s 13444
+ 18157 1
= 18158 14756
imp 18159 89
all 18160
imp 18161 89
+ 14761 13444
= 17 18163
imp 18164 89
all 18165
imp 18166 89
imp 18167 89
imp 18162 18168
imp 18169 89
imp 18170 89
imp 18156 18171
imp 18172 89
imp 18173 89
imp 1165 18174
imp 18175 89
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
all 18180
imp 18181 89
= 127 1158
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
imp 1156 18187
imp 18188 89
= 394 4361
imp 18190 89
all 18191
imp 18192 89
imp 18193 89
imp 4360 18194
imp 18195 89
imp 17078 18196
imp 12368 18197
all 18198
all 18199
= 127 18134
imp 18201 89
all 18202
imp 18203 89
imp 18204 89
imp 18133 18205
imp 18206 89
imp 18207 89
imp 18200 18208
imp 18209 89
imp 18210 89
imp 18189 18211
imp 18212 89
imp 18213 89
all 18214
imp 18215 89
spec 18180 5 4725
spec 18214 1 4725
* 51 127
s 18219
= 1150 18220
imp 18221 89
all 18222
imp 18223 89
* 1 18220
+ 18225 51
= 142 18226
imp 18227 89
all 18228
imp 18229 89
imp 18230 89
imp 18224 18231
imp 18232 89
= 246 1305
imp 18234 89
all 18235
imp 18236 89
= 246 3810
imp 18238 89
all 18239
imp 18240 89
* 51 142
s 18242
= 7 18243
imp 18244 89
all 18245
imp 18246 89
* 1 18243
+ 18248 5
= 394 18249
imp 18250 89
all 18251
imp 18252 89
imp 18253 89
imp 18247 18254
imp 18255 89
= 7 17141
imp 18257 89
all 18258
imp 18259 89
+ 17146 5
= 127 18261
imp 18262 89
all 18263
imp 18264 89
imp 18265 89
imp 18260 18266
imp 18267 89
imp 18256 18268
imp 18241 18269
spec 18079 0 4725
spec 18270 51 18271
spec 250 394 4725
mp 18237 18272 18273
mp 18233 18274 4725
mp 1165 4725 18275
= 5 549
imp 18277 89
* 3289 394
s 18279
= 4271 18280
imp 18281 89
all 18282
imp 18283 89
* 1 18280
+ 18285 4269
= 542 18286
imp 18287 89
all 18288
imp 18289 89
imp 18290 89
imp 18284 18291
imp 18292 89
+ 3289 1
= 18294 4590
imp 18295 89
all 18296
imp 18297 89
= 3531 2711
imp 18299 89
all 18300
imp 18301 89
* 1186 542
s 18303
= 7 18304
imp 18305 89
all 18306
imp 18307 89
* 1 18304
+ 18309 5
= 549 18310
imp 18311 89
all 18312
imp 18313 89
imp 18314 89
imp 18308 18315
imp 18316 89
= 7 1188
imp 18318 89
all 18319
imp 18320 89
+ 1193 5
= 394 18322
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
imp 18321 18327
imp 18328 89
imp 18317 18329
imp 18302 18330
* 1 720
imp 729 2706
imp 14750 18333
all 18334
spec 18335 6 4725
spec 18331 18332 18336
= 3531 6
imp 18338 89
all 18339
imp 18340 89
imp 2413 18341
spec 190 6 4725
spec 18342 549 18343
mp 2610 18344 4725
mp 18298 18337 18345
= 695 753
imp 18347 89
all 18348
imp 18349 89
= 4356 18304
imp 18351 89
all 18352
imp 18353 89
+ 18309 4354
= 549 18355
imp 18356 89
all 18357
imp 18358 89
imp 18359 89
imp 18354 18360
imp 18361 89
imp 1184 18362
imp 18350 18363
* 3289 549
s 18365
= 4502 18366
imp 18367 89
all 18368
imp 18369 89
* 1 18366
+ 18371 4500
= 720 18372
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
imp 18370 18377
imp 18378 89
imp 729 18379
imp 3174 18380
all 18381
spec 18382 5 4725
spec 18364 1 18383
mp 2610 18384 4725
all 18335
imp 14809 763
all 18387
all 18388
= 695 2711
imp 18390 89
all 18391
imp 18392 89
imp 654 1184
imp 18393 18394
imp 18389 18395
imp 2551 729
imp 14844 18397
all 18398
all 18399
imp 14750 2707
imp 18400 18401
all 18402
imp 2350 762
imp 541 18404
all 18405
all 18406
imp 558 762
imp 770 18408
imp 18407 18409
all 18410
all 18411
imp 2959 9613
imp 541 18413
all 18414
all 18415
imp 10459 2551
imp 770 18417
imp 18416 18418
all 18419
all 18420
all 18421
imp 9509 558
imp 541 18423
all 18424
all 18425
imp 777 2350
imp 770 18427
imp 18426 18428
all 18429
all 18430
all 18431
all 18432
= 2922 755
imp 18434 89
all 18435
imp 18436 89
imp 18437 89
imp 752 18438
imp 18439 89
imp 18440 558
imp 541 18441
all 18442
all 18443
= 2800 551
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
imp 548 18449
imp 18450 89
imp 777 18451
imp 770 18452
imp 18444 18453
all 18454
all 18455
all 18456
all 18457
all 18458
spec 786 394 4725
spec 18459 142 18460
spec 18433 127 18461
spec 18422 17 18462
spec 18412 3810 18463
spec 18403 5 18464
spec 18396 1 18465
mp 18386 18466 4725
mp 16360 18467 4725
mp 355 18468 4725
mp 2706 18385 18469
mp 18293 18346 18470
intro 18471
= 25 720
imp 18473 89
all 18474
imp 18475 89
imp 1672 2413
imp 136 18477
spec 225 5 4725
spec 18478 549 18479
= 695 6
imp 18481 89
all 18482
imp 18483 89
imp 18484 136
spec 282 5 4725
spec 18485 549 18486
mp 16360 18487 4725
mp 18476 18480 18488
mp 18278 18489 4725
mp 2610 18472 18490
mp 4283 4725 18491
intro 18492
* 17 1251
s 18494
+ 18495 1
* 3336 142
s 18497
= 18496 18498
imp 18499 89
all 18500
imp 18501 89
* 1 18498
+ 18503 18494
= 394 18504
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
imp 18502 18509
imp 18510 89
subst 991 5 549 4725 6046
* 13023 142
s 18513
= 4356 18514
imp 18515 89
all 18516
imp 18517 89
* 1 18514
+ 18519 4354
= 394 18520
imp 18521 89
all 18522
imp 18523 89
imp 18524 89
imp 18518 18525
imp 18526 89
* 4590 127
s 18528
= 7 18529
imp 18530 89
all 18531
imp 18532 89
* 1 18529
+ 18534 5
= 142 18535
imp 18536 89
all 18537
imp 18538 89
imp 18539 89
imp 18533 18540
imp 18541 89
= 5013 18529
imp 18543 89
all 18544
imp 18545 89
+ 18534 549
= 142 18547
imp 18548 89
all 18549
imp 18550 89
imp 18551 89
imp 18546 18552
imp 18553 89
* 2711 142
s 18555
= 4591 18556
imp 18557 89
all 18558
imp 18559 89
* 1 18556
+ 18561 720
= 394 18562
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
imp 18560 18567
imp 18568 89
= 7 18556
imp 18570 89
all 18571
imp 18572 89
+ 18561 5
= 394 18574
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
imp 18573 18579
imp 18580 89
imp 18581 13594
imp 18569 18582
* 4592 394
s 18584
= 184 18585
imp 18586 89
all 18587
imp 18588 89
* 1 18585
+ 18590 17
= 542 18591
imp 18592 89
all 18593
imp 18594 89
imp 18595 89
imp 18589 18596
imp 18597 89
= 7 18585
imp 18599 89
all 18600
imp 18601 89
+ 18590 5
= 542 18603
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
imp 18602 18608
imp 18609 89
imp 18610 119
imp 18598 18611
all 18612
imp 1184 119
imp 3015 18614
all 18615
all 18616
imp 10452 119
imp 10635 18618
all 18619
all 18620
all 18621
spec 660 127 4725
spec 18622 17 18623
spec 18617 549 18624
spec 18613 542 18625
spec 18583 1 18626
* 4590 394
s 18628
= 5013 18629
imp 18630 89
all 18631
imp 18632 89
* 1 18629
+ 18634 549
= 542 18635
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
imp 18633 18640
imp 18641 89
= 4591 4590
imp 18643 89
all 18644
imp 18645 89
= 5524 2711
imp 18647 89
all 18648
imp 18649 89
* 2711 542
s 18651
= 7 18652
imp 18653 89
all 18654
imp 18655 89
* 1 18652
+ 18657 5
= 549 18658
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
imp 18656 18663
imp 18664 89
imp 18665 18581
imp 18650 18666
spec 18335 549 4725
spec 18667 542 18668
spec 107 3810 4725
mp 18646 18669 18670
mp 18642 18671 4725
mp 18554 18627 18672
= 184 455
imp 18674 89
all 18675
imp 18676 89
* 1 455
+ 18678 17
= 394 18679
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
imp 18677 18684
imp 18685 89
subst 18686 5 549 4725 4725
mp 18542 18673 18687
subst 18527 542 1 18688 4725
subst 18511 549 5 18512 18689
mp 4283 4725 18690
intro 18691
mp 18278 18493 18692
intro 18693
dne 18694
intro 18695
intro 18696
gen 18697
gen 18698
mp 16363 4725 18699
mp 18064 18700 4725
intro 18701
mp 18067 18276 18702
intro 18703
mp 18070 18218 18704
intro 18705
mp 18216 18217 18706
intro 18707
intro 18708
mp 18080 4725 4725
intro 18710
intro 18711
mp 18082 4725 18712
intro 18713
dne 18714
mp 18080 18709 18715
intro 18716
mp 18064 4725 4725
intro 18718
intro 18719
mp 18082 4725 18720
intro 18721
dne 18722
mp 18064 18717 18723
intro 18724
mp 18083 18725 4725
mp 18182 4725 18726
intro 18727
gen 18728
mp 18085 4725 18729
intro 18730
dne 18731
mp 18153 4725 18732
intro 18733
gen 18734
mp 18088 18127 18735
intro 18736
dne 18737
intro 18738
mp 709 4725 4725
intro 18740
intro 18741
mp 3617 4725 18742
intro 18743
dne 18744
mp 709 18739 18745
intro 18746
mp 3616 4725 4725
intro 18748
intro 18749
mp 3617 4725 18750
intro 18751
dne 18752
mp 3616 18747 18753
intro 18754
mp 3618 4725 4725
intro 18756
intro 18757
mp 3620 4725 18758
intro 18759
dne 18760
mp 3618 18755 18761
intro 18762
mp 3620 4725 17487
intro 18764
dne 18765
mp 1165 18763 18766
intro 18767
mp 3621 18768 4725
mp 18076 4725 18769
intro 18770
gen 18771
mp 3623 4725 18772
intro 18773
dne 18774
mp 16356 4725 18775
intro 18776
gen 18777
mp 3626 4725 18778
intro 18779
dne 18780
intro 18781
gen 18782
gen 18783
gen 18784
mp 3660 18050 18785
intro 18786
= 51 1158
imp 18788 89
all 18789
imp 18790 89
imp 18791 89
imp 1156 18792
imp 18793 89
= 51 348
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
imp 337 18799
imp 18800 89
s 7955
+ 18802 1
= 18803 3291
imp 18804 89
all 18805
imp 18806 89
+ 3296 7955
= 51 18808
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
imp 18807 18813
imp 18814 89
imp 18801 18815
imp 3285 18816
all 18817
all 18818
imp 18794 89
imp 18819 18820
imp 18821 89
imp 18822 89
imp 18794 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
spec 3594 51 4725
s 12864
= 1150 18830
imp 18831 89
all 18832
imp 18833 89
* 1 18830
+ 18835 51
= 51 18836
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
imp 18834 18841
imp 18842 89
* 183 51
s 18844
= 7 18845
imp 18846 89
all 18847
imp 18848 89
* 1 18845
+ 18850 5
= 51 18851
imp 18852 89
all 18853
imp 18854 89
imp 18855 89
imp 18849 18856
imp 18857 89
s 3867
+ 18859 1
* 3289 51
s 18861
= 18860 18862
imp 18863 89
all 18864
imp 18865 89
* 1 18862
+ 18867 3867
= 51 18868
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
imp 18866 18873
imp 18874 89
imp 18858 18875
imp 3285 18876
all 18877
all 18878
imp 18843 89
imp 18879 18880
imp 18881 89
imp 18882 89
imp 18843 18883
imp 18884 89
spec 18826 51 4725
+ 1149 0
= 18887 18830
spec 18832 0 4725
= 18887 1
+ 51 51
= 1 18830
= 18830 1
= 1 18891
= 18891 1
+ 51 0
s 18896
= 18897 208
add0 51
law 18899
refl 18897
law 18901
subst 18898 18896 51 18900 18902
addS 51 0
law 18904
subst 18895 18897 1149 18903 18905
refl 18891
law 18907
subst 18894 18891 1149 18906 18908
= 18830 208
refl 18830
law 18911
subst 18910 12864 51 12866 18912
subst 18893 1149 18891 18909 18913
subst 18892 18830 18891 18914 18912
+ 18891 0
add0 18891
law 18917
+ 1 0
= 18887 18919
refl 18887
law 18921
subst 18920 1149 18891 18909 18922
subst 18890 18916 18891 18918 18923
subst 18890 18891 18830 18915 18924
mp 18888 18889 18925
intro 18926
mp 18834 4725 18927
* 0 18830
+ 18929 51
= 51 18930
spec 18838 0 4725
= 1 18930
= 18930 1
+ 0 51
spec 3 51 4725
+ 1 51
= 18930 18937
= 18929 1
* 0 18891
spec 49 18891 4725
= 18929 48
refl 18929
law 18943
subst 18942 18830 18891 18914 18944
subst 18939 18940 0 18941 18945
refl 18930
law 18947
subst 18938 18929 0 18946 18948
subst 18934 18935 51 18936 18949
subst 18933 18930 51 18950 18948
mp 18931 18932 18951
intro 18952
mp 18840 18928 18953
intro 18954
mp 18843 4725 18955
= 184 17
imp 18957 89
all 18958
imp 18959 89
spec 196 5 4725
= 2 17
imp 18962 89
all 18963
imp 18964 89
= 695 0
imp 18966 89
all 18967
imp 18968 89
imp 112 2413
imp 18969 18970
spec 17255 0 17256
spec 18971 5 18972
mp 3285 18973 4725
spec 112 5 4725
mp 18965 18974 18975
mp 18960 18961 18976
intro 18977
dne 18978
intro 18979
intro 18980
gen 18981
gen 18982
mp 18879 4725 18983
mp 18843 18984 18955
intro 18985
mp 18882 18956 18986
intro 18987
mp 18885 18886 18988
intro 18989
mp 18828 18829 18990
intro 18991
gen 18992
mp 3597 18787 18993
intro 18994
imp 3408 89
all 18996
imp 18997 89
imp 3563 18998
all 18999
imp 3381 89
all 19001
imp 19002 89
ind 3563
spec 19001 0 4725
spec 3499 1 4725
mp 3499 19005 19006
intro 19007
mp 19003 19004 19008
imp 3841 89
all 19010
imp 19011 89
spec 19010 1 4725
imp 3446 3841
imp 3444 19014
imp 713 8337
all 19016
all 19017
imp 19018 3514
imp 19019 89
imp 19020 89
imp 3335 19021
imp 19022 89
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
all 19027
imp 19028 89
imp 2536 8337
all 19030
all 19031
imp 19032 3397
imp 19033 89
imp 19034 89
imp 3335 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 836 19043
imp 19029 19044
all 19045
spec 3529 17 4725
spec 19046 5 19047
spec 19015 1 19048
mp 3525 19049 4725
mp 2113 19050 4725
mp 3408 19013 19051
intro 19052
mp 19012 4725 19053
intro 19054
spec 19010 208 4725
= 3531 1291
imp 19057 89
all 19058
imp 19059 89
+ 1296 313
= 17 19061
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
imp 19060 19066
imp 19067 89
imp 19068 89
imp 3817 19069
imp 19070 89
imp 19071 89
imp 3335 19072
imp 19073 89
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
all 19078
imp 19079 89
imp 3132 19080
imp 3444 19081
imp 19032 3544
imp 19083 89
imp 19084 89
imp 3335 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 834 19093
imp 19029 19094
all 19095
spec 3559 17 4725
spec 19096 5 19097
spec 19082 1 19098
mp 3525 19099 4725
mp 2111 19100 4725
mp 3555 19056 19101
intro 19102
mp 19012 4725 19103
intro 19104
mp 2113 19055 19105
intro 19106
dne 19107
mp 19012 4725 19108
intro 19109
gen 19110
mp 3562 4725 19111
intro 19112
dne 19113
intro 19114
gen 19115
mp 19000 19009 19116
gen 19117
mp 3565 18995 19118
intro 19119
+ 1289 1
= 19121 16366
imp 19122 89
all 19123
imp 19124 89
+ 16371 593
= 17 19126
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
imp 19125 19131
imp 19132 89
imp 19133 89
imp 16618 19134
imp 19135 89
imp 19136 89
imp 3335 19137
imp 19138 89
imp 19139 89
all 19140
imp 19141 89
imp 19142 89
all 19143
imp 19144 89
imp 19133 18081
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
spec 18101 183 18126
+ 16364 1
= 19154 12374
imp 19155 89
all 19156
imp 19157 89
+ 12379 1305
= 17 19159
imp 19160 89
all 19161
imp 19162 89
imp 19163 89
imp 19158 19164
imp 19165 89
imp 19166 89
imp 16645 19167
imp 19168 89
imp 19169 89
imp 3335 19170
imp 19171 89
imp 19172 89
all 19173
imp 19174 89
imp 19175 89
all 19176
imp 19177 89
imp 14750 8407
all 19179
all 19180
+ 12372 1
= 19182 14756
imp 19183 89
all 19184
imp 19185 89
+ 14761 3810
= 17 19187
imp 19188 89
all 19189
imp 19190 89
imp 19191 89
imp 19186 19192
imp 19193 89
imp 19194 89
imp 19181 19195
imp 19196 89
imp 19197 89
imp 3335 19198
imp 19199 89
imp 19200 89
all 19201
imp 19202 89
imp 19203 89
all 19204
imp 19205 89
imp 15528 19133
imp 15528 89
= 4055 16366
imp 19209 89
all 19210
imp 19211 89
+ 16371 394
= 17 19213
imp 19214 89
all 19215
imp 19216 89
imp 19217 89
imp 19212 19218
imp 19219 89
imp 19208 19220
imp 19221 89
imp 19207 19222
imp 19223 89
= 127 3328
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
imp 3327 19229
imp 19230 89
= 394 3342
imp 19232 89
all 19233
imp 19234 89
imp 19235 89
imp 3341 19236
imp 19237 89
imp 3206 19238
= 394 3355
imp 19240 89
all 19241
imp 19242 89
imp 19243 89
imp 3354 19244
imp 19245 89
imp 3208 19246
imp 19247 89
imp 19239 19248
imp 19249 89
imp 17078 19250
imp 12368 19251
all 19252
all 19253
= 127 19159
imp 19255 89
all 19256
imp 19257 89
imp 19258 89
imp 19158 19259
imp 19260 89
imp 19261 89
imp 19254 19262
imp 19263 89
imp 19264 89
imp 19231 19265
imp 19266 89
imp 19267 89
all 19268
imp 19269 89
spec 19204 5 4725
spec 19268 1 4725
= 246 18220
imp 19273 89
all 19274
imp 19275 89
+ 18225 0
= 142 19277
imp 19278 89
all 19279
imp 19280 89
imp 19281 89
imp 19276 19282
imp 19283 89
spec 18270 0 18271
mp 18237 19285 18273
mp 19284 19286 4725
mp 3335 4725 19287
= 3337 18280
imp 19289 89
all 19290
imp 19291 89
+ 18285 6
= 542 19293
imp 19294 89
all 19295
imp 19296 89
imp 19297 89
imp 19292 19298
imp 19299 89
spec 18331 208 18336
mp 18298 19301 18345
imp 8330 19300
= 7 18280
imp 19304 89
all 19305
imp 19306 89
+ 18285 5
= 542 19308
imp 19309 89
all 19310
imp 19311 89
imp 19312 89
imp 19307 19313
imp 19314 89
imp 8332 19315
imp 19316 89
imp 19303 19317
imp 3204 2081
all 19319
= 3337 18304
imp 19321 89
all 19322
imp 19323 89
+ 18309 6
= 549 19325
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
imp 19324 19330
imp 19331 89
imp 19320 19332
imp 19320 89
imp 19334 18317
imp 19335 89
imp 19333 19336
imp 19337 89
imp 1184 19338
imp 18350 19339
= 3337 18366
imp 19341 89
all 19342
imp 19343 89
+ 18371 6
= 720 19345
imp 19346 89
all 19347
imp 19348 89
imp 19349 89
imp 19344 19350
imp 19351 89
imp 8400 19352
= 7 18366
imp 19354 89
all 19355
imp 19356 89
+ 18371 5
= 720 19358
imp 19359 89
all 19360
imp 19361 89
imp 19362 89
imp 19357 19363
imp 19364 89
imp 8402 19365
imp 19366 89
imp 19353 19367
imp 19368 89
imp 729 19369
imp 3174 19370
all 19371
spec 19372 5 4725
spec 19340 1 19373
mp 2610 19374 4725
mp 2706 19375 18469
mp 19303 4725 4725
intro 19377
intro 19378
mp 19318 19376 19379
intro 19380
dne 19381
mp 8330 19382 4725
mp 19300 19302 19383
intro 19384
mp 8331 4725 19385
spec 18331 1 18336
mp 18298 19387 18345
mp 19316 4725 4725
intro 19389
intro 19390
mp 19318 19376 19391
intro 19392
dne 19393
mp 8332 19394 4725
mp 19315 19388 19395
intro 19396
mp 8333 19386 19397
intro 19398
intro 19399
mp 2610 19400 18490
mp 8336 4725 19401
intro 19402
imp 3204 877
all 19404
= 18294 18498
imp 19406 89
all 19407
imp 19408 89
+ 18503 183
= 394 19410
imp 19411 89
all 19412
imp 19413 89
imp 19414 89
imp 19409 19415
imp 19416 89
imp 19405 19417
imp 19405 89
= 184 18498
imp 19420 89
all 19421
imp 19422 89
+ 18503 17
= 394 19424
imp 19425 89
all 19426
imp 19427 89
imp 19428 89
imp 19423 19429
imp 19430 89
imp 19419 19431
imp 19432 89
imp 19418 19433
imp 19434 89
= 3337 18514
imp 19436 89
all 19437
imp 19438 89
+ 18519 6
= 394 19440
imp 19441 89
all 19442
imp 19443 89
imp 19444 89
imp 19439 19445
imp 19446 89
imp 5554 19447
imp 5554 89
= 7 18514
imp 19450 89
all 19451
imp 19452 89
+ 18519 5
= 394 19454
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
imp 19453 19459
imp 19460 89
imp 19449 19461
imp 19462 89
imp 19448 19463
imp 19464 89
subst 19465 542 1 18688 4725
subst 19435 549 5 18512 19466
mp 8336 4725 19467
intro 19468
mp 18278 19403 19469
intro 19470
dne 19471
intro 19472
intro 19473
gen 19474
gen 19475
mp 16618 4725 19476
mp 19133 19477 4725
intro 19478
mp 19136 19288 19479
intro 19480
mp 19139 19272 19481
intro 19482
mp 19270 19271 19483
intro 19484
intro 19485
intro 4725
mp 19207 4725 19487
mp 15528 4725 4725
intro 19489
dne 19490
intro 19491
mp 19221 19488 19492
intro 19493
mp 19224 19486 19494
intro 19495
mp 19146 4725 18712
intro 19497
dne 19498
mp 18080 19496 19499
intro 19500
mp 19133 4725 4725
intro 19502
intro 19503
mp 19146 4725 19504
intro 19505
dne 19506
mp 19133 19501 19507
intro 19508
mp 19147 19509 4725
mp 19206 4725 19510
intro 19511
gen 19512
mp 19149 4725 19513
intro 19514
dne 19515
mp 19178 4725 19516
intro 19517
gen 19518
mp 19152 19153 19519
intro 19520
dne 19521
intro 19522
mp 3515 4725 18742
intro 19524
dne 19525
mp 709 19523 19526
intro 19527
mp 3513 4725 4725
intro 19529
intro 19530
mp 3515 4725 19531
intro 19532
dne 19533
mp 3513 19528 19534
intro 19535
mp 3516 4725 4725
intro 19537
intro 19538
mp 3518 4725 19539
intro 19540
dne 19541
mp 3516 19536 19542
intro 19543
mp 3335 4725 4725
intro 19545
intro 19546
mp 3518 4725 19547
intro 19548
dne 19549
mp 3335 19544 19550
intro 19551
mp 3519 19552 4725
mp 19145 4725 19553
intro 19554
gen 19555
mp 3521 4725 19556
intro 19557
dne 19558
mp 16615 4725 19559
intro 19560
gen 19561
mp 3524 4725 19562
intro 19563
dne 19564
intro 19565
intro 19566
gen 19567
gen 19568
gen 19569
mp 3560 19120 19570
intro 19571
imp 19220 89
imp 16618 19573
imp 19574 89
imp 19575 89
imp 3335 19576
imp 19577 89
imp 19578 89
all 19579
imp 19580 89
imp 19581 89
all 19582
imp 19583 89
imp 19220 18081
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
all 19590
spec 18101 17 18126
imp 16645 12388
imp 19593 89
imp 19594 89
imp 3335 19595
imp 19596 89
imp 19597 89
all 19598
imp 19599 89
imp 19600 89
all 19601
imp 19602 89
= 5013 14756
imp 19604 89
all 19605
imp 19606 89
+ 14761 549
= 17 19608
imp 19609 89
all 19610
imp 19611 89
imp 19612 89
imp 19607 19613
imp 19614 89
imp 19615 89
imp 19181 19616
imp 19617 89
imp 19618 89
imp 3335 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
= 127 12380
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
imp 12378 19632
imp 19633 89
imp 19634 89
imp 19254 19635
imp 19636 89
imp 19637 89
imp 19231 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
spec 19625 5 4725
spec 19641 1 4725
mp 19220 19477 4725
intro 19646
mp 19575 19288 19647
intro 19648
mp 19578 19645 19649
intro 19650
mp 19643 19644 19651
intro 19652
intro 19653
mp 19207 4725 19492
mp 19221 19655 19487
intro 19656
mp 19224 19654 19657
intro 19658
mp 19585 4725 18712
intro 19660
dne 19661
mp 18080 19659 19662
intro 19663
mp 19220 4725 4725
intro 19665
intro 19666
mp 19585 4725 19667
intro 19668
dne 19669
mp 19220 19664 19670
intro 19671
mp 19586 19672 4725
mp 19627 4725 19673
intro 19674
gen 19675
mp 19588 4725 19676
intro 19677
dne 19678
mp 19603 4725 19679
intro 19680
gen 19681
mp 19591 19592 19682
intro 19683
dne 19684
intro 19685
mp 709 19686 19526
intro 19687
mp 3513 19688 19534
intro 19689
mp 3516 19690 19542
intro 19691
mp 3335 19692 19550
intro 19693
mp 3519 19694 4725
mp 19584 4725 19695
intro 19696
gen 19697
mp 3521 4725 19698
intro 19699
dne 19700
mp 16807 4725 19701
intro 19702
gen 19703
mp 3524 4725 19704
intro 19705
dne 19706
intro 19707
intro 19708
gen 19709
gen 19710
gen 19711
mp 3530 19572 19712
intro 19713
* 17 0
+ 5 19715
+ 5 70
= 19716 19717
imp 19718 89
all 19719
imp 19720 89
spec 3506 0 4725
* 5 0
+ 1 19723
= 19724 19724
spec 19719 0 4725
refl 19724
law 19727
mp 19725 19726 19728
intro 19729
mp 19721 19722 19730
intro 19731
gen 19732
gen 19733
mp 3510 19714 19734
intro 19735
= 0 3328
imp 19737 89
all 19738
imp 19739 89
imp 19740 89
imp 3327 19741
imp 19742 89
= 0 348
imp 19744 89
all 19745
imp 19746 89
imp 19747 89
imp 337 19748
imp 19749 89
= 0 3342
imp 19751 89
all 19752
imp 19753 89
imp 19754 89
imp 3341 19755
imp 19756 89
imp 791 19757
= 0 3355
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
imp 3354 19763
imp 19764 89
imp 794 19765
imp 19766 89
imp 19758 19767
imp 19768 89
imp 19750 19769
imp 3285 19770
all 19771
all 19772
imp 19743 89
imp 19773 19774
imp 19775 89
imp 19776 89
imp 19743 19777
imp 19778 89
imp 19779 89
all 19780
imp 19781 89
spec 3497 0 4725
* 51 0
s 19784
= 246 19785
imp 19786 89
all 19787
imp 19788 89
* 1 19785
+ 19790 0
= 0 19791
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
imp 19789 19796
imp 19797 89
* 183 0
s 19799
= 7 19800
imp 19801 89
all 19802
imp 19803 89
* 1 19800
+ 19805 5
= 0 19806
imp 19807 89
all 19808
imp 19809 89
imp 19810 89
imp 19804 19811
imp 19812 89
* 3289 0
s 19814
= 3337 19815
imp 19816 89
all 19817
imp 19818 89
* 1 19815
+ 19820 6
= 0 19821
imp 19822 89
all 19823
imp 19824 89
imp 19825 89
imp 19819 19826
imp 19827 89
imp 2111 19828
= 7 19815
imp 19830 89
all 19831
imp 19832 89
+ 19820 5
= 0 19834
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
imp 19833 19839
imp 19840 89
imp 2113 19841
imp 19842 89
imp 19829 19843
imp 19844 89
imp 19813 19845
imp 3285 19846
all 19847
all 19848
imp 19798 89
imp 19849 19850
imp 19851 89
imp 19852 89
imp 19798 19853
imp 19854 89
spec 19780 0 4725
= 18896 19785
spec 19787 0 4725
= 18896 1
= 1 19785
= 19785 208
mul0 51
law 19862
refl 19785
law 19864
subst 19861 19784 0 19863 19865
subst 19860 19785 51 19866 19865
subst 19859 51 19785 19867 18900
mp 19857 19858 19868
intro 19869
mp 19789 4725 19870
* 0 19785
+ 19872 0
= 0 19873
spec 19793 0 4725
= 1 19873
= 19873 1
+ 0 0
add0 0
law 19879
= 19873 18919
= 19872 1
* 0 51
spec 49 51 4725
= 19872 48
refl 19872
law 19886
subst 19885 19785 51 19866 19887
subst 19882 19883 0 19884 19888
refl 19873
law 19890
subst 19881 19872 0 19889 19891
subst 19877 19878 0 19880 19892
subst 19876 19873 0 19893 19891
mp 19874 19875 19894
intro 19895
mp 19795 19871 19896
intro 19897
mp 19798 4725 19898
mp 19849 4725 18983
mp 19798 19900 19898
intro 19901
mp 19852 19899 19902
intro 19903
mp 19855 19856 19904
intro 19905
mp 19782 19783 19906
intro 19907
gen 19908
mp 3500 19736 19909
intro 19910
imp 3841 119
imp 16807 19912
all 19913
all 19914
imp 3476 19915
all 19916
imp 3285 3393
all 19918
all 19919
imp 19920 8534
imp 19921 89
imp 19922 89
imp 3335 19923
imp 19924 89
imp 19925 89
all 19926
imp 19927 89
imp 19928 89
all 19929
imp 19930 89
imp 19920 3309
imp 19932 89
imp 19933 89
imp 3335 19934
imp 19935 89
imp 19936 89
all 19937
imp 19938 89
imp 19939 89
all 19940
imp 19941 89
imp 19942 119
imp 19931 19943
all 19944
all 19945
ind 3476
imp 3285 3417
all 19948
all 19949
imp 19950 3309
imp 19951 89
imp 19952 89
imp 3335 19953
imp 19954 89
imp 19955 89
all 19956
imp 19957 89
imp 19958 89
all 19959
imp 19960 89
imp 19961 206
spec 3383 17 4725
spec 19962 1 19963
mp 19942 19964 4725
subst 792 1 0 19965 7516
spec 19962 5 19963
mp 19931 19967 4725
subst 1671 0 1 19966 19968
intro 19969
intro 19970
gen 19971
gen 19972
mp 19946 19947 19973
= 17 208
imp 3700 19975
imp 16810 1671
imp 19977 89
imp 19976 19978
imp 19979 89
imp 19980 89
imp 16718 19981
imp 19982 89
imp 19983 89
all 19984
imp 2693 8369
all 19986
all 19987
imp 19988 6081
imp 19989 89
imp 19990 89
imp 3335 19991
imp 19992 89
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
all 19997
imp 19998 89
imp 3948 209
imp 3948 89
imp 20001 119
imp 20002 89
imp 20000 20003
imp 20004 89
imp 20005 89
imp 19999 20006
imp 20007 89
imp 20008 89
all 20009
imp 20010 89
imp 16640 20011
imp 8398 209
imp 8398 89
imp 20014 119
imp 20015 89
imp 20013 20016
imp 20017 89
imp 20018 89
imp 16695 20019
imp 20020 89
imp 20021 89
all 20022
imp 20023 89
imp 16823 20024
all 20025
spec 3459 127 4725
spec 20026 17 20027
spec 20012 5 20028
mp 16807 20029 4725
imp 3948 19975
imp 20001 1671
imp 20032 89
imp 20031 20033
imp 20034 89
imp 20035 89
imp 19999 20036
imp 20037 89
imp 20038 89
all 20039
imp 3174 8407
all 20041
all 20042
imp 20043 5053
imp 20044 89
imp 20045 89
imp 3335 20046
imp 20047 89
imp 20048 89
all 20049
imp 20050 89
imp 20051 89
all 20052
imp 20053 89
imp 15528 209
imp 19208 119
imp 20056 89
imp 20055 20057
imp 20058 89
imp 20059 89
imp 20054 20060
imp 20061 89
imp 20062 89
all 20063
imp 20064 89
imp 16667 20065
imp 2536 8407
all 20067
all 20068
imp 20069 3397
imp 20070 89
imp 20071 89
imp 3335 20072
imp 20073 89
imp 20074 89
all 20075
imp 20076 89
imp 20077 89
all 20078
imp 20079 89
imp 2602 4586
all 20081
all 20082
imp 20083 3433
imp 20084 89
imp 20085 89
imp 3335 20086
imp 20087 89
imp 20088 89
all 20089
imp 20090 89
imp 20091 89
all 20092
imp 20093 89
imp 927 2081
all 20095
imp 20096 209
imp 20096 89
imp 20098 119
imp 20099 89
imp 20097 20100
imp 20101 89
imp 20102 89
imp 20094 20103
imp 20104 89
imp 20105 89
all 20106
imp 20107 89
imp 20080 20108
all 20109
spec 3459 142 4725
spec 20110 127 20111
spec 20066 5 20112
mp 16629 20113 4725
mp 20032 4725 4725
intro 20115
intro 20116
mp 20034 4725 20117
intro 20118
dne 20119
mp 20001 20120 4725
subst 971 17 1 20121 12855
imp 19988 4667
imp 20123 89
imp 20124 89
imp 3335 20125
imp 20126 89
imp 20127 89
all 20128
imp 20129 89
imp 20130 89
all 20131
imp 20132 89
imp 20043 4652
imp 20134 89
imp 20135 89
imp 3335 20136
imp 20137 89
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
all 20142
imp 20143 89
imp 20054 1671
imp 20144 20145
imp 3041 4586
all 20147
all 20148
imp 20149 8411
imp 20150 89
imp 20151 89
imp 3335 20152
imp 20153 89
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
all 20158
imp 20159 89
imp 20149 5167
imp 20161 89
imp 20162 89
imp 3335 20163
imp 20164 89
imp 20165 89
all 20166
imp 20167 89
imp 20168 89
all 20169
imp 20170 89
imp 20171 119
imp 20160 20172
all 20173
spec 20174 5 4725
spec 20146 1 20175
mp 20133 20176 4725
mp 19999 20177 4725
subst 1671 1 17 20122 20178
= 127 6
imp 3948 20180
imp 20001 1670
imp 20182 89
imp 20181 20183
mp 20182 4725 4725
intro 20185
intro 20186
mp 20184 4725 20187
intro 20188
dne 20189
mp 20001 20190 4725
subst 12722 5 17 20179 20191
mp 16947 4725 20192
intro 20193
= 183 1
mp 20031 4725 4725
intro 20196
intro 20197
mp 20034 4725 20198
intro 20199
dne 20200
mp 3948 20201 4725
subst 971 17 208 20202 12855
= 183 208
refl 6
law 20205
subst 20204 5 1 20178 20206
subst 20195 208 17 20203 20207
mp 20181 4725 4725
intro 20209
intro 20210
mp 20184 4725 20211
intro 20212
dne 20213
mp 3948 20214 4725
subst 12722 6 17 20208 20215
mp 16947 4725 20216
intro 20217
mp 20001 20194 20218
intro 20219
dne 20220
intro 20221
mp 20035 4725 4725
intro 20223
intro 20224
mp 20037 4725 20225
intro 20226
dne 20227
mp 20035 20222 20228
intro 20229
mp 19999 4725 4725
intro 20231
intro 20232
mp 20037 4725 20233
intro 20234
dne 20235
mp 19999 20230 20236
intro 20237
mp 20038 20238 4725
mp 16947 4725 20239
intro 20240
gen 20241
mp 20040 20114 20242
intro 20243
dne 20244
intro 20245
mp 19980 4725 4725
intro 20247
intro 20248
mp 19982 4725 20249
intro 20250
dne 20251
mp 19980 20246 20252
intro 20253
mp 16718 4725 4725
intro 20255
intro 20256
mp 19982 4725 20257
intro 20258
dne 20259
mp 16718 20254 20260
intro 20261
mp 19983 20262 4725
mp 37 4725 20263
intro 20264
gen 20265
mp 19985 20030 20266
intro 20267
dne 20268
intro 20269
intro 20270
gen 20271
gen 20272
intro 20273
gen 20274
mp 19917 19974 20275
gen 20276
mp 3478 19911 20277
intro 20278
imp 19985 89
= 127 208
imp 3948 20281
= 127 1
imp 20001 20283
imp 20284 89
imp 20282 20285
imp 20286 89
imp 20287 89
imp 19999 20288
imp 20289 89
imp 20290 89
all 20291
imp 20292 89
= 142 208
imp 15528 20294
imp 19208 12722
imp 20296 89
imp 20295 20297
imp 20298 89
imp 20299 89
imp 20054 20300
imp 20301 89
imp 20302 89
all 20303
imp 20304 89
spec 20303 1 4725
= 142 3328
imp 20307 89
all 20308
imp 20309 89
imp 20310 89
imp 3327 20311
imp 20312 89
= 542 3342
imp 20314 89
all 20315
imp 20316 89
imp 20317 89
imp 3341 20318
imp 20319 89
imp 8330 20320
= 542 3355
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
imp 3354 20326
imp 20327 89
imp 8332 20328
imp 20329 89
imp 20321 20330
imp 20331 89
imp 17107 20332
imp 2610 20333
all 20334
all 20335
imp 20336 17131
imp 20337 89
imp 20338 89
imp 20313 20339
imp 20340 89
imp 20341 89
all 20342
imp 20343 89
spec 19997 17 4725
= 246 17141
imp 20346 89
all 20347
imp 20348 89
+ 17146 0
= 127 20350
imp 20351 89
all 20352
imp 20353 89
imp 20354 89
imp 20349 20355
imp 20356 89
= 3337 17156
imp 20358 89
all 20359
imp 20360 89
+ 17161 6
= 394 20362
imp 20363 89
all 20364
imp 20365 89
imp 20366 89
imp 20361 20367
imp 20368 89
imp 3410 20369
= 7 17156
imp 20371 89
all 20372
imp 20373 89
+ 17161 5
= 394 20375
imp 20376 89
all 20377
imp 20378 89
imp 20379 89
imp 20374 20380
imp 20381 89
imp 3412 20382
imp 20383 89
imp 20370 20384
imp 20385 89
imp 777 20386
imp 2602 20387
all 20388
all 20389
imp 20390 17070
imp 20391 89
imp 20392 89
imp 20357 20393
imp 20394 89
spec 20342 5 4725
mp 20357 4725 4725
= 3337 17199
imp 20398 89
all 20399
imp 20400 89
+ 17204 6
= 542 20402
imp 20403 89
all 20404
imp 20405 89
imp 20406 89
imp 20401 20407
imp 20408 89
imp 15573 20409
imp 15573 89
= 7 17199
imp 20412 89
all 20413
imp 20414 89
+ 17204 5
= 542 20416
imp 20417 89
all 20418
imp 20419 89
imp 20420 89
imp 20415 20421
imp 20422 89
imp 20411 20423
imp 20424 89
imp 20410 20425
imp 20426 89
imp 17197 20427
imp 17184 20428
= 3337 17216
imp 20430 89
all 20431
imp 20432 89
+ 17221 6
= 549 20434
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
imp 20433 20439
imp 20440 89
imp 3206 20441
= 7 17216
imp 20443 89
all 20444
imp 20445 89
+ 17221 5
= 549 20447
imp 20448 89
all 20449
imp 20450 89
imp 20451 89
imp 20446 20452
imp 20453 89
imp 3208 20454
imp 20455 89
imp 20442 20456
imp 20457 89
imp 558 20458
imp 12368 20459
all 20460
spec 20461 5 4725
spec 20429 1 20462
mp 3814 20463 17261
mp 777 20464 4725
intro 20465
intro 20466
gen 20467
gen 20468
mp 20390 4725 20469
mp 17069 20470 4725
intro 20471
mp 20392 20397 20472
intro 20473
mp 20395 20396 20474
intro 20475
mp 20344 20345 20476
intro 20477
mp 19999 4725 20478
= 3337 17279
imp 20480 89
all 20481
imp 20482 89
+ 17284 6
= 127 20484
imp 20485 89
all 20486
imp 20487 89
imp 20488 89
imp 20483 20489
imp 20490 89
spec 17333 208 17402
mp 17304 20492 4725
imp 3948 20491
= 7 17279
imp 20495 89
all 20496
imp 20497 89
+ 17284 5
= 127 20499
imp 20500 89
all 20501
imp 20502 89
imp 20503 89
imp 20498 20504
imp 20505 89
imp 20001 20506
imp 20507 89
imp 20494 20508
= 3337 17306
imp 20510 89
all 20511
imp 20512 89
+ 17311 6
= 142 20514
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
imp 20513 20519
imp 20520 89
imp 15528 20521
imp 19208 17331
imp 20523 89
imp 20522 20524
imp 20525 89
imp 17427 20526
imp 17412 20527
imp 3814 20387
all 20529
spec 20530 142 4725
spec 20528 1 20531
mp 17408 20532 17446
mp 17069 20533 4725
mp 20494 4725 4725
intro 20535
intro 20536
mp 20509 20534 20537
intro 20538
dne 20539
mp 3948 20540 4725
mp 20491 20493 20541
intro 20542
mp 20282 4725 20543
spec 17333 1 17402
mp 17304 20545 4725
mp 20507 4725 4725
intro 20547
intro 20548
mp 20509 20534 20549
intro 20550
dne 20551
mp 20001 20552 4725
mp 20506 20546 20553
intro 20554
mp 20284 20544 20555
intro 20556
mp 20287 20479 20557
intro 20558
mp 20290 20306 20559
intro 20560
mp 20305 4725 20561
intro 20562
gen 20563
mp 17071 17085 20564
intro 20565
dne 20566
intro 20567
mp 3398 4725 17463
intro 20569
dne 20570
mp 1963 20568 20571
intro 20572
mp 3396 4725 4725
intro 20574
intro 20575
mp 3398 4725 20576
intro 20577
dne 20578
mp 3396 20573 20579
intro 20580
mp 3399 4725 4725
intro 20582
intro 20583
mp 3401 4725 20584
intro 20585
dne 20586
mp 3399 20581 20587
intro 20588
mp 3401 4725 19547
intro 20590
dne 20591
mp 3335 20589 20592
intro 20593
mp 3402 20594 4725
mp 20293 4725 20595
intro 20596
gen 20597
mp 3404 4725 20598
intro 20599
dne 20600
mp 20280 4725 20601
intro 20602
gen 20603
mp 3407 4725 20604
intro 20605
dne 20606
intro 20607
gen 20608
gen 20609
gen 20610
mp 3460 20279 20611
intro 20612
= 592 17141
imp 20614 89
all 20615
imp 20616 89
+ 17146 142
= 127 20618
imp 20619 89
all 20620
imp 20621 89
imp 20622 89
imp 20617 20623
imp 20624 89
imp 18268 20283
imp 20625 20626
= 184 18220
imp 20628 89
all 20629
imp 20630 89
+ 18225 17
= 142 20632
imp 20633 89
all 20634
imp 20635 89
imp 20636 89
imp 20631 20637
imp 20638 89
= 7 18220
imp 20640 89
all 20641
imp 20642 89
+ 18225 5
= 142 20644
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
imp 20643 20649
imp 20650 89
imp 20651 119
imp 20639 20652
all 20653
= 542 492
imp 20655 89
all 20656
imp 20657 89
imp 20658 89
imp 490 20659
imp 20660 89
= 542 647
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
imp 646 20666
imp 20667 89
imp 20668 119
imp 20661 20669
all 20670
all 20671
all 20672
spec 660 5 4725
spec 20673 1 20674
spec 658 0 20675
spec 20654 17 20676
spec 20627 0 20677
mp 1878 20678 4725
mp 3335 20679 4725
intro 20680
mp 1878 4725 4725
intro 20682
intro 20683
mp 3371 4725 20684
intro 20685
dne 20686
mp 1878 20681 20687
intro 20688
mp 3370 4725 4725
intro 20690
intro 20691
mp 3371 4725 20692
intro 20693
dne 20694
mp 3370 20689 20695
intro 20696
mp 3372 4725 4725
intro 20698
intro 20699
mp 3374 4725 20700
intro 20701
dne 20702
mp 3372 20697 20703
intro 20704
mp 3374 4725 19547
intro 20706
dne 20707
mp 3335 20705 20708
intro 20709
mp 3375 20710 4725
mp 970 4725 20711
intro 20712
gen 20713
mp 3377 4725 20714
intro 20715
dne 20716
mp 990 4725 20717
intro 20718
gen 20719
mp 3380 4725 20720
intro 20721
dne 20722
intro 20723
gen 20724
gen 20725
mp 3384 20613 20726
intro 20727
spec 20627 51 20677
mp 1878 20729 4725
mp 1165 20730 4725
intro 20731
mp 3310 4725 20684
intro 20733
dne 20734
mp 1878 20732 20735
intro 20736
mp 3308 4725 4725
intro 20738
intro 20739
mp 3310 4725 20740
intro 20741
dne 20742
mp 3308 20737 20743
intro 20744
mp 3311 4725 4725
intro 20746
intro 20747
mp 3313 4725 20748
intro 20749
dne 20750
mp 3311 20745 20751
intro 20752
mp 3313 4725 17487
intro 20754
dne 20755
mp 1165 20753 20756
intro 20757
mp 3314 20758 4725
mp 13466 4725 20759
intro 20760
gen 20761
mp 3316 4725 20762
intro 20763
dne 20764
mp 882 4725 20765
intro 20766
gen 20767
mp 3319 4725 20768
intro 20769
dne 20770
intro 20771
gen 20772
gen 20773
mp 3323 20728 20774
intro 20775
= 1 3226
imp 8699 20777
= 8705 9353
imp 20779 89
all 20780
imp 20781 89
imp 20782 89
imp 2892 20783
imp 20784 89
imp 8704 20785
imp 20786 89
imp 20778 20787
imp 20788 89
imp 20789 8725
imp 20790 89
imp 20791 89
all 20792
= 592 2800
imp 20794 89
all 20795
imp 20796 89
= 7 2786
imp 20798 89
all 20799
imp 20800 89
+ 2791 5
= 720 20802
imp 20803 89
all 20804
imp 20805 89
imp 20806 89
imp 20801 20807
imp 20808 89
= 1 9353
imp 8782 20810
* 2800 394
= 8792 20812
imp 20813 89
all 20814
imp 20815 89
imp 20816 89
imp 8791 20817
imp 20818 89
imp 8787 20819
imp 20820 89
imp 20811 20821
imp 20822 89
imp 9074 119
imp 9074 89
imp 20825 882
imp 20826 89
imp 20824 20827
imp 20828 89
imp 20829 89
imp 20823 20830
imp 20831 89
imp 20832 89
all 20833
imp 20834 89
imp 20809 20835
imp 20797 20836
* 2800 17
= 1 20838
imp 10381 20839
* 2839 127
= 10388 20841
imp 20842 89
all 20843
imp 20844 89
imp 20845 89
imp 8847 20846
imp 20847 89
imp 10387 20848
imp 20849 89
imp 20840 20850
imp 20851 89
imp 9096 119
imp 9096 89
imp 20854 882
imp 20855 89
imp 20853 20856
imp 20857 89
imp 20858 89
imp 20852 20859
imp 20860 89
imp 20861 89
all 20862
imp 20863 89
imp 762 20864
imp 5148 20865
all 20866
spec 20867 17 4725
spec 20837 1 20868
mp 3263 20869 4725
mp 1184 20870 4725
= 184 1246
imp 20872 89
all 20873
imp 20874 89
+ 1252 17
= 1251 20876
imp 20877 89
all 20878
imp 20879 89
imp 20880 89
imp 20875 20881
imp 20882 89
* 591 1251
s 20884
= 7 20885
imp 20886 89
all 20887
imp 20888 89
* 1 20885
+ 20890 5
= 2003 20891
imp 20892 89
all 20893
imp 20894 89
imp 20895 89
imp 20889 20896
imp 20897 89
imp 20898 89
all 20899
imp 2959 89
all 20901
imp 20902 89
= 2839 348
imp 20904 89
all 20905
imp 20906 89
imp 20907 89
imp 337 20908
imp 20909 89
imp 20910 89
all 20911
imp 20912 89
all 20913
spec 365 753 4725
spec 20914 720 20915
spec 20903 17 20916
= 695 20885
imp 20918 89
all 20919
imp 20920 89
+ 20890 127
= 2003 20922
imp 20923 89
all 20924
imp 20925 89
imp 20926 89
imp 20921 20927
imp 20928 89
* 593 2003
s 20930
= 7 20931
imp 20932 89
all 20933
imp 20934 89
* 1 20931
+ 20936 5
= 2800 20937
imp 20938 89
all 20939
imp 20940 89
imp 20941 89
imp 20935 20942
imp 20943 89
imp 5511 3698
all 20945
imp 20946 89
imp 20946 2426
imp 20947 13466
imp 20949 89
imp 20948 20950
imp 9096 20283
imp 20854 14546
imp 20953 89
imp 20952 20954
imp 20955 89
= 127 9353
imp 8782 20957
= 592 2839
imp 20959 89
all 20960
imp 20961 89
+ 5122 142
= 20963 20812
imp 20964 89
all 20965
imp 20966 89
imp 20967 89
imp 20962 20968
imp 20969 89
imp 8787 20970
imp 20971 89
imp 20958 20972
imp 20973 89
= 5 9353
imp 8782 20975
+ 5122 17
= 20977 20812
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
imp 5148 20982
imp 20983 89
imp 8787 20984
imp 20985 89
imp 20976 20986
imp 20987 89
= 17 20812
imp 10381 20989
= 695 2922
imp 20991 89
all 20992
imp 20993 89
+ 5236 127
* 2839 542
= 20995 20996
imp 20997 89
all 20998
imp 20999 89
imp 21000 89
imp 20994 21001
imp 21002 89
imp 10387 21003
imp 21004 89
imp 20990 21005
imp 21006 89
= 1 20812
imp 10381 21008
= 10388 20996
imp 21010 89
all 21011
imp 21012 89
imp 21013 89
imp 8847 21014
imp 21015 89
imp 10387 21016
imp 21017 89
imp 21009 21018
imp 21019 89
imp 21020 1671
imp 21007 21021
= 5 20996
imp 10418 21023
+ 5367 17
* 2922 549
= 21025 21026
imp 21027 89
all 21028
imp 21029 89
imp 21030 89
imp 5636 21031
imp 21032 89
imp 10424 21033
imp 21034 89
imp 21024 21035
imp 21036 89
= 1 20996
imp 10418 21038
= 10425 21026
imp 21040 89
all 21041
imp 21042 89
imp 21043 89
imp 8943 21044
imp 21045 89
imp 10424 21046
imp 21047 89
imp 21039 21048
imp 21049 89
imp 21050 119
imp 21037 21051
all 21052
= 5 21026
imp 970 21054
* 2929 720
= 3153 21056
imp 21057 89
all 21058
imp 21059 89
imp 21060 89
imp 770 21061
imp 21062 89
imp 523 21063
imp 21064 89
imp 21055 21065
imp 21066 89
= 1 21026
imp 970 21068
= 973 21056
imp 21070 89
all 21071
imp 21072 89
imp 21073 89
imp 453 21074
imp 21075 89
imp 523 21076
imp 21077 89
imp 21069 21078
imp 21079 89
imp 21080 119
imp 21067 21081
all 21082
all 21083
spec 3169 9353 4725
spec 21084 2800 21085
spec 21053 5 21086
spec 21022 127 21087
mp 20988 21088 4725
* 593 542
s 21090
= 592 21091
imp 21092 89
all 21093
imp 21094 89
* 1 21091
+ 21096 142
= 549 21097
imp 21098 89
all 21099
imp 21100 89
imp 21101 89
imp 21095 21102
imp 21103 89
= 4055 2839
imp 21105 89
all 21106
imp 21107 89
= 4027 2922
imp 21109 89
all 21110
imp 21111 89
* 1305 549
s 21113
= 7 21114
imp 21115 89
all 21116
imp 21117 89
* 1 21114
+ 21119 5
= 720 21120
imp 21121 89
all 21122
imp 21123 89
imp 21124 89
imp 21118 21125
imp 21126 89
imp 21127 21020
imp 21112 21128
imp 762 10437
imp 5636 21130
all 21131
spec 21132 142 4725
spec 21129 127 21133
mp 21108 21134 4725
mp 21104 21135 4725
mp 20974 21089 21136
subst 20956 5 127 21137 4725
mp 20949 4725 4725
intro 21139
intro 21140
mp 20951 21138 21141
intro 21142
dne 21143
mp 20947 21144 4725
subst 971 17 51 21145 12855
imp 20946 971
imp 20947 788
imp 21148 89
imp 21147 21149
= 4055 2922
imp 21151 89
all 21152
imp 21153 89
imp 5558 3946
all 21155
= 1 142
imp 21156 21157
imp 21156 89
imp 21159 788
imp 21160 89
imp 21158 21161
imp 21162 89
imp 20944 21163
imp 21154 21164
imp 9509 9264
imp 5636 21166
all 21167
spec 21168 127 4725
spec 21165 1 21169
mp 20962 21170 4725
mp 20898 21171 4725
mp 21148 4725 4725
intro 21173
intro 21174
mp 21150 21172 21175
intro 21176
dne 21177
mp 20947 21178 4725
subst 119 51 17 21146 21179
mp 991 4725 21180
intro 21181
mp 20948 4725 4725
intro 21183
intro 21184
mp 20951 21138 21185
intro 21186
dne 21187
mp 20946 21188 4725
subst 971 17 127 21189 12855
mp 21147 4725 4725
intro 21191
intro 21192
mp 21150 21172 21193
intro 21194
dne 21195
mp 20946 21196 4725
subst 119 127 17 21190 21197
mp 991 4725 21198
intro 21199
mp 20947 21182 21200
intro 21201
dne 21202
subst 20944 1 17 21203 4725
mp 20929 4725 21204
intro 21205
gen 21206
mp 20900 20917 21207
intro 21208
dne 21209
intro 21210
mp 8724 4725 4725
intro 21212
intro 21213
mp 20790 4725 21214
intro 21215
dne 21216
mp 8724 21211 21217
intro 21218
mp 20789 4725 4725
intro 21220
intro 21221
mp 20790 4725 21222
intro 21223
dne 21224
mp 20789 21219 21225
intro 21226
mp 20791 21227 4725
mp 20883 4725 21228
intro 21229
gen 21230
mp 20793 20871 21231
intro 21232
dne 21233
intro 21234
+ 3224 17
= 21236 3226
imp 21237 89
all 21238
imp 21239 89
imp 21240 89
imp 3041 21241
= 5 3185
imp 3217 21243
imp 21242 89
imp 3223 21245
imp 21246 89
imp 21244 21247
imp 2052 20789
imp 20797 21249
= 1 4890
imp 8782 21251
= 8792 20838
imp 21253 89
all 21254
imp 21255 89
imp 21256 89
imp 8791 21257
imp 21258 89
imp 8787 21259
imp 21260 89
imp 21252 21261
imp 21262 89
imp 558 21263
imp 5148 21264
all 21265
spec 21266 17 4725
spec 21250 5 21267
mp 3263 21268 4725
mp 499 21269 4725
mp 21246 4725 4725
intro 21271
intro 21272
mp 21248 21270 21273
intro 21274
dne 21275
mp 3223 21276 4725
mp 3041 4725 4725
intro 21278
intro 21279
mp 21242 21277 21280
intro 21281
dne 21282
mp 3041 21235 21283
intro 21284
intro 21285
intro 21286
gen 21287
gen 21288
gen 21289
intro 21290
intro 21291
intro 21292
intro 21293
gen 21294
gen 21295
gen 21296
gen 21297
gen 21298
gen 21299
gen 21300
gen 21301
mp 3281 20776 21302
intro 21303
imp 2237 3155
imp 21305 89
= 1715 394
imp 21307 89
all 21308
imp 21309 89
imp 21310 89
imp 1714 21311
imp 21312 89
imp 1659 21308
imp 21314 89
imp 16947 89
imp 119 21316
= 592 394
imp 21318 89
all 21319
imp 21320 89
+ 1123 127
= 21322 394
imp 21323 89
imp 21321 21324
imp 21325 89
= 4055 542
imp 21327 89
all 21328
imp 21329 89
+ 1011 142
= 21331 542
imp 21332 89
imp 21330 21333
imp 21334 89
+ 1095 1
= 21336 542
imp 21337 89
imp 862 21338
imp 21339 89
imp 12722 89
imp 37 21341
imp 21342 89
imp 21340 21343
imp 21335 21344
= 4027 549
imp 21346 89
all 21347
imp 21348 89
+ 1024 394
= 21350 549
imp 21351 89
imp 21349 21352
imp 21353 89
+ 1504 1
= 21355 549
imp 21356 89
imp 1021 21357
imp 21358 89
= 394 1
imp 21360 89
imp 1670 21361
imp 21362 89
imp 21359 21363
imp 21354 21364
all 21365
+ 7988 17
= 21367 720
imp 21368 89
imp 2354 21369
imp 21370 89
= 4740 720
imp 21372 89
imp 909 21373
imp 21374 89
= 142 5
imp 21376 1672
imp 21377 89
imp 21375 21378
imp 21371 21379
all 21380
all 21381
+ 3972 17
= 21383 753
imp 21384 89
imp 18350 21385
imp 21386 89
= 5895 753
imp 21388 89
imp 3969 21389
imp 21390 89
imp 21391 1674
imp 21387 21392
all 21393
all 21394
all 21395
= 1660 1251
imp 21397 89
imp 1659 21398
imp 21399 89
= 1665 1251
imp 21401 89
imp 1076 21402
imp 21403 89
imp 21404 1674
imp 21400 21405
all 21406
all 21407
all 21408
all 21409
spec 1681 394 4725
spec 21410 142 21411
spec 21396 5 21412
spec 21382 127 21413
spec 21366 1 21414
spec 21345 17 21415
mp 21326 21416 4725
mp 21315 21417 4725
mp 16947 4725 4725
intro 21419
intro 21420
mp 21317 21418 21421
intro 21422
dne 21423
intro 21424
mp 1659 4725 4725
mp 21307 21426 4725
intro 21427
mp 21315 21425 21428
mp 16947 4725 21429
intro 21430
gen 21431
mp 21309 4725 21432
intro 21433
dne 21434
intro 21435
mp 21310 4725 4725
intro 21437
intro 21438
mp 21312 4725 21439
intro 21440
dne 21441
mp 21310 21436 21442
intro 21443
mp 1714 4725 4725
intro 21445
intro 21446
mp 21312 4725 21447
intro 21448
dne 21449
mp 1714 21444 21450
intro 21451
= 5 142
imp 1708 21453
imp 389 21313
imp 21455 89
imp 21454 21456
mp 21455 4725 4725
intro 21458
intro 21459
mp 21457 4725 21460
intro 21461
dne 21462
mp 389 21463 8459
mp 21313 21452 21464
intro 21465
mp 2237 4725 4725
mp 3154 21467 4725
intro 21468
mp 21306 21466 21469
mp 37 4725 21470
intro 21471
gen 21472
mp 3156 4725 21473
intro 21474
dne 21475
intro 21476
mp 3157 4725 4725
intro 21478
intro 21479
mp 3159 4725 21480
intro 21481
dne 21482
mp 3157 21477 21483
intro 21484
mp 770 4725 4725
intro 21486
intro 21487
mp 3159 4725 21488
intro 21489
dne 21490
mp 770 21485 21491
intro 21492
mp 3161 4725 4725
intro 21494
intro 21495
mp 3163 4725 21496
intro 21497
dne 21498
= 0 17
imp 21500 89
= 2 127
imp 21502 89
all 21503
imp 21504 89
spec 8449 17 8450
spec 112 17 4725
mp 21505 21506 21507
subst 206 0 17 4725 8455
mp 970 4725 21509
intro 21510
mp 21501 21508 21511
mp 523 21499 21512
mp 3160 21493 21513
mp 119 4725 21514
intro 21515
mp 972 4725 4725
intro 21517
intro 21518
mp 983 4725 21519
intro 21520
dne 21521
mp 970 21522 4725
subst 792 1 127 21523 7516
mp 3152 4725 4725
intro 21525
intro 21526
mp 3163 4725 21527
intro 21528
dne 21529
mp 970 21530 4725
subst 1671 127 1 21524 21531
mp 119 4725 21532
intro 21533
mp 1764 21516 21534
intro 21535
dne 21536
intro 21537
intro 21538
gen 21539
gen 21540
gen 21541
gen 21542
mp 3170 21304 21543
intro 21544
imp 654 1035
imp 2172 21546
imp 2706 15563
imp 2610 21548
all 21549
spec 21550 5 4725
spec 21547 1 21551
mp 713 21552 4725
mp 355 21553 4725
mp 1133 4725 4725
intro 21555
intro 21556
mp 1135 21554 21557
intro 21558
dne 21559
mp 858 21560 4725
mp 862 4725 4725
intro 21562
intro 21563
mp 1131 21561 21564
intro 21565
dne 21566
intro 21567
intro 21568
gen 21569
gen 21570
mp 3136 4725 21571
= 4345 4437
imp 21573 89
all 21574
imp 21575 89
imp 21576 89
all 21577
imp 21578 89
= 7518 4694
imp 21580 89
all 21581
imp 21582 89
imp 21583 89
all 21584
imp 21585 89
imp 909 20283
imp 2651 21587
imp 21586 21588
imp 3969 119
imp 2693 21590
imp 6312 21591
all 21592
spec 3129 542 4725
spec 21593 17 21594
spec 21589 5 21595
+ 7988 3176
+ 912 910
= 21597 21598
imp 21599 89
all 21600
imp 21601 89
imp 21602 89
all 21603
imp 21604 89
+ 1792 3970
= 7527 21606
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
all 21611
imp 21612 89
= 7518 4551
imp 21614 89
all 21615
imp 21616 89
imp 21617 89
all 21618
imp 21619 89
imp 21613 21620
imp 929 21621
imp 7553 7544
imp 3989 21623
all 21624
imp 7564 6321
imp 19405 21626
all 21627
all 21628
spec 1865 542 4725
spec 21629 17 21630
spec 21625 5 21631
spec 21622 394 21632
mp 15528 21633 4725
= 4436 21598
imp 21635 89
all 21636
imp 21637 89
imp 21638 89
all 21639
imp 21640 89
= 21597 15481
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
all 21646
imp 21647 89
* 720 394
+ 21649 4549
= 21650 15746
imp 21651 89
all 21652
imp 21653 89
imp 21654 89
all 21655
imp 21656 89
= 21650 4694
imp 21658 89
all 21659
imp 21660 89
imp 21661 89
all 21662
imp 21663 89
imp 4701 21664
imp 21657 21665
* 753 542
+ 21667 4770
= 21668 4772
imp 21669 89
all 21670
imp 21671 89
imp 21672 89
all 21673
imp 21674 89
= 21668 6305
imp 21676 89
all 21677
imp 21678 89
imp 21679 89
all 21680
imp 21681 89
imp 6312 21682
imp 21675 21683
all 21684
all 6339
all 21686
spec 1589 542 4725
spec 21687 1011 21688
spec 21685 1 21689
spec 21666 1095 21690
+ 7988 910
= 4436 21692
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
= 4550 15746
imp 21700 89
all 21701
imp 21702 89
imp 21703 89
all 21704
imp 21705 89
imp 4701 21706
= 6297 4772
imp 21708 89
all 21709
imp 21710 89
imp 21711 89
all 21712
imp 21713 89
imp 6312 21714
all 21715
spec 1398 542 4725
spec 21716 1 21717
spec 21707 1011 21718
= 1 1024
imp 898 21720
= 911 7988
imp 21722 89
all 21723
imp 21724 89
imp 21725 89
imp 909 21726
imp 21727 89
imp 905 21728
imp 21729 89
imp 21721 21730
imp 21731 89
+ 21649 3970
= 4550 21733
imp 21734 89
all 21735
imp 21736 89
imp 21737 89
all 21738
imp 21739 89
imp 21732 21740
= 1 7988
imp 990 21742
= 993 21649
imp 21744 89
all 21745
imp 21746 89
imp 21747 89
imp 409 21748
imp 21749 89
imp 255 21750
imp 21751 89
imp 21743 21752
imp 21753 89
+ 21667 268
= 1423 21755
imp 21756 89
all 21757
imp 21758 89
imp 21759 89
all 21760
imp 21761 89
imp 21754 21762
all 21763
spec 1706 1011 4725
spec 21764 542 21765
spec 21741 1 21766
imp 2052 21732
imp 2651 21768
= 1 4456
imp 3958 21770
= 3971 5841
imp 21772 89
all 21773
imp 21774 89
imp 21775 89
imp 3969 21776
imp 21777 89
imp 3965 21778
imp 21779 89
imp 21771 21780
imp 21781 89
imp 558 21782
imp 2693 21783
all 21784
spec 21785 17 4725
spec 21769 1 21786
mp 2172 21787 4725
mp 654 21788 4725
mp 1035 21767 21789
mp 21699 21719 21790
mp 21648 21691 21791
* 720 142
+ 21793 3970
= 4550 21794
imp 21795 89
all 21796
imp 21797 89
imp 21798 89
all 21799
imp 21800 89
imp 923 21801
= 1 912
imp 990 21803
= 993 21793
imp 21805 89
all 21806
imp 21807 89
imp 21808 89
imp 409 21809
imp 21810 89
imp 255 21811
imp 21812 89
imp 21804 21813
imp 21814 89
* 753 394
+ 21816 268
= 1423 21817
imp 21818 89
all 21819
imp 21820 89
imp 21821 89
all 21822
imp 21823 89
imp 21815 21824
all 21825
spec 1706 1095 4725
spec 21826 542 21827
spec 21802 1 21828
imp 17197 923
imp 2354 21830
spec 21785 5 4725
spec 21831 1 21832
mp 2602 21833 4725
mp 777 21834 4725
mp 1108 21829 21835
mp 21641 21792 21836
mp 21605 21634 21837
mp 21579 21596 21838
mp 2172 21839 4725
mp 2602 21840 4725
intro 21841
intro 21842
intro 21843
intro 21844
gen 21845
gen 21846
gen 21847
mp 3141 21572 21848
intro 21849
intro 21850
intro 21851
intro 21852
gen 21853
gen 21854
gen 21855
gen 21856
mp 3151 21545 21857
intro 21858
imp 294 1671
imp 136 21860
spec 229 5 4725
spec 21861 1 21862
+ 5 142
= 695 21864
imp 21865 89
all 21866
imp 21867 89
imp 21868 136
imp 1584 21869
+ 5 394
= 184 21871
imp 21872 89
all 21873
imp 21874 89
imp 21875 123
imp 3911 21876
all 21877
spec 3124 17 4725
spec 21878 5 21879
spec 21870 1 21880
mp 1386 21881 4725
= 128 3116
imp 21883 89
all 21884
imp 21885 89
imp 665 2413
imp 2237 21887
spec 17255 17 17256
spec 21888 42 21889
mp 770 21890 4725
= 25 42
spec 21884 1 4725
spec 7094 1 7095
mp 21892 21893 21894
intro 21895
mp 21886 21891 21896
mp 3120 21882 21897
mp 123 21863 21898
= 7 1441
imp 21900 89
all 21901
imp 21902 89
= 184 21864
imp 21904 89
all 21905
imp 21906 89
imp 21907 123
imp 1577 21908
spec 21878 1 21879
spec 21909 5 21910
= 4248 17890
imp 21912 89
all 21913
imp 21914 89
imp 21915 89
all 21916
imp 21917 89
imp 1584 21918
all 17629
spec 1398 17 4725
spec 21920 5 21921
spec 21919 1 21922
mp 1386 21923 4725
mp 1395 21911 21924
= 128 1441
imp 21926 89
all 21927
imp 21928 89
imp 665 201
imp 1714 21930
+ 5 17
= 695 17
imp 21933 89
all 21934
imp 21935 89
imp 123 2413
imp 21936 21937
all 21938
spec 140 208 4725
spec 21939 17 21940
spec 21931 21932 21941
mp 453 21942 4725
= 18 21932
spec 21927 5 4725
spec 7094 5 7095
mp 21944 21945 21946
intro 21947
mp 21929 21943 21948
mp 21903 21925 21949
mp 219 21899 21950
intro 21951
intro 21952
intro 21953
gen 21954
gen 21955
gen 21956
mp 3130 21859 21957
intro 21958
+ 3116 1
= 21960 17
imp 21961 89
all 21962
imp 21963 89
= 695 1439
imp 21965 89
all 21966
imp 21967 89
+ 1439 1
= 21969 5
imp 21970 89
all 21971
imp 21972 89
imp 21973 2413
imp 21968 21974
spec 17255 42 17256
spec 21975 5 21976
mp 3120 21977 4725
imp 201 21973
imp 1577 21979
+ 17 394
+ 21981 1
= 21982 5
imp 21983 89
all 21984
imp 21985 89
imp 201 21986
imp 3911 21987
all 21988
spec 3114 17 4725
spec 21989 1 21990
spec 21980 5 21991
mp 1395 21992 21924
imp 302 453
spec 589 5 4725
spec 21994 1 21995
mp 215 21996 4725
mp 409 21993 21997
mp 21964 21978 21998
mp 18960 18961 21999
intro 22000
dne 22001
intro 22002
intro 22003
gen 22004
gen 22005
gen 22006
mp 3125 21959 22007
intro 22008
= 25 183
imp 22010 89
all 22011
imp 22012 89
= 128 313
imp 22014 89
all 22015
imp 22016 89
imp 2413 136
imp 22017 22018
imp 123 665
imp 2474 22020
all 22021
spec 140 5 4725
spec 22022 6 22023
spec 22019 1 22024
spec 117 5 4725
mp 22013 22025 22026
mp 201 22027 4725
+ 7351 1
= 22029 17
imp 22030 89
all 22031
imp 22032 89
= 174 17
imp 22034 89
all 22035
imp 22036 89
= 22029 150
imp 22038 89
all 22039
imp 22040 89
+ 142 394
+ 22042 1
= 22043 148
imp 22044 89
all 22045
imp 22046 89
= 149 5
imp 22048 89
all 22049
imp 22050 89
= 22043 5
imp 22052 89
all 22053
imp 22054 89
imp 22051 22055
imp 22047 22056
+ 7012 1
= 22058 17
imp 22059 89
all 22060
imp 22061 89
= 22058 5
imp 22063 89
all 22064
imp 22065 89
imp 123 22066
imp 22062 22067
all 22068
spec 140 1441 4725
spec 22069 25 22070
spec 22057 5 22071
= 128 127
imp 22073 89
all 22074
imp 22075 89
= 143 142
imp 22077 89
all 22078
imp 22079 89
= 2133 5
imp 22081 89
all 22082
imp 22083 89
= 22043 8080
imp 22085 89
all 22086
imp 22087 89
imp 22084 22088
imp 22080 22089
= 2133 394
imp 22091 89
all 22092
imp 22093 89
+ 394 17
+ 22095 1
= 22096 505
imp 22097 89
all 22098
imp 22099 89
imp 123 22100
imp 22094 22101
all 22102
+ 542 17
+ 22104 1
= 22105 150
imp 22106 89
all 22107
imp 22108 89
imp 123 22109
imp 2300 22110
all 22111
all 22112
spec 159 17 4725
spec 22113 17 22114
spec 22103 127 22115
spec 22090 1 22116
spec 107 17 4725
mp 22076 22117 22118
= 1077 5
imp 22120 89
all 22121
imp 22122 89
imp 207 22084
imp 22123 22124
spec 1925 127 4725
spec 22125 1 22126
+ 148 1077
= 1450 22128
imp 22129 89
all 22130
imp 22131 89
imp 22132 89
all 22133
imp 22134 89
imp 22135 1492
imp 1492 22135
imp 22137 89
imp 22136 22138
+ 22095 863
= 3894 22140
imp 22141 89
all 22142
imp 22143 89
imp 22144 89
all 22145
imp 22146 89
imp 22147 22123
imp 22123 22147
imp 22149 89
imp 22148 22150
imp 22151 89
+ 1472 1022
= 4457 22153
imp 22154 89
all 22155
imp 22156 89
imp 22157 89
all 22158
imp 22159 89
= 863 5
imp 22161 89
all 22162
imp 22163 89
imp 22160 22164
imp 22164 22160
imp 22166 89
imp 22165 22167
imp 22168 89
all 22169
spec 1487 127 4725
spec 22170 17 22171
spec 22152 1 22172
mp 22136 4725 4725
intro 22174
intro 22175
mp 22139 22173 22176
intro 22177
dne 22178
= 1 150
refl 25
law 22181
subst 22180 25 5 4725 22182
subst 17929 5 25 22183 4725
mp 22135 22179 22184
mp 1492 22127 22185
mp 207 22186 4725
mp 665 22119 22187
mp 22041 22072 22188
= 150 1
imp 22190 22051
spec 125 25 4725
spec 22191 5 22192
mp 120 22193 4725
mp 22037 22189 22194
intro 22195
imp 20283 89
imp 17252 22197
spec 204 17 4725
spec 22198 5 22199
mp 21936 22200 4725
= 6202 1
= 6202 128
subst 792 1 0 4725 7516
subst 22203 0 1 22204 7774
subst 22202 25 5 4725 22205
subst 20283 7100 5 22206 7775
mp 37 22201 22207
intro 22208
mp 207 22196 22209
mp 22033 4725 22210
intro 22211
gen 22212
mp 122 22028 22213
intro 22214
dne 22215
intro 22216
intro 22217
gen 22218
gen 22219
gen 22220
mp 3115 22009 22221
intro 22222
imp 2706 13076
imp 14809 22224
all 22225
all 22226
= 695 2828
imp 22228 89
all 22229
imp 22230 89
imp 14844 2973
imp 22231 22232
all 22233
all 22234
all 22235
imp 22236 89
imp 22227 22237
imp 22238 89
imp 22231 3062
all 22240
all 22241
all 22242
= 695 2814
imp 22244 89
all 22245
imp 22246 89
+ 2819 127
= 17 22248
imp 22249 89
all 22250
imp 22251 89
imp 22252 89
imp 22247 22253
imp 22254 89
imp 2832 2023
all 22256
imp 22257 89
imp 22255 22258
imp 22259 89
imp 22260 89
imp 1165 22261
imp 22262 89
imp 22263 89
all 22264
imp 22265 89
imp 22266 89
all 22267
imp 22268 89
imp 22269 119
imp 2873 22270
imp 22243 22271
imp 22239 22272
all 22273
all 22274
all 22275
all 22276
all 22277
all 22278
all 22279
all 22280
imp 3104 22281
all 22282
imp 2706 1169
imp 3285 22284
all 22285
all 22286
imp 3285 2973
imp 18969 22288
all 22289
all 22290
all 22291
imp 22292 89
imp 22287 22293
imp 22294 89
imp 18969 3062
all 22296
all 22297
all 22298
imp 8533 12499
imp 22300 89
imp 22301 89
imp 1165 22302
imp 22303 89
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
all 22308
imp 22309 89
imp 1878 12513
imp 22311 89
imp 22312 89
imp 1165 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
imp 22318 89
all 22319
imp 22320 89
imp 22321 119
imp 22310 22322
imp 22299 22323
imp 22295 22324
all 22325
all 22326
all 22327
all 22328
all 22329
all 22330
all 22331
all 22332
ind 3104
spec 12579 1 12615
mp 22321 22335 4725
subst 792 1 51 22336 7516
spec 12815 5 12851
mp 22310 22338 4725
subst 1671 51 1 22337 22339
intro 22340
intro 22341
intro 22342
intro 22343
gen 22344
gen 22345
gen 22346
gen 22347
gen 22348
gen 22349
gen 22350
gen 22351
mp 22333 22334 22352
* 4592 142
s 22354
= 7 22355
imp 22356 89
all 22357
imp 22358 89
* 1 22355
+ 22360 5
= 394 22361
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
imp 22359 22366
imp 22367 89
imp 22368 89
all 22369
imp 2706 89
all 22371
imp 22372 89
imp 10417 89
all 22374
imp 22375 89
all 22376
spec 365 127 4725
spec 22377 17 22378
spec 22373 720 22379
= 8 1251
imp 22381 89
all 22382
imp 22383 89
imp 2551 89
all 22385
imp 2350 89
all 22387
imp 22388 89
= 2800 348
imp 22390 89
all 22391
imp 22392 89
imp 22393 89
imp 337 22394
imp 22395 89
imp 22396 89
all 22397
imp 22398 89
all 22399
spec 365 720 4725
spec 22400 549 22401
spec 22389 1 22402
imp 9176 9226
all 22404
imp 22405 89
imp 11263 22406
imp 22407 89
imp 22408 89
imp 1165 22409
imp 22410 89
imp 22411 89
all 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
* 5640 753
s 22418
= 7 22419
imp 22420 89
all 22421
imp 22422 89
* 1 22419
+ 22424 5
= 1251 22425
imp 22426 89
all 22427
imp 22428 89
imp 22429 89
imp 22423 22430
imp 22431 89
= 142 59
imp 22433 89
imp 22432 22434
imp 22435 89
imp 22436 89
imp 22417 22437
imp 22438 89
imp 22439 89
all 22440
imp 22441 89
imp 22442 89
all 22443
= 4055 13713
imp 22445 89
all 22446
imp 22447 89
+ 13718 394
= 17 22449
imp 22450 89
all 22451
imp 22452 89
imp 22453 89
imp 22448 22454
imp 22455 89
= 7 5715
imp 22457 89
all 22458
imp 22459 89
imp 22460 2859
all 22461
imp 22462 89
imp 22456 22463
imp 22464 89
imp 22465 89
imp 1165 22466
imp 22467 89
imp 22468 89
all 22469
imp 22470 89
imp 22471 89
all 22472
imp 22473 89
= 7 9157
imp 22475 89
all 22476
imp 22477 89
imp 22478 4093
all 22479
imp 22480 89
imp 13815 22481
imp 22482 89
imp 22483 89
imp 1165 22484
imp 22485 89
imp 22486 89
all 22487
imp 22488 89
imp 22489 89
all 22490
imp 22491 89
imp 9535 9697
all 22493
imp 22494 89
imp 9531 22495
imp 22496 89
imp 22497 89
imp 1165 22498
imp 22499 89
imp 22500 89
all 22501
imp 22502 89
imp 22503 89
all 22504
imp 22505 89
* 5715 1251
s 22507
= 7 22508
imp 22509 89
all 22510
imp 22511 89
* 1 22508
+ 22513 5
= 2003 22514
imp 22515 89
all 22516
imp 22517 89
imp 22518 89
imp 22512 22519
imp 22520 89
imp 22521 2054
imp 22522 89
imp 22523 89
imp 22506 22524
imp 22525 89
imp 22526 89
all 22527
imp 22528 89
imp 22529 89
all 22530
imp 22531 89
imp 22492 22532
imp 1967 9226
all 22534
imp 22535 89
imp 1963 22536
imp 22537 89
imp 22538 89
imp 1165 22539
imp 22540 89
imp 22541 89
all 22542
imp 22543 89
imp 22544 89
all 22545
imp 22546 89
imp 1021 9815
all 22548
imp 22549 89
imp 1996 22550
imp 22551 89
imp 22552 89
imp 1165 22553
imp 22554 89
imp 22555 89
all 22556
imp 22557 89
imp 22558 89
all 22559
imp 22560 89
* 591 2003
s 22562
= 7 22563
imp 22564 89
all 22565
imp 22566 89
* 1 22563
+ 22568 5
= 2800 22569
imp 22570 89
all 22571
imp 22572 89
imp 22573 89
imp 22567 22574
imp 22575 89
imp 22576 2054
imp 22577 89
imp 22578 89
imp 22561 22579
imp 22580 89
imp 22581 89
all 22582
imp 22583 89
imp 22584 89
all 22585
imp 22586 89
imp 22547 22587
all 22588
imp 1967 9290
all 22590
imp 22591 89
imp 1963 22592
imp 22593 89
imp 22594 89
imp 1165 22595
imp 22596 89
imp 22597 89
all 22598
imp 22599 89
imp 22600 89
all 22601
imp 22602 89
= 5421 2005
imp 22604 89
all 22605
imp 22606 89
imp 22607 89
imp 2002 22608
imp 22609 89
imp 22610 1202
imp 22611 89
imp 22612 89
imp 499 22613
imp 22614 89
imp 22615 89
all 22616
imp 22617 89
imp 22618 89
all 22619
imp 22620 89
imp 1021 22621
all 22622
imp 22623 89
imp 1996 22624
imp 22625 89
imp 22626 89
imp 1165 22627
imp 22628 89
imp 22629 89
all 22630
imp 22631 89
imp 22632 89
all 22633
imp 22634 89
= 2839 2045
imp 22636 89
all 22637
imp 22638 89
imp 22639 89
imp 2043 22640
imp 22641 89
imp 22642 2054
imp 22643 89
imp 22644 89
imp 22635 22645
imp 22646 89
imp 22647 89
all 22648
imp 22649 89
imp 22650 89
all 22651
imp 22652 89
imp 22603 22653
all 22654
all 22655
spec 2069 549 4725
spec 22656 542 22657
spec 22589 1251 22658
spec 22533 17 22659
mp 22474 22660 4725
= 142 127
= 394 142
imp 18350 1709
= 2327 127
imp 22665 89
all 22666
imp 22667 89
imp 22668 2239
imp 22669 89
imp 22664 22670
imp 22671 89
imp 654 10052
imp 22672 22673
imp 9595 22674
all 22675
all 22676
all 22677
imp 22678 89
all 22679
imp 22680 89
imp 22681 89
all 22682
= 695 1251
imp 22684 89
all 22685
imp 22686 89
imp 22687 1709
+ 1251 1
= 22689 127
imp 22690 89
all 22691
imp 22692 89
imp 22693 2239
imp 22694 89
imp 22688 22695
imp 22696 89
* 183 5315
s 22698
= 7 22699
imp 22700 89
all 22701
imp 22702 89
* 1 22699
+ 22704 5
= 5421 22705
imp 22706 89
all 22707
imp 22708 89
imp 22709 89
imp 22703 22710
imp 22711 89
imp 654 22712
imp 22697 22713
imp 2258 22714
all 22715
all 22716
all 22717
imp 22718 89
all 22719
imp 22720 89
imp 22721 89
all 22722
imp 22723 89
* 183 5421
s 22725
= 7 22726
imp 22727 89
all 22728
imp 22729 89
* 1 22726
+ 22731 5
= 9748 22732
imp 22733 89
all 22734
imp 22735 89
imp 22736 89
imp 22730 22737
imp 22738 89
imp 654 22739
imp 2263 22740
imp 2258 22741
all 22742
all 22743
all 22744
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
all 22751
= 9867 755
imp 22753 89
all 22754
imp 22755 89
imp 22756 89
imp 752 22757
imp 22758 89
imp 654 22759
imp 2263 22760
imp 2258 22761
all 22762
all 22763
all 22764
imp 22765 89
all 22766
imp 22767 89
imp 22768 89
all 22769
imp 22770 89
all 22771
all 22772
spec 2278 2003 4725
spec 22773 1251 22774
spec 22752 127 22775
spec 22724 2800 22776
= 542 394
= 549 542
imp 355 9789
imp 9756 22780
all 22781
all 22782
imp 9875 2612
imp 9871 22784
all 22785
all 22786
all 22787
imp 22788 89
imp 22783 22789
imp 22790 89
* 9652 2003
s 22792
= 4591 22793
imp 22794 89
all 22795
imp 22796 89
* 1 22793
+ 22798 720
= 2800 22799
imp 22800 89
all 22801
imp 22802 89
imp 22803 89
imp 22797 22804
imp 22805 89
= 592 10021
imp 22807 89
all 22808
imp 22809 89
imp 22810 2284
+ 10021 1
= 22812 142
imp 22813 89
all 22814
imp 22815 89
imp 22816 2290
imp 22817 89
imp 22811 22818
imp 22819 89
imp 2804 991
= 9192 127
imp 22822 89
all 22823
imp 22824 89
imp 22825 2138
imp 22826 89
imp 22821 22827
imp 22828 89
imp 9898 22829
imp 22820 22830
imp 2647 22831
imp 22810 22832
all 22833
all 22834
all 22835
all 22836
imp 22837 89
imp 22806 22838
imp 22839 89
imp 22840 89
imp 22791 22841
imp 22842 89
imp 22843 89
all 22844
imp 22845 89
imp 22846 89
all 22847
= 7 9652
imp 22849 89
all 22850
imp 22851 89
imp 2959 22852
imp 13857 22853
all 22854
all 22855
= 695 9770
imp 22857 89
all 22858
imp 22859 89
= 184 9770
imp 22861 89
all 22862
imp 22863 89
imp 9509 37
imp 2848 22865
imp 22864 22866
imp 22860 22867
all 22868
all 22869
all 22870
imp 22871 89
imp 22856 22872
imp 22873 89
* 9157 753
s 22875
= 4027 22876
imp 22877 89
all 22878
imp 22879 89
* 1 22876
+ 22881 542
= 1251 22882
imp 22883 89
all 22884
imp 22885 89
imp 22886 89
imp 22880 22887
imp 22888 89
= 2296 2929
imp 22890 89
all 22891
imp 22892 89
+ 2929 1
= 22894 2929
imp 22895 89
all 22896
imp 22897 89
+ 4010 1
= 22899 4010
imp 22900 89
all 22901
imp 22902 89
* 9516 1251
s 22904
= 7 22905
imp 22906 89
all 22907
imp 22908 89
* 1 22905
+ 22910 5
= 2003 22911
imp 22912 89
all 22913
imp 22914 89
imp 22915 89
imp 22909 22916
imp 22917 89
= 7 9770
imp 22919 89
all 22920
imp 22921 89
imp 9509 22922
imp 22864 22923
all 22924
all 22925
= 695 9905
imp 22927 89
all 22928
imp 22929 89
= 184 9905
imp 22931 89
all 22932
imp 22933 89
imp 9645 37
imp 4082 22935
imp 22934 22936
imp 22930 22937
all 22938
all 22939
all 22940
imp 22941 89
imp 22926 22942
imp 22943 89
imp 355 9924
imp 9875 22945
all 22946
all 22947
imp 10029 2612
imp 10025 22949
all 22950
all 22951
all 22952
imp 22953 89
imp 22948 22954
imp 22955 89
* 9770 2800
s 22957
= 695 22958
imp 22959 89
all 22960
imp 22961 89
* 1 22958
+ 22963 127
= 2839 22964
imp 22965 89
all 22966
imp 22967 89
imp 22968 89
imp 22962 22969
imp 22970 89
= 592 10158
imp 22972 89
all 22973
imp 22974 89
imp 22975 2284
+ 10158 1
= 22977 142
imp 22978 89
all 22979
imp 22980 89
imp 22981 2290
imp 22982 89
imp 22976 22983
imp 22984 89
imp 10052 2182
imp 22985 22986
imp 2647 22987
imp 22975 22988
all 22989
all 22990
all 22991
all 22992
imp 22993 89
imp 22971 22994
imp 22995 89
imp 22996 89
imp 22956 22997
imp 22998 89
imp 22999 89
all 23000
imp 23001 89
imp 23002 89
all 23003
imp 23004 89
imp 22944 23005
imp 22918 23006
imp 11982 23007
imp 22903 23008
= 25 5315
imp 23010 89
all 23011
imp 23012 89
= 7 9905
imp 23014 89
all 23015
imp 23016 89
imp 9645 23017
imp 22934 23018
all 23019
all 23020
= 695 10059
imp 23022 89
all 23023
imp 23024 89
= 184 10059
imp 23026 89
all 23027
imp 23028 89
imp 2938 37
imp 9215 23030
imp 23029 23031
imp 23025 23032
all 23033
all 23034
all 23035
imp 23036 89
imp 23021 23037
imp 23038 89
imp 355 10078
imp 10029 23040
all 23041
all 23042
imp 10166 2612
imp 10162 23044
all 23045
all 23046
all 23047
imp 23048 89
imp 23043 23049
imp 23050 89
* 591 2839
s 23052
= 695 23053
imp 23054 89
all 23055
imp 23056 89
* 1 23053
+ 23058 127
= 2922 23059
imp 23060 89
all 23061
imp 23062 89
imp 23063 89
imp 23057 23064
imp 23065 89
= 592 10280
imp 23067 89
all 23068
imp 23069 89
imp 22712 2182
imp 2660 23071
imp 2647 23072
imp 23070 23073
all 23074
all 23075
all 23076
all 23077
imp 23078 89
imp 23066 23079
imp 23080 89
imp 23081 89
imp 23051 23082
imp 23083 89
imp 23084 89
all 23085
imp 23086 89
imp 23087 89
all 23088
imp 23089 89
imp 23039 23090
imp 2959 23091
imp 12112 23092
imp 23013 23093
all 23094
imp 2938 1967
imp 2524 23096
all 23097
all 23098
imp 9898 37
imp 9686 23100
imp 2536 23101
imp 2532 23102
all 23103
all 23104
all 23105
imp 23106 89
imp 23099 23107
imp 23108 89
= 695 13161
imp 23110 89
all 23111
imp 23112 89
+ 13166 127
= 2929 23114
imp 23115 89
all 23116
imp 23117 89
imp 23118 89
imp 23113 23119
imp 23120 89
imp 22739 2182
imp 2660 23122
imp 2647 23123
imp 2325 23124
all 23125
all 23126
all 23127
all 23128
imp 23129 89
imp 23121 23130
imp 23131 89
imp 23132 89
imp 2620 23133
imp 23134 89
imp 23135 89
all 23136
imp 23137 89
imp 23138 89
all 23139
imp 23140 89
imp 23109 23141
imp 9509 23142
imp 294 23143
imp 405 23144
all 23145
all 23146
= 2922 673
imp 23148 89
all 23149
imp 23150 89
imp 23151 89
imp 671 23152
imp 23153 89
= 4010 551
imp 23155 89
all 23156
imp 23157 89
imp 23158 89
imp 548 23159
imp 23160 89
imp 23161 1967
imp 2524 23162
all 23163
all 23164
= 5315 1886
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
imp 1884 23170
imp 23171 89
= 5315 722
imp 23173 89
all 23174
imp 23175 89
imp 23176 89
imp 719 23177
imp 23178 89
imp 23179 37
imp 23172 23180
imp 2536 23181
imp 2532 23182
all 23183
all 23184
all 23185
imp 23186 89
imp 23165 23187
imp 23188 89
= 4010 2628
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
imp 2626 23194
imp 23195 89
= 9867 2343
imp 23197 89
all 23198
imp 23199 89
imp 23200 89
imp 2341 23201
imp 23202 89
imp 23203 2182
imp 2660 23204
imp 2647 23205
imp 2325 23206
all 23207
all 23208
all 23209
all 23210
imp 23211 89
imp 23196 23212
imp 23213 89
imp 23214 89
imp 2620 23215
imp 23216 89
imp 23217 89
all 23218
imp 23219 89
imp 23220 89
all 23221
imp 23222 89
imp 23189 23223
imp 23154 23224
imp 294 23225
imp 405 23226
all 23227
all 23228
all 23229
spec 2688 753 4725
spec 23230 720 23231
spec 23147 2922 23232
spec 23095 2922 23233
spec 23009 394 23234
spec 107 2922 4725
mp 22898 23235 23236
mp 22893 23237 4725
mp 22889 23238 4725
mp 22874 23239 4725
= 720 549
= 753 720
imp 10078 1271
all 23243
imp 23244 89
imp 10130 23245
imp 23246 89
imp 23247 89
imp 1165 23248
imp 23249 89
imp 23250 89
all 23251
imp 23252 89
imp 23253 89
all 23254
imp 23255 89
imp 23256 89
all 23257
imp 1076 2023
all 23259
imp 23260 89
imp 709 23261
imp 23262 89
imp 23263 89
imp 1165 23264
imp 23265 89
imp 23266 89
all 23267
imp 23268 89
imp 23269 89
all 23270
imp 23271 89
imp 23272 89
all 23273
imp 23274 89
= 2800 1338
imp 23276 89
all 23277
imp 23278 89
imp 23279 89
imp 1336 23280
imp 23281 89
imp 23282 1202
imp 23283 89
imp 23284 89
imp 499 23285
imp 23286 89
imp 23287 89
all 23288
imp 23289 89
imp 23290 89
all 23291
imp 23292 89
imp 1076 23293
all 23294
imp 23295 89
imp 709 23296
imp 23297 89
imp 23298 89
imp 1165 23299
imp 23300 89
imp 23301 89
all 23302
imp 23303 89
imp 23304 89
all 23305
imp 23306 89
imp 23307 89
all 23308
imp 23309 89
all 23310
spec 1375 127 4725
spec 23311 17 23312
spec 23275 4010 23313
= 1251 753
= 1 1251
s 10059
* 23317 5
s 23318
= 11227 23319
imp 23320 89
all 23321
imp 23322 89
* 1 23319
+ 23324 2839
= 17 23325
imp 23326 89
all 23327
imp 23328 89
imp 23329 89
imp 23323 23330
imp 23331 89
= 7 10188
imp 23333 89
all 23334
imp 23335 89
imp 23336 14190
all 23337
imp 23338 89
imp 23332 23339
imp 23340 89
imp 23341 89
imp 1165 23342
imp 23343 89
imp 23344 89
all 23345
imp 23346 89
imp 23347 89
all 23348
imp 23349 89
imp 2804 1709
imp 22825 2239
imp 23352 89
imp 23351 23353
imp 23354 89
* 183 9748
s 23356
= 7 23357
imp 23358 89
all 23359
imp 23360 89
* 1 23357
+ 23362 5
= 9867 23363
imp 23364 89
all 23365
imp 23366 89
imp 23367 89
imp 23361 23368
imp 23369 89
imp 1893 23370
imp 23355 23371
imp 10025 23372
all 23373
all 23374
all 23375
* 2711 4010
s 23377
= 4591 23378
imp 23379 89
all 23380
imp 23381 89
* 1 23378
+ 23383 720
= 5315 23384
imp 23385 89
all 23386
imp 23387 89
imp 23388 89
imp 23382 23389
imp 23390 89
= 2327 5421
imp 23392 89
all 23393
imp 23394 89
= 22689 9748
imp 23396 89
all 23397
imp 23398 89
* 4592 5315
s 23400
= 5524 23401
imp 23402 89
all 23403
imp 23404 89
* 1 23401
+ 23406 753
= 5421 23407
imp 23408 89
all 23409
imp 23410 89
imp 23411 89
imp 23405 23412
imp 23413 89
= 695 2839
imp 23415 89
all 23416
imp 23417 89
imp 23418 1709
= 14461 127
imp 23420 89
all 23421
imp 23422 89
imp 23423 2239
imp 23424 89
imp 23419 23425
imp 23426 89
* 183 9867
s 23428
= 7 23429
imp 23430 89
all 23431
imp 23432 89
* 1 23429
+ 23434 5
= 10021 23435
imp 23436 89
all 23437
imp 23438 89
imp 23439 89
imp 23433 23440
imp 23441 89
imp 1345 23442
imp 23427 23443
imp 10162 23444
all 23445
all 23446
all 23447
s 10188
* 23449 5
s 23450
= 11308 23451
imp 23452 89
all 23453
imp 23454 89
* 1 23451
+ 23456 2922
= 17 23457
imp 23458 89
all 23459
imp 23460 89
imp 23461 89
imp 23455 23462
imp 23463 89
= 7 10301
imp 23465 89
all 23466
imp 23467 89
imp 23468 14297
all 23469
imp 23470 89
imp 23464 23471
imp 23472 89
imp 23473 89
imp 1165 23474
imp 23475 89
imp 23476 89
all 23477
imp 23478 89
imp 23479 89
all 23480
imp 23481 89
= 2003 910
imp 10265 23483
imp 23482 23484
imp 23448 23485
imp 23414 23486
imp 23399 23487
= 14434 9867
imp 23489 89
all 23490
imp 23491 89
* 2811 5421
s 23493
= 5571 23494
imp 23495 89
all 23496
imp 23497 89
* 1 23494
+ 23499 1251
= 9748 23500
imp 23501 89
all 23502
imp 23503 89
imp 23504 89
imp 23498 23505
imp 23506 89
imp 20994 1709
+ 2922 1
= 23509 127
imp 23510 89
all 23511
imp 23512 89
imp 23513 2239
imp 23514 89
imp 23508 23515
imp 23516 89
* 183 10021
s 23518
= 7 23519
imp 23520 89
all 23521
imp 23522 89
* 1 23519
+ 23524 5
= 10158 23525
imp 23526 89
all 23527
imp 23528 89
imp 23529 89
imp 23523 23530
imp 23531 89
imp 1260 23532
imp 23517 23533
imp 10284 23534
all 23535
all 23536
all 23537
s 10301
* 23539 5
s 23540
= 592 23541
imp 23542 89
all 23543
imp 23544 89
* 1 23541
+ 23546 142
= 17 23547
imp 23548 89
all 23549
imp 23550 89
imp 23551 89
imp 23545 23552
imp 23553 89
s 10280
= 7 23555
imp 23556 89
all 23557
imp 23558 89
imp 23559 14399
all 23560
imp 23561 89
imp 23554 23562
imp 23563 89
imp 23564 89
imp 1165 23565
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
imp 10320 4145
all 23574
imp 23575 89
imp 10346 23576
imp 23577 89
imp 23578 89
imp 1165 23579
imp 23580 89
imp 23581 89
all 23582
imp 23583 89
imp 23584 89
all 23585
imp 23586 89
= 5 3970
imp 23587 23588
imp 23573 23589
imp 23538 23590
imp 23507 23591
imp 23492 23592
all 23593
= 9192 10021
imp 23595 89
all 23596
imp 23597 89
* 2828 9748
s 23599
= 695 23600
imp 23601 89
all 23602
imp 23603 89
* 1 23600
+ 23605 127
= 9867 23606
imp 23607 89
all 23608
imp 23609 89
imp 23610 89
imp 23604 23611
imp 23612 89
= 695 11839
imp 23614 89
all 23615
imp 23616 89
imp 9369 1709
= 22894 127
imp 23619 89
all 23620
imp 23621 89
imp 23622 2239
imp 23623 89
imp 23618 23624
imp 23625 89
* 183 10158
s 23627
= 7 23628
imp 23629 89
all 23630
imp 23631 89
* 1 23628
+ 23633 5
= 10280 23634
imp 23635 89
all 23636
imp 23637 89
imp 23638 89
imp 23632 23639
imp 23640 89
imp 2012 23641
imp 23626 23642
imp 23617 23643
all 23644
all 23645
all 23646
s 23555
* 23648 5
s 23649
= 592 23650
imp 23651 89
all 23652
imp 23653 89
* 1 23650
+ 23655 142
= 17 23656
imp 23657 89
all 23658
imp 23659 89
imp 23660 89
imp 23654 23661
imp 23662 89
s 11839
= 7 23664
imp 23665 89
all 23666
imp 23667 89
* 313 11839
s 23669
= 7 23670
imp 23671 89
all 23672
imp 23673 89
* 1 23670
+ 23675 5
= 11983 23676
imp 23677 89
all 23678
imp 23679 89
imp 23680 89
imp 23674 23681
imp 23682 89
imp 23683 1202
imp 23684 89
imp 23685 89
imp 499 23686
imp 23687 89
imp 23688 89
all 23689
imp 23690 89
imp 23691 89
all 23692
imp 23693 89
imp 23668 23694
all 23695
imp 23696 89
imp 23663 23697
imp 23698 89
imp 23699 89
imp 1165 23700
imp 23701 89
imp 23702 89
all 23703
imp 23704 89
imp 23705 89
all 23706
imp 23707 89
* 23555 5
s 23709
= 695 23710
imp 23711 89
all 23712
imp 23713 89
* 1 23710
+ 23715 127
= 17 23716
imp 23717 89
all 23718
imp 23719 89
imp 23720 89
imp 23714 23721
imp 23722 89
= 7 11839
imp 23724 89
all 23725
imp 23726 89
imp 23727 2859
all 23728
imp 23729 89
imp 23723 23730
imp 23731 89
imp 23732 89
imp 1165 23733
imp 23734 89
imp 23735 89
all 23736
imp 23737 89
imp 23738 89
all 23739
imp 23740 89
imp 23741 2907
imp 23708 23742
imp 23647 23743
imp 23613 23744
imp 23598 23745
all 23746
all 23747
= 143 10158
imp 23749 89
all 23750
imp 23751 89
* 591 9867
s 23753
= 695 23754
imp 23755 89
all 23756
imp 23757 89
* 1 23754
+ 23759 127
= 10021 23760
imp 23761 89
all 23762
imp 23763 89
imp 23764 89
imp 23758 23765
imp 23766 89
= 695 11983
imp 23768 89
all 23769
imp 23770 89
* 183 10280
s 23772
= 7 23773
imp 23774 89
all 23775
imp 23776 89
* 1 23773
+ 23778 5
= 11839 23779
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
imp 23777 23784
imp 23785 89
imp 4134 23786
imp 2263 23787
imp 23771 23788
all 23789
all 23790
all 23791
s 23664
* 23793 5
s 23794
= 592 23795
imp 23796 89
all 23797
imp 23798 89
* 1 23795
+ 23800 142
= 17 23801
imp 23802 89
all 23803
imp 23804 89
imp 23805 89
imp 23799 23806
imp 23807 89
s 11983
= 7 23809
imp 23810 89
all 23811
imp 23812 89
* 313 11983
s 23814
= 7 23815
imp 23816 89
all 23817
imp 23818 89
* 1 23815
+ 23820 5
= 12113 23821
imp 23822 89
all 23823
imp 23824 89
imp 23825 89
imp 23819 23826
imp 23827 89
imp 23828 1202
imp 23829 89
imp 23830 89
imp 499 23831
imp 23832 89
imp 23833 89
all 23834
imp 23835 89
imp 23836 89
all 23837
imp 23838 89
imp 23813 23839
all 23840
imp 23841 89
imp 23808 23842
imp 23843 89
imp 23844 89
imp 1165 23845
imp 23846 89
imp 23847 89
all 23848
imp 23849 89
imp 23850 89
all 23851
imp 23852 89
* 23664 5
s 23854
= 695 23855
imp 23856 89
all 23857
imp 23858 89
* 1 23855
+ 23860 127
= 17 23861
imp 23862 89
all 23863
imp 23864 89
imp 23865 89
imp 23859 23866
imp 23867 89
= 7 11983
imp 23869 89
all 23870
imp 23871 89
imp 23872 4093
all 23873
imp 23874 89
imp 23868 23875
imp 23876 89
imp 23877 89
imp 1165 23878
imp 23879 89
imp 23880 89
all 23881
imp 23882 89
imp 23883 89
all 23884
imp 23885 89
imp 23886 2907
imp 23853 23887
imp 23792 23888
imp 23767 23889
imp 23752 23890
all 23891
all 23892
all 23893
= 143 10280
imp 23895 89
all 23896
imp 23897 89
* 591 10021
s 23899
= 695 23900
imp 23901 89
all 23902
imp 23903 89
* 1 23900
+ 23905 127
= 10158 23906
imp 23907 89
all 23908
imp 23909 89
imp 23910 89
imp 23904 23911
imp 23912 89
= 695 12113
imp 23914 89
all 23915
imp 23916 89
* 183 11839
s 23918
= 7 23919
imp 23920 89
all 23921
imp 23922 89
* 1 23919
+ 23924 5
= 11983 23925
imp 23926 89
all 23927
imp 23928 89
imp 23929 89
imp 23923 23930
imp 23931 89
imp 8983 23932
imp 2263 23933
imp 23917 23934
all 23935
all 23936
all 23937
s 23809
* 23939 5
s 23940
= 592 23941
imp 23942 89
all 23943
imp 23944 89
* 1 23941
+ 23946 142
= 17 23947
imp 23948 89
all 23949
imp 23950 89
imp 23951 89
imp 23945 23952
imp 23953 89
s 12113
= 7 23955
imp 23956 89
all 23957
imp 23958 89
* 313 12113
s 23960
= 7 23961
imp 23962 89
all 23963
imp 23964 89
* 1 23961
+ 23966 5
= 12228 23967
imp 23968 89
all 23969
imp 23970 89
imp 23971 89
imp 23965 23972
imp 23973 89
imp 23974 1202
imp 23975 89
imp 23976 89
imp 499 23977
imp 23978 89
imp 23979 89
all 23980
imp 23981 89
imp 23982 89
all 23983
imp 23984 89
imp 23959 23985
all 23986
imp 23987 89
imp 23954 23988
imp 23989 89
imp 23990 89
imp 1165 23991
imp 23992 89
imp 23993 89
all 23994
imp 23995 89
imp 23996 89
all 23997
imp 23998 89
* 23809 5
s 24000
= 695 24001
imp 24002 89
all 24003
imp 24004 89
* 1 24001
+ 24006 127
= 17 24007
imp 24008 89
all 24009
imp 24010 89
imp 24011 89
imp 24005 24012
imp 24013 89
= 7 12113
imp 24015 89
all 24016
imp 24017 89
= 2929 2005
imp 24019 89
all 24020
imp 24021 89
imp 24022 89
imp 2002 24023
imp 24024 89
imp 24025 1202
imp 24026 89
imp 24027 89
imp 499 24028
imp 24029 89
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
all 24034
imp 24035 89
imp 24018 24036
all 24037
imp 24038 89
imp 24014 24039
imp 24040 89
imp 24041 89
imp 1165 24042
imp 24043 89
imp 24044 89
all 24045
imp 24046 89
imp 24047 89
all 24048
imp 24049 89
imp 24050 2907
imp 23999 24051
imp 23938 24052
imp 23913 24053
imp 23898 24054
all 24055
all 24056
all 24057
all 24058
= 143 11839
imp 24060 89
all 24061
imp 24062 89
* 591 10158
s 24064
= 695 24065
imp 24066 89
all 24067
imp 24068 89
* 1 24065
+ 24070 127
= 10280 24071
imp 24072 89
all 24073
imp 24074 89
imp 24075 89
imp 24069 24076
imp 24077 89
= 695 12228
imp 24079 89
all 24080
imp 24081 89
* 183 11983
s 24083
= 7 24084
imp 24085 89
all 24086
imp 24087 89
* 1 24084
+ 24089 5
= 12113 24090
imp 24091 89
all 24092
imp 24093 89
imp 24094 89
imp 24088 24095
imp 24096 89
imp 1345 24097
imp 2263 24098
imp 24082 24099
all 24100
all 24101
all 24102
s 23955
* 24104 5
s 24105
= 592 24106
imp 24107 89
all 24108
imp 24109 89
* 1 24106
+ 24111 142
= 17 24112
imp 24113 89
all 24114
imp 24115 89
imp 24116 89
imp 24110 24117
imp 24118 89
s 12228
= 7 24120
imp 24121 89
all 24122
imp 24123 89
* 313 12228
s 24125
= 7 24126
imp 24127 89
all 24128
imp 24129 89
v n28
* 1 24126
+ 24132 5
= 24131 24133
imp 24134 89
all 24135
imp 24136 89
imp 24137 89
imp 24130 24138
imp 24139 89
imp 24140 1202
imp 24141 89
imp 24142 89
imp 499 24143
imp 24144 89
imp 24145 89
all 24146
imp 24147 89
imp 24148 89
all 24149
imp 24150 89
imp 24124 24151
all 24152
imp 24153 89
imp 24119 24154
imp 24155 89
imp 24156 89
imp 1165 24157
imp 24158 89
imp 24159 89
all 24160
imp 24161 89
imp 24162 89
all 24163
imp 24164 89
* 23955 5
s 24166
= 695 24167
imp 24168 89
all 24169
imp 24170 89
* 1 24167
+ 24172 127
= 17 24173
imp 24174 89
all 24175
imp 24176 89
imp 24177 89
imp 24171 24178
imp 24179 89
= 7 12228
imp 24181 89
all 24182
imp 24183 89
imp 24184 2023
all 24185
imp 24186 89
imp 24180 24187
imp 24188 89
imp 24189 89
imp 1165 24190
imp 24191 89
imp 24192 89
all 24193
imp 24194 89
imp 24195 89
all 24196
imp 24197 89
imp 24198 2907
imp 24165 24199
imp 24103 24200
imp 24078 24201
imp 24063 24202
all 24203
all 24204
all 24205
all 24206
all 24207
= 143 11983
imp 24209 89
all 24210
imp 24211 89
= 11839 2792
imp 24213 89
all 24214
imp 24215 89
imp 24216 89
imp 2790 24217
imp 24218 89
= 695 24131
imp 24220 89
all 24221
imp 24222 89
= 12228 2343
imp 24224 89
all 24225
imp 24226 89
imp 24227 89
imp 2341 24228
imp 24229 89
imp 1345 24230
imp 2263 24231
imp 24223 24232
all 24233
all 24234
all 24235
s 24120
* 24237 5
s 24238
= 592 24239
imp 24240 89
all 24241
imp 24242 89
* 1 24239
+ 24244 142
= 17 24245
imp 24246 89
all 24247
imp 24248 89
imp 24249 89
imp 24243 24250
imp 24251 89
s 24131
= 7 24253
imp 24254 89
all 24255
imp 24256 89
v n29
= 24258 2841
imp 24259 89
all 24260
imp 24261 89
imp 24262 89
imp 2838 24263
imp 24264 89
imp 24265 1202
imp 24266 89
imp 24267 89
imp 499 24268
imp 24269 89
imp 24270 89
all 24271
imp 24272 89
imp 24273 89
all 24274
imp 24275 89
imp 24257 24276
all 24277
imp 24278 89
imp 24252 24279
imp 24280 89
imp 24281 89
imp 1165 24282
imp 24283 89
imp 24284 89
all 24285
imp 24286 89
imp 24287 89
all 24288
imp 24289 89
* 24120 5
s 24291
= 695 24292
imp 24293 89
all 24294
imp 24295 89
* 1 24292
+ 24297 127
= 17 24298
imp 24299 89
all 24300
imp 24301 89
imp 24302 89
imp 24296 24303
imp 24304 89
= 7 24131
imp 24306 89
all 24307
imp 24308 89
imp 24309 2023
all 24310
imp 24311 89
imp 24305 24312
imp 24313 89
imp 24314 89
imp 1165 24315
imp 24316 89
imp 24317 89
all 24318
imp 24319 89
imp 24320 89
all 24321
imp 24322 89
imp 24323 2907
imp 24290 24324
imp 24236 24325
imp 24219 24326
imp 24212 24327
all 24328
all 24329
all 24330
all 24331
all 24332
all 24333
= 143 12113
imp 24335 89
all 24336
imp 24337 89
= 695 24258
imp 24339 89
all 24340
imp 24341 89
imp 24342 2806
all 24343
all 24344
all 24345
s 24253
* 24347 5
s 24348
= 592 24349
imp 24350 89
all 24351
imp 24352 89
* 1 24349
+ 24354 142
= 17 24355
imp 24356 89
all 24357
imp 24358 89
imp 24359 89
imp 24353 24360
imp 24361 89
s 24258
= 7 24363
imp 24364 89
all 24365
imp 24366 89
imp 24367 2859
all 24368
imp 24369 89
imp 24362 24370
imp 24371 89
imp 24372 89
imp 1165 24373
imp 24374 89
imp 24375 89
all 24376
imp 24377 89
imp 24378 89
all 24379
imp 24380 89
* 24253 5
s 24382
= 695 24383
imp 24384 89
all 24385
imp 24386 89
* 1 24383
+ 24388 127
= 17 24389
imp 24390 89
all 24391
imp 24392 89
imp 24393 89
imp 24387 24394
imp 24395 89
= 7 24258
imp 24397 89
all 24398
imp 24399 89
imp 24400 2023
all 24401
imp 24402 89
imp 24396 24403
imp 24404 89
imp 24405 89
imp 1165 24406
imp 24407 89
imp 24408 89
all 24409
imp 24410 89
imp 24411 89
all 24412
imp 24413 89
imp 24414 2907
imp 24381 24415
imp 24346 24416
imp 2799 24417
imp 24338 24418
all 24419
all 24420
all 24421
all 24422
all 24423
all 24424
all 24425
spec 2920 5315 4725
spec 24426 4010 24427
spec 24334 2929 24428
spec 24208 142 24429
spec 24059 127 24430
spec 23894 720 24431
spec 23748 549 24432
spec 23594 1251 24433
spec 23488 1 24434
mp 23395 24435 4725
mp 23391 24436 4725
mp 23376 24437 4725
mp 23350 24438 4725
mp 23256 24439 4725
refl 1251
law 24441
subst 14717 1251 1022 24440 24442
= 3176 1
refl 753
law 24445
subst 23316 753 13495 4725 24446
= 910 14006
= 5524 10061
imp 24449 89
all 24450
imp 24451 89
+ 10066 753
= 17 24453
imp 24454 89
all 24455
imp 24456 89
imp 24457 89
imp 24452 24458
imp 24459 89
imp 10078 11892
all 24461
imp 24462 89
imp 24460 24463
imp 24464 89
imp 24465 89
imp 1165 24466
imp 24467 89
imp 24468 89
all 24469
imp 24470 89
imp 24471 89
all 24472
imp 24473 89
imp 9939 729
imp 17375 24475
imp 10025 24476
all 24477
all 24478
all 24479
imp 777 9924
imp 9875 24481
all 24482
all 24483
imp 2706 37
imp 17197 24485
imp 10029 24486
imp 10025 24487
all 24488
all 24489
all 24490
imp 24491 89
imp 24484 24492
imp 24493 89
imp 10093 762
imp 3015 24495
imp 10162 24496
all 24497
all 24498
all 24499
imp 10203 10254
imp 24501 89
imp 24502 89
imp 1165 24503
imp 24504 89
imp 24505 89
all 24506
imp 24507 89
imp 24508 89
all 24509
imp 24510 89
imp 10207 14078
all 24512
imp 24513 89
imp 10251 24514
imp 24515 89
imp 24516 89
imp 1165 24517
imp 24518 89
imp 24519 89
all 24520
imp 24521 89
imp 24522 89
all 24523
imp 24524 89
imp 24525 119
imp 24511 24526
imp 24500 24527
imp 10174 24528
imp 558 10207
imp 10166 24530
all 24531
all 24532
imp 10288 2567
imp 10284 24534
all 24535
all 24536
all 24537
imp 24538 89
imp 24533 24539
imp 24540 89
imp 11881 2551
imp 9413 24542
imp 10284 24543
all 24544
all 24545
all 24546
imp 10316 23576
imp 24548 89
imp 24549 89
imp 1165 24550
imp 24551 89
imp 24552 89
all 24553
imp 24554 89
imp 24555 89
all 24556
imp 24557 89
imp 10320 14190
all 24559
imp 24560 89
imp 10346 24561
imp 24562 89
imp 24563 89
imp 1165 24564
imp 24565 89
imp 24566 89
all 24567
imp 24568 89
imp 24569 89
all 24570
imp 24571 89
imp 24572 119
imp 24558 24573
imp 24547 24574
imp 24541 24575
all 24576
= 720 2699
imp 24578 89
all 24579
imp 24580 89
imp 24581 89
imp 2697 24582
imp 24583 89
imp 24584 10320
imp 10288 24585
all 24586
all 24587
= 184 11839
imp 24589 89
all 24590
imp 24591 89
= 753 1177
imp 24593 89
all 24594
imp 24595 89
imp 24596 89
imp 1175 24597
imp 24598 89
= 753 551
imp 24600 89
all 24601
imp 24602 89
imp 24603 89
imp 548 24604
imp 24605 89
imp 24606 37
imp 24599 24607
imp 24592 24608
imp 23617 24609
all 24610
all 24611
all 24612
imp 24613 89
imp 24588 24614
imp 24615 89
= 753 3008
imp 24617 89
all 24618
imp 24619 89
imp 24620 89
imp 3007 24621
imp 24622 89
imp 14067 2350
imp 24623 24624
imp 23617 24625
all 24626
all 24627
all 24628
= 592 23710
imp 24630 89
all 24631
imp 24632 89
+ 23715 142
= 17 24634
imp 24635 89
all 24636
imp 24637 89
imp 24638 89
imp 24633 24639
imp 24640 89
imp 24641 23730
imp 24642 89
imp 24643 89
imp 1165 24644
imp 24645 89
imp 24646 89
all 24647
imp 24648 89
imp 24649 89
all 24650
imp 24651 89
imp 23727 14297
all 24653
imp 24654 89
imp 23723 24655
imp 24656 89
imp 24657 89
imp 1165 24658
imp 24659 89
imp 24660 89
all 24661
imp 24662 89
imp 24663 89
all 24664
imp 24665 89
imp 24666 119
imp 24652 24667
imp 24629 24668
imp 24616 24669
all 24670
all 24671
imp 2706 23727
imp 24592 24673
all 24674
all 24675
= 184 11983
imp 24677 89
all 24678
imp 24679 89
imp 24680 2973
imp 23771 24681
all 24682
all 24683
all 24684
imp 24685 89
imp 24676 24686
imp 24687 89
imp 14179 2959
imp 3015 24689
imp 23771 24690
all 24691
all 24692
all 24693
= 592 23855
imp 24695 89
all 24696
imp 24697 89
+ 23860 142
= 17 24699
imp 24700 89
all 24701
imp 24702 89
imp 24703 89
imp 24698 24704
imp 24705 89
imp 24706 23875
imp 24707 89
imp 24708 89
imp 1165 24709
imp 24710 89
imp 24711 89
all 24712
imp 24713 89
imp 24714 89
all 24715
imp 24716 89
imp 23872 14399
all 24718
imp 24719 89
imp 23868 24720
imp 24721 89
imp 24722 89
imp 1165 24723
imp 24724 89
imp 24725 89
all 24726
imp 24727 89
imp 24728 89
all 24729
imp 24730 89
imp 24731 119
imp 24717 24732
imp 24694 24733
imp 24688 24734
all 24735
all 24736
all 24737
imp 2706 23872
imp 24680 24739
all 24740
all 24741
= 184 12113
imp 24743 89
all 24744
imp 24745 89
imp 24746 2973
imp 23917 24747
all 24748
all 24749
all 24750
imp 24751 89
imp 24742 24752
imp 24753 89
= 10280 1338
imp 24755 89
all 24756
imp 24757 89
imp 24758 89
imp 1336 24759
imp 24760 89
imp 24761 9509
imp 3015 24762
imp 23917 24763
all 24764
all 24765
all 24766
= 592 24001
imp 24768 89
all 24769
imp 24770 89
+ 24006 142
= 17 24772
imp 24773 89
all 24774
imp 24775 89
imp 24776 89
imp 24771 24777
imp 24778 89
imp 24018 9226
all 24780
imp 24781 89
imp 24779 24782
imp 24783 89
imp 24784 89
imp 1165 24785
imp 24786 89
imp 24787 89
all 24788
imp 24789 89
imp 24790 89
all 24791
imp 24792 89
= 11983 2005
imp 24794 89
all 24795
imp 24796 89
imp 24797 89
imp 2002 24798
imp 24799 89
imp 24800 1202
imp 24801 89
imp 24802 89
imp 499 24803
imp 24804 89
imp 24805 89
all 24806
imp 24807 89
imp 24808 89
all 24809
imp 24810 89
imp 24018 24811
all 24812
imp 24813 89
imp 24014 24814
imp 24815 89
imp 24816 89
imp 1165 24817
imp 24818 89
imp 24819 89
all 24820
imp 24821 89
imp 24822 89
all 24823
imp 24824 89
imp 24825 119
imp 24793 24826
imp 24767 24827
imp 24754 24828
all 24829
all 24830
all 24831
all 24832
imp 2706 24018
imp 24746 24834
all 24835
all 24836
= 184 12228
imp 24838 89
all 24839
imp 24840 89
imp 24841 2973
imp 24082 24842
all 24843
all 24844
all 24845
imp 24846 89
imp 24837 24847
imp 24848 89
imp 1345 9645
imp 3015 24850
imp 24082 24851
all 24852
all 24853
all 24854
= 592 24167
imp 24856 89
all 24857
imp 24858 89
+ 24172 142
= 17 24860
imp 24861 89
all 24862
imp 24863 89
imp 24864 89
imp 24859 24865
imp 24866 89
imp 24184 9697
all 24868
imp 24869 89
imp 24867 24870
imp 24871 89
imp 24872 89
imp 1165 24873
imp 24874 89
imp 24875 89
all 24876
imp 24877 89
imp 24878 89
all 24879
imp 24880 89
imp 24198 119
imp 24881 24882
imp 24855 24883
imp 24849 24884
all 24885
all 24886
all 24887
all 24888
all 24889
imp 2706 24184
imp 24841 24891
all 24892
all 24893
= 184 24131
imp 24895 89
all 24896
imp 24897 89
imp 24898 2973
imp 24223 24899
all 24900
all 24901
all 24902
imp 24903 89
imp 24894 24904
imp 24905 89
= 2929 2343
imp 24907 89
all 24908
imp 24909 89
imp 24910 89
imp 2341 24911
imp 24912 89
imp 1345 24913
imp 3015 24914
imp 24223 24915
all 24916
all 24917
all 24918
= 592 24292
imp 24920 89
all 24921
imp 24922 89
+ 24297 142
= 17 24924
imp 24925 89
all 24926
imp 24927 89
imp 24928 89
imp 24923 24929
imp 24930 89
= 5315 2841
imp 24932 89
all 24933
imp 24934 89
imp 24935 89
imp 2838 24936
imp 24937 89
imp 24938 1202
imp 24939 89
imp 24940 89
imp 499 24941
imp 24942 89
imp 24943 89
all 24944
imp 24945 89
imp 24946 89
all 24947
imp 24948 89
imp 24309 24949
all 24950
imp 24951 89
imp 24931 24952
imp 24953 89
imp 24954 89
imp 1165 24955
imp 24956 89
imp 24957 89
all 24958
imp 24959 89
imp 24960 89
all 24961
imp 24962 89
imp 24323 119
imp 24963 24964
imp 24919 24965
imp 24906 24966
all 24967
all 24968
all 24969
all 24970
all 24971
all 24972
imp 2706 24309
imp 24898 24974
all 24975
all 24976
= 184 24258
imp 24978 89
all 24979
imp 24980 89
imp 24981 2973
imp 24342 24982
all 24983
all 24984
all 24985
imp 24986 89
imp 24977 24987
imp 24988 89
imp 24342 3062
all 24990
all 24991
all 24992
= 592 24383
imp 24994 89
all 24995
imp 24996 89
+ 24388 142
= 17 24998
imp 24999 89
all 25000
imp 25001 89
imp 25002 89
imp 24997 25003
imp 25004 89
imp 24400 2859
all 25006
imp 25007 89
imp 25005 25008
imp 25009 89
imp 25010 89
imp 1165 25011
imp 25012 89
imp 25013 89
all 25014
imp 25015 89
imp 25016 89
all 25017
imp 25018 89
imp 24414 119
imp 25019 25020
imp 24993 25021
imp 24989 25022
all 25023
all 25024
all 25025
all 25026
all 25027
all 25028
all 25029
spec 25030 142 4725
spec 24973 127 25031
spec 24890 2922 25032
spec 24833 2839 25033
spec 24738 17 25034
spec 24672 5 25035
spec 24577 1 25036
spec 24529 542 25037
mp 24494 25038 4725
= 695 10188
imp 25040 89
all 25041
imp 25042 89
= 184 9673
imp 25044 89
all 25045
imp 25046 89
+ 9678 17
= 4010 25048
imp 25049 89
all 25050
imp 25051 89
imp 25052 89
imp 25047 25053
imp 25054 89
imp 9939 23370
imp 25055 25056
imp 25043 25057
all 25058
all 25059
all 25060
imp 23418 991
imp 23423 2138
imp 25063 89
imp 25062 25064
imp 25065 89
imp 10052 25066
imp 22985 25067
imp 2635 25068
imp 22975 25069
all 25070
all 25071
all 25072
all 25073
imp 2243 23443
imp 10162 25075
all 25076
all 25077
all 25078
imp 23070 2284
+ 10280 1
= 25081 142
imp 25082 89
all 25083
imp 25084 89
imp 25085 2290
imp 25086 89
imp 25080 25087
imp 25088 89
imp 22712 2142
imp 25089 25090
imp 2799 25091
imp 23070 25092
all 25093
all 25094
all 25095
all 25096
= 695 10301
imp 25098 89
all 25099
imp 25100 89
= 184 9791
imp 25102 89
all 25103
imp 25104 89
+ 9796 17
= 5315 25106
imp 25107 89
all 25108
imp 25109 89
imp 25110 89
imp 25105 25111
imp 25112 89
imp 10093 23442
imp 25113 25114
imp 25101 25115
all 25116
all 25117
all 25118
imp 25119 24500
imp 10174 25120
imp 25097 25121
imp 25079 25122
imp 2243 23533
imp 1659 25124
all 25125
all 25126
all 25127
imp 22739 2142
imp 2512 25129
imp 2499 25130
imp 2503 25131
all 25132
all 25133
all 25134
all 25135
imp 558 1628
imp 1714 25137
all 25138
all 25139
imp 541 2567
imp 1659 25141
all 25142
all 25143
all 25144
imp 25145 89
imp 25140 25146
imp 25147 89
= 184 9926
imp 25149 89
all 25150
imp 25151 89
+ 9931 17
= 5421 25153
imp 25154 89
all 25155
imp 25156 89
imp 25157 89
imp 25152 25158
imp 25159 89
imp 11881 23532
imp 25160 25161
imp 2985 25162
all 25163
all 25164
all 25165
imp 1659 24543
all 25167
all 25168
all 25169
imp 25166 25170
imp 25148 25171
imp 25136 25172
imp 25128 25173
all 25174
imp 2243 23642
imp 1659 25176
all 25177
all 25178
all 25179
= 1251 2792
imp 25181 89
all 25182
imp 25183 89
imp 25184 89
imp 2790 25185
imp 25186 89
imp 23370 2142
imp 2512 25188
imp 25187 25189
imp 2503 25190
all 25191
all 25192
all 25193
all 25194
imp 24584 1628
imp 1714 25196
all 25197
all 25198
imp 541 24608
imp 1659 25200
all 25201
all 25202
all 25203
imp 25204 89
imp 25199 25205
imp 25206 89
= 184 10080
imp 25208 89
all 25209
imp 25210 89
+ 10085 17
= 9748 25212
imp 25213 89
all 25214
imp 25215 89
imp 25216 89
imp 25211 25217
imp 25218 89
imp 14067 23641
imp 25219 25220
imp 2985 25221
all 25222
all 25223
all 25224
imp 1659 24625
all 25226
all 25227
all 25228
imp 25225 25229
imp 25207 25230
imp 25195 25231
imp 25180 25232
all 25233
all 25234
imp 2243 23787
imp 1659 25236
all 25237
all 25238
all 25239
imp 23442 2142
imp 2512 25241
imp 2799 25242
imp 2503 25243
all 25244
all 25245
all 25246
all 25247
= 184 11868
imp 25249 89
all 25250
imp 25251 89
+ 11873 17
= 9867 25253
imp 25254 89
all 25255
imp 25256 89
imp 25257 89
imp 25252 25258
imp 25259 89
imp 14179 23786
imp 25260 25261
imp 2985 25262
all 25263
all 25264
all 25265
imp 1659 24690
all 25267
all 25268
all 25269
imp 25266 25270
imp 2981 25271
imp 25248 25272
imp 25240 25273
all 25274
all 25275
all 25276
imp 2243 23933
imp 1659 25278
all 25279
all 25280
all 25281
imp 23532 2142
imp 2512 25283
imp 2799 25284
imp 2503 25285
all 25286
all 25287
all 25288
all 25289
= 184 14054
imp 25291 89
all 25292
imp 25293 89
+ 14059 17
= 10021 25295
imp 25296 89
all 25297
imp 25298 89
imp 25299 89
imp 25294 25300
imp 25301 89
imp 14286 23932
imp 25302 25303
imp 2985 25304
all 25305
all 25306
all 25307
= 2839 755
imp 25309 89
all 25310
imp 25311 89
imp 25312 89
imp 752 25313
imp 25314 89
imp 14286 25315
imp 3015 25316
imp 1659 25317
all 25318
all 25319
all 25320
imp 25308 25321
imp 2981 25322
imp 25290 25323
imp 25282 25324
all 25325
all 25326
all 25327
all 25328
imp 2243 24098
imp 1659 25330
all 25331
all 25332
all 25333
imp 23641 2142
imp 2512 25335
imp 2799 25336
imp 2503 25337
all 25338
all 25339
all 25340
all 25341
= 184 14166
imp 25343 89
all 25344
imp 25345 89
+ 14171 17
= 10158 25347
imp 25348 89
all 25349
imp 25350 89
imp 25351 89
imp 25346 25352
imp 25353 89
imp 14388 24097
imp 25354 25355
imp 2985 25356
all 25357
all 25358
all 25359
imp 14388 762
imp 3015 25361
imp 1659 25362
all 25363
all 25364
all 25365
imp 25360 25366
imp 2981 25367
imp 25342 25368
imp 25334 25369
all 25370
all 25371
all 25372
all 25373
all 25374
* 183 12113
s 25376
= 7 25377
imp 25378 89
all 25379
imp 25380 89
* 1 25377
+ 25382 5
= 12228 25383
imp 25384 89
all 25385
imp 25386 89
imp 25387 89
imp 25381 25388
imp 25389 89
imp 1345 25390
imp 2243 25391
imp 1659 25392
all 25393
all 25394
all 25395
= 11839 2952
imp 25397 89
all 25398
imp 25399 89
imp 25400 89
imp 2950 25401
imp 25402 89
imp 25403 2142
imp 2512 25404
imp 2799 25405
imp 2503 25406
all 25407
all 25408
all 25409
all 25410
= 10280 2990
imp 25412 89
all 25413
imp 25414 89
imp 25415 89
imp 2989 25416
imp 25417 89
imp 23683 25390
imp 25418 25419
imp 2985 25420
all 25421
all 25422
all 25423
imp 23683 762
imp 3015 25425
imp 1659 25426
all 25427
all 25428
all 25429
imp 25424 25430
imp 2981 25431
imp 25411 25432
imp 25396 25433
all 25434
all 25435
all 25436
all 25437
all 25438
all 25439
* 183 12228
s 25441
= 7 25442
imp 25443 89
all 25444
imp 25445 89
* 1 25442
+ 25447 5
= 24131 25448
imp 25449 89
all 25450
imp 25451 89
imp 25452 89
imp 25446 25453
imp 25454 89
imp 1345 25455
imp 2243 25456
imp 1659 25457
all 25458
all 25459
all 25460
imp 23828 25455
imp 2997 25462
imp 2985 25463
all 25464
all 25465
all 25466
imp 23828 762
imp 3015 25468
imp 1659 25469
all 25470
all 25471
all 25472
imp 25467 25473
imp 2981 25474
imp 2967 25475
imp 25461 25476
all 25477
all 25478
all 25479
all 25480
all 25481
all 25482
all 25483
* 183 24131
s 25485
= 7 25486
imp 25487 89
all 25488
imp 25489 89
* 1 25486
+ 25491 5
= 24258 25492
imp 25493 89
all 25494
imp 25495 89
imp 25496 89
imp 25490 25497
imp 25498 89
imp 1345 25499
imp 2243 25500
imp 1659 25501
all 25502
all 25503
all 25504
= 12228 2841
imp 25506 89
all 25507
imp 25508 89
imp 25509 89
imp 2838 25510
imp 25511 89
imp 25512 25499
imp 2997 25513
imp 2985 25514
all 25515
all 25516
all 25517
imp 25512 762
imp 3015 25519
imp 1659 25520
all 25521
all 25522
all 25523
imp 25518 25524
imp 2981 25525
imp 2967 25526
imp 25505 25527
all 25528
all 25529
all 25530
all 25531
all 25532
all 25533
all 25534
all 25535
* 183 24258
s 25537
= 7 25538
imp 25539 89
all 25540
imp 25541 89
v n30
* 1 25538
+ 25544 5
= 25543 25545
imp 25546 89
all 25547
imp 25548 89
imp 25549 89
imp 25542 25550
imp 25551 89
imp 1345 25552
imp 2243 25553
imp 1659 25554
all 25555
all 25556
all 25557
imp 2848 25552
imp 2997 25559
imp 2985 25560
all 25561
all 25562
all 25563
imp 25564 3021
imp 2981 25565
imp 2967 25566
imp 25558 25567
all 25568
all 25569
all 25570
all 25571
all 25572
all 25573
all 25574
all 25575
all 25576
v n31
= 25578 2931
imp 25579 89
all 25580
imp 25581 89
imp 25582 89
imp 2928 25583
imp 25584 89
imp 1345 25585
imp 2243 25586
imp 1659 25587
all 25588
all 25589
all 25590
imp 2848 25585
imp 2997 25592
imp 2985 25593
all 25594
all 25595
all 25596
imp 25597 3021
imp 2981 25598
imp 2967 25599
imp 25591 25600
all 25601
all 25602
all 25603
all 25604
all 25605
all 25606
all 25607
all 25608
all 25609
all 25610
spec 3036 4010 4725
spec 25611 2929 25612
spec 25577 2922 25613
spec 25536 2839 25614
spec 25484 2800 25615
spec 25440 2003 25616
spec 25375 142 25617
spec 25329 127 25618
spec 25277 17 25619
spec 25235 5 25620
spec 25175 5315 25621
spec 25123 720 25622
mp 23376 25623 4725
mp 25074 25624 4725
mp 24494 25625 4725
mp 25061 25626 4725
mp 24480 25039 25627
mp 23256 25628 4725
mp 24474 25629 4725
subst 792 1 542 25630 7516
= 5813 14006
= 4027 23378
imp 25633 89
all 25634
imp 25635 89
+ 23383 542
= 5315 25637
imp 25638 89
all 25639
imp 25640 89
imp 25641 89
imp 25636 25642
imp 25643 89
= 7 23401
imp 25645 89
all 25646
imp 25647 89
+ 23406 5
= 5421 25649
imp 25650 89
all 25651
imp 25652 89
imp 25653 89
imp 25648 25654
imp 25655 89
= 720 1
imp 25656 25657
imp 23414 25658
= 184 23494
imp 25660 89
all 25661
imp 25662 89
+ 23499 17
= 9748 25664
imp 25665 89
all 25666
imp 25667 89
imp 25668 89
imp 25663 25669
imp 25670 89
= 7 23494
imp 25672 89
all 25673
imp 25674 89
+ 23499 5
= 9748 25676
imp 25677 89
all 25678
imp 25679 89
imp 25680 89
imp 25675 25681
imp 25682 89
imp 25683 119
imp 25671 25684
all 25685
imp 11881 119
imp 25260 25687
all 25688
all 25689
= 10021 492
imp 25691 89
all 25692
imp 25693 89
imp 25694 89
imp 490 25695
imp 25696 89
= 10021 647
imp 25698 89
all 25699
imp 25700 89
imp 25701 89
imp 646 25702
imp 25703 89
imp 25704 119
imp 25697 25705
all 25706
all 25707
all 25708
spec 660 4010 4725
spec 25709 2929 25710
spec 25690 720 25711
spec 25686 549 25712
spec 25659 394 25713
mp 23391 25714 4725
* 9770 2922
s 25716
= 4027 25717
imp 25718 89
all 25719
imp 25720 89
* 1 25717
+ 25722 542
= 2929 25723
imp 25724 89
all 25725
imp 25726 89
imp 25727 89
imp 25721 25728
imp 25729 89
= 5524 22958
imp 25731 89
all 25732
imp 25733 89
+ 22963 753
= 2839 25735
imp 25736 89
all 25737
imp 25738 89
imp 25739 89
imp 25734 25740
imp 25741 89
+ 9770 1
= 25743 9770
imp 25744 89
all 25745
imp 25746 89
+ 9905 1
= 25748 9905
imp 25749 89
all 25750
imp 25751 89
* 9905 2839
s 25753
= 5571 25754
imp 25755 89
all 25756
imp 25757 89
* 1 25754
+ 25759 1251
= 2922 25760
imp 25761 89
all 25762
imp 25763 89
imp 25764 89
imp 25758 25765
imp 25766 89
* 9905 2929
s 25768
= 7 25769
imp 25770 89
all 25771
imp 25772 89
* 1 25769
+ 25774 5
= 4010 25775
imp 25776 89
all 25777
imp 25778 89
imp 25779 89
imp 25773 25780
imp 25781 89
imp 25782 25656
imp 25767 25783
imp 25752 25784
+ 10059 1
= 25786 10059
imp 25787 89
all 25788
imp 25789 89
* 10059 2922
s 25791
= 184 25792
imp 25793 89
all 25794
imp 25795 89
* 1 25792
+ 25797 17
= 2929 25798
imp 25799 89
all 25800
imp 25801 89
imp 25802 89
imp 25796 25803
imp 25804 89
* 10059 4010
s 25806
= 7 25807
imp 25808 89
all 25809
imp 25810 89
* 1 25807
+ 25812 5
= 5315 25813
imp 25814 89
all 25815
imp 25816 89
imp 25817 89
imp 25811 25818
imp 25819 89
imp 25820 22739
imp 25805 25821
imp 25790 25822
all 25823
spec 25060 5315 4725
spec 25824 720 25825
spec 25785 394 25826
spec 107 9652 4725
mp 25747 25827 25828
mp 25742 25829 4725
mp 25730 25830 4725
mp 25644 25715 25831
subst 5911 549 394 25832 13480
= 1 14006
* 394 542
spec 5814 394 5815
refl 13495
law 25837
subst 25834 13495 25835 25836 25838
subst 25632 394 549 25833 25839
subst 24448 542 1 25631 25840
subst 24444 13495 753 24447 25841
subst 23316 1022 1251 24443 25842
mp 23315 4725 25843
intro 25844
gen 25845
mp 23258 23314 25846
intro 25847
dne 25848
intro 25849
mp 22837 4725 4725
intro 25851
intro 25852
mp 22839 4725 25853
intro 25854
dne 25855
mp 22837 25850 25856
intro 25857
mp 22806 4725 4725
intro 25859
intro 25860
mp 22839 4725 25861
intro 25862
dne 25863
mp 22806 25858 25864
intro 25865
mp 22840 25866 4725
intro 25867
mp 22840 4725 4725
intro 25869
intro 25870
mp 22842 4725 25871
intro 25872
dne 25873
mp 22840 25868 25874
intro 25875
mp 22791 4725 4725
intro 25877
intro 25878
mp 22842 4725 25879
intro 25880
dne 25881
mp 22791 25876 25882
intro 25883
mp 22843 25884 4725
mp 23242 4725 25885
intro 25886
gen 25887
mp 22845 4725 25888
intro 25889
dne 25890
mp 23241 4725 25891
intro 25892
gen 25893
mp 22848 23240 25894
intro 25895
dne 25896
mp 22779 4725 25897
intro 25898
gen 25899
mp 22680 4725 25900
intro 25901
dne 25902
mp 22778 4725 25903
intro 25904
gen 25905
mp 22683 22777 25906
intro 25907
dne 25908
intro 25909
mp 22433 4725 4725
intro 25911
intro 25912
mp 22435 4725 25913
intro 25914
dne 25915
mp 22433 25910 25916
intro 25917
mp 22432 4725 4725
intro 25919
intro 25920
mp 22435 4725 25921
intro 25922
dne 25923
mp 22432 25918 25924
intro 25925
mp 22436 4725 4725
intro 25927
intro 25928
mp 22438 4725 25929
intro 25930
dne 25931
mp 22436 25926 25932
intro 25933
mp 22417 4725 4725
intro 25935
intro 25936
mp 22438 4725 25937
intro 25938
dne 25939
mp 22417 25934 25940
intro 25941
mp 22439 25942 4725
mp 22663 4725 25943
intro 25944
gen 25945
mp 22441 4725 25946
intro 25947
dne 25948
mp 22662 4725 25949
intro 25950
gen 25951
mp 22444 22661 25952
intro 25953
dne 25954
mp 16947 4725 25955
intro 25956
gen 25957
mp 22386 22403 25958
intro 25959
dne 25960
intro 25961
spec 282 1 4725
spec 281 753 25963
= 5571 4592
imp 25965 89
all 25966
imp 25967 89
= 11168 2811
imp 25969 89
all 25970
imp 25971 89
* 2811 394
s 25973
= 7 25974
imp 25975 89
all 25976
imp 25977 89
* 1 25974
+ 25979 5
= 542 25980
imp 25981 89
all 25982
imp 25983 89
imp 25984 89
imp 25978 25985
imp 25986 89
imp 25987 13076
imp 25972 25988
imp 558 2832
imp 14844 25990
all 25991
spec 25992 753 4725
spec 25989 1 25993
spec 107 2711 4725
mp 25968 25994 25995
mp 22368 25996 4725
mp 13042 25964 25997
mp 22384 25962 25998
mp 37 4725 25999
intro 26000
gen 26001
mp 22370 22380 26002
intro 26003
dne 26004
intro 26005
mp 22236 4725 4725
intro 26007
intro 26008
mp 22238 4725 26009
intro 26010
dne 26011
mp 22236 26006 26012
intro 26013
mp 22227 4725 4725
intro 26015
intro 26016
mp 22238 4725 26017
intro 26018
dne 26019
mp 22227 26014 26020
intro 26021
mp 22239 26022 4725
intro 26023
intro 26024
intro 26025
intro 26026
gen 26027
gen 26028
gen 26029
gen 26030
gen 26031
gen 26032
gen 26033
gen 26034
intro 26035
gen 26036
mp 22283 22353 26037
mp 3105 22223 26038
intro 26039
imp 22576 89
all 26041
imp 9509 89
all 26043
imp 26044 89
= 2922 348
imp 26046 89
all 26047
imp 26048 89
imp 26049 89
imp 337 26050
imp 26051 89
imp 26052 89
all 26053
imp 26054 89
all 26055
spec 365 1251 4725
spec 26056 753 26057
spec 26045 17 26058
= 695 10039
imp 26060 89
all 26061
imp 26062 89
+ 10044 127
= 5315 26064
imp 26065 89
all 26066
imp 26067 89
imp 26068 89
imp 26063 26069
imp 26070 89
imp 9939 119
imp 25160 26072
* 591 5421
s 26074
= 184 26075
imp 26076 89
all 26077
imp 26078 89
* 1 26075
+ 26080 17
= 9748 26081
imp 26082 89
all 26083
imp 26084 89
imp 26085 89
imp 26079 26086
imp 26087 89
= 7 26075
imp 26089 89
all 26090
imp 26091 89
+ 26080 5
= 9748 26093
imp 26094 89
all 26095
imp 26096 89
imp 26097 89
imp 26092 26098
imp 26099 89
imp 26100 119
imp 26088 26101
all 26102
spec 25690 5 25711
spec 26103 1 26104
spec 26073 17 26105
= 4055 720
imp 26107 89
all 26108
imp 26109 89
= 17 142
imp 5827 26111
= 2174 394
imp 26113 89
all 26114
imp 26115 89
= 17 591
imp 26116 26117
imp 26118 89
imp 26112 26119
imp 26120 89
imp 20944 9939
imp 26121 26122
imp 26110 26123
= 4027 753
imp 26125 89
all 26126
imp 26127 89
= 4027 720
imp 26129 89
all 26130
imp 26131 89
= 5 394
imp 26132 26133
= 2356 542
imp 26135 89
all 26136
imp 26137 89
= 5 593
imp 26138 26139
imp 26140 89
imp 26134 26141
imp 26142 89
* 1305 2800
s 26144
= 7 26145
imp 26146 89
all 26147
imp 26148 89
* 1 26145
+ 26150 5
= 2839 26151
imp 26152 89
all 26153
imp 26154 89
imp 26155 89
imp 26149 26156
imp 26157 89
imp 26158 22739
imp 26143 26159
imp 26128 26160
all 26161
imp 4082 23370
imp 22672 26163
imp 22687 26164
all 26165
all 26166
spec 26167 127 4725
spec 26162 5 26168
spec 26124 1 26169
mp 2283 26170 4725
mp 2512 26171 4725
mp 20898 26172 4725
mp 10052 26106 26173
* 593 2922
s 26175
= 695 26176
imp 26177 89
all 26178
imp 26179 89
* 1 26176
+ 26181 127
= 2929 26182
imp 26183 89
all 26184
imp 26185 89
imp 26186 89
imp 26180 26187
imp 26188 89
* 593 2800
s 26190
= 184 26191
imp 26192 89
all 26193
imp 26194 89
* 1 26191
+ 26196 17
= 2839 26197
imp 26198 89
all 26199
imp 26200 89
imp 26201 89
imp 26195 26202
imp 26203 89
= 4055 3810
imp 26205 89
all 26206
imp 26207 89
= 4027 4590
imp 26209 89
all 26210
imp 26211 89
* 1305 2839
s 26213
= 695 26214
imp 26215 89
all 26216
imp 26217 89
* 1 26214
+ 26219 127
= 2922 26220
imp 26221 89
all 26222
imp 26223 89
imp 26224 89
imp 26218 26225
imp 26226 89
* 1305 2929
s 26228
= 7 26229
imp 26230 89
all 26231
imp 26232 89
* 1 26229
+ 26234 5
= 4010 26235
imp 26236 89
all 26237
imp 26238 89
imp 26239 89
imp 26233 26240
imp 26241 89
imp 26242 9939
imp 26227 26243
imp 26212 26244
= 5013 2711
imp 26246 89
all 26247
imp 26248 89
* 3810 2922
s 26250
= 184 26251
imp 26252 89
all 26253
imp 26254 89
* 1 26251
+ 26256 17
= 2929 26257
imp 26258 89
all 26259
imp 26260 89
imp 26261 89
imp 26255 26262
imp 26263 89
* 3810 4010
s 26265
= 7 26266
imp 26267 89
all 26268
imp 26269 89
* 1 26266
+ 26271 5
= 5315 26272
imp 26273 89
all 26274
imp 26275 89
imp 26276 89
imp 26270 26277
imp 26278 89
imp 26279 22739
imp 26264 26280
imp 26249 26281
all 26282
= 695 4592
imp 26284 89
all 26285
imp 26286 89
imp 26287 25057
all 26288
all 26289
spec 26290 142 4725
spec 26283 5 26291
spec 26245 17 26292
= 4027 5
imp 26294 89
all 26295
imp 26296 89
imp 17242 26297
imp 26132 26298
= 5013 17
imp 26300 89
all 26301
imp 26302 89
= 5013 5
imp 26304 89
all 26305
imp 26306 89
imp 123 26307
imp 26303 26308
all 26309
spec 140 591 4725
spec 26310 542 26311
spec 26299 1305 26312
mp 5827 26313 4725
mp 17238 26314 17260
mp 26208 26293 26315
mp 26204 26316 4725
mp 26189 26317 4725
mp 26071 26174 26318
subst 20944 1 17 26319 4725
mp 20929 4725 26320
intro 26321
gen 26322
mp 20900 20917 26323
intro 26324
dne 26325
intro 26326
= 127 127
imp 2503 26328
= 127 313
imp 2508 26330
imp 26331 89
imp 26329 26332
imp 26333 89
* 593 720
s 26335
= 592 26336
imp 26337 89
all 26338
imp 26339 89
* 1 26336
+ 26341 142
= 753 26342
imp 26343 89
all 26344
imp 26345 89
imp 26346 89
imp 26340 26347
imp 26348 89
= 142 142
imp 5827 26350
= 142 591
imp 26116 26352
imp 26353 89
imp 26351 26354
imp 26355 89
= 7 26191
imp 26357 89
all 26358
imp 26359 89
+ 26196 5
= 2839 26361
imp 26362 89
all 26363
imp 26364 89
imp 26365 89
imp 26360 26366
imp 26367 89
imp 2503 971
= 1 313
imp 2508 26370
imp 26371 89
imp 26369 26372
imp 26373 89
imp 26368 26374
imp 26356 26375
imp 26349 26376
imp 5827 26377
* 1305 753
s 26379
= 4055 26380
imp 26381 89
all 26382
imp 26383 89
* 1 26380
+ 26385 394
= 1251 26386
imp 26387 89
all 26388
imp 26389 89
imp 26390 89
imp 26384 26391
imp 26392 89
imp 5827 21157
= 1 591
imp 26116 26395
imp 26396 89
imp 26394 26397
imp 26398 89
imp 9645 26399
imp 26143 26400
imp 26393 26401
imp 26132 26402
all 26403
= 5013 753
imp 26405 89
all 26406
imp 26407 89
* 3810 1251
s 26409
= 695 26410
imp 26411 89
all 26412
imp 26413 89
* 1 26410
+ 26415 127
= 2003 26416
imp 26417 89
all 26418
imp 26419 89
imp 26420 89
imp 26414 26421
imp 26422 89
= 5 542
imp 26408 26424
= 2327 549
imp 26426 89
all 26427
imp 26428 89
= 5 1305
imp 26429 26430
imp 26431 89
imp 26425 26432
imp 26433 89
imp 2938 2364
imp 26434 26435
imp 26423 26436
imp 26408 26437
all 26438
all 26439
= 592 1251
imp 26441 89
all 26442
imp 26443 89
= 695 22563
imp 26445 89
all 26446
imp 26447 89
+ 22568 127
= 2800 26449
imp 26450 89
all 26451
imp 26452 89
imp 26453 89
imp 26448 26454
imp 26455 89
imp 26444 2284
= 22689 142
imp 26458 89
all 26459
imp 26460 89
imp 26461 2290
imp 26462 89
imp 26457 26463
imp 26464 89
imp 18350 991
imp 22668 2138
imp 26467 89
imp 26466 26468
imp 26469 89
imp 9898 26470
imp 26465 26471
imp 26456 26472
imp 26444 26473
all 26474
all 26475
all 26476
spec 26477 127 4725
spec 26440 17 26478
spec 26404 127 26479
spec 26378 1 26480
mp 2503 26481 4725
mp 2799 26482 4725
refl 127
law 26484
intro 26485
mp 26329 4725 26486
= 592 142
imp 26488 89
all 26489
imp 26490 89
spec 196 127 4725
= 2174 5
imp 26493 89
all 26494
imp 26495 89
= 4055 5
imp 26497 89
all 26498
imp 26499 89
imp 26496 26500
imp 5827 26501
= 4027 17
imp 26503 89
all 26504
imp 26505 89
imp 123 26297
imp 26506 26507
all 26508
spec 140 313 4725
spec 26509 394 26510
spec 26502 127 26511
mp 2503 26512 4725
mp 2508 26513 4725
mp 26491 26492 26514
intro 26515
dne 26516
intro 26517
mp 26331 26487 26518
intro 26519
mp 26334 26483 26520
mp 22576 26521 4725
mp 2142 26327 26522
mp 20883 4725 26523
intro 26524
gen 26525
mp 26042 26059 26526
intro 26527
dne 26528
intro 26529
imp 20809 862
imp 2503 26531
imp 762 1021
imp 2602 26533
all 26534
spec 26535 17 4725
spec 26532 5 26536
mp 1659 26537 4725
mp 3015 26538 4725
mp 541 26530 26539
intro 26540
intro 26541
intro 26542
gen 26543
gen 26544
gen 26545
intro 26546
mp 2978 4725 4725
intro 26548
intro 26549
mp 2980 4725 26550
intro 26551
dne 26552
mp 2978 26547 26553
intro 26554
mp 2971 4725 4725
intro 26556
intro 26557
mp 2980 4725 26558
intro 26559
dne 26560
mp 2971 26555 26561
intro 26562
mp 2981 26563 4725
intro 26564
intro 26565
intro 26566
intro 26567
gen 26568
gen 26569
gen 26570
gen 26571
gen 26572
gen 26573
gen 26574
gen 26575
gen 26576
gen 26577
gen 26578
gen 26579
mp 3037 26040 26580
intro 26581
= 143 2711
imp 26583 89
all 26584
imp 26585 89
imp 22231 2806
all 26587
all 26588
all 26589
s 2812
* 26591 5
s 26592
= 592 26593
imp 26594 89
all 26595
imp 26596 89
* 1 26593
+ 26598 142
= 17 26599
imp 26600 89
all 26601
imp 26602 89
imp 26603 89
imp 26597 26604
imp 26605 89
= 7 13365
imp 26607 89
all 26608
imp 26609 89
imp 26610 2859
all 26611
imp 26612 89
imp 26606 26613
imp 26614 89
imp 26615 89
imp 1165 26616
imp 26617 89
imp 26618 89
all 26619
imp 26620 89
imp 26621 89
all 26622
imp 26623 89
imp 22269 2907
imp 26624 26625
imp 26590 26626
imp 2799 26627
imp 26586 26628
all 26629
all 26630
all 26631
all 26632
all 26633
all 26634
all 26635
all 26636
imp 2920 26637
all 26638
= 143 0
imp 26640 89
all 26641
imp 26642 89
imp 18969 2806
all 26644
all 26645
all 26646
* 1149 5
s 26648
= 592 26649
imp 26650 89
all 26651
imp 26652 89
* 1 26649
+ 26654 142
= 17 26655
imp 26656 89
all 26657
imp 26658 89
imp 26659 89
imp 26653 26660
imp 26661 89
= 7 51
imp 26663 89
all 26664
imp 26665 89
imp 26666 2859
all 26667
imp 26668 89
imp 26662 26669
imp 26670 89
imp 26671 89
imp 1165 26672
imp 26673 89
imp 26674 89
all 26675
imp 26676 89
imp 26677 89
all 26678
imp 26679 89
imp 22321 2907
imp 26680 26681
imp 26647 26682
imp 2799 26683
imp 26643 26684
all 26685
all 26686
all 26687
all 26688
all 26689
all 26690
all 26691
all 26692
ind 2920
imp 1169 9226
all 26695
imp 26696 89
imp 8533 26697
imp 26698 89
imp 26699 89
imp 1165 26700
imp 26701 89
imp 26702 89
all 26703
imp 26704 89
imp 26705 89
all 26706
imp 26707 89
* 51 753
s 26709
= 7 26710
imp 26711 89
all 26712
imp 26713 89
* 1 26710
+ 26715 5
= 1251 26716
imp 26717 89
all 26718
imp 26719 89
imp 26720 89
imp 26714 26721
imp 26722 89
= 127 59
imp 26724 89
imp 26723 26725
imp 26726 89
imp 26727 89
imp 26708 26728
imp 26729 89
imp 26730 89
all 26731
imp 26732 89
imp 26733 89
all 26734
= 695 26649
imp 26736 89
all 26737
imp 26738 89
+ 26654 127
= 17 26740
imp 26741 89
all 26742
imp 26743 89
imp 26744 89
imp 26739 26745
imp 26746 89
imp 26666 4093
all 26748
imp 26749 89
imp 26747 26750
imp 26751 89
imp 26752 89
imp 1165 26753
imp 26754 89
imp 26755 89
all 26756
imp 26757 89
imp 26758 89
all 26759
imp 26760 89
imp 1169 9697
all 26762
imp 26763 89
imp 8533 26764
imp 26765 89
imp 26766 89
imp 1165 26767
imp 26768 89
imp 26769 89
all 26770
imp 26771 89
imp 26772 89
all 26773
imp 26774 89
* 51 1251
s 26776
= 7 26777
imp 26778 89
all 26779
imp 26780 89
* 1 26777
+ 26782 5
= 2003 26783
imp 26784 89
all 26785
imp 26786 89
imp 26787 89
imp 26781 26788
imp 26789 89
imp 26790 2054
imp 26791 89
imp 26792 89
imp 26775 26793
imp 26794 89
imp 26795 89
all 26796
imp 26797 89
imp 26798 89
all 26799
imp 26800 89
imp 26761 26801
spec 22589 0 22658
spec 26802 5 26803
mp 26680 26804 4725
= 17 163
= 127 161
= 1 865
subst 21157 127 59 4725 26485
= 64 865
imp 1878 26764
imp 26811 89
imp 26812 89
imp 1165 26813
imp 26814 89
imp 26815 89
all 26816
imp 26817 89
imp 26818 89
all 26819
imp 26820 89
imp 26821 788
imp 23172 1202
imp 26823 89
imp 26824 89
imp 499 26825
imp 26826 89
imp 26827 89
all 26828
imp 26829 89
imp 26830 89
all 26831
imp 26832 89
imp 1169 26833
all 26834
imp 26835 89
imp 1878 26836
imp 26837 89
imp 26838 89
imp 1165 26839
imp 26840 89
imp 26841 89
all 26842
imp 26843 89
imp 26844 89
all 26845
imp 26846 89
imp 26847 788
all 26848
spec 1921 753 4725
spec 26849 720 26850
spec 26822 5 26851
mp 26708 26852 4725
subst 991 5 51 26853 6046
= 1151 1077
* 394 51
= 55 26856
= 4055 26710
imp 26858 89
all 26859
imp 26860 89
+ 26715 394
= 1251 26862
imp 26863 89
all 26864
imp 26865 89
imp 26866 89
imp 26861 26867
imp 26868 89
= 184 26777
imp 26870 89
all 26871
imp 26872 89
+ 26782 17
= 2003 26874
imp 26875 89
all 26876
imp 26877 89
imp 26878 89
imp 26873 26879
imp 26880 89
imp 26790 119
imp 26881 26882
* 51 2003
s 26884
= 184 26885
imp 26886 89
all 26887
imp 26888 89
* 1 26885
+ 26890 17
= 2800 26891
imp 26892 89
all 26893
imp 26894 89
imp 26895 89
imp 26889 26896
imp 26897 89
= 7 26885
imp 26899 89
all 26900
imp 26901 89
+ 26890 5
= 2800 26903
imp 26904 89
all 26905
imp 26906 89
imp 26907 89
imp 26902 26908
imp 26909 89
imp 26910 119
imp 26898 26911
all 26912
= 184 2834
imp 26914 89
all 26915
imp 26916 89
+ 2840 17
= 2839 26918
imp 26919 89
all 26920
imp 26921 89
imp 26922 89
imp 26917 26923
imp 26924 89
imp 2848 119
imp 26925 26926
all 26927
all 26928
= 2922 492
imp 26930 89
all 26931
imp 26932 89
imp 26933 89
imp 490 26934
imp 26935 89
= 2922 647
imp 26937 89
all 26938
imp 26939 89
imp 26940 89
imp 646 26941
imp 26942 89
imp 26943 119
imp 26936 26944
all 26945
all 26946
all 26947
spec 660 753 4725
spec 26948 720 26949
spec 26929 0 26950
spec 26913 1 26951
spec 26883 142 26952
mp 26723 26953 4725
* 6 1251
s 26955
= 4027 26956
imp 26957 89
all 26958
imp 26959 89
* 1 26956
+ 26961 542
= 2003 26962
imp 26963 89
all 26964
imp 26965 89
imp 26966 89
imp 26960 26967
imp 26968 89
subst 26969 394 0 4725 4725
mp 26869 26954 26970
subst 792 1 142 26971 7516
* 51 394
= 26973 1
= 1 26856
spec 53 142 4725
refl 7188
law 26977
subst 26975 7188 142 26976 26978
spec 56 142 4725
subst 26974 142 7188 26979 26980
subst 26857 142 1 26972 26981
subst 26855 51 17 12856 26982
subst 26810 51 5 26854 26983
subst 26808 59 127 26809 26984
intro 26985
mp 26724 4725 4725
intro 26987
intro 26988
mp 26726 4725 26989
intro 26990
dne 26991
mp 26724 26986 26992
intro 26993
mp 26723 4725 4725
intro 26995
intro 26996
mp 26726 4725 26997
intro 26998
dne 26999
mp 26723 26994 27000
intro 27001
mp 26727 4725 4725
intro 27003
intro 27004
mp 26729 4725 27005
intro 27006
dne 27007
mp 26727 27002 27008
intro 27009
mp 26708 4725 4725
intro 27011
intro 27012
mp 26729 4725 27013
intro 27014
dne 27015
mp 26708 27010 27016
intro 27017
mp 26730 27018 4725
mp 26807 4725 27019
intro 27020
gen 27021
mp 26732 4725 27022
intro 27023
dne 27024
mp 26806 4725 27025
intro 27026
gen 27027
mp 26735 26805 27028
intro 27029
dne 27030
intro 27031
= 8 394
imp 27033 89
all 27034
imp 27035 89
imp 27036 12722
imp 22084 27037
spec 229 127 4725
spec 27038 0 27039
mp 26643 27040 4725
mp 8445 27041 8452
mp 1708 27032 27042
intro 27043
intro 27044
intro 27045
intro 27046
intro 27047
gen 27048
gen 27049
gen 27050
gen 27051
gen 27052
gen 27053
gen 27054
gen 27055
mp 26693 26694 27056
= 127 4590
imp 27058 89
= 592 13713
imp 27060 89
all 27061
imp 27062 89
+ 13718 142
= 17 27064
imp 27065 89
all 27066
imp 27067 89
imp 27068 89
imp 27063 27069
imp 27070 89
imp 22460 9226
all 27072
imp 27073 89
imp 27071 27074
imp 27075 89
imp 27076 89
imp 1165 27077
imp 27078 89
imp 27079 89
all 27080
imp 27081 89
imp 27082 89
all 27083
imp 27084 89
* 2812 753
s 27086
= 7 27087
imp 27088 89
all 27089
imp 27090 89
* 1 27087
+ 27092 5
= 1251 27093
imp 27094 89
all 27095
imp 27096 89
imp 27097 89
imp 27091 27098
imp 27099 89
imp 27100 26725
imp 27101 89
imp 27102 89
imp 27085 27103
imp 27104 89
imp 27105 89
all 27106
imp 27107 89
imp 27108 89
all 27109
s 13365
* 27111 5
s 27112
= 695 27113
imp 27114 89
all 27115
imp 27116 89
* 1 27113
+ 27118 127
= 17 27119
imp 27120 89
all 27121
imp 27122 89
imp 27123 89
imp 27117 27124
imp 27125 89
= 7 13711
imp 27127 89
all 27128
imp 27129 89
imp 27130 4093
all 27131
imp 27132 89
imp 27126 27133
imp 27134 89
imp 27135 89
imp 1165 27136
imp 27137 89
imp 27138 89
all 27139
imp 27140 89
imp 27141 89
all 27142
imp 27143 89
= 592 13802
imp 27145 89
all 27146
imp 27147 89
+ 13807 142
= 17 27149
imp 27150 89
all 27151
imp 27152 89
imp 27153 89
imp 27148 27154
imp 27155 89
imp 22478 9697
all 27157
imp 27158 89
imp 27156 27159
imp 27160 89
imp 27161 89
imp 1165 27162
imp 27163 89
imp 27164 89
all 27165
imp 27166 89
imp 27167 89
all 27168
imp 27169 89
* 13365 1251
s 27171
= 7 27172
imp 27173 89
all 27174
imp 27175 89
* 1 27172
+ 27177 5
= 2003 27178
imp 27179 89
all 27180
imp 27181 89
imp 27182 89
imp 27176 27183
imp 27184 89
imp 27185 2054
imp 27186 89
imp 27187 89
imp 27170 27188
imp 27189 89
imp 27190 89
all 27191
imp 27192 89
imp 27193 89
all 27194
imp 27195 89
imp 27144 27196
spec 22589 4590 22658
spec 27197 5 27198
mp 26624 27199 4725
= 142 865
= 394 7873
= 1 15718
refl 394
law 27204
subst 5854 394 378 4725 27205
= 1286 1022
= 1 394
refl 142
law 27209
subst 27208 142 59 4725 27210
* 549 69
= 3781 27212
= 4027 13863
imp 27214 89
all 27215
imp 27216 89
+ 13868 542
= 17 27218
imp 27219 89
all 27220
imp 27221 89
imp 27222 89
imp 27217 27223
imp 27224 89
= 7 9516
imp 27226 89
all 27227
imp 27228 89
imp 27229 9815
all 27230
imp 27231 89
imp 27225 27232
imp 27233 89
imp 27234 89
imp 1165 27235
imp 27236 89
imp 27237 89
all 27238
imp 27239 89
imp 27240 89
all 27241
imp 27242 89
imp 3263 1709
= 14434 127
imp 27245 89
all 27246
imp 27247 89
imp 27248 2239
imp 27249 89
imp 27244 27250
imp 27251 89
imp 27252 2998
imp 9393 27253
all 27254
all 27255
all 27256
* 4590 2003
s 27258
= 5013 27259
imp 27260 89
all 27261
imp 27262 89
* 1 27259
+ 27264 549
= 2800 27265
imp 27266 89
all 27267
imp 27268 89
imp 27269 89
imp 27263 27270
imp 27271 89
= 2356 2839
imp 27273 89
all 27274
imp 27275 89
= 2327 2922
imp 27277 89
all 27278
imp 27279 89
= 4591 12997
imp 27281 89
all 27282
imp 27283 89
+ 13002 720
= 2839 27285
imp 27286 89
all 27287
imp 27288 89
imp 27289 89
imp 27284 27290
imp 27291 89
imp 4082 9898
imp 23355 27293
imp 9468 27294
all 27295
all 27296
all 27297
s 9516
* 27299 5
s 27300
= 5013 27301
imp 27302 89
all 27303
imp 27304 89
* 1 27301
+ 27306 549
= 17 27307
imp 27308 89
all 27309
imp 27310 89
imp 27311 89
imp 27305 27312
imp 27313 89
imp 22852 9950
all 27315
imp 27316 89
imp 27314 27317
imp 27318 89
imp 27319 89
imp 1165 27320
imp 27321 89
imp 27322 89
all 27323
imp 27324 89
imp 27325 89
all 27326
imp 27327 89
imp 9561 22495
imp 27329 89
imp 27330 89
imp 1165 27331
imp 27332 89
imp 27333 89
all 27334
imp 27335 89
imp 27336 89
all 27337
imp 27338 89
= 142 1022
imp 27339 27340
imp 27328 27341
imp 27298 27342
imp 27292 27343
imp 27280 27344
= 22689 2929
imp 27346 89
all 27347
imp 27348 89
= 5524 13106
imp 27350 89
all 27351
imp 27352 89
+ 13111 753
= 2922 27354
imp 27355 89
all 27356
imp 27357 89
imp 27358 89
imp 27353 27359
imp 27360 89
imp 9215 10052
imp 23427 27362
imp 9595 27363
all 27364
all 27365
all 27366
s 9652
* 27368 5
s 27369
= 592 27370
imp 27371 89
all 27372
imp 27373 89
* 1 27370
+ 27375 142
= 17 27376
imp 27377 89
all 27378
imp 27379 89
imp 27380 89
imp 27374 27381
imp 27382 89
imp 22922 10104
all 27384
imp 27385 89
imp 27383 27386
imp 27387 89
imp 27388 89
imp 1165 27389
imp 27390 89
imp 27391 89
all 27392
imp 27393 89
imp 27394 89
all 27395
imp 27396 89
imp 9671 9815
all 27398
imp 27399 89
imp 9723 27400
imp 27401 89
imp 27402 89
imp 1165 27403
imp 27404 89
imp 27405 89
all 27406
imp 27407 89
imp 27408 89
all 27409
imp 27410 89
= 5 910
imp 27411 27412
imp 27397 27413
imp 27367 27414
imp 27361 27415
imp 27349 27416
all 27417
= 14434 4010
imp 27419 89
all 27420
imp 27421 89
imp 9686 22712
imp 23517 27423
imp 9752 27424
all 27425
all 27426
all 27427
s 9770
* 27429 5
s 27430
= 592 27431
imp 27432 89
all 27433
imp 27434 89
* 1 27431
+ 27436 142
= 17 27437
imp 27438 89
all 27439
imp 27440 89
imp 27441 89
imp 27435 27442
imp 27443 89
imp 23017 11892
all 27445
imp 27446 89
imp 27444 27447
imp 27448 89
imp 27449 89
imp 1165 27450
imp 27451 89
imp 27452 89
all 27453
imp 27454 89
imp 27455 89
all 27456
imp 27457 89
imp 9789 9950
all 27459
imp 27460 89
imp 9841 27461
imp 27462 89
imp 27463 89
imp 1165 27464
imp 27465 89
imp 27466 89
all 27467
imp 27468 89
imp 27469 89
all 27470
imp 27471 89
imp 27472 2907
imp 27458 27473
imp 27428 27474
imp 14697 27475
imp 27422 27476
all 27477
all 27478
= 143 5315
imp 27480 89
all 27481
imp 27482 89
* 591 2929
s 27484
= 695 27485
imp 27486 89
all 27487
imp 27488 89
* 1 27485
+ 27490 127
= 4010 27491
imp 27492 89
all 27493
imp 27494 89
imp 27495 89
imp 27489 27496
imp 27497 89
imp 9804 22739
imp 2263 27499
imp 9871 27500
all 27501
all 27502
all 27503
s 9905
* 27505 5
s 27506
= 592 27507
imp 27508 89
all 27509
imp 27510 89
* 1 27507
+ 27512 142
= 17 27513
imp 27514 89
all 27515
imp 27516 89
imp 27517 89
imp 27511 27518
imp 27519 89
= 7 10059
imp 27521 89
all 27522
imp 27523 89
imp 27524 14078
all 27525
imp 27526 89
imp 27520 27527
imp 27528 89
imp 27529 89
imp 1165 27530
imp 27531 89
imp 27532 89
all 27533
imp 27534 89
imp 27535 89
all 27536
imp 27537 89
imp 9924 10104
all 27539
imp 27540 89
imp 9976 27541
imp 27542 89
imp 27543 89
imp 1165 27544
imp 27545 89
imp 27546 89
all 27547
imp 27548 89
imp 27549 89
all 27550
imp 27551 89
imp 27552 2907
imp 27538 27553
imp 27504 27554
imp 27498 27555
imp 27483 27556
all 27557
all 27558
all 27559
= 143 5421
imp 27561 89
all 27562
imp 27563 89
* 591 4010
s 27565
= 695 27566
imp 27567 89
all 27568
imp 27569 89
* 1 27566
+ 27571 127
= 5315 27572
imp 27573 89
all 27574
imp 27575 89
imp 27576 89
imp 27570 27577
imp 27578 89
= 5421 1338
imp 27580 89
all 27581
imp 27582 89
imp 27583 89
imp 1336 27584
imp 27585 89
imp 27586 23370
imp 2263 27587
imp 10025 27588
all 27589
all 27590
all 27591
= 592 23319
imp 27593 89
all 27594
imp 27595 89
+ 23324 142
= 17 27597
imp 27598 89
all 27599
imp 27600 89
imp 27601 89
imp 27596 27602
imp 27603 89
imp 27604 23339
imp 27605 89
imp 27606 89
imp 1165 27607
imp 27608 89
imp 27609 89
all 27610
imp 27611 89
imp 27612 89
all 27613
imp 27614 89
= 9867 2005
imp 27616 89
all 27617
imp 27618 89
imp 27619 89
imp 2002 27620
imp 27621 89
imp 27622 1202
imp 27623 89
imp 27624 89
imp 499 27625
imp 27626 89
imp 27627 89
all 27628
imp 27629 89
imp 27630 89
all 27631
imp 27632 89
imp 10078 27633
all 27634
imp 27635 89
imp 10130 27636
imp 27637 89
imp 27638 89
imp 1165 27639
imp 27640 89
imp 27641 89
all 27642
imp 27643 89
imp 27644 89
all 27645
imp 27646 89
imp 27647 2907
imp 27615 27648
imp 27592 27649
imp 27579 27650
imp 27564 27651
all 27652
all 27653
all 27654
all 27655
= 143 9748
imp 27657 89
all 27658
imp 27659 89
* 591 5315
s 27661
= 695 27662
imp 27663 89
all 27664
imp 27665 89
* 1 27662
+ 27667 127
= 5421 27668
imp 27669 89
all 27670
imp 27671 89
imp 27672 89
imp 27666 27673
imp 27674 89
imp 2263 23443
imp 10162 27676
all 27677
all 27678
all 27679
= 592 23451
imp 27681 89
all 27682
imp 27683 89
+ 23456 142
= 17 27685
imp 27686 89
all 27687
imp 27688 89
imp 27689 89
imp 27684 27690
imp 27691 89
imp 27692 23471
imp 27693 89
imp 27694 89
imp 1165 27695
imp 27696 89
imp 27697 89
all 27698
imp 27699 89
imp 27700 89
all 27701
imp 27702 89
imp 10265 2907
imp 27703 27704
imp 27680 27705
imp 27675 27706
imp 27660 27707
all 27708
all 27709
all 27710
all 27711
all 27712
= 143 9867
imp 27714 89
all 27715
imp 27716 89
= 9748 2792
imp 27718 89
all 27719
imp 27720 89
imp 27721 89
imp 2790 27722
imp 27723 89
= 10158 2343
imp 27725 89
all 27726
imp 27727 89
imp 27728 89
imp 2341 27729
imp 27730 89
imp 1345 27731
imp 2263 27732
imp 10284 27733
all 27734
all 27735
all 27736
= 11839 2841
imp 27738 89
all 27739
imp 27740 89
imp 27741 89
imp 2838 27742
imp 27743 89
imp 27744 1202
imp 27745 89
imp 27746 89
imp 499 27747
imp 27748 89
imp 27749 89
all 27750
imp 27751 89
imp 27752 89
all 27753
imp 27754 89
imp 23559 27755
all 27756
imp 27757 89
imp 23554 27758
imp 27759 89
imp 27760 89
imp 1165 27761
imp 27762 89
imp 27763 89
all 27764
imp 27765 89
imp 27766 89
all 27767
imp 27768 89
imp 10360 2907
imp 27769 27770
imp 27737 27771
imp 27724 27772
imp 27717 27773
all 27774
all 27775
all 27776
all 27777
all 27778
all 27779
= 143 10021
imp 27781 89
all 27782
imp 27783 89
imp 23617 2806
all 27785
all 27786
all 27787
imp 23668 2859
all 27789
imp 27790 89
imp 23663 27791
imp 27792 89
imp 27793 89
imp 1165 27794
imp 27795 89
imp 27796 89
all 27797
imp 27798 89
imp 27799 89
all 27800
imp 27801 89
imp 23727 2023
all 27803
imp 27804 89
imp 23723 27805
imp 27806 89
imp 27807 89
imp 1165 27808
imp 27809 89
imp 27810 89
all 27811
imp 27812 89
imp 27813 89
all 27814
imp 27815 89
imp 27816 2907
imp 27802 27817
imp 27788 27818
imp 2799 27819
imp 27784 27820
all 27821
all 27822
all 27823
all 27824
all 27825
all 27826
all 27827
spec 27828 2003 4725
spec 27780 1251 27829
spec 27713 753 27830
spec 27656 720 27831
spec 27560 549 27832
spec 27479 542 27833
spec 27418 127 27834
spec 27345 5 27835
= 4591 5640
imp 27837 89
all 27838
imp 27839 89
= 5524 6
imp 27841 89
all 27842
imp 27843 89
= 2327 5
imp 27845 89
all 27846
imp 27847 89
imp 27844 27848
spec 282 549 4725
spec 27849 2800 27850
= 549 2828
imp 27852 89
= 2356 5640
imp 27854 89
all 27855
imp 27856 89
imp 25657 89
= 5524 5
imp 27859 89
all 27860
imp 27861 89
imp 27858 27862
imp 27848 27863
spec 225 549 4725
spec 27864 2828 27865
mp 27857 27866 4725
mp 27852 4725 4725
intro 27868
mp 27853 27867 27869
mp 27840 27851 27870
mp 27276 27836 27871
mp 27272 27872 4725
= 695 9516
imp 27874 89
all 27875
imp 27876 89
= 592 9652
imp 27878 89
all 27879
imp 27880 89
imp 20797 2426
= 9192 142
imp 27883 89
all 27884
imp 27885 89
= 17 313
imp 27886 27887
imp 27888 89
imp 27882 27889
imp 27890 89
= 7 23053
imp 27892 89
all 27893
imp 27894 89
+ 23058 5
= 2922 27896
imp 27897 89
all 27898
imp 27899 89
imp 27900 89
imp 27895 27901
imp 27902 89
imp 27903 9686
imp 27891 27904
imp 27881 27905
= 4055 9770
imp 27907 89
all 27908
imp 27909 89
imp 21108 21453
= 14461 394
imp 27912 89
all 27913
imp 27914 89
= 5 591
imp 27915 27916
imp 27917 89
imp 27911 27918
imp 27919 89
= 7 26176
imp 27921 89
all 27922
imp 27923 89
+ 26181 5
= 2929 27925
imp 27926 89
all 27927
imp 27928 89
imp 27929 89
imp 27924 27930
imp 27931 89
imp 27932 10052
imp 27920 27933
imp 27910 27934
all 27935
imp 22930 27424
all 27937
all 27938
spec 27939 17 4725
spec 27936 5 27940
spec 27906 1 27941
= 22899 9516
imp 27943 89
all 27944
imp 27945 89
= 592 5315
imp 27947 89
all 27948
imp 27949 89
+ 5315 1
= 27951 5
imp 27952 89
all 27953
imp 27954 89
imp 27955 17252
imp 27950 27956
= 4055 17
imp 27958 89
all 27959
imp 27960 89
imp 123 26500
imp 27961 27962
all 27963
spec 140 183 4725
spec 27964 2929 27965
spec 27957 9157 27966
mp 9393 27967 4725
spec 117 2929 4725
mp 27946 27968 27969
mp 27877 27942 27970
mp 27252 27971 4725
mp 2848 27972 4725
intro 27973
intro 27974
intro 27975
gen 27976
gen 27977
gen 27978
mp 27257 27873 27979
mp 27243 27980 4725
mp 22417 27981 4725
subst 21157 127 1504 27982 26485
* 3959 1
= 27984 27212
* 13711 2003
s 27986
= 7 27987
imp 27988 89
all 27989
imp 27990 89
* 1 27987
+ 27992 5
= 2800 27993
imp 27994 89
all 27995
imp 27996 89
imp 27997 89
imp 27991 27998
imp 27999 89
= 695 27987
imp 28001 89
all 28002
imp 28003 89
+ 27992 127
= 2800 28005
imp 28006 89
all 28007
imp 28008 89
imp 28009 89
imp 28004 28010
imp 28011 89
* 13800 2800
s 28013
= 592 28014
imp 28015 89
all 28016
imp 28017 89
* 1 28014
+ 28019 142
= 2839 28020
imp 28021 89
all 28022
imp 28023 89
imp 28024 89
imp 28018 28025
imp 28026 89
= 7 28014
imp 28028 89
all 28029
imp 28030 89
+ 28019 5
= 2839 28032
imp 28033 89
all 28034
imp 28035 89
imp 28036 89
imp 28031 28037
imp 28038 89
imp 28039 20283
imp 28027 28040
* 13861 2839
s 28042
= 184 28043
imp 28044 89
all 28045
imp 28046 89
* 1 28043
+ 28048 17
= 2922 28049
imp 28050 89
all 28051
imp 28052 89
imp 28053 89
imp 28047 28054
imp 28055 89
= 7 28043
imp 28057 89
all 28058
imp 28059 89
+ 28048 5
= 2922 28061
imp 28062 89
all 28063
imp 28064 89
imp 28065 89
imp 28060 28066
imp 28067 89
imp 28068 119
imp 28056 28069
all 28070
= 184 9202
imp 28072 89
all 28073
imp 28074 89
+ 9207 17
= 2929 28076
imp 28077 89
all 28078
imp 28079 89
imp 28080 89
imp 28075 28081
imp 28082 89
imp 9215 119
imp 28083 28084
all 28085
all 28086
= 4010 492
imp 28088 89
all 28089
imp 28090 89
imp 28091 89
imp 490 28092
imp 28093 89
= 4010 647
imp 28095 89
all 28096
imp 28097 89
imp 28098 89
imp 646 28099
imp 28100 89
imp 28101 119
imp 28094 28102
all 28103
all 28104
all 28105
spec 660 2003 4725
spec 28106 1251 28107
spec 28087 2828 28108
spec 28071 17 28109
spec 28041 1 28110
mp 28012 28111 4725
= 11227 720
imp 28113 89
all 28114
imp 28115 89
= 2828 2800
imp 28116 28117
= 2828 2828
imp 27276 28119
imp 28120 89
imp 28118 28121
imp 28122 89
= 11227 5640
imp 28124 89
all 28125
imp 28126 89
= 11308 5715
imp 28128 89
all 28129
imp 28130 89
= 11308 753
imp 28132 89
all 28133
imp 28134 89
= 5640 2839
imp 28135 28136
= 5640 5640
imp 27280 28138
imp 28139 89
imp 28137 28140
imp 28141 89
imp 22521 28039
imp 28142 28143
imp 28131 28144
= 11404 9157
imp 28146 89
all 28147
imp 28148 89
= 11404 1251
imp 28150 89
all 28151
imp 28152 89
= 5 2922
imp 28153 28154
= 5 5715
imp 27349 28156
imp 28157 89
imp 28155 28158
imp 28159 89
* 9157 2003
s 28161
= 7 28162
imp 28163 89
all 28164
imp 28165 89
* 1 28162
+ 28167 5
= 2800 28168
imp 28169 89
all 28170
imp 28171 89
imp 28172 89
imp 28166 28173
imp 28174 89
imp 28175 9645
imp 28160 28176
imp 28149 28177
all 28178
imp 27877 27253
all 28180
all 28181
spec 28182 2800 4725
spec 28179 2828 28183
spec 28145 1 28184
spec 107 2828 4725
mp 28127 28185 28186
= 11227 2839
imp 28188 89
all 28189
imp 28190 89
spec 196 2800 4725
= 11308 5
imp 28193 89
all 28194
imp 28195 89
imp 27848 28196
imp 28135 28197
= 11404 17
imp 28199 89
all 28200
imp 28201 89
= 11404 5
imp 28203 89
all 28204
imp 28205 89
imp 123 28206
imp 28202 28207
all 28208
spec 140 2828 4725
spec 28209 549 28210
spec 28198 2800 28211
mp 28116 28212 4725
mp 27276 28213 27871
mp 28191 28192 28214
intro 28215
dne 28216
intro 28217
mp 28118 4725 28218
refl 2828
law 28220
intro 28221
mp 28120 28219 28222
intro 28223
mp 28123 28187 28224
mp 22432 28225 4725
mp 28000 28112 28226
subst 971 17 1 28227 12855
* 3959 5
= 28229 1
* 1 3286
= 1 27212
= 27212 1
* 542 64
* 549 7197
= 28235 1
* 1 1504
* 5 3959
= 28238 59
spec 5814 5 5815
refl 28237
law 28241
subst 28239 1504 3286 28240 28242
* 5797 5
* 3598 1
* 5 1022
= 28245 28246
spec 85 542 7959
spec 28247 5 28248
* 863 5
* 4456 17
= 28251 15933
refl 28250
law 28253
subst 28252 863 5797 5816 28254
= 1 28251
* 3176 1
* 720 59
= 28257 28258
all 28259
spec 86 542 4725
spec 28260 1 28261
spec 15962 5 28262
subst 28256 28250 28234 28263 28254
subst 28236 28250 28244 28255 28264
subst 28236 28244 28237 28249 28265
subst 28236 28237 28231 28243 28266
= 27212 1022
= 70 15933
spec 66 5 4725
spec 28269 1 28270
refl 14948
law 28272
subst 28268 59 64 28271 28273
subst 28233 28234 28231 28267 28274
subst 28232 14948 28231 28275 28273
* 14219 5
= 28277 1
* 5 5797
* 17 3598
= 28280 1
* 64 542
* 7197 1
* 5 70
= 28283 28284
spec 85 5 7959
spec 28285 542 28286
* 59 542
* 69 549
= 28289 5813
refl 28288
law 28291
subst 28290 59 64 28271 28292
= 1 28289
spec 16071 1 16072
spec 84 542 28295
subst 28294 28288 28279 28296 28292
subst 28281 28288 28282 28293 28297
subst 28281 28282 28231 28287 28298
* 17 4456
= 28300 70
refl 15948
law 28302
subst 28301 863 5797 5816 28303
* 17 1022
= 16240 28305
spec 16071 542 16072
spec 28306 1 28307
subst 28278 15948 28279 28304 28308
subst 28278 28279 28231 28299 28309
= 28229 64
refl 14947
law 28312
subst 28311 1504 3286 28240 28313
subst 28230 15947 28231 28310 28314
subst 28230 28231 14948 28276 28315
subst 27985 1 17 28228 28316
subst 27213 1504 127 27983 28317
subst 27207 59 142 27211 28318
subst 27203 378 394 27206 28319
intro 28320
mp 22433 28321 25916
intro 28322
mp 22432 28323 25924
intro 28324
mp 22436 28325 25932
intro 28326
mp 22417 28327 25940
intro 28328
mp 22439 28329 4725
mp 27202 4725 28330
intro 28331
gen 28332
mp 22441 4725 28333
intro 28334
dne 28335
mp 27201 4725 28336
intro 28337
gen 28338
mp 22444 22661 28339
intro 28340
dne 28341
intro 28342
mp 27101 4725 26989
intro 28344
dne 28345
mp 26724 28343 28346
intro 28347
mp 27100 4725 4725
intro 28349
intro 28350
mp 27101 4725 28351
intro 28352
dne 28353
mp 27100 28348 28354
intro 28355
mp 27102 4725 4725
intro 28357
intro 28358
mp 27104 4725 28359
intro 28360
dne 28361
mp 27102 28356 28362
intro 28363
mp 27085 4725 4725
intro 28365
intro 28366
mp 27104 4725 28367
intro 28368
dne 28369
mp 27085 28364 28370
intro 28371
mp 27105 28372 4725
mp 26807 4725 28373
intro 28374
gen 28375
mp 27107 4725 28376
intro 28377
dne 28378
mp 26806 4725 28379
intro 28380
gen 28381
mp 27110 27200 28382
intro 28383
dne 28384
mp 2907 4725 28385
intro 28386
= 184 5640
imp 28388 89
all 28389
imp 28390 89
imp 2551 2959
imp 28391 28392
all 28393
all 28394
= 184 5715
imp 28396 89
all 28397
imp 28398 89
imp 2350 9509
imp 28399 28400
all 28401
all 28402
= 4055 13802
imp 28404 89
all 28405
imp 28406 89
+ 13807 394
= 17 28408
imp 28409 89
all 28410
imp 28411 89
imp 28412 89
imp 28407 28413
imp 28414 89
imp 28415 27159
imp 28416 89
imp 28417 89
imp 1165 28418
imp 28419 89
imp 28420 89
all 28421
imp 28422 89
imp 28423 89
all 28424
imp 28425 89
imp 22492 1671
imp 28426 28427
imp 28403 28428
imp 2959 9645
imp 13707 28430
all 28431
all 28432
= 592 13863
imp 28434 89
all 28435
imp 28436 89
+ 13868 142
= 17 28438
imp 28439 89
all 28440
imp 28441 89
imp 28442 89
imp 28437 28443
imp 28444 89
imp 28445 27232
imp 28446 89
imp 28447 89
imp 1165 28448
imp 28449 89
imp 28450 89
all 28451
imp 28452 89
imp 28453 89
all 28454
imp 28455 89
imp 27229 9226
all 28457
imp 28458 89
imp 13876 28459
imp 28460 89
imp 28461 89
imp 1165 28462
imp 28463 89
imp 28464 89
all 28465
imp 28466 89
imp 28467 89
all 28468
imp 28469 89
imp 28470 119
imp 28456 28471
imp 28433 28472
all 28473
imp 11970 2938
imp 13796 28475
all 28476
all 28477
= 592 27301
imp 28479 89
all 28480
imp 28481 89
+ 27306 142
= 17 28483
imp 28484 89
all 28485
imp 28486 89
imp 28487 89
imp 28482 28488
imp 28489 89
imp 28490 27317
imp 28491 89
imp 28492 89
imp 1165 28493
imp 28494 89
imp 28495 89
all 28496
imp 28497 89
imp 28498 89
all 28499
imp 28500 89
= 695 27301
imp 28502 89
all 28503
imp 28504 89
+ 27306 127
= 17 28506
imp 28507 89
all 28508
imp 28509 89
imp 28510 89
imp 28505 28511
imp 28512 89
imp 22852 9290
all 28514
imp 28515 89
imp 28513 28516
imp 28517 89
imp 28518 89
imp 1165 28519
imp 28520 89
imp 28521 89
all 28522
imp 28523 89
imp 28524 89
all 28525
imp 28526 89
imp 28527 119
imp 28501 28528
imp 28478 28529
all 28530
all 28531
imp 2706 9898
imp 13857 28533
all 28534
all 28535
= 695 27370
imp 28537 89
all 28538
imp 28539 89
+ 27375 127
= 17 28541
imp 28542 89
all 28543
imp 28544 89
imp 28545 89
imp 28540 28546
imp 28547 89
imp 22922 1356
all 28549
imp 28550 89
imp 28548 28551
imp 28552 89
imp 28553 89
imp 1165 28554
imp 28555 89
imp 28556 89
all 28557
imp 28558 89
imp 28559 89
all 28560
imp 28561 89
imp 28562 119
imp 27397 28563
imp 28536 28564
all 28565
all 28566
all 28567
imp 2706 23179
imp 22864 28569
all 28570
all 28571
imp 23017 27633
all 28573
imp 28574 89
imp 27444 28575
imp 28576 89
imp 28577 89
imp 1165 28578
imp 28579 89
imp 28580 89
all 28581
imp 28582 89
imp 28583 89
all 28584
imp 28585 89
= 695 27431
imp 28587 89
all 28588
imp 28589 89
+ 27436 127
= 17 28591
imp 28592 89
all 28593
imp 28594 89
imp 28595 89
imp 28590 28596
imp 28597 89
imp 23017 1356
all 28599
imp 28600 89
imp 28598 28601
imp 28602 89
imp 28603 89
imp 1165 28604
imp 28605 89
imp 28606 89
all 28607
imp 28608 89
imp 28609 89
all 28610
imp 28611 89
imp 28612 119
imp 28586 28613
imp 28572 28614
all 28615
all 28616
all 28617
all 28618
imp 22934 2707
all 28620
all 28621
imp 27524 2023
all 28623
imp 28624 89
imp 27520 28625
imp 28626 89
imp 28627 89
imp 1165 28628
imp 28629 89
imp 28630 89
all 28631
imp 28632 89
imp 28633 89
all 28634
imp 28635 89
= 695 27507
imp 28637 89
all 28638
imp 28639 89
+ 27512 127
= 17 28641
imp 28642 89
all 28643
imp 28644 89
imp 28645 89
imp 28640 28646
imp 28647 89
imp 27524 1356
all 28649
imp 28650 89
imp 28648 28651
imp 28652 89
imp 28653 89
imp 1165 28654
imp 28655 89
imp 28656 89
all 28657
imp 28658 89
imp 28659 89
all 28660
imp 28661 89
imp 28662 119
imp 28636 28663
imp 28622 28664
all 28665
all 28666
all 28667
all 28668
all 28669
spec 2779 4592 4725
spec 28670 753 28671
spec 28619 720 28672
spec 28568 549 28673
spec 28532 542 28674
spec 28474 5 28675
spec 28429 17 28676
= 5 5
imp 2610 28678
= 2356 17
imp 28680 89
all 28681
imp 28682 89
= 5 6
imp 28683 28684
imp 28685 89
imp 28679 28686
imp 28687 89
= 695 5715
imp 28689 89
all 28690
imp 28691 89
= 17 17
imp 18350 28693
= 17 183
imp 22668 28695
imp 28696 89
imp 28694 28697
imp 28698 89
imp 2012 2848
imp 28699 28700
imp 28692 28701
= 592 9157
imp 28703 89
all 28704
imp 28705 89
imp 22576 9645
imp 26465 28707
imp 28706 28708
all 28709
spec 28182 5 4725
spec 28710 5 28711
spec 28702 1 28712
mp 28391 28713 4725
intro 6046
mp 28679 4725 28715
imp 27848 2413
imp 18350 28717
spec 17255 549 17256
spec 28718 5 28719
subst 5911 549 2828 4725 13480
subst 2413 2828 549 28721 4725
mp 2610 28720 28722
mp 28683 28723 4725
mp 18960 18961 28724
intro 28725
dne 28726
intro 28727
mp 28685 28716 28728
intro 28729
mp 28688 28714 28730
mp 2551 28731 4725
intro 28732
intro 28733
gen 28734
gen 28735
mp 28395 28677 28736
mp 27085 28737 4725
mp 22474 28738 4725
subst 991 5 17 28739 6046
= 268 865
= 4055 27087
imp 28742 89
all 28743
imp 28744 89
+ 27092 394
= 1251 28746
imp 28747 89
all 28748
imp 28749 89
imp 28750 89
imp 28745 28751
imp 28752 89
= 184 27172
imp 28754 89
all 28755
imp 28756 89
+ 27177 17
= 2003 28758
imp 28759 89
all 28760
imp 28761 89
imp 28762 89
imp 28757 28763
imp 28764 89
imp 27185 119
imp 28765 28766
= 184 27987
imp 28768 89
all 28769
imp 28770 89
+ 27992 17
= 2800 28772
imp 28773 89
all 28774
imp 28775 89
imp 28776 89
imp 28771 28777
imp 28778 89
imp 28000 119
imp 28779 28780
all 28781
spec 26929 4592 26950
spec 28782 1 28783
spec 28767 142 28784
mp 27100 28785 4725
subst 26969 394 4592 4725 4725
mp 28753 28786 28787
subst 792 1 142 28788 7516
refl 161
law 28790
subst 26808 161 1792 14972 28791
subst 28741 142 1 28789 28792
subst 26810 17 5 28740 28793
subst 26808 59 127 26809 28794
intro 28795
mp 26724 28796 28346
intro 28797
mp 27100 28798 28354
intro 28799
mp 27102 28800 28362
intro 28801
mp 27085 28802 28370
intro 28803
mp 27105 28804 4725
mp 26807 4725 28805
intro 28806
gen 28807
mp 27107 4725 28808
intro 28809
dne 28810
mp 26806 4725 28811
intro 28812
gen 28813
mp 27110 27200 28814
intro 28815
dne 28816
mp 2907 4725 28817
intro 28818
mp 27059 28387 28819
intro 28820
dne 28821
intro 28822
intro 28823
intro 28824
intro 28825
intro 28826
gen 28827
gen 28828
gen 28829
gen 28830
gen 28831
gen 28832
gen 28833
gen 28834
intro 28835
gen 28836
mp 26639 27057 28837
mp 2921 26582 28838
intro 28839
imp 12368 2707
all 28841
all 28842
= 592 13025
imp 28844 89
all 28845
imp 28846 89
+ 13030 142
= 17 28848
imp 28849 89
all 28850
imp 28851 89
imp 28852 89
imp 28847 28853
imp 28854 89
imp 13042 2023
all 28856
imp 28857 89
imp 28855 28858
imp 28859 89
imp 28860 89
imp 1165 28861
imp 28862 89
imp 28863 89
all 28864
imp 28865 89
imp 28866 89
all 28867
imp 28868 89
imp 13042 1356
all 28870
imp 28871 89
imp 14824 28872
imp 28873 89
imp 28874 89
imp 1165 28875
imp 28876 89
imp 28877 89
all 28878
imp 28879 89
imp 28880 89
all 28881
imp 28882 89
imp 28883 119
imp 28869 28884
imp 28843 28885
all 28886
all 28887
all 28888
all 28889
all 28890
all 28891
imp 2779 28892
all 28893
imp 3285 2707
all 28895
all 28896
imp 1169 1356
all 28898
imp 28899 89
imp 1878 28900
imp 28901 89
imp 28902 89
imp 1165 28903
imp 28904 89
imp 28905 89
all 28906
imp 28907 89
imp 28908 89
all 28909
imp 28910 89
imp 28911 119
imp 12524 28912
imp 28897 28913
all 28914
all 28915
all 28916
all 28917
all 28918
all 28919
ind 2779
imp 1169 1271
all 28922
imp 28923 89
imp 1878 28924
imp 28925 89
imp 28926 89
imp 1165 28927
imp 28928 89
imp 28929 89
all 28930
imp 28931 89
imp 28932 89
all 28933
imp 28934 89
imp 28935 788
= 2003 1886
imp 28937 89
all 28938
imp 28939 89
imp 28940 89
imp 1884 28941
imp 28942 89
imp 28943 1202
imp 28944 89
imp 28945 89
imp 499 28946
imp 28947 89
imp 28948 89
all 28949
imp 28950 89
imp 28951 89
all 28952
imp 28953 89
imp 1169 28954
all 28955
imp 28956 89
imp 1878 28957
imp 28958 89
imp 28959 89
imp 1165 28960
imp 28961 89
imp 28962 89
all 28963
imp 28964 89
imp 28965 89
all 28966
imp 28967 89
imp 28968 788
all 28969
spec 1921 127 4725
spec 28970 17 28971
spec 28936 1 28972
mp 28911 28973 4725
subst 792 1 51 28974 7516
subst 1671 51 1 28975 12617
intro 28976
intro 28977
intro 28978
gen 28979
gen 28980
gen 28981
gen 28982
gen 28983
gen 28984
mp 28920 28921 28985
* 2711 549
s 28987
= 7 28988
imp 28989 89
all 28990
imp 28991 89
* 1 28988
+ 28993 5
= 720 28994
imp 28995 89
all 28996
imp 28997 89
imp 28998 89
imp 28992 28999
imp 29000 89
imp 29001 26725
imp 29002 89
imp 29003 89
imp 3092 29004
imp 29005 89
imp 29006 89
all 29007
imp 29008 89
imp 29009 89
all 29010
imp 13076 4145
all 29012
imp 29013 89
imp 13072 29014
imp 29015 89
imp 29016 89
imp 1165 29017
imp 29018 89
imp 29019 89
all 29020
imp 29021 89
imp 29022 89
all 29023
imp 29024 89
imp 8791 4093
all 29026
imp 29027 89
imp 5282 29028
imp 29029 89
imp 29030 89
imp 1165 29031
imp 29032 89
imp 29033 89
all 29034
imp 29035 89
imp 29036 89
all 29037
imp 29038 89
* 4592 720
s 29040
= 7 29041
imp 29042 89
all 29043
imp 29044 89
* 1 29041
+ 29046 5
= 753 29047
imp 29048 89
all 29049
imp 29050 89
imp 29051 89
imp 29045 29052
imp 29053 89
imp 29054 2054
imp 29055 89
imp 29056 89
imp 29039 29057
imp 29058 89
imp 29059 89
all 29060
imp 29061 89
imp 29062 89
all 29063
imp 29064 89
imp 29025 29065
imp 1967 2859
all 29067
imp 29068 89
imp 1963 29069
imp 29070 89
imp 29071 89
imp 1165 29072
imp 29073 89
imp 29074 89
all 29075
imp 29076 89
imp 29077 89
all 29078
imp 29079 89
imp 1021 9226
all 29081
imp 29082 89
imp 1996 29083
imp 29084 89
imp 29085 89
imp 1165 29086
imp 29087 89
imp 29088 89
all 29089
imp 29090 89
imp 29091 89
all 29092
imp 29093 89
* 591 753
s 29095
= 7 29096
imp 29097 89
all 29098
imp 29099 89
* 1 29096
+ 29101 5
= 1251 29102
imp 29103 89
all 29104
imp 29105 89
imp 29106 89
imp 29100 29107
imp 29108 89
imp 29109 2054
imp 29110 89
imp 29111 89
imp 29094 29112
imp 29113 89
imp 29114 89
all 29115
imp 29116 89
imp 29117 89
all 29118
imp 29119 89
imp 29080 29120
all 29121
imp 1967 8898
all 29123
imp 29124 89
imp 1963 29125
imp 29126 89
imp 29127 89
imp 1165 29128
imp 29129 89
imp 29130 89
all 29131
imp 29132 89
imp 29133 89
all 29134
imp 29135 89
imp 1021 9994
all 29137
imp 29138 89
imp 1996 29139
imp 29140 89
imp 29141 89
imp 1165 29142
imp 29143 89
imp 29144 89
all 29145
imp 29146 89
imp 29147 89
all 29148
imp 29149 89
= 2003 2045
imp 29151 89
all 29152
imp 29153 89
imp 29154 89
imp 2043 29155
imp 29156 89
imp 29157 2054
imp 29158 89
imp 29159 89
imp 29150 29160
imp 29161 89
imp 29162 89
all 29163
imp 29164 89
imp 29165 89
all 29166
imp 29167 89
imp 29136 29168
all 29169
all 29170
spec 2069 394 4725
spec 29171 142 29172
spec 29122 542 29173
spec 29066 5 29174
mp 28869 29175 4725
imp 8847 2859
all 29177
imp 29178 89
imp 5655 29179
imp 29180 89
imp 29181 89
imp 1165 29182
imp 29183 89
imp 29184 89
all 29185
imp 29186 89
imp 29187 89
all 29188
imp 29189 89
* 2811 549
s 29191
= 7 29192
imp 29193 89
all 29194
imp 29195 89
* 1 29192
+ 29197 5
= 720 29198
imp 29199 89
all 29200
imp 29201 89
imp 29202 89
imp 29196 29203
imp 29204 89
imp 29205 22434
imp 29206 89
imp 29207 89
imp 29190 29208
imp 29209 89
imp 29210 89
all 29211
imp 29212 89
imp 29213 89
all 29214
= 4055 2814
imp 29216 89
all 29217
imp 29218 89
+ 2819 394
= 17 29220
imp 29221 89
all 29222
imp 29223 89
imp 29224 89
imp 29219 29225
imp 29226 89
imp 29227 22258
imp 29228 89
imp 29229 89
imp 1165 29230
imp 29231 89
imp 29232 89
all 29233
imp 29234 89
imp 29235 89
all 29236
imp 29237 89
imp 13384 4145
all 29239
imp 29240 89
imp 13380 29241
imp 29242 89
imp 29243 89
imp 1165 29244
imp 29245 89
imp 29246 89
all 29247
imp 29248 89
imp 29249 89
all 29250
imp 29251 89
imp 8943 4093
all 29253
imp 29254 89
imp 5730 29255
imp 29256 89
imp 29257 89
imp 1165 29258
imp 29259 89
imp 29260 89
all 29261
imp 29262 89
imp 29263 89
all 29264
imp 29265 89
* 2828 720
s 29267
= 7 29268
imp 29269 89
all 29270
imp 29271 89
* 1 29268
+ 29273 5
= 753 29274
imp 29275 89
all 29276
imp 29277 89
imp 29278 89
imp 29272 29279
imp 29280 89
imp 29281 2054
imp 29282 89
imp 29283 89
imp 29266 29284
imp 29285 89
imp 29286 89
all 29287
imp 29288 89
imp 29289 89
all 29290
imp 29291 89
imp 29252 29292
spec 29122 720 29173
spec 29293 17 29294
mp 29238 29295 4725
= 1286 1
= 3781 69
imp 8847 9226
all 29299
imp 29300 89
imp 14026 29301
imp 29302 89
imp 29303 89
imp 1165 29304
imp 29305 89
imp 29306 89
all 29307
imp 29308 89
imp 29309 89
all 29310
imp 29311 89
imp 5148 28392
all 29313
all 29314
imp 5264 28400
all 29316
all 29317
imp 8943 9697
all 29319
imp 29320 89
imp 14052 29321
imp 29322 89
imp 29323 89
imp 1165 29324
imp 29325 89
imp 29326 89
all 29327
imp 29328 89
imp 29329 89
all 29330
imp 29331 89
imp 8939 29255
imp 29333 89
imp 29334 89
imp 1165 29335
imp 29336 89
imp 29337 89
all 29338
imp 29339 89
imp 29340 89
all 29341
imp 29342 89
imp 29343 12722
imp 29332 29344
imp 29318 29345
imp 5636 28430
all 29347
all 29348
imp 9176 9815
all 29350
imp 29351 89
imp 11263 29352
imp 29353 89
imp 29354 89
imp 1165 29355
imp 29356 89
imp 29357 89
all 29358
imp 29359 89
imp 29360 89
all 29361
imp 29362 89
imp 9172 22406
imp 29364 89
imp 29365 89
imp 1165 29366
imp 29367 89
imp 29368 89
all 29369
imp 29370 89
imp 29371 89
all 29372
imp 29373 89
imp 29374 119
imp 29363 29375
imp 29349 29376
all 29377
imp 5698 28475
all 29379
all 29380
imp 9535 9950
all 29382
imp 29383 89
imp 9531 29384
imp 29385 89
imp 29386 89
imp 1165 29387
imp 29388 89
imp 29389 89
all 29390
imp 29391 89
imp 29392 89
all 29393
imp 29394 89
imp 9535 9290
all 29396
imp 29397 89
imp 9561 29398
imp 29399 89
imp 29400 89
imp 1165 29401
imp 29402 89
imp 29403 89
all 29404
imp 29405 89
imp 29406 89
all 29407
imp 29408 89
imp 29409 119
imp 29395 29410
imp 29381 29411
all 29412
all 29413
imp 9472 28533
all 29415
all 29416
imp 9671 10104
all 29418
imp 29419 89
imp 9667 29420
imp 29421 89
imp 29422 89
imp 1165 29423
imp 29424 89
imp 29425 89
all 29426
imp 29427 89
imp 29428 89
all 29429
imp 29430 89
imp 9671 1356
all 29432
imp 29433 89
imp 9723 29434
imp 29435 89
imp 29436 89
imp 1165 29437
imp 29438 89
imp 29439 89
all 29440
imp 29441 89
imp 29442 89
all 29443
imp 29444 89
imp 29445 119
imp 29431 29446
imp 29417 29447
all 29448
all 29449
all 29450
imp 9599 28569
all 29452
all 29453
imp 9789 27633
all 29455
imp 29456 89
imp 9785 29457
imp 29458 89
imp 29459 89
imp 1165 29460
imp 29461 89
imp 29462 89
all 29463
imp 29464 89
imp 29465 89
all 29466
imp 29467 89
imp 9789 1356
all 29469
imp 29470 89
imp 9841 29471
imp 29472 89
imp 29473 89
imp 1165 29474
imp 29475 89
imp 29476 89
all 29477
imp 29478 89
imp 29479 89
all 29480
imp 29481 89
imp 29482 119
imp 29468 29483
imp 29454 29484
all 29485
all 29486
all 29487
all 29488
imp 9756 2707
all 29490
all 29491
imp 9924 2023
all 29493
imp 29494 89
imp 9920 29495
imp 29496 89
imp 29497 89
imp 1165 29498
imp 29499 89
imp 29500 89
all 29501
imp 29502 89
imp 29503 89
all 29504
imp 29505 89
imp 9924 1356
all 29507
imp 29508 89
imp 9976 29509
imp 29510 89
imp 29511 89
imp 1165 29512
imp 29513 89
imp 29514 89
all 29515
imp 29516 89
imp 29517 89
all 29518
imp 29519 89
imp 29520 119
imp 29506 29521
imp 29492 29522
all 29523
all 29524
all 29525
all 29526
all 29527
spec 29528 753 4725
spec 29489 720 29529
spec 29451 549 29530
spec 29414 542 29531
spec 29378 127 29532
spec 29346 5 29533
imp 28692 28700
spec 28432 5 4725
spec 29535 1 29536
= 14461 5640
imp 29538 89
all 29539
imp 29540 89
= 23509 5
imp 29542 89
all 29543
imp 29544 89
imp 29545 2413
imp 20994 29546
spec 17255 2800 17256
spec 29547 2828 29548
mp 5148 29549 4725
spec 117 2800 4725
mp 29541 29550 29551
mp 28391 29537 29552
mp 2551 29553 4725
intro 29554
intro 29555
gen 29556
gen 29557
mp 29315 29534 29558
mp 29312 29559 4725
mp 29190 29560 4725
subst 21157 127 5 29561 26485
= 70 69
* 2811 753
s 29564
= 7 29565
imp 29566 89
all 29567
imp 29568 89
* 1 29565
+ 29570 5
= 1251 29571
imp 29572 89
all 29573
imp 29574 89
imp 29575 89
imp 29569 29576
imp 29577 89
= 695 29565
imp 29579 89
all 29580
imp 29581 89
+ 29570 127
= 1251 29583
imp 29584 89
all 29585
imp 29586 89
imp 29587 89
imp 29582 29588
imp 29589 89
* 2828 1251
s 29591
= 592 29592
imp 29593 89
all 29594
imp 29595 89
* 1 29592
+ 29597 142
= 2003 29598
imp 29599 89
all 29600
imp 29601 89
imp 29602 89
imp 29596 29603
imp 29604 89
= 7 29592
imp 29606 89
all 29607
imp 29608 89
+ 29597 5
= 2003 29610
imp 29611 89
all 29612
imp 29613 89
imp 29614 89
imp 29609 29615
imp 29616 89
imp 29617 20283
imp 29605 29618
* 5640 2003
s 29620
= 184 29621
imp 29622 89
all 29623
imp 29624 89
* 1 29621
+ 29626 17
= 2800 29627
imp 29628 89
all 29629
imp 29630 89
imp 29631 89
imp 29625 29632
imp 29633 89
= 7 29621
imp 29635 89
all 29636
imp 29637 89
+ 29626 5
= 2800 29639
imp 29640 89
all 29641
imp 29642 89
imp 29643 89
imp 29638 29644
imp 29645 89
imp 29646 119
imp 29634 29647
all 29648
spec 26929 1251 26950
spec 29649 17 29650
spec 29619 1 29651
mp 29590 29652 4725
= 11193 2828
imp 29654 89
all 29655
imp 29656 89
imp 29281 29617
imp 29657 29658
spec 28394 1251 4725
spec 29659 1 29660
spec 107 4592 4725
mp 25972 29661 29662
mp 29205 29663 4725
mp 29578 29653 29664
subst 971 17 1 29665 12855
subst 29563 1 17 29666 7756
subst 29298 5 127 29562 29667
subst 29297 59 142 27211 29668
subst 27208 378 394 27206 29669
intro 29670
mp 29206 4725 25913
intro 29672
dne 29673
mp 22433 29671 29674
intro 29675
mp 29205 4725 4725
intro 29677
intro 29678
mp 29206 4725 29679
intro 29680
dne 29681
mp 29205 29676 29682
intro 29683
mp 29207 4725 4725
intro 29685
intro 29686
mp 29209 4725 29687
intro 29688
dne 29689
mp 29207 29684 29690
intro 29691
mp 29190 4725 4725
intro 29693
intro 29694
mp 29209 4725 29695
intro 29696
dne 29697
mp 29190 29692 29698
intro 29699
mp 29210 29700 4725
mp 22663 4725 29701
intro 29702
gen 29703
mp 29212 4725 29704
intro 29705
dne 29706
mp 22662 4725 29707
intro 29708
gen 29709
mp 29215 29296 29710
intro 29711
dne 29712
intro 29713
mp 29002 4725 26989
intro 29715
dne 29716
mp 26724 29714 29717
intro 29718
mp 29001 4725 4725
intro 29720
intro 29721
mp 29002 4725 29722
intro 29723
dne 29724
mp 29001 29719 29725
intro 29726
mp 29003 4725 4725
intro 29728
intro 29729
mp 29005 4725 29730
intro 29731
dne 29732
mp 29003 29727 29733
intro 29734
mp 3092 4725 4725
intro 29736
intro 29737
mp 29005 4725 29738
intro 29739
dne 29740
mp 3092 29735 29741
intro 29742
mp 29006 29743 4725
mp 16947 4725 29744
intro 29745
gen 29746
mp 29008 4725 29747
intro 29748
dne 29749
mp 37 4725 29750
intro 29751
gen 29752
mp 29011 29176 29753
intro 29754
dne 29755
intro 29756
intro 29757
intro 29758
gen 29759
gen 29760
gen 29761
gen 29762
gen 29763
gen 29764
intro 29765
gen 29766
mp 28894 28986 29767
mp 2780 28840 29768
intro 29769
imp 2182 89
imp 2350 29771
imp 29772 89
imp 29773 89
imp 2660 29774
imp 29775 89
imp 29776 89
all 29777
imp 29778 89
imp 29779 89
all 29780
imp 29781 89
imp 355 29782
imp 2602 29783
all 29784
all 29785
imp 29786 89
all 29787
imp 29788 89
imp 29789 89
all 29790
imp 2142 89
imp 762 29792
imp 29793 89
imp 29794 89
imp 2512 29795
imp 29796 89
imp 29797 89
all 29798
imp 29799 89
imp 29800 89
all 29801
imp 29802 89
imp 29803 89
all 29804
imp 29805 89
imp 1628 29806
all 29807
imp 2551 2305
imp 29809 89
imp 29810 89
imp 2294 29811
imp 29812 89
imp 29813 89
all 29814
imp 29815 89
imp 29816 89
all 29817
imp 29818 89
imp 29819 89
all 29820
imp 29821 89
imp 409 29822
all 29823
imp 2959 2365
imp 29825 89
imp 29826 89
imp 2335 29827
imp 29828 89
imp 29829 89
all 29830
imp 29831 89
imp 29832 89
all 29833
imp 29834 89
imp 355 29835
imp 541 29836
all 29837
all 29838
imp 29839 89
all 29840
imp 29841 89
imp 29842 89
all 29843
imp 29844 89
imp 29824 29845
imp 2350 2305
imp 29847 89
imp 29848 89
imp 2660 29849
imp 29850 89
imp 29851 89
all 29852
imp 29853 89
imp 29854 89
all 29855
imp 29856 89
imp 29857 89
all 29858
imp 29859 89
imp 409 29860
all 29861
imp 9509 2365
imp 29863 89
imp 29864 89
imp 26465 29865
imp 29866 89
imp 29867 89
all 29868
imp 29869 89
imp 29870 89
all 29871
imp 29872 89
imp 355 29873
imp 541 29874
all 29875
all 29876
imp 29877 89
all 29878
imp 29879 89
imp 29880 89
all 29881
imp 29882 89
imp 29862 29883
all 29884
imp 2959 2305
imp 29886 89
imp 29887 89
imp 2294 29888
imp 29889 89
imp 29890 89
all 29891
imp 29892 89
imp 29893 89
all 29894
imp 29895 89
imp 29896 89
all 29897
imp 29898 89
imp 409 29899
all 29900
imp 9645 2365
imp 29902 89
imp 29903 89
imp 2335 29904
imp 29905 89
imp 29906 89
all 29907
imp 29908 89
imp 29909 89
all 29910
imp 29911 89
imp 355 29912
imp 541 29913
all 29914
all 29915
imp 29916 89
all 29917
imp 29918 89
imp 29919 89
all 29920
imp 29921 89
imp 29901 29922
all 29923
all 29924
imp 25315 2305
imp 29926 89
imp 29927 89
imp 2294 29928
imp 29929 89
imp 29930 89
all 29931
imp 29932 89
imp 29933 89
all 29934
imp 29935 89
imp 29936 89
all 29937
imp 29938 89
imp 409 29939
all 29940
imp 24913 2365
imp 29942 89
imp 29943 89
imp 2335 29944
imp 29945 89
imp 29946 89
all 29947
imp 29948 89
imp 29949 89
all 29950
imp 29951 89
imp 355 29952
imp 541 29953
all 29954
all 29955
imp 29956 89
all 29957
imp 29958 89
imp 29959 89
all 29960
imp 29961 89
imp 29941 29962
all 29963
all 29964
all 29965
spec 2391 142 4725
spec 29966 127 29967
spec 29925 5 29968
spec 29885 1 29969
spec 29846 17 29970
imp 2478 89
all 29972
imp 541 792
= 2133 17
imp 29975 89
all 29976
imp 29977 89
imp 29978 2224
imp 29979 89
imp 29974 29980
imp 29981 89
imp 29982 89
all 29983
imp 29984 89
spec 2232 17 4725
spec 29985 1 29986
imp 5827 21453
imp 26116 27916
imp 29989 89
imp 29988 29990
imp 29991 89
imp 29992 29811
imp 29993 89
imp 29994 89
all 29995
imp 29996 89
imp 29997 89
all 29998
imp 29999 89
imp 30000 89
all 30001
imp 30002 89
imp 729 89
all 30004
imp 762 89
all 30006
imp 30007 89
= 1251 348
imp 30009 89
all 30010
imp 30011 89
imp 30012 89
imp 337 30013
imp 30014 89
imp 30015 89
all 30016
imp 30017 89
all 30018
spec 365 542 4725
spec 30019 394 30020
spec 30008 1 30021
imp 26143 29774
imp 30023 89
imp 30024 89
all 30025
imp 30026 89
imp 30027 89
all 30028
imp 30029 89
imp 30030 89
all 30031
imp 30032 89
imp 1076 119
imp 22084 209
imp 30035 89
imp 30034 30036
imp 30037 89
imp 30038 89
all 30039
imp 971 89
imp 21157 89
imp 862 119
= 2296 5
imp 30044 89
all 30045
imp 30046 89
imp 30047 209
imp 30048 89
imp 30043 30049
imp 30050 89
imp 30051 89
all 30052
imp 30053 89
imp 30042 30054
spec 2403 127 4725
spec 30055 1 30056
imp 1659 1709
imp 2137 2239
imp 30059 89
imp 30058 30060
imp 30061 89
imp 27208 89
imp 26374 30063
imp 2602 792
= 2174 17
imp 30066 89
all 30067
imp 30068 89
imp 30069 2224
imp 30070 89
imp 30065 30071
imp 30072 89
imp 5854 89
imp 30073 30074
all 30075
spec 2408 142 4725
spec 30076 17 30077
spec 30064 5 30078
mp 30062 30079 4725
* 593 549
s 30081
= 592 30082
imp 30083 89
all 30084
imp 30085 89
* 1 30082
+ 30087 142
= 720 30088
imp 30089 89
all 30090
imp 30091 89
imp 30092 89
imp 30086 30093
imp 30094 89
= 592 715
imp 30096 89
all 30097
imp 30098 89
+ 721 142
= 720 30100
imp 30101 89
all 30102
imp 30103 89
imp 30104 89
imp 30099 30105
imp 30106 89
= 4055 1305
imp 30108 89
all 30109
imp 30110 89
= 695 3810
imp 30112 89
all 30113
imp 30114 89
= 4027 3810
imp 30116 89
all 30117
imp 30118 89
* 1305 720
s 30120
= 7 30121
imp 30122 89
all 30123
imp 30124 89
* 1 30121
+ 30126 5
= 753 30127
imp 30128 89
all 30129
imp 30130 89
imp 30131 89
imp 30125 30132
imp 30133 89
= 17 394
imp 30134 30135
imp 1345 30136
imp 30119 30137
imp 30115 30138
= 592 4590
imp 30140 89
all 30141
imp 30142 89
imp 2551 1670
imp 29109 30144
imp 16360 30145
imp 30143 30146
all 30147
imp 2350 37
imp 2012 30149
imp 12368 30150
imp 18393 30151
all 30152
all 30153
spec 30154 5 4725
spec 30148 142 30155
spec 30139 127 30156
imp 2258 2536
imp 2536 2258
imp 30159 89
imp 30158 30160
= 2133 542
imp 30162 89
all 30163
imp 30164 89
imp 2503 2426
imp 2508 27887
imp 30167 89
imp 30166 30168
imp 30169 89
imp 17252 18484
imp 18484 17252
imp 30172 89
imp 30171 30173
imp 30174 89
imp 30170 30175
imp 30047 30176
imp 26500 188
imp 188 26500
imp 30179 89
imp 30178 30180
imp 30181 89
imp 29992 30182
imp 26496 30183
all 30184
imp 2354 1709
imp 2360 2239
imp 30187 89
imp 30186 30188
imp 30189 89
imp 30190 2418
imp 17242 30191
all 30192
all 30193
spec 2423 142 4725
spec 30194 17 30195
spec 30185 5 30196
spec 30177 394 30197
mp 30165 30198 4725
mp 30062 30199 4725
mp 30158 4725 4725
intro 30201
intro 30202
mp 30161 30200 30203
intro 30204
dne 30205
mp 2258 30206 4725
mp 2536 30157 30207
= 4027 6
imp 30209 89
all 30210
imp 30211 89
imp 30047 30212
spec 190 142 4725
spec 30213 394 30214
mp 30165 30215 4725
mp 30111 30208 30216
subst 1345 1 127 4725 4725
mp 30107 30217 30218
mp 30095 30219 4725
mp 21453 30080 30220
intro 30221
mp 30041 30057 30222
imp 26434 29827
imp 30224 89
imp 30225 89
all 30226
imp 30227 89
imp 30228 89
all 30229
imp 30230 89
imp 30231 89
all 30232
imp 30233 89
spec 30232 1 4725
imp 5827 4620
= 127 591
imp 26116 30237
imp 30238 89
imp 30236 30239
imp 30240 89
imp 713 792
= 2296 17
imp 30243 89
all 30244
imp 30245 89
imp 30246 2224
imp 30247 89
imp 30242 30248
imp 30249 89
imp 30250 89
imp 29109 30251
imp 30252 89
imp 30253 89
imp 30241 30254
imp 30255 89
imp 30256 89
all 30257
imp 30258 89
spec 30028 17 4725
imp 9494 30039
imp 30261 89
imp 30262 89
imp 30170 30263
imp 30264 89
spec 30257 5 4725
mp 30170 4725 4725
mp 9494 4725 4725
mp 30038 30268 4725
intro 30269
mp 30262 30267 30270
intro 30271
mp 30265 30266 30272
intro 30273
mp 30259 30260 30274
intro 30275
mp 30030 30235 30276
intro 30277
mp 30234 4725 30278
intro 30279
gen 30280
mp 30040 30223 30281
intro 30282
dne 30283
mp 30033 4725 30284
intro 30285
gen 30286
mp 30005 30022 30287
intro 30288
dne 30289
mp 30003 4725 30290
intro 30291
gen 30292
mp 29973 29987 30293
intro 30294
dne 30295
intro 30296
gen 30297
mp 29808 29971 30298
imp 355 909
imp 2610 30300
all 30301
all 30302
imp 2693 2612
imp 18350 30304
all 30305
all 30306
all 30307
imp 30308 89
imp 30303 30309
imp 30310 89
imp 2959 2364
imp 2335 30312
imp 2647 30313
imp 26444 30314
all 30315
all 30316
all 30317
all 30318
imp 30319 89
imp 30095 30320
imp 30321 89
imp 30322 89
imp 30311 30323
imp 30324 89
imp 30325 89
all 30326
imp 30327 89
imp 30328 89
all 30329
imp 30330 89
imp 355 3969
imp 2693 30332
all 30333
all 30334
imp 3174 2612
imp 22687 30336
all 30337
all 30338
all 30339
imp 30340 89
imp 30335 30341
imp 30342 89
= 4055 30121
imp 30344 89
all 30345
imp 30346 89
+ 30126 394
= 753 30348
imp 30349 89
all 30350
imp 30351 89
imp 30352 89
imp 30347 30353
imp 30354 89
= 592 2003
imp 30356 89
all 30357
imp 30358 89
imp 9509 26470
imp 26465 30360
imp 2647 30361
imp 30359 30362
all 30363
all 30364
all 30365
all 30366
imp 30367 89
imp 30355 30368
imp 30369 89
imp 30370 89
imp 30343 30371
imp 30372 89
imp 30373 89
all 30374
imp 30375 89
imp 30376 89
all 30377
imp 30378 89
imp 17078 909
imp 2610 30380
all 30381
all 30382
= 542 673
imp 30384 89
all 30385
imp 30386 89
imp 30387 89
imp 671 30388
imp 30389 89
imp 30390 37
imp 20668 30391
imp 2693 30392
imp 18350 30393
all 30394
all 30395
all 30396
imp 30397 89
imp 30383 30398
imp 30399 89
= 549 2640
imp 30401 89
all 30402
imp 30403 89
imp 30404 89
imp 2639 30405
imp 30406 89
imp 30407 30313
imp 26444 30408
all 30409
all 30410
all 30411
all 30412
imp 30413 89
imp 30095 30414
imp 30415 89
imp 30416 89
imp 30400 30417
imp 30418 89
imp 30419 89
all 30420
imp 30421 89
spec 30377 5 4725
spec 30420 1 4725
= 7 3810
imp 30425 89
all 30426
imp 30427 89
imp 762 30428
imp 3814 30429
all 30430
all 30431
imp 16360 2553
imp 17184 30433
all 30434
all 30435
all 30436
imp 30437 89
imp 30432 30438
imp 30439 89
= 128 394
imp 30441 89
all 30442
imp 30443 89
= 143 394
imp 30445 89
all 30446
imp 30447 89
= 8 542
imp 30449 89
all 30450
imp 30451 89
imp 2335 2960
imp 2635 30453
imp 26444 30454
all 30455
all 30456
all 30457
all 30458
imp 2551 12415
imp 16360 30460
all 30461
all 30462
all 30154
imp 30464 89
imp 30463 30465
imp 30466 89
imp 777 909
imp 2610 30468
all 30469
all 30470
imp 2693 24486
imp 18350 30472
all 30473
all 30474
all 30475
imp 30476 89
imp 30471 30477
imp 30478 89
imp 30467 30479
imp 30459 30480
imp 30452 30481
imp 30165 30482
= 25 549
imp 30484 89
all 30485
imp 30486 89
imp 9509 2142
imp 2512 30488
imp 2799 30489
imp 30359 30490
all 30491
all 30492
all 30493
all 30494
= 7 2711
imp 30496 89
all 30497
imp 30498 89
imp 2350 30499
imp 12368 30500
all 30501
all 30502
imp 2959 37
imp 4134 30504
imp 14750 30505
imp 26287 30506
all 30507
all 30508
all 30509
imp 30510 89
imp 30503 30511
imp 30512 89
imp 2706 3969
imp 2693 30514
all 30515
all 30516
imp 3174 2973
imp 22687 30518
all 30519
all 30520
all 30521
imp 30522 89
imp 30517 30523
imp 30524 89
imp 30513 30525
imp 30495 30526
imp 4009 30527
imp 30487 30528
all 30529
imp 9645 2142
imp 2512 30531
imp 2499 30532
imp 2283 30533
all 30534
all 30535
all 30536
all 30537
imp 2959 1967
imp 2524 30539
all 30540
all 30541
imp 2536 22866
imp 2532 30543
all 30544
all 30545
all 30546
imp 30547 89
imp 30542 30548
imp 30549 89
imp 30550 2575
imp 30538 30551
imp 294 30552
imp 405 30553
all 30554
all 30555
= 1251 2492
imp 30557 89
all 30558
imp 30559 89
imp 30560 89
imp 2490 30561
imp 30562 89
imp 2938 2142
imp 2512 30564
imp 30563 30565
imp 2283 30566
all 30567
all 30568
all 30569
all 30570
imp 9509 1967
imp 2524 30572
all 30573
all 30574
imp 2536 22936
imp 2532 30576
all 30577
all 30578
all 30579
imp 30580 89
imp 30575 30581
imp 30582 89
= 720 551
imp 30584 89
all 30585
imp 30586 89
imp 30587 89
imp 548 30588
imp 30589 89
imp 30590 1076
imp 541 30591
all 30592
all 30593
= 753 1886
imp 30595 89
all 30596
imp 30597 89
imp 30598 89
imp 1884 30599
imp 30600 89
imp 18108 37
imp 30601 30602
imp 713 30603
imp 2258 30604
all 30605
all 30606
all 30607
imp 30608 89
imp 30594 30609
imp 30610 89
imp 30583 30611
imp 30571 30612
imp 294 30613
imp 405 30614
all 30615
all 30616
all 30617
imp 9898 2142
imp 2512 30619
imp 2499 30620
imp 2283 30621
all 30622
all 30623
all 30624
all 30625
imp 9645 1967
imp 2524 30627
all 30628
all 30629
imp 2536 23031
imp 2532 30631
all 30632
all 30633
all 30634
imp 30635 89
imp 30630 30636
imp 30637 89
imp 30638 2575
imp 30626 30639
imp 294 30640
imp 405 30641
all 30642
all 30643
all 30644
all 30645
= 5315 2343
imp 30647 89
all 30648
imp 30649 89
imp 30650 89
imp 2341 30651
imp 30652 89
imp 30653 2142
imp 2512 30654
imp 2499 30655
imp 2283 30656
all 30657
all 30658
all 30659
all 30660
= 2929 755
imp 30662 89
all 30663
imp 30664 89
imp 30665 89
imp 752 30666
imp 30667 89
imp 30668 1967
imp 2524 30669
all 30670
all 30671
= 4010 1253
imp 30673 89
all 30674
imp 30675 89
imp 30676 89
imp 1250 30677
imp 30678 89
= 4010 2544
imp 30680 89
all 30681
imp 30682 89
imp 30683 89
imp 2542 30684
imp 30685 89
imp 30686 37
imp 30679 30687
imp 2536 30688
imp 2532 30689
all 30690
all 30691
all 30692
imp 30693 89
imp 30672 30694
imp 30695 89
imp 30696 2575
imp 30661 30697
imp 294 30698
imp 405 30699
all 30700
all 30701
all 30702
all 30703
all 30704
spec 2585 542 4725
spec 30705 394 30706
spec 30646 5 30707
spec 30618 1 30708
spec 30556 142 30709
spec 30530 127 30710
spec 30483 17 30711
mp 30448 30712 4725
mp 30444 30713 4725
mp 2668 30714 4725
mp 30440 30715 4725
mp 2620 4725 30716
mp 2635 4725 4725
mp 2668 30718 4725
intro 30719
mp 2671 30717 30720
intro 30721
mp 2674 30424 30722
intro 30723
mp 30422 30423 30724
intro 30725
intro 30726
= 4027 1251
imp 30728 89
all 30729
imp 30730 89
imp 30731 26133
= 22689 542
imp 30733 89
all 30734
imp 30735 89
imp 30736 26139
imp 30737 89
imp 30732 30738
imp 30739 89
= 4055 753
imp 30741 89
all 30742
imp 30743 89
imp 30744 21157
= 2327 394
imp 30746 89
all 30747
imp 30748 89
imp 30749 26395
imp 30750 89
imp 30745 30751
imp 30752 89
imp 30753 89
imp 9509 30754
imp 30755 89
imp 30756 89
imp 30740 30757
imp 30758 89
imp 30759 89
all 30760
imp 30761 89
imp 30762 89
all 30763
= 4055 1251
imp 30765 89
all 30766
imp 30767 89
= 7 21091
imp 30769 89
all 30770
imp 30771 89
+ 21096 5
= 549 30773
imp 30774 89
all 30775
imp 30776 89
imp 30777 89
imp 30772 30778
imp 30779 89
= 5013 2003
imp 30781 89
all 30782
imp 30783 89
imp 30784 26424
= 14434 549
imp 30786 89
all 30787
imp 30788 89
imp 30789 26430
imp 30790 89
imp 30785 30791
imp 30792 89
imp 22687 991
imp 22693 2138
imp 30795 89
imp 30794 30796
imp 30797 89
imp 30798 89
imp 9645 30799
imp 30800 89
imp 30801 89
imp 30793 30802
imp 30803 89
imp 30804 89
all 30805
imp 30806 89
imp 30807 89
all 30808
imp 30809 89
imp 30780 30810
imp 30768 30811
imp 20797 2284
imp 27886 2290
imp 30814 89
imp 30813 30815
imp 30816 89
imp 3263 991
imp 27248 2138
imp 30819 89
imp 30818 30820
imp 30821 89
imp 30822 89
imp 2938 30823
imp 30824 89
imp 30825 89
imp 30817 30826
imp 30827 89
imp 30828 89
all 30829
imp 30830 89
imp 30831 89
all 30832
imp 30833 89
imp 729 30834
imp 3041 30835
all 30836
spec 30837 127 4725
spec 30812 17 30838
mp 2325 30839 4725
mp 2647 30840 4725
imp 30744 26111
imp 30749 26117
imp 30843 89
imp 30842 30844
imp 30845 89
imp 30731 27208
= 1 593
imp 30736 30848
imp 30849 89
imp 30847 30850
imp 30851 89
* 591 2800
s 30853
= 695 30854
imp 30855 89
all 30856
imp 30857 89
* 1 30854
+ 30859 127
= 2839 30860
imp 30861 89
all 30862
imp 30863 89
imp 30864 89
imp 30858 30865
imp 30866 89
= 7 30854
imp 30868 89
all 30869
imp 30870 89
+ 30859 5
= 2839 30872
imp 30873 89
all 30874
imp 30875 89
imp 30876 89
imp 30871 30877
imp 30878 89
* 593 2839
s 30880
= 184 30881
imp 30882 89
all 30883
imp 30884 89
* 1 30881
+ 30886 17
= 2922 30887
imp 30888 89
all 30889
imp 30890 89
imp 30891 89
imp 30885 30892
imp 30893 89
= 7 30881
imp 30895 89
all 30896
imp 30897 89
+ 30886 5
= 2922 30899
imp 30900 89
all 30901
imp 30902 89
imp 30903 89
imp 30898 30904
imp 30905 89
imp 30906 119
imp 30894 30907
* 1305 2922
s 30909
= 184 30910
imp 30911 89
all 30912
imp 30913 89
* 1 30910
+ 30915 17
= 2929 30916
imp 30917 89
all 30918
imp 30919 89
imp 30920 89
imp 30914 30921
imp 30922 89
= 7 30910
imp 30924 89
all 30925
imp 30926 89
+ 30915 5
= 2929 30928
imp 30929 89
all 30930
imp 30931 89
imp 30932 89
imp 30927 30933
imp 30934 89
imp 30935 119
imp 30923 30936
all 30937
imp 9686 119
imp 25055 30939
all 30940
all 30941
= 5315 492
imp 30943 89
all 30944
imp 30945 89
imp 30946 89
imp 490 30947
imp 30948 89
= 5315 647
imp 30950 89
all 30951
imp 30952 89
imp 30953 89
imp 646 30954
imp 30955 89
imp 30956 119
imp 30949 30957
all 30958
all 30959
all 30960
spec 660 2800 4725
spec 30961 2003 30962
spec 30942 127 30963
spec 30938 1 30964
spec 30908 17 30965
* 6 2839
s 30967
= 184 30968
imp 30969 89
all 30970
imp 30971 89
* 1 30968
+ 30973 17
= 2922 30974
imp 30975 89
all 30976
imp 30977 89
imp 30978 89
imp 30972 30979
imp 30980 89
= 127 394
imp 30731 30982
= 127 593
imp 30736 30984
imp 30985 89
imp 30983 30986
imp 30987 89
= 142 542
imp 30784 30989
= 142 1305
imp 30789 30991
imp 30992 89
imp 30990 30993
imp 30994 89
imp 30784 5854
imp 30789 13830
imp 30997 89
imp 30996 30998
imp 30999 89
imp 31000 12722
imp 30995 31001
= 4591 2800
imp 31003 89
all 31004
imp 31005 89
imp 31006 18277
= 9192 720
imp 31008 89
all 31009
imp 31010 89
= 5 3810
imp 31011 31012
imp 31013 89
imp 31007 31014
imp 31015 89
imp 31006 5882
= 1 3810
imp 31011 31018
imp 31019 89
imp 31017 31020
imp 31021 89
imp 31022 119
imp 31016 31023
all 31024
imp 25066 119
imp 23427 31026
all 31027
all 31028
spec 2253 753 4725
spec 31029 394 31030
spec 31025 127 31031
spec 31002 5 31032
mp 30988 31033 4725
mp 30740 31034 4725
subst 21157 127 5 31035 26485
subst 30981 5 127 31036 4725
mp 30879 30966 31037
mp 30867 31038 4725
subst 30852 1 17 31039 4725
intro 31040
mp 30753 4725 4725
intro 31042
intro 31043
mp 30755 4725 31044
intro 31045
dne 31046
mp 30753 31041 31047
intro 31048
mp 9509 4725 4725
intro 31050
intro 31051
mp 30755 4725 31052
intro 31053
dne 31054
mp 9509 31049 31055
intro 31056
mp 30756 4725 4725
intro 31058
intro 31059
mp 30758 4725 31060
intro 31061
dne 31062
mp 30756 31057 31063
intro 31064
mp 30740 4725 4725
intro 31066
intro 31067
mp 30758 4725 31068
intro 31069
dne 31070
mp 30740 31065 31071
intro 31072
mp 30759 31073 4725
mp 30846 4725 31074
intro 31075
gen 31076
mp 30761 4725 31077
intro 31078
dne 31079
mp 2660 4725 31080
intro 31081
gen 31082
mp 30764 30841 31083
intro 31084
dne 31085
intro 31086
intro 31087
intro 31088
intro 31089
gen 31090
gen 31091
gen 31092
gen 31093
mp 2668 30727 31094
mp 30379 4725 31095
intro 31096
gen 31097
mp 29788 4725 31098
intro 31099
dne 31100
mp 30331 4725 31101
intro 31102
gen 31103
mp 29791 30299 31104
intro 31105
dne 31106
intro 31107
mp 2595 4725 4725
intro 31109
intro 31110
mp 2597 4725 31111
intro 31112
dne 31113
mp 2595 31108 31114
intro 31115
mp 2590 4725 4725
intro 31117
intro 31118
mp 2597 4725 31119
intro 31120
dne 31121
mp 2590 31116 31122
intro 31123
mp 2598 31124 4725
intro 31125
intro 31126
intro 31127
intro 31128
gen 31129
gen 31130
gen 31131
gen 31132
gen 31133
mp 2689 29770 31134
intro 31135
all 29792
all 30251
imp 31138 89
spec 2232 127 4725
spec 31139 5 31140
spec 20903 1 20916
imp 2172 30428
imp 30428 2172
imp 31144 89
imp 31143 31145
= 2133 549
imp 31147 89
all 31148
imp 31149 89
imp 17252 188
imp 188 17252
imp 31152 89
imp 31151 31153
imp 31154 89
imp 2512 31155
imp 30047 31156
spec 30185 1 30196
spec 31157 542 31158
mp 31150 31159 4725
* 593 753
s 31161
= 592 31162
imp 31163 89
all 31164
imp 31165 89
* 1 31162
+ 31167 142
= 1251 31168
imp 31169 89
all 31170
imp 31171 89
imp 31172 89
imp 31166 31173
imp 31174 89
imp 4134 26374
imp 26121 31176
imp 31175 31177
imp 26110 31178
s 5961
= 4055 31180
imp 31181 89
all 31182
imp 31183 89
* 1 31180
+ 31185 394
= 2003 31186
imp 31187 89
all 31188
imp 31189 89
imp 31190 89
imp 31184 31191
imp 31192 89
imp 9509 26399
imp 26143 31194
imp 31193 31195
imp 26128 31196
all 31197
= 5013 1251
imp 31199 89
all 31200
imp 31201 89
* 3810 2003
s 31203
= 695 31204
imp 31205 89
all 31206
imp 31207 89
* 1 31204
+ 31209 127
= 2800 31210
imp 31211 89
all 31212
imp 31213 89
imp 31214 89
imp 31208 31215
imp 31216 89
imp 9645 2364
imp 26434 31218
imp 31217 31219
imp 31202 31220
all 31221
all 31222
imp 2938 26470
imp 26465 31224
imp 30867 31225
imp 30359 31226
all 31227
all 31228
all 31229
spec 31230 127 4725
spec 31223 17 31231
spec 31198 5 31232
spec 31179 1 31233
mp 2283 31234 4725
mp 2499 31235 4725
mp 2512 31236 4725
mp 2350 31237 4725
mp 2142 31160 31238
mp 31144 4725 4725
intro 31240
intro 31241
mp 31146 31239 31242
intro 31243
dne 31244
imp 4134 12415
imp 17184 31246
imp 9509 30499
imp 12368 31248
all 31249
spec 31250 5 4725
spec 31247 1 31251
imp 2283 3814
imp 3814 2283
imp 31254 89
imp 31253 31255
= 2296 549
imp 31257 89
all 31258
imp 31259 89
imp 26500 18484
imp 18484 26500
imp 31262 89
imp 31261 31263
imp 31264 89
imp 26121 31265
imp 26496 31266
imp 26297 188
imp 188 26297
imp 31269 89
imp 31268 31270
imp 31271 89
imp 26143 31272
imp 17242 31273
all 31274
imp 22672 2418
imp 27848 31276
all 31277
all 31278
spec 2423 394 4725
spec 31279 127 31280
spec 31275 5 31281
spec 31267 542 31282
mp 31260 31283 4725
mp 2512 31284 4725
mp 31253 4725 4725
intro 31286
intro 31287
mp 31256 31285 31288
intro 31289
dne 31290
mp 2283 31291 4725
mp 3814 31252 31292
mp 2350 31293 4725
mp 30428 31245 31294
mp 2172 4725 31295
intro 31296
gen 31297
mp 22388 31142 31298
intro 31299
dne 31300
mp 713 4725 31301
intro 31302
gen 31303
mp 31137 31141 31304
intro 31305
dne 31306
intro 31307
intro 31308
gen 31309
gen 31310
mp 2565 4725 31311
imp 26374 89
all 31313
imp 30073 89
all 31315
imp 31316 89
spec 2232 142 4725
spec 31317 17 31318
imp 2283 971
imp 2289 26370
imp 31321 89
imp 31320 31322
imp 31323 89
imp 31324 89
all 31325
imp 2610 792
imp 28683 2224
imp 31328 89
imp 31327 31329
imp 31330 89
imp 31331 89
all 31332
imp 31333 89
spec 2232 394 4725
spec 31334 17 31335
imp 2848 89
all 31337
imp 9645 89
all 31339
imp 31340 89
= 2929 348
imp 31342 89
all 31343
imp 31344 89
imp 31345 89
imp 337 31346
imp 31347 89
imp 31348 89
all 31349
imp 31350 89
all 31351
spec 365 2003 4725
spec 31352 1251 31353
spec 31341 5 31354
imp 4082 89
all 31356
imp 2938 89
all 31358
imp 31359 89
= 4010 348
imp 31361 89
all 31362
imp 31363 89
imp 31364 89
imp 337 31365
imp 31366 89
imp 31367 89
all 31368
imp 31369 89
all 31370
spec 365 2800 4725
spec 31371 2003 31372
spec 31360 5 31373
imp 26128 30982
= 2327 542
imp 31376 89
all 31377
imp 31378 89
imp 31379 30984
imp 31380 89
imp 31375 31381
imp 31382 89
= 127 542
imp 26408 31384
= 127 1305
imp 26429 31386
imp 31387 89
imp 31385 31388
imp 31389 89
= 4591 1251
imp 31391 89
all 31392
imp 31393 89
imp 31394 5882
= 22689 720
imp 31396 89
all 31397
imp 31398 89
imp 31399 31018
imp 31400 89
imp 31395 31401
imp 31402 89
imp 31202 5854
= 22689 549
imp 31405 89
all 31406
imp 31407 89
imp 31408 13830
imp 31409 89
imp 31404 31410
imp 31411 89
imp 31412 22779
imp 31403 31413
= 5524 2003
imp 31415 89
all 31416
imp 31417 89
imp 31418 5911
= 14434 753
imp 31420 89
all 31421
imp 31422 89
= 1 4590
imp 31423 31424
imp 31425 89
imp 31419 31426
imp 31427 89
imp 3041 792
= 14434 17
imp 31430 89
all 31431
imp 31432 89
imp 31433 2224
imp 31434 89
imp 31429 31435
imp 31436 89
= 720 5
imp 31437 31438
imp 31428 31439
all 31440
imp 3053 792
= 9192 17
imp 31443 89
all 31444
imp 31445 89
imp 31446 2224
imp 31447 89
imp 31442 31448
imp 31449 89
imp 31450 37
imp 22829 31451
all 31452
all 31453
spec 2483 720 4725
spec 31454 542 31455
spec 31441 394 31456
spec 31414 127 31457
mp 31390 31458 4725
= 184 4069
imp 31460 89
all 31461
imp 31462 89
+ 4074 17
= 2922 31464
imp 31465 89
all 31466
imp 31467 89
imp 31468 89
imp 31463 31469
imp 31470 89
= 184 23053
imp 31472 89
all 31473
imp 31474 89
+ 23058 17
= 2922 31476
imp 31477 89
all 31478
imp 31479 89
imp 31480 89
imp 31475 31481
imp 31482 89
= 592 4592
imp 31484 89
all 31485
imp 31486 89
= 4055 2811
imp 31488 89
all 31489
imp 31490 89
= 592 2811
imp 31492 89
all 31493
imp 31494 89
imp 13174 22662
imp 27932 31496
imp 31495 31497
imp 31491 31498
= 4027 2828
imp 31500 89
all 31501
imp 31502 89
= 394 5
imp 9898 31504
imp 26242 31505
imp 14844 31506
imp 31503 31507
all 31508
= 695 5640
imp 31510 89
all 31511
imp 31512 89
imp 10052 37
imp 9804 31514
imp 28391 31515
imp 31513 31516
all 31517
all 31518
spec 31519 127 4725
spec 31509 17 31520
spec 31499 5 31521
imp 31202 31487
imp 31487 31202
imp 31524 89
imp 31523 31525
= 2327 1251
imp 31527 89
all 31528
imp 31529 89
= 22689 5
imp 31531 89
all 31532
imp 31533 89
= 142 549
imp 31394 31535
= 142 3810
imp 31399 31537
imp 31538 89
imp 31536 31539
imp 31540 89
= 4591 5
imp 31542 89
all 31543
imp 31544 89
= 4055 6
imp 31546 89
all 31547
imp 31548 89
imp 31545 31549
imp 31549 31545
imp 31551 89
imp 31550 31552
imp 31553 89
imp 31541 31554
imp 31534 31555
= 14434 5
imp 31557 89
all 31558
imp 31559 89
= 5 720
imp 31418 31561
= 5 4590
imp 31423 31563
imp 31564 89
imp 31562 31565
imp 31566 89
imp 27862 188
imp 188 27862
imp 31569 89
imp 31568 31570
imp 31571 89
imp 31567 31572
imp 31560 31573
all 31574
imp 23355 2418
imp 14458 31576
all 31577
all 31578
spec 2423 720 4725
spec 31579 542 31580
spec 31575 127 31581
spec 31556 753 31582
mp 31530 31583 4725
mp 31390 31584 4725
mp 31523 4725 4725
intro 31586
intro 31587
mp 31526 31585 31588
intro 31589
dne 31590
mp 31202 31591 4725
mp 31487 31522 31592
imp 30731 26287
imp 26287 30731
imp 31595 89
imp 31594 31596
imp 26128 30135
= 17 593
imp 31379 31599
imp 31600 89
imp 31598 31601
imp 31602 89
imp 31202 31384
imp 31408 31386
imp 31605 89
imp 31604 31606
imp 31607 89
= 592 6
imp 31609 89
all 31610
imp 31611 89
imp 26307 31612
imp 31612 26307
imp 31614 89
imp 31613 31615
imp 31616 89
imp 31608 31617
imp 31534 31618
= 4591 2003
imp 31620 89
all 31621
imp 31622 89
imp 31623 18277
= 14434 720
imp 31625 89
all 31626
imp 31627 89
imp 31628 31012
imp 31629 89
imp 31624 31630
imp 31631 89
imp 31545 188
imp 188 31545
imp 31634 89
imp 31633 31635
imp 31636 89
imp 31632 31637
imp 31560 31638
all 31639
spec 31579 394 31580
spec 31640 17 31641
spec 31619 753 31642
mp 31530 31643 4725
mp 31603 31644 4725
mp 31594 4725 4725
intro 31646
intro 31647
mp 31597 31645 31648
intro 31649
dne 31650
mp 30731 31651 4725
mp 26287 31593 31652
mp 31483 31653 4725
imp 26110 21157
= 2356 394
imp 31656 89
all 31657
imp 31658 89
imp 31659 26395
imp 31660 89
imp 31655 31661
imp 31662 89
imp 26110 21453
imp 31659 27916
imp 31665 89
imp 31664 31666
imp 31667 89
imp 26128 27208
imp 31379 30848
imp 31670 89
imp 31669 31671
imp 31672 89
imp 31673 1671
imp 31603 31674
imp 31202 26424
imp 31408 26430
imp 31677 89
imp 31676 31678
imp 31679 89
imp 31412 119
imp 31680 31681
all 31682
imp 30822 119
imp 27252 31684
all 31685
all 31686
spec 2253 549 4725
spec 31687 142 31688
spec 31683 5 31689
spec 31675 1 31690
= 4055 31204
imp 31692 89
all 31693
imp 31694 89
+ 31209 394
= 2800 31696
imp 31697 89
all 31698
imp 31699 89
imp 31700 89
imp 31695 31701
imp 31702 89
* 4590 2800
s 31704
= 4027 31705
imp 31706 89
all 31707
imp 31708 89
* 1 31705
+ 31710 542
= 2839 31711
imp 31712 89
all 31713
imp 31714 89
imp 31715 89
imp 31709 31716
imp 31717 89
imp 27932 31673
imp 31541 31719
imp 31718 31720
imp 31623 31721
= 5524 2800
imp 31723 89
all 31724
imp 31725 89
* 2711 2839
s 31727
= 5013 31728
imp 31729 89
all 31730
imp 31731 89
* 1 31728
+ 31733 549
= 2922 31734
imp 31735 89
all 31736
imp 31737 89
imp 31738 89
imp 31732 31739
imp 31740 89
imp 9898 31412
imp 31567 31742
imp 31741 31743
imp 31726 31744
all 31745
= 5571 2839
imp 31747 89
all 31748
imp 31749 89
* 4592 2922
s 31751
= 695 31752
imp 31753 89
all 31754
imp 31755 89
* 1 31752
+ 31757 127
= 2929 31758
imp 31759 89
all 31760
imp 31761 89
imp 31762 89
imp 31756 31763
imp 31764 89
= 5571 2800
imp 31766 89
all 31767
imp 31768 89
= 5 753
imp 31769 31770
= 9192 1251
imp 31772 89
all 31773
imp 31774 89
= 5 2711
imp 31775 31776
imp 31777 89
imp 31771 31778
imp 31779 89
imp 10052 30822
imp 31780 31781
imp 31765 31782
imp 31750 31783
all 31784
all 31785
= 592 2922
imp 31787 89
all 31788
imp 31789 89
imp 20962 2284
= 14461 142
imp 31792 89
all 31793
imp 31794 89
imp 31795 2290
imp 31796 89
imp 31791 31797
imp 31798 89
imp 22712 22829
imp 31799 31800
imp 27498 31801
imp 31790 31802
all 31803
all 31804
all 31805
spec 31806 542 4725
spec 31786 142 31807
spec 31746 127 31808
spec 31722 5 31809
mp 31202 31810 4725
mp 31703 31811 4725
mp 31390 31812 4725
mp 31483 31813 4725
mp 31668 31691 31814
* 1305 2003
s 31816
= 4055 31817
imp 31818 89
all 31819
imp 31820 89
* 1 31817
+ 31822 394
= 2800 31823
imp 31824 89
all 31825
imp 31826 89
imp 31827 89
imp 31821 31828
imp 31829 89
* 3810 2800
s 31831
= 4027 31832
imp 31833 89
all 31834
imp 31835 89
* 1 31832
+ 31837 542
= 2839 31838
imp 31839 89
all 31840
imp 31841 89
imp 31842 89
imp 31836 31843
imp 31844 89
imp 13174 31673
imp 31608 31846
imp 31845 31847
imp 30784 31848
* 4590 2839
s 31850
= 5013 31851
imp 31852 89
all 31853
imp 31854 89
* 1 31851
+ 31856 549
= 2922 31857
imp 31858 89
all 31859
imp 31860 89
imp 31861 89
imp 31855 31862
imp 31863 89
imp 31632 31742
imp 31864 31865
imp 31006 31866
all 31867
= 5524 2839
imp 31869 89
all 31870
imp 31871 89
* 2711 2922
s 31873
= 695 31874
imp 31875 89
all 31876
imp 31877 89
* 1 31874
+ 31879 127
= 2929 31880
imp 31881 89
all 31882
imp 31883 89
imp 31884 89
imp 31878 31885
imp 31886 89
imp 31726 31561
= 9192 753
imp 31889 89
all 31890
imp 31891 89
imp 31892 31563
imp 31893 89
imp 31888 31894
imp 31895 89
imp 31896 31781
imp 31887 31897
imp 31872 31898
all 31899
all 31900
spec 31806 394 4725
spec 31901 142 31902
spec 31868 17 31903
spec 31849 1 31904
mp 30731 31905 4725
mp 31830 31906 4725
mp 31603 31907 4725
mp 4082 31908 4725
mp 31663 31815 31909
subst 991 5 1 31910 6046
subst 13174 1 5 31911 4725
mp 31471 31654 31912
subst 21157 127 17 31913 26485
subst 31412 17 127 31914 4725
mp 31383 31459 31915
mp 22778 4725 31916
intro 31917
gen 31918
mp 31357 31374 31919
intro 31920
dne 31921
mp 22663 4725 31922
intro 31923
gen 31924
mp 31338 31355 31925
intro 31926
dne 31927
mp 22662 4725 31928
intro 31929
gen 31930
mp 31326 31336 31931
intro 31932
dne 31933
mp 16947 4725 31934
intro 31935
gen 31936
mp 31314 31319 31937
intro 31938
dne 31939
intro 31940
intro 31941
intro 31942
intro 31943
gen 31944
gen 31945
gen 31946
mp 2572 31312 31947
intro 31948
intro 31949
mp 2558 4725 4725
intro 31951
intro 31952
mp 2560 4725 31953
intro 31954
dne 31955
mp 2558 31950 31956
intro 31957
mp 2528 4725 4725
intro 31959
intro 31960
mp 2560 4725 31961
intro 31962
dne 31963
mp 2528 31958 31964
intro 31965
mp 2561 31966 4725
intro 31967
intro 31968
intro 31969
intro 31970
gen 31971
gen 31972
gen 31973
gen 31974
gen 31975
gen 31976
gen 31977
mp 2586 31136 31978
intro 31979
= 183 6
inj 17 5
law 31982
imp 1628 2454
imp 971 2456
imp 17252 2458
imp 31986 89
imp 31985 31987
imp 31988 89
imp 31989 89
imp 31984 31990
imp 31991 89
imp 1628 20204
= 183 0
imp 971 31994
imp 17252 20195
imp 31996 89
imp 31995 31997
imp 31998 89
imp 31999 89
imp 31993 32000
imp 32001 89
= 313 6
imp 541 32003
= 313 0
imp 21453 32005
= 313 5
imp 27961 32007
imp 32008 89
imp 32006 32009
imp 32010 89
imp 32011 89
imp 32004 32012
imp 32013 89
imp 541 2224
imp 21453 206
imp 27961 792
imp 32017 89
imp 32016 32018
imp 32019 89
imp 32020 89
imp 32015 32021
imp 32022 89
imp 32023 7091
imp 32014 32024
imp 2258 2239
imp 30135 990
= 4027 127
imp 32028 89
all 32029
imp 32030 89
imp 32031 1709
imp 32032 89
imp 32027 32033
imp 32034 89
imp 32035 89
imp 32026 32036
imp 32037 89
imp 2258 2138
imp 30135 206
imp 32031 991
imp 32041 89
imp 32040 32042
imp 32043 89
imp 32044 89
imp 32039 32045
imp 32046 89
imp 32047 119
imp 32038 32048
all 32049
imp 2172 2239
= 17 542
imp 32052 990
= 5013 127
imp 32054 89
all 32055
imp 32056 89
imp 32057 1709
imp 32058 89
imp 32053 32059
imp 32060 89
imp 32061 89
imp 32051 32062
imp 32063 89
imp 2172 2138
imp 32052 206
imp 32057 991
imp 32067 89
imp 32066 32068
imp 32069 89
imp 32070 89
imp 32065 32071
imp 32072 89
imp 32073 119
imp 32064 32074
all 32075
all 32076
spec 2452 127 4725
spec 32077 1 32078
spec 32050 183 32079
spec 32025 6 32080
imp 21321 971
= 2133 142
imp 32083 89
all 32084
imp 32085 89
imp 32086 26370
imp 32087 89
imp 32082 32088
imp 32089 89
= 313 208
imp 1076 32091
imp 21157 32005
imp 26500 7091
imp 32094 89
imp 32093 32095
imp 32096 89
imp 32097 89
imp 32092 32098
imp 32099 89
imp 32090 32100
imp 862 2454
imp 27208 2456
imp 26297 2458
imp 32104 89
imp 32103 32105
imp 32106 89
imp 32107 89
imp 32102 32108
imp 32109 89
imp 30250 32110
all 32111
spec 2468 127 4725
spec 32112 17 32113
spec 32101 1 32114
mp 2248 32115 4725
mp 32002 32081 32116
imp 1076 20204
imp 21157 31994
imp 26500 20195
imp 32120 89
imp 32119 32121
imp 32122 89
imp 32123 89
imp 32118 32124
imp 32125 89
imp 2142 32126
spec 32112 5 32113
spec 32127 1 32128
mp 2478 32129 4725
mp 31992 32117 32130
mp 31981 31983 32131
intro 32132
intro 32133
gen 32134
gen 32135
gen 32136
gen 32137
mp 2484 31980 32138
intro 32139
imp 770 89
= 695 183
imp 32142 89
all 32143
imp 32144 89
mp 2225 4725 4725
intro 32146
intro 32147
mp 2227 4725 32148
intro 32149
dne 32150
mp 132 32151 4725
subst 792 1 6 32152 7516
= 6 17
imp 32154 2456
= 6 6
imp 32145 32156
imp 32157 89
imp 32155 32158
imp 32159 89
= 18294 127
imp 32161 89
all 32162
imp 32163 89
= 6 3336
imp 32164 32165
= 695 127
imp 32167 89
all 32168
imp 32169 89
spec 196 17 4725
= 592 313
imp 32172 89
all 32173
imp 32174 89
imp 2413 17252
imp 32175 32176
spec 27964 6 27965
spec 32177 17 32178
mp 32145 32179 4725
= 184 3289
imp 32181 89
all 32182
imp 32183 89
= 695 1186
imp 32185 89
all 32186
imp 32187 89
= 3531 5
imp 32189 89
all 32190
imp 32191 89
imp 32192 2413
imp 32188 32193
spec 17255 3336 17256
spec 32194 17 32195
spec 117 6 4725
mp 32184 32196 32197
mp 32164 32198 4725
mp 770 32180 32199
mp 32170 32171 32200
intro 32201
dne 32202
intro 32203
mp 32166 4725 32204
= 17 6
spec 22198 6 22199
mp 32145 32207 4725
subst 2138 6 17 4725 20206
mp 32206 32208 32209
intro 32210
dne 32211
intro 32212
mp 32155 4725 32213
intro 20206
mp 32157 32214 32215
intro 32216
mp 32160 32205 32217
intro 32218
subst 32002 6 1 32153 32219
intro 32220
imp 665 31612
spec 190 17 4725
spec 32222 5 32223
mp 132 32224 4725
mp 32145 32221 32225
intro 32226
imp 2413 89
imp 32228 294
spec 2221 5 4725
spec 32229 17 32230
mp 32141 32231 4725
mp 132 32227 32232
mp 2465 4725 32233
intro 32234
mp 2223 4725 4725
intro 32236
intro 32237
mp 2227 4725 32238
intro 32239
dne 32240
mp 770 32241 4725
subst 792 1 5 32242 7516
imp 1709 2456
= 6 5
imp 21936 32245
imp 32246 89
imp 32244 32247
imp 32248 89
imp 770 32156
mp 32250 4725 32215
imp 2413 1672
spec 204 5 4725
spec 32252 17 32253
mp 770 32254 4725
mp 1709 32255 4725
intro 32256
dne 32257
intro 32258
mp 32244 4725 32259
spec 21888 5 21889
mp 770 32261 4725
= 143 591
imp 32263 89
all 32264
imp 32265 89
imp 17252 665
imp 32266 32267
imp 123 22084
imp 29978 32269
all 32270
spec 140 17 4725
spec 32271 183 32272
spec 32268 5 32273
spec 117 17 4725
mp 22017 32274 32275
mp 21936 32276 4725
mp 132 32262 32277
mp 18960 18961 32278
intro 32279
dne 32280
intro 32281
mp 32246 32260 32282
intro 32283
mp 32249 32251 32284
intro 32285
subst 32002 5 1 32243 32286
mp 2465 4725 32287
intro 32288
mp 32141 32235 32289
intro 32290
dne 32291
intro 32292
gen 32293
gen 32294
gen 32295
mp 2469 32140 32296
intro 32297
imp 2237 89
imp 2426 89
mp 2431 4725 4725
subst 792 1 17 32301 7516
subst 1671 17 1 32302 32301
intro 32303
imp 21341 26500
imp 22084 32305
spec 225 127 4725
spec 32306 17 32307
imp 17252 89
imp 32309 393
spec 2221 17 4725
spec 32310 127 32311
mp 32299 32312 4725
mp 147 32308 32313
subst 21157 127 17 4725 26485
mp 2426 4725 32315
intro 32316
mp 21316 32314 32317
mp 2431 32304 32318
mp 119 4725 32319
intro 32320
mp 2426 4725 4725
subst 792 1 0 32322 7516
subst 1671 0 1 32323 32322
mp 119 4725 32324
intro 32325
mp 32300 32321 32326
intro 32327
dne 32328
mp 119 4725 32329
intro 32330
subst 792 1 183 21467 7516
subst 1671 183 1 32332 21467
mp 119 4725 32333
intro 32334
mp 32299 32331 32335
intro 32336
dne 32337
intro 32338
mp 2441 4725 4725
intro 32340
intro 32341
mp 2443 4725 32342
intro 32343
dne 32344
mp 2441 32339 32345
intro 32346
mp 2440 4725 4725
intro 32348
intro 32349
mp 2443 4725 32350
intro 32351
dne 32352
mp 2440 32347 32353
intro 32354
mp 2444 4725 4725
intro 32356
intro 32357
mp 2446 4725 32358
intro 32359
dne 32360
mp 2444 32355 32361
intro 32362
mp 2439 4725 4725
intro 32364
intro 32365
mp 2446 4725 32366
intro 32367
dne 32368
mp 2439 32363 32369
intro 32370
mp 2447 32371 4725
intro 32372
mp 2432 4725 4725
intro 32374
intro 32375
mp 2434 4725 32376
intro 32377
dne 32378
mp 2432 32373 32379
intro 32380
mp 2427 4725 4725
intro 32382
intro 32383
mp 2434 4725 32384
intro 32385
dne 32386
mp 2427 32381 32387
intro 32388
mp 2435 4725 4725
intro 32390
intro 32391
mp 2437 4725 32392
intro 32393
dne 32394
mp 2435 32389 32395
intro 32396
mp 2425 4725 4725
intro 32398
intro 32399
mp 2437 4725 32400
intro 32401
dne 32402
mp 2425 32397 32403
intro 32404
mp 2438 32405 4725
intro 32406
intro 32407
gen 32408
gen 32409
gen 32410
gen 32411
mp 2453 32298 32412
intro 32413
= 7 183
imp 32415 89
all 32416
imp 32417 89
mp 2240 4725 4725
intro 32419
intro 32420
mp 2242 4725 32421
intro 32422
dne 32423
mp 147 32424 4725
subst 991 5 183 32425 6046
= 16591 6
imp 32427 89
all 32428
imp 32429 89
imp 17252 32430
spec 190 183 4725
spec 32431 1 32432
mp 2413 32433 4725
subst 32418 183 5 32426 32434
intro 32435
mp 2414 4725 32436
imp 32430 17252
spec 282 183 4725
spec 32438 1 32439
subst 32418 5 183 32425 4725
mp 18341 32440 32441
intro 32442
mp 2415 32437 32443
intro 32444
intro 32445
mp 147 32446 32313
mp 2418 4725 32447
intro 32448
mp 2238 4725 4725
intro 32450
intro 32451
mp 2242 4725 32452
intro 32453
dne 32454
mp 2237 32455 4725
subst 991 5 17 32456 6046
spec 27964 1 27965
spec 17254 208 32458
mp 2413 32459 4725
spec 117 1 4725
mp 117 32460 32461
subst 32418 17 5 32457 32462
intro 32463
mp 2414 4725 32464
imp 22084 17252
imp 21321 32466
spec 27964 127 27965
spec 32467 1 32468
mp 2237 32469 4725
mp 665 32470 4725
intro 32471
mp 2415 32465 32472
intro 32473
mp 2418 4725 32474
intro 32475
mp 32299 32449 32476
intro 32477
dne 32478
intro 32479
intro 32480
gen 32481
gen 32482
gen 32483
gen 32484
mp 2424 32414 32485
intro 32486
mp 32145 32207 32225
subst 792 1 17 4725 7516
subst 20283 1 6 32152 32489
mp 32206 32488 32490
intro 32491
intro 32492
mp 132 32493 32232
mp 2405 4725 32494
intro 32495
subst 30041 5 1 32243 32255
mp 2405 4725 32497
intro 32498
mp 32141 32496 32499
intro 32500
dne 32501
intro 32502
gen 32503
gen 32504
gen 32505
mp 2409 32487 32506
intro 32507
imp 409 89
spec 367 1 4725
= 246 183
imp 32511 89
all 32512
imp 32513 89
= 246 313
imp 32515 89
all 32516
imp 32517 89
imp 2413 259
imp 32518 32519
imp 123 259
imp 255 32521
all 32522
spec 140 51 4725
spec 32523 6 32524
spec 32520 1 32525
imp 112 250
spec 190 0 4725
spec 32527 5 32528
mp 18965 32529 18975
mp 32514 32526 32530
mp 201 32531 4725
mp 259 32510 32532
imp 1628 1671
imp 665 19975
imp 32535 89
imp 32534 32536
imp 32537 89
imp 32538 89
all 32539
imp 32540 89
spec 32539 1 4725
subst 991 5 208 4725 6046
= 208 208
imp 136 32544
= 208 1
imp 453 32546
spec 196 1 4725
spec 21931 1 21941
mp 453 32549 4725
mp 136 32550 4725
mp 195 32548 32551
intro 32552
dne 32553
intro 32554
mp 32547 4725 32555
refl 208
law 32557
intro 32558
mp 32545 32556 32559
intro 32560
subst 2478 208 5 32543 32561
mp 2398 32542 32562
intro 32563
intro 32564
imp 31612 665
spec 282 17 4725
spec 32566 1 32567
subst 17252 5 208 4725 4725
mp 18484 32568 32569
mp 136 32565 32570
mp 32541 4725 32571
intro 32572
gen 32573
mp 211 32533 32574
intro 32575
dne 32576
intro 32577
spec 18478 1 18479
spec 2221 1 4725
spec 2220 5 32580
mp 32509 32581 4725
mp 123 32579 32582
subst 991 5 1 4725 6046
mp 792 4725 32584
intro 32585
mp 202 32583 32586
mp 201 32578 32587
mp 2401 4725 32588
intro 32589
= 1 1
imp 409 32591
= 1 208
imp 123 32593
imp 32594 89
imp 32592 32595
imp 32596 89
spec 2399 1 4725
intro 7516
mp 32592 4725 32599
imp 136 201
imp 770 32601
spec 21939 5 21940
spec 32602 1 32603
mp 409 32604 4725
mp 123 32605 4725
mp 195 32548 32606
intro 32607
dne 32608
intro 32609
mp 32594 32600 32610
intro 32611
mp 32597 32598 32612
intro 32613
mp 2401 4725 32614
intro 32615
mp 32509 32590 32616
intro 32617
dne 32618
intro 32619
gen 32620
gen 32621
mp 2404 32508 32622
intro 32623
imp 32418 2319
all 32625
imp 2524 2377
all 32627
all 32628
imp 32629 89
all 32630
imp 32631 89
imp 32632 89
all 32633
imp 32634 89
imp 32626 32635
imp 2387 32636
all 32637
imp 729 29792
imp 32639 89
imp 32640 89
imp 2512 32641
imp 32642 89
imp 32643 89
all 32644
imp 32645 89
imp 32646 89
all 32647
imp 32648 89
imp 32649 89
all 32650
imp 32651 89
imp 1169 32652
all 32653
imp 2551 29771
imp 32655 89
imp 32656 89
imp 2660 32657
imp 32658 89
imp 32659 89
all 32660
imp 32661 89
imp 32662 89
all 32663
imp 32664 89
imp 355 32665
imp 3285 32666
all 32667
all 32668
imp 32669 89
all 32670
imp 32671 89
imp 32672 89
all 32673
imp 32674 89
imp 32654 32675
ind 2387
imp 19750 2316
imp 3285 32678
all 32679
all 32680
imp 32681 89
all 32682
imp 32683 89
spec 32673 0 4725
imp 19813 32649
imp 3285 32686
all 32687
all 32688
spec 32682 0 4725
mp 32689 32690 18983
intro 32691
mp 32684 32685 32692
intro 32693
intro 32694
mp 32676 32677 32695
imp 32665 89
all 32697
imp 32698 89
imp 317 32699
spec 32700 1 4725
spec 32602 6 32603
mp 409 32702 4725
mp 22013 32703 22026
mp 32418 32701 32704
intro 32705
gen 32706
mp 2321 4725 32707
imp 26470 89
imp 2959 32709
imp 32710 89
imp 32711 89
imp 26465 32712
imp 32713 89
imp 32714 89
all 32715
imp 32716 89
imp 32717 89
all 32718
imp 32719 89
imp 355 32720
imp 2536 32721
all 32722
all 32723
imp 32724 89
all 32725
imp 32726 89
imp 32727 89
all 32728
imp 32729 89
imp 30359 2284
= 14434 142
imp 32732 89
all 32733
imp 32734 89
imp 32735 2290
imp 32736 89
imp 32731 32737
imp 32738 89
imp 9509 30799
imp 32740 89
imp 32741 89
imp 32739 32742
imp 32743 89
imp 32744 89
all 32745
imp 32746 89
imp 32747 89
all 32748
imp 32749 89
imp 355 32750
imp 3814 32751
all 32752
all 32753
imp 32754 89
all 32755
imp 32756 89
imp 32757 89
all 32758
imp 32759 89
imp 26143 32657
imp 32761 89
imp 32762 89
all 32763
imp 32764 89
imp 32765 89
all 32766
imp 32767 89
imp 32768 89
all 32769
= 695 313
imp 32771 89
all 32772
imp 32773 89
= 7 591
imp 32775 89
all 32776
imp 32777 89
imp 2376 89
all 32779
imp 32780 89
imp 32778 32781
spec 32782 17 4725
spec 107 183 4725
mp 32774 32783 32784
imp 9645 30823
imp 32786 89
imp 32787 89
imp 30817 32788
imp 32789 89
imp 32790 89
all 32791
imp 32792 89
imp 32793 89
all 32794
imp 32795 89
imp 355 32796
imp 16360 32797
all 32798
all 32799
imp 32800 89
all 32801
imp 32802 89
imp 32803 89
all 32804
imp 32805 89
imp 2610 18089
all 32807
all 32808
imp 32809 89
imp 4190 32810
imp 32811 89
imp 32812 89
all 32813
imp 32814 89
imp 32815 89
all 32816
imp 2693 730
all 32818
all 32819
imp 32820 89
imp 6080 32821
imp 32822 89
imp 32823 89
all 32824
imp 32825 89
imp 32826 89
all 32827
imp 32828 89
imp 762 355
imp 713 32830
all 32831
all 32832
imp 32833 89
imp 709 32834
imp 32835 89
imp 32836 89
all 32837
imp 32838 89
imp 32839 89
all 32840
imp 32841 89
all 32842
= 1251 722
imp 32844 89
all 32845
imp 32846 89
imp 32847 89
imp 719 32848
imp 32849 89
imp 32850 355
imp 713 32851
all 32852
all 32853
imp 32854 89
imp 709 32855
imp 32856 89
imp 32857 89
all 32858
imp 32859 89
imp 32860 89
all 32861
imp 32862 89
all 32863
all 32864
spec 745 17 4725
spec 32865 5 32866
spec 32843 127 32867
spec 32829 1 32868
imp 22829 89
imp 2938 32870
imp 32871 89
imp 32872 89
imp 31799 32873
imp 32874 89
imp 32875 89
all 32876
imp 32877 89
imp 32878 89
all 32879
imp 32880 89
imp 355 32881
imp 12368 32882
all 32883
all 32884
imp 32885 89
all 32886
imp 32887 89
imp 32888 89
all 32889
imp 32890 89
imp 31790 2284
= 23509 142
imp 32893 89
all 32894
imp 32895 89
imp 32896 2290
imp 32897 89
imp 32892 32898
imp 32899 89
imp 25066 89
imp 9898 32901
imp 32902 89
imp 32903 89
imp 32900 32904
imp 32905 89
imp 32906 89
all 32907
imp 32908 89
imp 32909 89
all 32910
imp 32911 89
imp 355 32912
imp 14750 32913
all 32914
all 32915
imp 32916 89
all 32917
imp 32918 89
imp 32919 89
all 32920
imp 32921 89
imp 17078 32881
imp 12368 32923
all 32924
all 32925
imp 32926 89
all 32927
imp 32928 89
spec 32920 5 4725
spec 32927 1 4725
imp 27920 32873
imp 32932 89
imp 32933 89
all 32934
imp 32935 89
imp 32936 89
all 32937
imp 32938 89
imp 1893 32939
imp 18350 32940
imp 762 32912
imp 3174 32942
all 32943
spec 32944 5 4725
spec 32941 1 32945
mp 2610 32946 4725
imp 762 2706
imp 3174 32948
all 32949
all 32950
imp 2551 558
imp 3041 32952
all 32953
all 32954
imp 654 1893
imp 18350 32956
imp 32955 32957
imp 2350 729
imp 3053 32959
all 32960
all 32961
imp 2706 762
imp 3174 32963
imp 32962 32964
all 32965
imp 2959 762
imp 541 32967
all 32968
all 32969
imp 558 2551
imp 770 32971
imp 32970 32972
all 32973
all 32974
imp 9509 9613
imp 541 32976
all 32977
all 32978
imp 10459 2350
imp 770 32980
imp 32979 32981
all 32982
all 32983
all 32984
imp 9645 558
imp 541 32986
all 32987
all 32988
imp 777 2959
imp 770 32990
imp 32989 32991
all 32992
all 32993
all 32994
all 32995
imp 30668 558
imp 541 32997
all 32998
all 32999
= 2839 551
imp 33001 89
all 33002
imp 33003 89
imp 33004 89
imp 548 33005
imp 33006 89
imp 777 33007
imp 770 33008
imp 33000 33009
all 33010
all 33011
all 33012
all 33013
all 33014
spec 786 542 4725
spec 33015 394 33016
spec 32996 127 33017
spec 32985 17 33018
spec 32975 549 33019
spec 32966 5 33020
spec 32958 1 33021
mp 32951 33022 4725
mp 2610 33023 4725
mp 355 33024 4725
mp 558 32947 33025
intro 33026
mp 2610 33027 18490
mp 32796 4725 33028
intro 33029
imp 20797 971
imp 27886 26370
imp 33032 89
imp 33031 33033
imp 33034 89
imp 33035 89
imp 2938 33036
imp 33037 89
imp 33038 89
imp 23427 33039
imp 33040 89
imp 33041 89
all 33042
imp 33043 89
imp 33044 89
all 33045
imp 33046 89
= 11168 2839
imp 33048 89
all 33049
imp 33050 89
= 5 1251
imp 33051 33052
= 14461 2003
imp 33054 89
all 33055
imp 33056 89
= 5 4592
imp 33057 33058
imp 33059 89
imp 33053 33060
imp 33061 89
imp 33062 32873
imp 33063 89
imp 33064 89
all 33065
imp 33066 89
imp 33067 89
all 33068
imp 33069 89
= 4055 18529
imp 33071 89
all 33072
imp 33073 89
+ 18534 394
= 142 33075
imp 33076 89
all 33077
imp 33078 89
imp 33079 89
imp 33074 33080
imp 33081 89
= 4027 18556
imp 33083 89
all 33084
imp 33085 89
+ 18561 542
= 394 33087
imp 33088 89
all 33089
imp 33090 89
imp 33091 89
imp 33086 33092
imp 33093 89
imp 18581 21360
imp 33094 33095
spec 18613 142 18625
spec 33096 1 33097
mp 33082 33098 4725
mp 18542 33099 18687
subst 33070 142 1 33100 4725
subst 33047 549 5 18512 33101
mp 32796 4725 33102
intro 33103
mp 18278 33030 33104
intro 33105
dne 33106
intro 33107
intro 33108
gen 33109
gen 33110
mp 32800 32931 33111
intro 33112
mp 32929 32930 33113
intro 33114
intro 33115
mp 32809 4725 4725
intro 33117
intro 33118
mp 32811 4725 33119
intro 33120
dne 33121
mp 32809 33116 33122
intro 33123
mp 4190 4725 4725
intro 33125
intro 33126
mp 32811 4725 33127
intro 33128
dne 33129
mp 4190 33124 33130
intro 33131
mp 32812 33132 4725
mp 32922 4725 33133
intro 33134
gen 33135
mp 32814 4725 33136
intro 33137
dne 33138
mp 32891 4725 33139
intro 33140
gen 33141
mp 32817 32869 33142
intro 33143
dne 33144
mp 32806 4725 33145
intro 33146
gen 33147
mp 32770 32785 33148
intro 33149
dne 33150
mp 32760 4725 33151
intro 33152
gen 33153
mp 2382 4725 33154
intro 33155
dne 33156
mp 32730 4725 33157
intro 33158
gen 33159
mp 2385 32708 33160
intro 33161
dne 33162
intro 33163
intro 33164
gen 33165
mp 32638 32696 33166
gen 33167
gen 33168
gen 33169
gen 33170
mp 2392 32624 33171
intro 33172
* 6 549
s 33174
= 184 33175
imp 33176 89
all 33177
imp 33178 89
* 1 33175
+ 33180 17
= 720 33181
imp 33182 89
all 33183
imp 33184 89
imp 33185 89
imp 33179 33186
imp 33187 89
imp 33188 89
imp 2304 33189
imp 33190 89
imp 33191 89
all 33192
imp 33193 89
imp 33194 89
all 33195
imp 33196 89
imp 409 33197
all 33198
* 6 753
s 33200
= 184 33201
imp 33202 89
all 33203
imp 33204 89
* 1 33201
+ 33206 17
= 1251 33207
imp 33208 89
all 33209
imp 33210 89
imp 33211 89
imp 33205 33212
imp 33213 89
imp 33214 89
imp 2364 33215
imp 33216 89
imp 33217 89
all 33218
imp 33219 89
imp 355 33220
imp 541 33221
all 33222
all 33223
imp 33224 89
all 33225
imp 33226 89
imp 33227 89
all 33228
imp 33229 89
imp 33199 33230
imp 2142 2198
imp 33232 89
imp 33233 89
all 33234
imp 33235 89
imp 33236 89
all 33237
imp 33238 89
imp 409 33239
all 33240
= 184 26956
imp 33242 89
all 33243
imp 33244 89
+ 26961 17
= 2003 33246
imp 33247 89
all 33248
imp 33249 89
imp 33250 89
imp 33245 33251
imp 33252 89
imp 33253 89
imp 2182 33254
imp 33255 89
imp 33256 89
all 33257
imp 33258 89
imp 355 33259
imp 541 33260
all 33261
all 33262
imp 33263 89
all 33264
imp 33265 89
imp 33266 89
all 33267
imp 33268 89
imp 33241 33269
all 33270
= 1251 2150
imp 33272 89
all 33273
imp 33274 89
imp 33275 89
imp 2148 33276
imp 33277 89
imp 33278 89
imp 2142 33279
imp 33280 89
imp 33281 89
all 33282
imp 33283 89
imp 33284 89
all 33285
imp 33286 89
imp 409 33287
all 33288
= 2800 2190
imp 33290 89
all 33291
imp 33292 89
imp 33293 89
imp 2188 33294
imp 33295 89
imp 33296 89
imp 2182 33297
imp 33298 89
imp 33299 89
all 33300
imp 33301 89
imp 355 33302
imp 541 33303
all 33304
all 33305
imp 33306 89
all 33307
imp 33308 89
imp 33309 89
all 33310
imp 33311 89
imp 33289 33312
all 33313
all 33314
spec 2217 127 4725
spec 33315 17 33316
spec 33271 5 33317
spec 33231 1 33318
imp 26374 33189
imp 33320 89
imp 33321 89
all 33322
imp 33323 89
imp 33324 89
all 33325
imp 33326 89
imp 558 89
all 33328
imp 30005 89
imp 11708 89
all 33331
imp 33332 89
all 33333
spec 365 394 4725
spec 33334 142 33335
spec 33330 1 33336
imp 26399 2198
imp 33338 89
imp 33339 89
all 33340
imp 33341 89
imp 33342 89
all 33343
imp 33344 89
spec 33343 1 4725
imp 30062 33328
imp 33347 89
spec 33322 5 4725
mp 30062 4725 4725
mp 558 33350 4725
intro 33351
mp 33348 33349 33352
intro 33353
mp 33324 33346 33354
intro 33355
mp 33345 4725 33356
intro 33357
gen 33358
mp 33329 33337 33359
intro 33360
dne 33361
mp 33327 4725 33362
intro 33363
gen 33364
mp 29973 29987 33365
intro 33366
dne 33367
intro 33368
gen 33369
mp 2168 33319 33370
imp 654 2551
imp 30190 33372
imp 2172 33373
all 33374
all 33375
all 33376
imp 33377 89
all 33378
imp 33379 89
imp 33380 89
all 33381
imp 33382 89
imp 654 2350
imp 22672 33384
imp 2354 33385
all 33386
all 33387
all 33388
imp 33389 89
all 33390
imp 33391 89
imp 33392 89
all 33393
imp 33394 89
imp 20668 2551
imp 30190 33396
imp 2172 33397
all 33398
all 33399
all 33400
imp 33401 89
all 33402
imp 33403 89
spec 33393 5 4725
spec 33402 1 4725
imp 2651 971
imp 2656 26370
imp 33408 89
imp 33407 33409
imp 33410 89
imp 33411 33215
imp 33412 89
imp 33413 89
all 33414
imp 30753 33254
imp 33416 89
imp 33417 89
all 33418
imp 33419 89
imp 2052 33420
imp 2283 33421
* 6 2003
s 33423
= 184 33424
imp 33425 89
all 33426
imp 33427 89
* 1 33424
+ 33429 17
= 2800 33430
imp 33431 89
all 33432
imp 33433 89
imp 33434 89
imp 33428 33435
imp 33436 89
imp 33437 89
imp 30798 33438
imp 33439 89
imp 33440 89
all 33441
imp 33442 89
imp 558 33443
imp 2610 33444
all 33445
spec 33446 17 4725
spec 33422 1 33447
mp 2258 33448 4725
mp 654 33449 4725
= 695 26956
imp 33451 89
all 33452
imp 33453 89
+ 26961 127
= 2003 33455
imp 33456 89
all 33457
imp 33458 89
imp 33459 89
imp 33454 33460
imp 33461 89
imp 2651 2426
imp 2656 27887
imp 33464 89
imp 33463 33465
imp 33466 89
imp 30744 21453
imp 30749 27916
imp 33469 89
imp 33468 33470
imp 33471 89
imp 30753 119
imp 33472 33473
imp 30852 119
imp 30740 33475
all 33476
spec 31687 127 31688
spec 33477 1 33478
spec 33474 17 33479
mp 33411 33480 4725
mp 33467 33481 4725
subst 33462 1 17 33482 4725
intro 33483
mp 33214 4725 4725
intro 33485
intro 33486
mp 33412 4725 33487
intro 33488
dne 33489
mp 33214 33484 33490
intro 33491
mp 33411 4725 4725
intro 33493
intro 33494
mp 33412 4725 33495
intro 33496
dne 33497
mp 33411 33492 33498
intro 33499
mp 33413 33500 4725
mp 20883 4725 33501
intro 33502
gen 33503
mp 33415 33450 33504
intro 33505
dne 33506
intro 33507
intro 33508
intro 33509
gen 33510
gen 33511
gen 33512
mp 2269 33406 33513
intro 33514
mp 33404 33405 33515
intro 33516
mp 33395 4725 33517
intro 33518
gen 33519
mp 2209 4725 33520
intro 33521
dne 33522
mp 33383 4725 33523
intro 33524
gen 33525
mp 2212 33371 33526
intro 33527
dne 33528
gen 33529
gen 33530
gen 33531
gen 33532
mp 2279 33173 33533
intro 33534
mp 2245 4725 4725
intro 33536
intro 33537
mp 2247 4725 33538
intro 33539
dne 33540
mp 147 33541 4725
subst 792 1 183 33542 7516
subst 1671 183 1 33543 32425
intro 33544
mp 147 33545 32313
mp 119 4725 33546
intro 33547
mp 2244 4725 4725
intro 33549
intro 33550
mp 2247 4725 33551
intro 33552
dne 33553
mp 2237 33554 4725
subst 792 1 17 33555 7516
subst 1671 17 1 33556 32456
mp 119 4725 33557
intro 33558
mp 32299 33548 33559
intro 33560
dne 33561
intro 33562
intro 33563
gen 33564
gen 33565
gen 33566
gen 33567
mp 2254 33535 33568
intro 33569
imp 409 32546
imp 123 32544
imp 33572 89
imp 33571 33573
imp 33574 89
spec 2229 208 4725
mp 33571 4725 32610
mp 33572 33577 32559
intro 33578
mp 33575 33576 33579
intro 33580
intro 33581
mp 123 33582 32582
mp 2231 4725 33583
intro 33584
spec 2229 1 4725
mp 32597 33586 32612
intro 33587
mp 2231 4725 33588
intro 33589
mp 32509 33585 33590
intro 33591
dne 33592
gen 33593
gen 33594
mp 2233 33570 33595
intro 33596
imp 219 89
spec 589 1 4725
spec 588 5 33599
mp 33598 33600 4725
mp 201 4725 33601
intro 33602
dne 33603
intro 33604
gen 33605
gen 33606
mp 2222 33597 33607
intro 33608
imp 32418 2166
all 33610
imp 2524 2204
all 33612
all 33613
imp 33614 89
all 33615
imp 33616 89
imp 33617 89
all 33618
imp 33619 89
imp 33611 33620
imp 2214 33621
all 33622
* 6 394
s 33624
= 184 33625
imp 33626 89
all 33627
imp 33628 89
* 1 33625
+ 33630 17
= 542 33631
imp 33632 89
all 33633
imp 33634 89
imp 33635 89
imp 33629 33636
imp 33637 89
imp 33638 89
imp 2248 33639
imp 33640 89
imp 33641 89
all 33642
imp 33643 89
imp 33644 89
all 33645
imp 33646 89
imp 1169 33647
all 33648
imp 355 33194
imp 3285 33650
all 33651
all 33652
imp 33653 89
all 33654
imp 33655 89
imp 33656 89
all 33657
imp 33658 89
imp 33649 33659
ind 2214
imp 19750 2163
imp 3285 33662
all 33663
all 33664
imp 33665 89
all 33666
imp 33667 89
spec 33657 0 4725
imp 19813 33644
imp 3285 33670
all 33671
all 33672
spec 33666 0 4725
mp 33673 33674 18983
intro 33675
mp 33668 33669 33676
intro 33677
intro 33678
mp 33660 33661 33679
imp 317 33197
spec 33681 1 4725
mp 32418 33682 32704
intro 33683
gen 33684
mp 2168 4725 33685
imp 2536 33221
all 33687
all 33688
imp 33689 89
all 33690
imp 33691 89
imp 33692 89
all 33693
imp 33694 89
imp 26470 33254
imp 33696 89
imp 33697 89
all 33698
imp 33699 89
imp 355 33700
imp 3814 33701
all 33702
all 33703
imp 33704 89
all 33705
imp 33706 89
imp 33707 89
all 33708
imp 33709 89
imp 21330 21157
= 2296 394
imp 33712 89
all 33713
imp 33714 89
imp 33715 26395
imp 33716 89
imp 33711 33717
imp 33718 89
imp 33719 33189
imp 33720 89
imp 33721 89
all 33722
imp 33723 89
imp 33724 89
all 33725
imp 2203 89
all 33727
imp 33728 89
imp 32778 33729
spec 33730 17 4725
mp 32774 33731 32784
imp 355 33443
imp 16360 33733
all 33734
all 33735
imp 33736 89
all 33737
imp 33738 89
imp 33739 89
all 33740
imp 33741 89
* 6 2800
s 33743
= 184 33744
imp 33745 89
all 33746
imp 33747 89
* 1 33744
+ 33749 17
= 2839 33750
imp 33751 89
all 33752
imp 33753 89
imp 33754 89
imp 33748 33755
imp 33756 89
imp 33757 89
imp 30822 33758
imp 33759 89
imp 33760 89
all 33761
imp 33762 89
imp 355 33763
imp 12368 33764
all 33765
all 33766
imp 33767 89
all 33768
imp 33769 89
imp 33770 89
all 33771
imp 33772 89
imp 30981 89
imp 22829 33774
imp 33775 89
imp 33776 89
all 33777
imp 33778 89
imp 355 33779
imp 14750 33780
all 33781
all 33782
imp 33783 89
all 33784
imp 33785 89
imp 33786 89
all 33787
imp 33788 89
imp 17078 33763
imp 12368 33790
all 33791
all 33792
imp 33793 89
all 33794
imp 33795 89
spec 33787 5 4725
spec 33794 1 4725
imp 30359 971
imp 32735 26370
imp 33800 89
imp 33799 33801
imp 33802 89
imp 33803 33758
imp 33804 89
imp 33805 89
all 33806
imp 33807 89
imp 1893 33808
imp 18350 33809
imp 762 33779
imp 3174 33811
all 33812
spec 33813 5 4725
spec 33810 1 33814
mp 2610 33815 4725
mp 558 33816 33025
intro 33817
mp 2610 33818 18490
mp 33443 4725 33819
intro 33820
= 695 33744
imp 33822 89
all 33823
imp 33824 89
+ 33749 127
= 2839 33826
imp 33827 89
all 33828
imp 33829 89
imp 33830 89
imp 33825 33831
imp 33832 89
imp 33833 89
imp 31437 33834
imp 33835 89
imp 33836 89
all 33837
imp 33838 89
= 5571 2003
imp 33840 89
all 33841
imp 33842 89
imp 33843 13491
= 14434 1251
imp 33845 89
all 33846
imp 33847 89
= 1 2711
imp 33848 33849
imp 33850 89
imp 33844 33851
imp 33852 89
imp 33853 33758
imp 33854 89
imp 33855 89
all 33856
imp 33857 89
subst 33858 142 1 33100 4725
subst 33839 549 5 18512 33859
mp 33443 4725 33860
intro 33861
mp 18278 33821 33862
intro 33863
dne 33864
intro 33865
intro 33866
gen 33867
gen 33868
mp 33736 33798 33869
intro 33870
mp 33796 33797 33871
intro 33872
intro 33873
mp 32809 33874 33122
intro 33875
mp 4190 33876 33130
intro 33877
mp 32812 33878 4725
mp 33789 4725 33879
intro 33880
gen 33881
mp 32814 4725 33882
intro 33883
dne 33884
mp 33773 4725 33885
intro 33886
gen 33887
mp 32817 32869 33888
intro 33889
dne 33890
mp 33742 4725 33891
intro 33892
gen 33893
mp 33726 33732 33894
intro 33895
dne 33896
mp 33710 4725 33897
intro 33898
gen 33899
mp 2209 4725 33900
intro 33901
dne 33902
mp 33695 4725 33903
intro 33904
gen 33905
mp 2212 33686 33906
intro 33907
dne 33908
intro 33909
intro 33910
gen 33911
mp 33623 33680 33912
gen 33913
gen 33914
gen 33915
mp 2218 33609 33916
intro 33917
imp 1981 2123
all 33919
imp 1628 33920
imp 2126 33921
all 33922
imp 1918 1851
all 33924
imp 21505 33925
ind 2126
imp 28911 788
= 1251 1886
imp 33929 89
all 33930
imp 33931 89
imp 33932 89
imp 1884 33933
imp 33934 89
imp 33935 1202
imp 33936 89
imp 33937 89
imp 499 33938
imp 33939 89
imp 33940 89
all 33941
imp 33942 89
imp 33943 89
all 33944
imp 33945 89
imp 1169 33946
all 33947
imp 33948 89
imp 1878 33949
imp 33950 89
imp 33951 89
imp 1165 33952
imp 33953 89
imp 33954 89
all 33955
imp 33956 89
imp 33957 89
all 33958
imp 33959 89
imp 33960 788
all 33961
spec 1921 17 4725
spec 33962 5 33963
spec 33928 1 33964
mp 1918 33965 4725
subst 792 1 51 33966 7516
imp 398 1937
all 33968
imp 33969 1941
imp 1941 33969
imp 33971 89
imp 33970 33972
spec 1946 127 4725
mp 33971 4725 4725
intro 33975
intro 33976
mp 33973 33974 33977
intro 33978
dne 33979
mp 1941 33980 19487
subst 2123 51 1 33967 33981
intro 33982
gen 33983
intro 33984
mp 33926 33927 33985
imp 3829 1312
imp 33987 89
imp 33988 89
imp 1165 33989
imp 33990 89
imp 33991 89
all 33992
imp 33993 89
imp 33994 89
all 33995
imp 33996 89
imp 30780 2054
imp 33998 89
imp 33999 89
imp 4159 34000
imp 34001 89
imp 34002 89
all 34003
imp 34004 89
imp 34005 89
all 34006
imp 34007 89
imp 33997 34008
imp 1967 2023
all 34010
imp 34011 89
imp 1963 34012
imp 34013 89
imp 34014 89
imp 1165 34015
imp 34016 89
imp 34017 89
all 34018
imp 34019 89
imp 34020 89
all 34021
imp 34022 89
imp 1021 2859
all 34024
imp 34025 89
imp 1996 34026
imp 34027 89
imp 34028 89
imp 1165 34029
imp 34030 89
imp 34031 89
all 34032
imp 34033 89
imp 34034 89
all 34035
imp 34036 89
imp 20809 2054
imp 34038 89
imp 34039 89
imp 34037 34040
imp 34041 89
imp 34042 89
all 34043
imp 34044 89
imp 34045 89
all 34046
imp 34047 89
imp 34023 34048
all 34049
imp 1967 23293
all 34051
imp 34052 89
imp 1963 34053
imp 34054 89
imp 34055 89
imp 1165 34056
imp 34057 89
imp 34058 89
all 34059
imp 34060 89
imp 34061 89
all 34062
imp 34063 89
= 2922 2005
imp 34065 89
all 34066
imp 34067 89
imp 34068 89
imp 2002 34069
imp 34070 89
imp 34071 1202
imp 34072 89
imp 34073 89
imp 499 34074
imp 34075 89
imp 34076 89
all 34077
imp 34078 89
imp 34079 89
all 34080
imp 34081 89
imp 1021 34082
all 34083
imp 34084 89
imp 1996 34085
imp 34086 89
imp 34087 89
imp 1165 34088
imp 34089 89
imp 34090 89
all 34091
imp 34092 89
imp 34093 89
all 34094
imp 34095 89
= 753 2045
imp 34097 89
all 34098
imp 34099 89
imp 34100 89
imp 2043 34101
imp 34102 89
imp 34103 2054
imp 34104 89
imp 34105 89
imp 34096 34106
imp 34107 89
imp 34108 89
all 34109
imp 34110 89
imp 34111 89
all 34112
imp 34113 89
imp 34064 34114
all 34115
all 34116
spec 2069 127 4725
spec 34117 17 34118
spec 34050 5 34119
spec 34009 1 34120
mp 1981 34121 4725
subst 971 17 59 4725 12855
imp 1840 4571
all 34124
imp 2096 788
imp 298 34126
all 34127
imp 2098 34128
spec 2072 59 4725
spec 34129 542 34130
imp 446 4571
all 34132
imp 298 4571
all 34134
imp 34135 89
imp 34133 34136
imp 34137 89
imp 34125 34138
imp 34138 34125
imp 34140 89
imp 34139 34141
= 59 865
imp 34143 89
all 34144
imp 34145 89
imp 34146 877
all 34147
imp 1851 2099
imp 34149 89
imp 34148 34150
imp 34150 34148
imp 34152 89
imp 34151 34153
imp 34154 89
all 34155
spec 2108 5 4725
spec 34156 1 34157
spec 2106 542 34158
mp 34140 4725 4725
intro 34160
intro 34161
mp 34142 34159 34162
intro 34163
dne 34164
imp 298 5549
all 34166
imp 929 34167
spec 2072 542 4725
spec 34168 5 34169
imp 6080 4148
imp 34171 89
imp 34172 89
imp 1165 34173
imp 34174 89
imp 34175 89
all 34176
imp 34177 89
imp 34178 89
all 34179
imp 34180 89
imp 34181 929
= 143 549
imp 34183 89
all 34184
imp 34185 89
= 2133 593
imp 34187 89
all 34188
imp 34189 89
imp 26500 22084
imp 34190 34191
imp 123 30047
imp 30246 34193
all 34194
spec 140 127 4725
spec 34195 313 34196
spec 34192 542 34197
spec 117 127 4725
mp 32266 34198 34199
mp 2283 34200 4725
mp 34186 4725 34201
spec 34182 5 34202
mp 2037 34203 4725
mp 3386 34170 34204
mp 34133 4725 34205
spec 34168 1 34169
imp 1039 3698
all 34208
imp 34209 971
imp 34209 89
imp 34211 788
imp 34212 89
imp 34210 34213
imp 34214 89
imp 927 3946
all 34216
imp 34217 21157
imp 34217 89
imp 34219 788
imp 34220 89
imp 34218 34221
imp 34222 89
imp 34223 929
imp 8330 792
imp 8332 788
imp 34226 89
imp 34225 34227
imp 34228 89
imp 34229 3989
all 34230
spec 2120 542 4725
spec 34231 127 34232
spec 34224 1 34233
imp 30780 34223
imp 26110 34235
imp 729 34229
imp 2693 34237
all 34238
spec 34239 127 4725
spec 34236 1 34240
mp 2283 34241 4725
mp 2052 34242 4725
mp 34215 34234 34243
mp 1041 34207 34244
mp 34135 34206 34245
intro 34246
mp 34138 34165 34247
mp 34125 34131 34248
subst 929 59 17 34123 34249
intro 34250
mp 2053 4725 4725
intro 34252
intro 34253
mp 2055 4725 34254
intro 34255
dne 34256
mp 2053 34251 34257
intro 34258
mp 2052 4725 4725
intro 34260
intro 34261
mp 2055 4725 34262
intro 34263
dne 34264
mp 2052 34259 34265
intro 34266
mp 2056 4725 4725
intro 34268
intro 34269
mp 2058 4725 34270
intro 34271
dne 34272
mp 2056 34267 34273
intro 34274
mp 2037 4725 4725
intro 34276
intro 34277
mp 2058 4725 34278
intro 34279
dne 34280
mp 2037 34275 34281
intro 34282
mp 2059 34283 4725
mp 8398 4725 34284
intro 34285
gen 34286
mp 2061 4725 34287
intro 34288
dne 34289
mp 809 4725 34290
intro 34291
gen 34292
mp 2064 34122 34293
intro 34294
dne 34295
intro 34296
gen 34297
intro 34298
intro 34299
gen 34300
mp 33923 33986 34301
intro 34302
gen 34303
gen 34304
gen 34305
mp 2131 33918 34306
intro 34307
mp 2114 4725 4725
intro 34309
intro 34310
mp 2116 4725 34311
intro 34312
dne 34313
mp 2113 34314 4725
subst 792 1 51 34315 7516
imp 527 1937
all 34317
imp 34318 1941
imp 1941 34318
imp 34320 89
imp 34319 34321
spec 1946 17 4725
mp 34320 4725 4725
intro 34324
intro 34325
mp 34322 34323 34326
intro 34327
dne 34328
mp 1941 34329 19487
subst 1851 51 1 34316 34330
mp 2075 4725 34331
intro 34332
mp 2112 4725 4725
intro 34334
intro 34335
mp 2116 4725 34336
intro 34337
dne 34338
mp 2111 34339 4725
subst 792 1 5 34340 7516
subst 1851 5 1 34341 4725
mp 2075 4725 34342
intro 34343
mp 2113 34333 34344
intro 34345
dne 34346
intro 34347
gen 34348
gen 34349
gen 34350
mp 2121 34308 34351
intro 34352
= 268 378
imp 34354 89
all 34355
imp 34356 89
= 1378 1286
imp 34358 89
all 34359
imp 34360 89
imp 17704 1851
imp 34361 34362
= 1077 17
imp 34364 89
all 34365
imp 34366 89
imp 1814 2123
imp 34367 34368
all 34369
spec 2079 17 4725
spec 34370 69 34371
spec 34363 1 34372
= 69 69
spec 34355 5 4725
mp 34374 34375 17776
intro 34376
mp 34357 34373 34377
mp 2098 34378 4725
mp 2075 4725 34379
spec 17762 1 17771
mp 17756 34381 17779
mp 2098 34382 4725
mp 1814 34380 34383
intro 34384
intro 34385
mp 2102 4725 34386
spec 2110 1 4725
imp 2096 446
imp 446 2096
imp 34390 89
imp 34389 34391
imp 17589 527
imp 527 17589
imp 34394 89
imp 34393 34395
imp 34396 89
imp 17593 34397
= 59 899
imp 34399 89
all 34400
imp 34401 89
imp 34402 298
imp 298 34402
imp 34404 89
imp 34403 34405
imp 34406 89
imp 17606 34407
all 34408
spec 2091 127 4725
spec 34409 17 34410
spec 34398 1 34411
= 70 127
imp 34413 89
all 34414
imp 34415 89
imp 2075 1814
imp 34416 34417
spec 2079 1 4725
spec 2078 5 34419
spec 34418 127 34420
mp 298 34421 4725
mp 17695 34422 17742
mp 17565 34412 34423
mp 34389 4725 4725
intro 34425
intro 34426
mp 34392 34424 34427
intro 34428
dne 34429
mp 2096 34430 4725
mp 446 34388 34431
mp 298 34432 4725
intro 34433
intro 34434
gen 34435
intro 34436
mp 1814 4725 4725
intro 34438
intro 34439
mp 2100 4725 34440
intro 34441
dne 34442
mp 1814 34437 34443
intro 34444
mp 2075 4725 4725
intro 34446
intro 34447
mp 2100 4725 34448
intro 34449
dne 34450
mp 2075 34445 34451
intro 34452
mp 2101 34453 4725
intro 34454
mp 2103 34387 34455
intro 34456
gen 34457
gen 34458
gen 34459
mp 2109 34353 34460
intro 34461
imp 1801 298
imp 298 1801
imp 34464 89
imp 34463 34465
= 59 1506
imp 34467 89
all 34468
imp 34469 89
imp 34470 446
imp 446 34470
imp 34472 89
imp 34471 34473
imp 34474 89
imp 17565 34475
= 59 161
imp 34477 89
all 34478
imp 34479 89
imp 34480 527
imp 527 34480
imp 34482 89
imp 34481 34483
imp 34484 89
imp 1836 34485
all 34486
spec 1848 5 4725
spec 34487 17 34488
spec 34476 1 34489
mp 2083 34490 4725
mp 34463 4725 4725
intro 34492
intro 34493
mp 34466 34491 34494
intro 34495
dne 34496
subst 1435 69 7197 16078 4725
mp 1801 34497 34498
intro 34499
mp 2084 4725 34500
= 70 163
imp 34502 89
all 34503
imp 34504 89
imp 34416 34505
spec 279 1 4725
spec 278 5 34507
spec 34506 17 34508
mp 298 34509 4725
subst 1435 7197 69 17777 34510
intro 34511
mp 2085 34501 34512
intro 34513
intro 34514
gen 34515
gen 34516
gen 34517
mp 2092 34462 34518
intro 34519
imp 22123 1435
imp 17901 34521
spec 1753 1 4725
spec 1752 127 34523
spec 34522 17 34524
mp 527 34525 4725
mp 1594 34526 4725
mp 446 34388 34527
mp 298 34528 4725
intro 34529
intro 34530
gen 34531
intro 34532
intro 34533
gen 34534
gen 34535
gen 34536
mp 2080 34520 34537
intro 34538
mp 446 34388 4725
mp 298 34540 4725
intro 34541
intro 34542
gen 34543
intro 34544
gen 34545
gen 34546
mp 2073 34539 34547
intro 34548
imp 30780 26725
imp 34550 89
imp 34551 89
imp 4159 34552
imp 34553 89
imp 34554 89
all 34555
imp 34556 89
imp 34557 89
all 34558
imp 34559 89
imp 3969 2859
all 34561
imp 34562 89
imp 6109 34563
imp 34564 89
imp 34565 89
imp 1165 34566
imp 34567 89
imp 34568 89
all 34569
imp 34570 89
imp 34571 89
all 34572
imp 34573 89
imp 21127 22434
imp 34575 89
imp 34576 89
imp 34574 34577
imp 34578 89
imp 34579 89
all 34580
imp 34581 89
imp 34582 89
all 34583
imp 34584 89
= 184 17414
imp 34586 89
all 34587
imp 34588 89
+ 17419 17
= 142 34590
imp 34591 89
all 34592
imp 34593 89
imp 34594 89
imp 34589 34595
imp 34596 89
= 1185 17306
imp 34598 89
all 34599
imp 34600 89
+ 17311 69
= 142 34602
imp 34603 89
all 34604
imp 34605 89
imp 34606 89
imp 34601 34607
imp 34608 89
imp 34609 89
imp 21127 34610
imp 34611 89
imp 34612 89
imp 34597 34613
imp 34614 89
imp 34615 89
all 34616
imp 34617 89
imp 34618 89
all 34619
= 592 591
imp 34621 89
all 34622
imp 34623 89
spec 1968 127 4725
spec 107 313 4725
mp 34624 34625 34626
imp 2730 4093
all 34628
imp 34629 89
imp 2726 34630
imp 34631 89
imp 34632 89
imp 1165 34633
imp 34634 89
imp 34635 89
all 34636
imp 34637 89
imp 34638 89
all 34639
imp 34640 89
* 3810 720
s 34642
= 7 34643
imp 34644 89
all 34645
imp 34646 89
* 1 34643
+ 34648 5
= 753 34649
imp 34650 89
all 34651
imp 34652 89
imp 34653 89
imp 34647 34654
imp 34655 89
= 394 59
imp 34657 89
imp 34656 34658
imp 34659 89
imp 34660 89
imp 34641 34661
imp 34662 89
imp 34663 89
all 34664
imp 34665 89
imp 34666 89
all 34667
imp 34668 89
imp 3045 9226
all 34670
imp 34671 89
imp 13611 34672
imp 34673 89
imp 34674 89
imp 1165 34675
imp 34676 89
imp 34677 89
all 34678
imp 34679 89
imp 34680 89
all 34681
imp 34682 89
* 4590 753
s 34684
= 7 34685
imp 34686 89
all 34687
imp 34688 89
* 1 34685
+ 34690 5
= 1251 34691
imp 34692 89
all 34693
imp 34694 89
imp 34695 89
imp 34689 34696
imp 34697 89
imp 34698 13012
imp 34699 89
imp 34700 89
imp 34683 34701
imp 34702 89
imp 34703 89
all 34704
imp 34705 89
imp 34706 89
all 34707
imp 34708 89
= 4055 2713
imp 34710 89
all 34711
imp 34712 89
+ 2718 394
= 17 34714
imp 34715 89
all 34716
imp 34717 89
imp 34718 89
imp 34713 34719
imp 34720 89
imp 34721 34630
imp 34722 89
imp 34723 89
imp 1165 34724
imp 34725 89
imp 34726 89
all 34727
imp 34728 89
imp 34729 89
all 34730
imp 34731 89
= 394 70
imp 34733 89
imp 34656 34734
imp 34735 89
imp 34736 89
imp 34732 34737
imp 34738 89
imp 34739 89
all 34740
imp 34741 89
spec 34707 5 4725
spec 34740 1 4725
= 394 1158
imp 34745 89
all 34746
imp 34747 89
imp 34748 89
imp 1156 34749
imp 34750 89
= 394 6073
imp 34752 89
all 34753
imp 34754 89
imp 34755 89
imp 6072 34756
imp 34757 89
= 720 1194
imp 34759 89
all 34760
imp 34761 89
imp 34762 89
imp 1192 34763
imp 34764 89
imp 34765 89
imp 4134 34766
imp 34767 89
imp 34768 89
imp 10635 34769
imp 34770 89
imp 34771 89
all 34772
imp 34773 89
imp 34774 89
all 34775
imp 34776 89
imp 909 34777
all 34778
imp 34779 89
imp 34758 34780
imp 34781 89
imp 34782 89
imp 34751 34783
imp 34784 89
imp 34785 89
all 34786
imp 34787 89
spec 34572 127 4725
= 1185 18304
imp 34790 89
all 34791
imp 34792 89
+ 18309 69
= 549 34794
imp 34795 89
all 34796
imp 34797 89
imp 34798 89
imp 34793 34799
imp 34800 89
imp 34801 89
imp 2012 34802
imp 34803 89
imp 34804 89
imp 3015 34805
imp 34806 89
imp 34807 89
all 34808
imp 34809 89
imp 34810 89
all 34811
imp 34812 89
imp 1021 34813
all 34814
imp 34815 89
imp 34597 34816
imp 34817 89
imp 34818 89
imp 18233 34819
imp 34820 89
spec 34786 17 4725
mp 18233 4725 4725
mp 34597 4725 4725
* 1186 549
s 34825
= 1185 34826
imp 34827 89
all 34828
imp 34829 89
* 1 34826
+ 34831 69
= 720 34832
imp 34833 89
all 34834
imp 34835 89
imp 34836 89
imp 34830 34837
imp 34838 89
imp 34839 89
imp 4134 34840
imp 34841 89
imp 34842 89
imp 9413 34843
imp 34844 89
imp 34845 89
all 34846
imp 34847 89
imp 34848 89
all 34849
imp 34850 89
imp 12415 34851
spec 34852 1 4725
imp 17242 201
imp 2610 34854
spec 21939 542 21940
spec 34855 1305 34856
mp 1021 34857 4725
mp 17238 34858 17260
mp 30428 34853 34859
intro 34860
gen 34861
mp 34815 34824 34862
intro 34863
mp 34818 34823 34864
intro 34865
mp 34821 34822 34866
intro 34867
mp 34788 34789 34868
intro 34869
mp 34574 4725 34870
mp 21127 4725 4725
= 4027 17335
imp 34873 89
all 34874
imp 34875 89
+ 17340 542
= 394 34877
imp 34878 89
all 34879
imp 34880 89
imp 34881 89
imp 34876 34882
imp 34883 89
imp 17360 21360
imp 34884 34885
* 14754 394
s 34887
= 184 34888
imp 34889 89
all 34890
imp 34891 89
* 1 34888
+ 34893 17
= 542 34894
imp 34895 89
all 34896
imp 34897 89
imp 34898 89
imp 34892 34899
imp 34900 89
= 7 34888
imp 34902 89
all 34903
imp 34904 89
+ 34893 5
= 542 34906
imp 34907 89
all 34908
imp 34909 89
imp 34910 89
imp 34905 34911
imp 34912 89
imp 34913 119
imp 34901 34914
all 34915
spec 18617 593 18624
spec 34916 142 34917
spec 34886 59 34918
mp 17319 34919 4725
mp 34609 34920 4725
mp 22433 34872 34921
intro 34922
mp 34576 34871 34923
intro 34924
mp 34579 34744 34925
intro 34926
mp 34742 34743 34927
intro 34928
intro 34929
mp 34609 4725 4725
intro 34931
intro 34932
mp 34611 4725 34933
intro 34934
dne 34935
mp 34609 34930 34936
intro 34937
intro 34872
intro 34939
mp 34611 4725 34940
intro 34941
dne 34942
mp 21127 34938 34943
intro 34944
mp 34612 4725 4725
intro 34946
intro 34947
mp 34614 4725 34948
intro 34949
dne 34950
mp 34612 34945 34951
intro 34952
intro 34824
intro 34954
mp 34614 4725 34955
intro 34956
dne 34957
mp 34597 34953 34958
intro 34959
mp 34615 34960 4725
mp 34709 4725 34961
intro 34962
gen 34963
mp 34617 4725 34964
intro 34965
dne 34966
mp 34669 4725 34967
intro 34968
gen 34969
mp 34620 34627 34970
intro 34971
dne 34972
intro 34973
mp 1969 4725 4725
intro 34975
intro 34976
mp 1971 4725 34977
intro 34978
dne 34979
mp 1969 34974 34980
intro 34981
mp 1971 4725 17463
intro 34983
dne 34984
mp 1963 34982 34985
intro 34986
mp 1972 4725 4725
intro 34988
intro 34989
mp 1974 4725 34990
intro 34991
dne 34992
mp 1972 34987 34993
intro 34994
mp 1974 4725 17487
intro 34996
dne 34997
mp 1165 34995 34998
intro 34999
mp 1975 35000 4725
mp 34585 4725 35001
intro 35002
gen 35003
mp 1977 4725 35004
intro 35005
dne 35006
mp 34560 4725 35007
intro 35008
gen 35009
mp 1980 4725 35010
intro 35011
dne 35012
intro 35013
gen 35014
gen 35015
gen 35016
gen 35017
mp 2070 34549 35018
intro 35019
intro 19487
mp 1942 4725 35021
spec 1937 1 4725
mp 1822 35023 4725
intro 35024
intro 35025
gen 35026
intro 35027
mp 1943 35022 35028
intro 35029
gen 35030
mp 1947 35020 35031
intro 35032
spec 1935 1 4725
spec 1934 51 35034
mp 1822 35035 4725
spec 97 1 4725
mp 97 35036 35037
intro 35038
gen 35039
mp 1938 35033 35040
intro 35041
imp 990 89
imp 207 136
imp 1412 35044
spec 1925 5 4725
spec 35045 1 35046
mp 1435 35047 4725
mp 207 35048 4725
mp 123 21863 35049
spec 1925 1 4725
spec 1924 5 35051
mp 298 35052 4725
mp 35043 35053 4725
mp 219 35050 35054
mp 119 4725 35055
intro 35056
subst 991 5 0 4725 6046
subst 119 0 5 35058 4725
intro 35059
= 48 17
imp 35061 89
all 35062
imp 35063 89
spec 1931 5 4725
subst 446 1 0 4725 4725
mp 35064 35065 35066
mp 990 35060 35067
subst 792 1 5 35068 7516
mp 119 4725 35069
intro 35070
mp 207 35057 35071
intro 35072
dne 35073
mp 119 4725 35074
intro 35075
subst 1671 0 1 22204 4725
intro 35077
spec 1931 1 4725
subst 298 5 0 4725 4725
mp 1930 35079 35080
mp 206 35078 35081
mp 119 4725 35082
intro 35083
mp 35043 35076 35084
intro 35085
dne 35086
intro 35087
intro 35088
gen 35089
gen 35090
mp 1936 35042 35091
intro 35092
spec 49 1 4725
* 0 5
= 1 35095
refl 48
law 35097
subst 35096 48 5 4725 35098
subst 1671 48 0 35094 35099
mp 990 4725 35100
intro 35101
gen 35102
mp 1929 4725 35103
intro 35104
dne 35105
intro 35106
gen 35107
mp 1932 35093 35108
intro 35109
+ 163 1
= 35111 17
imp 35112 89
all 35113
imp 35114 89
= 128 163
imp 35116 89
all 35117
imp 35118 89
= 143 161
imp 35120 89
all 35121
imp 35122 89
= 162 5
imp 35124 89
all 35125
imp 35126 89
imp 35127 665
imp 35123 35128
spec 32271 70 32272
spec 35129 5 35130
= 143 1123
imp 35132 89
all 35133
imp 35134 89
imp 259 35135
spec 289 17 4725
spec 35136 1 35137
spec 8449 1 8450
spec 112 1 4725
mp 112 35139 35140
subst 206 0 1 4725 8455
mp 206 4725 35142
intro 35143
mp 8447 35141 35144
mp 259 35138 35145
mp 35119 35131 35146
= 163 1
imp 35148 35127
spec 125 70 4725
spec 35149 5 35150
mp 1432 35151 4725
mp 35115 35147 35152
intro 35153
mul0 17
law 35155
= 163 268
refl 70
law 35158
subst 35157 1 0 4725 35159
subst 35148 19715 0 35156 35160
subst 1067 70 5 4725 35159
subst 1671 70 0 35161 35162
mp 990 4725 35163
intro 35164
mp 207 35154 35165
mp 132 4725 35166
intro 35167
gen 35168
mp 1434 4725 35169
intro 35170
dne 35171
intro 35172
intro 35173
gen 35174
gen 35175
mp 1926 35110 35176
intro 35177
mp 1906 4725 4725
intro 35179
intro 35180
mp 1908 4725 35181
intro 35182
dne 35183
mp 1906 20732 35184
intro 35185
mp 1908 4725 20684
intro 35187
dne 35188
mp 1878 35186 35189
intro 35190
mp 1909 4725 4725
intro 35192
intro 35193
mp 1911 4725 35194
intro 35195
dne 35196
mp 1909 35191 35197
intro 35198
mp 1911 4725 17487
intro 35200
dne 35201
mp 1165 35199 35202
intro 35203
mp 1912 35204 4725
mp 13466 4725 35205
intro 35206
gen 35207
mp 1914 4725 35208
intro 35209
dne 35210
mp 882 4725 35211
intro 35212
gen 35213
mp 1917 4725 35214
intro 35215
dne 35216
intro 35217
gen 35218
gen 35219
gen 35220
mp 1922 35178 35221
intro 35222
= 1077 69
imp 35224 89
all 35225
imp 35226 89
imp 35227 22123
all 35228
+ 16219 4456
+ 1503 1022
= 35230 35231
imp 35232 89
all 35233
imp 35234 89
imp 35235 89
all 35236
imp 35237 89
= 1022 163
imp 35239 89
all 35240
imp 35241 89
imp 35242 1435
all 35243
+ 542 69
+ 394 70
= 35245 35246
imp 35247 89
all 35248
imp 35249 89
imp 35250 89
all 35251
imp 35252 89
imp 35244 35253
imp 35238 35254
all 35255
+ 7014 3176
+ 1506 910
= 35257 35258
imp 35259 89
all 35260
imp 35261 89
imp 35262 89
all 35263
imp 35264 89
= 910 163
imp 35266 89
all 35267
imp 35268 89
imp 35269 1435
all 35270
+ 549 69
= 35272 1522
imp 35273 89
all 35274
imp 35275 89
imp 35276 89
all 35277
imp 35278 89
imp 35271 35279
imp 35265 35280
all 35281
all 35282
+ 1503 4549
+ 1506 3970
= 35284 35285
imp 35286 89
all 35287
imp 35288 89
imp 35289 89
all 35290
imp 35291 89
= 3970 163
imp 35293 89
all 35294
imp 35295 89
imp 35296 1435
all 35297
imp 35298 1529
imp 35292 35299
all 35300
all 35301
all 35302
spec 1535 127 4725
spec 35303 17 35304
spec 35283 5 35305
spec 35256 1 35306
spec 1531 127 35307
mp 1860 35308 4725
= 1077 7197
imp 35310 89
all 35311
imp 35312 89
imp 35313 22123
imp 22123 35313
imp 35315 89
imp 35314 35316
imp 34466 89
imp 2083 35318
spec 1848 1 4725
spec 1847 5 35320
spec 35319 142 35321
mp 834 35322 4725
mp 35314 4725 4725
intro 35324
intro 35325
mp 35317 35323 35326
intro 35327
dne 35328
subst 22164 59 64 28271 4725
mp 35313 35329 35330
intro 35331
gen 35332
mp 35229 35309 35333
intro 35334
intro 35335
gen 35336
gen 35337
gen 35338
gen 35339
mp 1866 35223 35340
intro 35341
spec 53 17 4725
= 59 163
imp 35344 89
all 35345
imp 35346 89
imp 446 1822
imp 298 35348
all 35349
imp 35350 89
imp 1818 35351
imp 35352 89
imp 35353 89
imp 97 35354
imp 35355 89
= 55 127
imp 35357 89
all 35358
imp 35359 89
imp 527 1822
imp 446 35361
all 35362
imp 35363 89
imp 35360 35364
imp 35365 89
imp 35366 89
imp 1818 35367
imp 35368 89
= 59 7188
imp 35370 89
all 35371
imp 35372 89
imp 2096 35373
imp 34480 35374
imp 35369 35375
= 55 142
imp 35377 89
all 35378
imp 35379 89
imp 398 1822
imp 527 35381
all 35382
imp 35383 89
imp 35380 35384
imp 35385 89
imp 35386 89
imp 35360 35387
imp 35388 89
= 59 7528
imp 35390 89
all 35391
imp 35392 89
imp 1796 35393
imp 1801 35394
imp 35389 35395
all 35396
imp 832 527
imp 398 35398
all 35399
imp 35400 89
imp 1773 35401
imp 35402 89
imp 35403 89
imp 1777 35404
imp 35405 89
imp 1791 1801
imp 1796 35407
imp 35406 35408
all 35409
all 35410
spec 1808 1 4725
spec 1807 5 35412
spec 35411 51 35413
spec 35397 17 35414
spec 35376 1 35415
spec 1833 1 4725
spec 1832 5 35417
mp 1836 35418 4725
mp 35356 35416 35419
= 15933 70
spec 35345 17 4725
subst 1067 70 15933 15974 35159
mp 35421 35422 35423
intro 35424
mp 35347 35420 35425
mp 1840 35426 4725
subst 1435 7528 17 35343 35427
intro 35428
mp 1841 4725 35429
= 70 142
imp 35431 89
all 35432
imp 35433 89
= 70 1123
imp 35435 89
all 35436
imp 35437 89
imp 35434 35438
spec 278 17 34507
spec 35439 5 35440
mp 446 35441 4725
intro 35442
mp 1842 35430 35443
intro 35444
intro 35445
gen 35446
gen 35447
gen 35448
mp 1849 35342 35449
intro 35450
spec 97 5 4725
mp 1818 4725 35452
mp 97 4725 35037
spec 1811 1 4725
spec 1810 51 35455
mp 788 35456 34541
intro 35457
intro 35458
gen 35459
mp 1825 35454 35460
intro 35461
mp 1828 35453 35462
intro 35463
intro 35464
gen 35465
gen 35466
mp 1834 35451 35467
intro 35468
spec 92 5 4725
subst 1412 5 1 4725 35470
intro 35471
gen 35472
gen 35473
mp 1812 35469 35474
intro 35475
= 59 16219
imp 35477 89
all 35478
imp 35479 89
= 59 1503
imp 35481 89
all 35482
imp 35483 89
* 142 549
= 59 35485
imp 35486 89
all 35487
imp 35488 89
= 59 12973
imp 35490 89
all 35491
imp 35492 89
imp 35493 298
imp 35489 35494
all 35495
imp 35496 89
imp 35484 35497
imp 35498 89
imp 35499 89
imp 35480 35500
imp 35501 89
imp 35502 89
all 35503
* 394 720
= 59 35505
imp 35506 89
all 35507
imp 35508 89
imp 35509 1547
all 35510
imp 35511 89
imp 298 35512
imp 35513 89
imp 35514 89
imp 35489 35515
imp 35516 89
imp 35517 89
all 35518
imp 35519 89
spec 1748 7955 4725
spec 35520 3867 35521
= 70 1506
imp 35523 89
all 35524
imp 35525 89
= 268 1503
imp 35527 89
all 35528
imp 35529 89
= 268 16219
imp 35531 89
all 35532
imp 35533 89
mp 35499 4725 4725
intro 35535
intro 35536
mp 35501 4725 35537
intro 35538
dne 35539
mp 35496 4725 4725
intro 35541
intro 35542
mp 35498 35540 35543
intro 35544
dne 35545
spec 35495 17 35546
= 1787 1787
spec 35532 394 4725
refl 1787
law 35550
mp 35548 35549 35551
intro 35552
mp 35534 35547 35553
= 1792 1792
spec 35528 142 4725
refl 1792
law 35557
mp 35555 35556 35558
intro 35559
mp 35530 35554 35560
= 268 7198
imp 35562 89
all 35563
imp 35564 89
= 70 7198
imp 35566 89
all 35567
imp 35568 89
imp 1412 1492
imp 1594 35570
imp 1435 22123
imp 34367 35572
all 35573
spec 1753 17 4725
spec 35574 5 35575
spec 35571 1506 35576
= 268 12973
imp 35578 89
all 35579
imp 35580 89
= 268 35485
imp 35582 89
all 35583
imp 35584 89
= 59 13279
imp 35586 89
all 35587
imp 35588 89
imp 35589 446
imp 35509 35590
= 70 12973
imp 35592 89
all 35593
imp 35594 89
all 35591
imp 35596 89
imp 35595 35597
= 70 35485
imp 35599 89
all 35600
imp 35601 89
imp 35598 89
imp 35603 89
imp 35602 35604
mp 35603 4725 4725
intro 35606
intro 35607
mp 35605 4725 35608
intro 35609
dne 35610
mp 35596 4725 4725
intro 35612
intro 35613
mp 35598 35611 35614
intro 35615
dne 35616
spec 35591 17 35617
mp 35585 35618 4725
mp 35581 35619 4725
mp 272 35577 35620
= 59 25835
imp 35622 89
all 35623
imp 35624 89
* 1011 1
= 35626 1095
imp 35627 89
all 35628
imp 35629 89
imp 1435 35630
= 16140 1504
imp 35632 89
all 35633
imp 35634 89
imp 1435 35635
all 35636
spec 1762 127 4725
spec 35637 1 35638
spec 35631 142 35639
imp 807 832
imp 1039 35641
= 1077 542
imp 35643 89
all 35644
imp 35645 89
all 35642
imp 35647 89
imp 35646 35648
= 1077 549
imp 35650 89
all 35651
imp 35652 89
imp 35649 89
imp 35654 89
imp 35653 35655
mp 35654 4725 4725
intro 35657
intro 35658
mp 35656 4725 35659
intro 35660
dne 35661
mp 35647 4725 4725
intro 35663
intro 35664
mp 35649 35662 35665
intro 35666
dne 35667
spec 35642 1 35668
= 7971 35485
imp 35670 89
all 35671
imp 35672 89
imp 1066 89
imp 35630 1435
imp 35674 35675
imp 852 89
imp 35635 1435
imp 35677 35678
all 35679
spec 1768 127 4725
spec 35680 1 35681
spec 35676 542 35682
mp 8328 35683 4725
refl 268
law 35685
subst 1124 268 5 4725 35686
mp 35602 4725 4725
intro 35688
intro 35689
mp 35605 4725 35690
intro 35691
dne 35692
subst 35509 5 268 35687 35693
mp 35673 35684 35694
mp 807 35669 35695
= 7971 12973
imp 35697 89
all 35698
imp 35699 89
spec 35676 394 35682
mp 8328 35701 4725
mp 35595 4725 4725
intro 35703
intro 35704
mp 35598 35611 35705
intro 35706
dne 35707
subst 35589 5 268 35687 35708
mp 35700 35702 35709
mp 832 35696 35710
mp 398 35640 35711
subst 35625 268 5 4725 35712
mp 35569 35621 35713
mp 35565 4725 35714
intro 35715
gen 35716
mp 1411 35561 35717
intro 35718
dne 35719
mp 35526 4725 35720
intro 35721
gen 35722
mp 35504 35522 35723
intro 35724
dne 35725
mp 1801 4725 35726
intro 35727
= 1 1797
= 3781 0
spec 49 17 4725
subst 35730 0 5 35058 35731
refl 7197
law 35733
subst 35729 7197 0 35732 35734
spec 102 1 4725
subst 1435 0 7197 35735 35736
mp 1801 4725 35737
intro 35738
mp 35043 35728 35739
intro 35740
dne 35741
intro 35742
intro 35743
intro 35744
gen 35745
gen 35746
gen 35747
gen 35748
gen 35749
mp 1809 35476 35750
intro 35751
spec 270 1 4725
imp 20294 89
all 35754
spec 213 127 4725
mp 8328 35756 4725
= 163 17
* 163 208
= 35759 235
* 161 208
* 127 208
= 35761 35762
= 161 127
imp 35763 35764
* 865 208
= 35766 236
= 865 5
imp 35767 35768
all 35769
spec 244 163 4725
spec 35770 17 35771
spec 35765 1 35772
* 161 1
= 35774 268
* 161 394
= 35776 1
* 1286 5
* 3711 17
= 35779 1
subst 35780 161 1792 14972 4725
* 5 1506
= 1 35779
* 1506 5
* 7198 17
= 35785 1
* 127 7955
* 142 1787
= 35788 1
* 3867 142
* 1792 1
* 17 1378
= 35791 35792
spec 16071 127 16072
spec 35793 142 35794
* 163 142
= 35776 7795
spec 7964 5 7965
refl 35796
law 35799
subst 35797 163 3867 35798 35800
= 1 35776
* 142 70
= 35774 35803
spec 7977 5 7978
spec 35804 142 35805
subst 35802 35796 35787 35806 35800
subst 35789 35796 35790 35801 35807
subst 35789 35790 35782 35795 35808
* 127 1123
* 142 1011
= 35811 1378
spec 13995 5 13996
refl 35810
law 35814
subst 35812 1123 7955 35813 35815
spec 14933 5 14934
subst 35786 35810 35787 35816 35817
subst 35786 35787 35782 35809 35818
= 35779 15933
refl 35778
law 35821
subst 35820 1286 1506 13997 35822
subst 35780 35784 35782 35819 35823
subst 35783 35778 35782 35824 35822
subst 35777 35790 35782 35795 35801
subst 35777 35782 35778 35825 35826
subst 35777 35778 1792 35781 35827
subst 35775 142 208 4725 35828
mp 35760 35773 35829
mp 35758 4725 35830
intro 35831
gen 35832
mp 35755 35757 35833
intro 35834
dne 35835
mp 1432 35753 35836
intro 35837
mp 272 4725 35838
intro 35839
gen 35840
mp 1758 4725 35841
intro 35842
dne 35843
intro 35844
intro 35845
gen 35846
gen 35847
gen 35848
mp 1769 35752 35849
intro 35850
= 15071 161
imp 35852 89
all 35853
imp 35854 89
spec 35853 1 4725
= 35778 1
* 142 163
= 35858 1378
refl 16083
law 35860
subst 35859 70 5 4725 35861
* 1 1797
= 1 35858
= 35858 1
* 127 15933
* 142 3867
= 35867 1
* 1 378
* 5 1286
= 35870 59
refl 35869
law 35872
subst 35871 378 1797 15043 35873
* 3781 17
spec 7958 17 7960
* 268 17
* 1123 127
= 35878 3781
refl 35877
law 35880
subst 35879 268 3781 7966 35881
= 1 35878
spec 7973 17 7979
subst 35883 35877 35866 35884 35881
subst 35868 35877 35875 35882 35885
subst 35868 35875 35869 35876 35886
subst 35868 35869 35863 35874 35887
subst 35859 70 15933 15974 35861
subst 35865 35866 35863 35888 35889
subst 35864 16083 35863 35890 35861
= 35784 1
* 17 3781
= 35787 1
* 15933 127
spec 15998 127 15999
* 70 127
= 35796 7963
refl 35897
law 35899
subst 35898 70 15933 15974 35900
= 1 35796
spec 16010 127 16011
subst 35902 35897 35893 35903 35900
subst 35894 35897 35895 35901 35904
subst 35894 35895 35863 35896 35905
= 35810 268
refl 16069
law 35908
subst 35907 268 3781 7966 35909
spec 15060 1 15061
subst 35892 16069 35893 35910 35911
subst 35892 35893 35863 35906 35912
= 35778 64
refl 1755
law 35915
subst 35914 378 1797 15043 35916
subst 35857 16068 35863 35913 35917
subst 35857 35863 16083 35891 35918
subst 35857 16083 163 35862 35919
mp 1756 35856 35920
intro 35921
mp 35855 4725 35922
intro 35923
gen 35924
mp 1434 4725 35925
intro 35926
dne 35927
intro 35928
gen 35929
gen 35930
gen 35931
mp 1763 35851 35932
intro 35933
= 1077 127
imp 35935 89
all 35936
imp 35937 89
= 7972 17
spec 35936 59 4725
= 15904 1
* 1011 5
= 35942 1
= 35942 64
refl 7971
law 35945
subst 35944 1123 127 4725 35946
subst 35943 268 17 4725 35947
= 1 35942
= 35626 15906
spec 14950 5 14951
spec 35950 1 35951
subst 35949 7971 7972 35952 35946
subst 35941 7971 17 35948 35953
mp 35939 35940 35954
intro 35955
mp 35938 4725 35956
intro 35957
gen 35958
mp 271 4725 35959
intro 35960
dne 35961
mp 17766 4725 35962
intro 35963
gen 35964
mp 271 4725 35965
intro 35966
dne 35967
intro 35968
intro 35969
gen 35970
gen 35971
gen 35972
mp 1754 35934 35973
intro 35974
= 25 17
imp 35976 89
all 35977
imp 35978 89
imp 398 1547
all 35980
imp 35981 89
imp 298 35982
imp 35983 89
imp 35984 89
imp 527 35985
imp 35986 89
imp 35987 89
all 35988
imp 35989 89
imp 22076 35990
= 25 142
imp 35992 89
all 35993
imp 35994 89
imp 35995 1743
all 35996
spec 1746 5 4725
spec 35997 5 35998
spec 35991 1 35999
spec 107 5 4725
mp 35979 36000 36001
gen 36002
gen 36003
mp 1749 35975 36004
intro 36005
= 25 313
imp 36007 89
all 36008
imp 36009 89
imp 36010 1743
all 36011
all 36012
imp 1746 36013
all 36014
= 25 0
imp 36016 89
all 36017
imp 36018 89
imp 36019 1743
all 36020
all 36021
ind 1746
imp 446 1537
all 36024
imp 36025 89
imp 92 36026
imp 36027 89
imp 36028 89
imp 298 36029
imp 36030 89
spec 1741 1 4725
imp 7734 89
all 36033
imp 36034 89
imp 446 446
imp 298 36036
all 36037
imp 36038 89
imp 36035 36039
imp 36040 89
imp 36041 89
imp 1435 36042
imp 36043 89
spec 1403 5 4725
mp 36019 36045 4725
subst 991 5 0 36046 6046
spec 1545 1 4725
subst 36044 0 5 36047 36048
mp 36031 36032 36049
intro 36050
intro 36051
gen 36052
gen 36053
mp 36022 36023 36054
imp 970 792
= 973 17
imp 36057 89
all 36058
imp 36059 89
imp 36060 89
imp 453 36061
imp 36062 89
imp 523 36063
imp 36064 89
imp 36056 36065
imp 36066 89
imp 36067 89
all 36068
spec 1008 1 4725
spec 1007 5 36070
imp 1734 89
all 36072
imp 36073 89
imp 1617 89
all 36075
= 25 394
imp 36077 89
all 36078
imp 36079 89
imp 36080 1743
= 25 542
imp 36082 89
all 36083
imp 36084 89
imp 36085 1743
all 36086
spec 36087 1 4725
spec 36081 17 36088
spec 281 127 25963
= 128 591
imp 36091 89
all 36092
imp 36093 89
spec 21931 313 21941
mp 36064 4725 4725
intro 36096
intro 36097
mp 36066 4725 36098
intro 36099
dne 36100
mp 523 36101 21512
mp 453 4725 4725
intro 36103
intro 36104
mp 36062 36102 36105
intro 36106
dne 36107
mp 453 36095 36108
mp 36094 36109 4725
mp 32778 36090 36110
mp 393 36089 36111
imp 832 1601
all 36113
imp 36114 89
imp 527 36115
imp 36116 89
imp 36117 89
imp 398 36118
imp 36119 89
imp 36120 89
all 36121
imp 36122 89
spec 36121 1 4725
imp 1066 2426
+ 1077 127
= 36126 142
imp 36127 89
all 36128
imp 36129 89
imp 36130 89
imp 1659 36131
imp 36132 89
imp 1072 36133
imp 36134 89
imp 36125 36135
imp 36136 89
imp 832 298
imp 527 36138
all 36139
imp 36140 89
imp 398 36141
imp 36142 89
imp 36143 89
imp 446 36144
imp 36145 89
imp 36146 36120
imp 36137 36147
imp 852 21453
+ 863 17
= 36150 394
imp 36151 89
all 36152
imp 36153 89
imp 36154 89
imp 713 36155
imp 36156 89
imp 858 36157
imp 36158 89
imp 36149 36159
imp 36160 89
imp 807 298
imp 446 36162
all 36163
imp 36164 89
imp 832 36165
imp 36166 89
imp 36167 89
imp 298 36168
imp 36169 89
imp 807 36138
all 36171
imp 36172 89
imp 398 36173
imp 36174 89
imp 36175 89
imp 832 36176
imp 36177 89
imp 36170 36178
imp 36161 36179
all 36180
imp 1010 1709
+ 1022 17
= 36183 127
imp 36184 89
all 36185
imp 36186 89
imp 36187 89
imp 2602 36188
imp 36189 89
imp 1017 36190
imp 36191 89
imp 36182 36192
imp 36193 89
imp 1039 298
imp 446 36195
all 36196
imp 36197 89
imp 807 36198
imp 36199 89
imp 36200 89
imp 298 36201
imp 36202 89
imp 1039 1556
all 36204
imp 36205 89
imp 446 36206
imp 36207 89
imp 36208 89
imp 807 36209
imp 36210 89
imp 36203 36211
imp 36194 36212
all 36213
all 36214
spec 1739 127 4725
spec 36215 17 36216
spec 36181 5 36217
spec 36148 1 36218
mp 1726 36219 4725
mp 1617 36220 4725
mp 1734 36124 36221
intro 36222
mp 36123 4725 36223
intro 36224
gen 36225
mp 36076 36112 36226
intro 36227
dne 36228
mp 36074 4725 36229
intro 36230
gen 36231
mp 36069 36071 36232
intro 36233
dne 36234
mp 1743 4725 36235
intro 36236
subst 36044 0 5 35058 36048
mp 36031 36032 36238
intro 36239
mp 1743 4725 36240
intro 36241
mp 35043 36237 36242
intro 36243
dne 36244
intro 36245
gen 36246
gen 36247
intro 36248
gen 36249
mp 36015 36055 36250
mp 1747 36006 36251
intro 36252
imp 398 36138
all 36254
imp 36255 89
imp 398 36256
imp 36257 89
imp 36258 89
imp 527 36259
imp 36260 89
imp 36261 36120
imp 832 1547
all 36263
imp 36264 89
imp 298 36265
imp 36266 89
imp 36267 89
imp 398 36268
imp 36269 89
imp 446 36138
all 36271
imp 36272 89
imp 398 36273
imp 36274 89
imp 36275 89
imp 298 36276
imp 36277 89
imp 36270 36278
all 36279
spec 1567 17 4725
spec 36280 127 36281
spec 36262 1 36282
= 15916 17930
imp 36284 89
all 36285
imp 36286 89
imp 36287 89
all 36288
imp 36289 89
imp 36146 36261
imp 36290 36291
+ 394 4456
= 36293 15825
imp 36294 89
all 36295
imp 36296 89
imp 36297 89
all 36298
imp 36299 89
imp 398 36162
all 36301
imp 36302 89
imp 832 36303
imp 36304 89
imp 36305 89
imp 527 36306
imp 36307 89
imp 36308 36170
imp 36300 36309
all 36310
imp 527 36195
all 36312
imp 36313 89
imp 807 36314
imp 36315 89
imp 36316 89
imp 446 36317
imp 36318 89
imp 36319 36203
imp 21579 36320
all 36321
all 36322
spec 1622 127 4725
spec 36323 5 36324
spec 36311 17 36325
spec 36292 1 36326
imp 1066 971
= 1078 142
imp 36329 89
all 36330
imp 36331 89
imp 36332 89
imp 1076 36333
imp 36334 89
imp 1072 36335
imp 36336 89
imp 36328 36337
imp 36338 89
imp 36339 17937
imp 990 21157
= 993 394
imp 36342 89
all 36343
imp 36344 89
imp 36345 89
imp 409 36346
imp 36347 89
imp 255 36348
imp 36349 89
imp 36341 36350
imp 36351 89
+ 542 268
= 1423 36353
imp 36354 89
all 36355
imp 36356 89
imp 36357 89
all 36358
imp 36359 89
imp 36352 36360
all 36361
spec 1706 17 4725
spec 36362 127 36363
spec 36340 5 36364
mp 1726 36365 4725
mp 17897 36327 36366
mp 1617 36367 4725
mp 1609 36283 36368
intro 36369
intro 36370
gen 36371
gen 36372
gen 36373
gen 36374
mp 1740 36253 36375
intro 36376
imp 970 206
= 35111 142
imp 36379 89
imp 1628 36380
imp 36381 89
imp 36382 89
all 36383
imp 36384 89
imp 523 36385
imp 36386 89
imp 36378 36387
imp 36388 89
imp 36389 89
all 36390
= 956 394
imp 36392 89
imp 453 36393
imp 36394 89
imp 36395 89
all 36396
imp 36397 89
imp 255 36398
imp 36399 89
imp 1646 36400
imp 36401 89
imp 36402 89
all 36403
imp 36404 89
spec 1654 17 4725
spec 36405 5 36406
+ 394 1378
= 1377 36408
imp 36409 89
all 36410
imp 36411 89
imp 36412 89
all 36413
imp 36414 89
spec 36413 1 4725
+ 127 19715
= 19717 36417
spec 1698 0 4725
= 1423 1
+ 163 17
= 36421 1
* 127 0
+ 142 36423
= 1 36424
= 36424 1
= 36424 143
refl 36417
law 36428
subst 36427 19715 0 35156 36429
subst 36426 6202 127 6204 36430
subst 36425 36417 127 36431 36429
imp 1708 990
= 162 394
imp 36434 89
imp 1076 36435
imp 36436 89
imp 36437 89
all 36438
imp 36439 89
imp 389 36440
imp 36441 89
imp 36433 36442
imp 36443 89
imp 1708 21157
= 3675 394
imp 36446 89
all 36447
imp 36448 89
imp 36449 89
imp 1628 36450
imp 36451 89
imp 389 36452
imp 36453 89
imp 36445 36454
imp 36455 89
imp 36456 36379
imp 36444 36457
imp 1066 990
+ 1011 1
= 36460 542
imp 36461 89
imp 862 36462
imp 36463 89
imp 36464 89
all 36465
imp 36466 89
imp 1072 36467
imp 36468 89
imp 36459 36469
imp 36470 89
imp 1066 27208
= 1078 542
imp 36473 89
all 36474
imp 36475 89
imp 36476 89
imp 1076 36477
imp 36478 89
imp 1072 36479
imp 36480 89
imp 36472 36481
imp 36482 89
imp 36483 1666
imp 36471 36484
all 36485
= 1629 549
imp 36487 89
imp 1628 36488
imp 36489 89
imp 36490 89
all 36491
imp 36492 89
imp 523 36493
imp 36494 89
imp 1624 36495
imp 36496 89
imp 970 5854
= 973 549
imp 36499 89
all 36500
imp 36501 89
imp 36502 89
imp 453 36503
imp 36504 89
imp 523 36505
imp 36506 89
imp 36498 36507
imp 36508 89
= 956 542
imp 36509 36510
imp 36497 36511
all 36512
all 36513
spec 1694 127 4725
spec 36514 17 36515
spec 36486 1 36516
spec 36458 5 36517
mp 36389 36518 4725
mp 3164 36519 4725
subst 36422 127 36417 36432 36520
+ 15933 5
= 1 36421
= 36421 42
refl 993
law 36525
subst 36524 70 15933 15974 36526
subst 36523 993 36522 36527 36526
+ 5 15933
spec 15 5 4725
spec 21892 15933 36530
= 1423 25
refl 19717
law 36533
subst 36532 70 15933 15974 36534
subst 36420 36529 36522 36531 36535
subst 36420 36522 993 36528 36536
subst 36420 993 36417 36521 36537
mp 36418 36419 36538
intro 36539
mp 1700 36416 36540
intro 36541
mp 36415 4725 36542
intro 36543
gen 36544
mp 36391 36407 36545
intro 36546
dne 36547
intro 36548
gen 36549
gen 36550
gen 36551
mp 1707 36377 36552
intro 36553
imp 1708 970
+ 1286 1
= 36556 394
imp 36557 89
imp 1076 36558
imp 36559 89
imp 36560 89
all 36561
imp 36562 89
imp 389 36563
imp 36564 89
imp 36555 36565
imp 36566 89
imp 36456 1633
imp 36567 36568
imp 389 36569
imp 36483 1669
imp 36471 36571
imp 1072 36572
all 36573
imp 36510 89
imp 453 36575
imp 36576 89
imp 36509 36577
imp 36497 36578
imp 523 36579
all 36580
all 36581
spec 1688 127 4725
spec 36582 17 36583
spec 36574 5 36584
spec 36570 1 36585
mp 523 36586 21512
mp 1640 36587 4725
mp 984 36588 4725
mp 957 4725 4725
intro 36590
intro 36591
mp 959 36589 36592
intro 36593
dne 36594
mp 957 4725 36595
intro 36596
= 475 1
spec 3 1 4725
= 475 13
= 378 1
spec 49 5 4725
= 378 15933
subst 36603 17 0 4725 17776
subst 36601 35095 0 36602 36604
refl 956
law 36606
subst 36600 69 0 36605 36607
subst 36598 2 1 36599 36608
subst 36598 1 127 21523 36609
mp 957 4725 36610
intro 36611
mp 1764 36597 36612
intro 36613
dne 36614
intro 36615
intro 36616
gen 36617
gen 36618
gen 36619
gen 36620
mp 1695 36554 36621
intro 36622
mp 1637 4725 4725
intro 36624
intro 36625
mp 1639 4725 36626
intro 36627
dne 36628
mp 523 36629 4725
= 475 142
imp 36631 89
imp 1714 36632
imp 36633 89
+ 3711 1
= 36635 542
imp 36636 89
imp 862 36637
imp 36638 89
imp 1709 89
imp 20283 36640
+ 1286 5
= 36642 394
imp 36643 89
imp 541 36644
imp 36645 89
+ 3711 17
= 36647 542
imp 36648 89
imp 2258 36649
imp 36650 89
imp 21340 21378
imp 36651 36652
+ 13495 127
= 36654 549
imp 36655 89
imp 2283 36656
imp 36657 89
imp 31504 22197
imp 36659 89
imp 21359 36660
imp 36658 36661
all 36662
+ 14006 17
= 36664 720
imp 36665 89
imp 2354 36666
imp 36667 89
= 542 5
imp 36669 1672
imp 36670 89
imp 21375 36671
imp 36668 36672
all 36673
all 36674
spec 21396 127 21412
spec 36675 5 36676
spec 36663 1 36677
spec 36653 17 36678
mp 36646 36679 4725
mp 21315 36680 4725
mp 1709 4725 4725
intro 36682
intro 36683
mp 36641 36681 36684
intro 36685
dne 36686
subst 36639 5 17 36687 4725
intro 36688
mp 21315 36689 21428
mp 1664 4725 36690
intro 36691
gen 36692
mp 21309 4725 36693
intro 36694
dne 36695
intro 36696
mp 21310 36697 21442
intro 36698
mp 1714 36699 21450
intro 36700
mp 389 21463 4725
mp 21313 36701 36702
intro 36703
mp 1630 4725 4725
intro 36705
intro 36706
mp 1632 4725 36707
intro 36708
dne 36709
mp 1630 36704 36710
intro 36711
mp 1628 4725 4725
intro 36713
intro 36714
mp 1632 4725 36715
intro 36716
dne 36717
mp 1628 36712 36718
intro 36719
mp 1633 36720 4725
mp 36634 4725 36721
intro 36722
gen 36723
mp 1635 36630 36724
intro 36725
dne 36726
intro 36727
intro 36728
intro 36729
gen 36730
gen 36731
gen 36732
gen 36733
mp 1689 36623 36734
intro 36735
= 394 208
imp 36737 89
all 36738
spec 367 142 4725
= 246 591
imp 36741 89
all 36742
imp 36743 89
imp 17252 259
imp 36744 36745
spec 32523 183 32524
spec 36746 142 36747
spec 32527 17 32528
mp 21505 36749 21507
mp 32518 36748 36750
intro 21426
intro 36752
mp 1663 4725 36753
intro 36754
dne 36755
mp 1659 36751 36756
mp 1072 36740 36757
= 142 17
imp 1670 89
imp 36759 36760
imp 36761 89
* 208 142
+ 36763 127
= 36764 542
imp 36765 89
imp 31612 36766
imp 36767 89
* 208 17
+ 36769 5
= 36770 542
imp 36771 89
imp 188 36772
imp 36773 89
imp 30452 21360
imp 30047 36775
spec 229 142 4725
spec 36776 17 36777
* 6 127
+ 36779 17
= 36780 549
+ 58 142
= 36782 549
imp 36783 393
imp 36781 36784
imp 32145 36785
* 183 5
+ 36787 127
= 36788 720
* 183 1
+ 36790 394
= 36791 720
imp 36792 219
imp 36789 36793
imp 32175 36794
all 36795
= 4055 591
imp 36797 89
all 36798
imp 36799 89
+ 5770 142
= 36801 753
= 617 753
imp 36803 219
imp 36802 36804
imp 36800 36805
all 36806
all 36807
= 599 1251
= 602 1251
imp 36810 219
imp 36809 36811
imp 597 36812
all 36813
all 36814
all 36815
= 599 2003
= 602 2003
imp 36818 219
imp 36817 36819
imp 597 36820
all 36821
all 36822
all 36823
all 36824
spec 611 542 4725
spec 36825 1 36826
spec 36816 5 36827
spec 36808 127 36828
spec 36796 17 36829
spec 36786 142 36830
mp 188 36831 4725
mp 36771 36832 4725
mp 36765 36833 4725
mp 2137 36778 36834
= 4055 183
imp 36836 89
all 36837
imp 36838 89
+ 33624 142
= 36840 549
+ 58 17
= 36842 549
imp 36843 30452
imp 36841 36844
imp 36839 36845
= 4027 313
imp 36847 89
all 36848
imp 36849 89
+ 36787 394
= 36851 720
+ 36790 127
= 36853 720
imp 36854 219
imp 36852 36855
imp 36850 36856
all 36857
= 5013 591
imp 36859 89
all 36860
imp 36861 89
+ 5770 542
= 36863 753
imp 36864 36804
imp 36862 36865
all 36866
all 36867
spec 36816 127 36827
spec 36868 5 36869
spec 36858 142 36870
spec 36846 17 36871
mp 31612 36872 4725
mp 36765 36873 4725
mp 36771 36874 4725
mp 30444 36835 36875
mp 36759 4725 36876
+ 36763 5
= 36764 36878
= 16034 42
imp 36880 36759
= 5805 13
imp 36882 31504
all 36883
spec 46 127 4725
spec 36884 5 36885
spec 36881 36763 36886
= 36840 1
= 36780 36842
subst 27208 142 17 36876 27210
refl 36770
law 36891
subst 36889 17 142 36890 36892
= 1 36780
subst 36894 36770 542 4725 36892
subst 13594 36770 36878 36893 36895
subst 36888 542 36878 36896 4725
mp 36879 36887 36897
mp 1670 36877 36898
intro 36899
intro 36900
mp 36771 4725 4725
intro 36902
intro 36903
mp 36773 4725 36904
intro 36905
dne 36906
mp 36771 36901 36907
intro 36908
mp 188 4725 4725
intro 36910
intro 36911
mp 36773 4725 36912
intro 36913
dne 36914
mp 188 36909 36915
intro 36916
+ 3781 17
= 36918 549
imp 36919 89
imp 2413 36920
imp 36921 89
subst 36922 394 208 4725 4725
mp 36774 36917 36923
intro 36924
mp 36765 4725 4725
intro 36926
intro 36927
mp 36767 4725 36928
intro 36929
dne 36930
mp 36765 36925 36931
intro 36932
mp 31612 4725 4725
intro 36934
intro 36935
mp 36767 4725 36936
intro 36937
dne 36938
mp 31612 36933 36939
intro 36940
+ 7795 142
= 36942 549
imp 36943 89
imp 26500 36944
imp 36945 89
subst 36946 394 208 4725 4725
mp 36768 36941 36947
mp 36762 4725 36948
intro 36949
gen 36950
mp 36739 36758 36951
intro 36952
dne 36953
intro 36954
intro 36955
gen 36956
gen 36957
gen 36958
gen 36959
gen 36960
gen 36961
mp 1682 36736 36962
intro 36963
= 956 142
imp 36965 89
imp 453 36966
imp 36967 89
imp 36968 89
all 36969
imp 36970 89
imp 36971 89
all 36972
imp 36973 89
imp 259 36974
spec 968 5 4725
spec 36975 1 36976
mp 259 36977 35145
imp 36391 89
imp 1708 206
imp 1669 89
all 36981
imp 36982 89
imp 389 36983
imp 36984 89
imp 36980 36985
imp 36986 89
imp 36987 89
all 36988
imp 36989 89
spec 36988 5 4725
imp 1633 36567
imp 1669 36471
all 36993
imp 36577 36497
all 36995
all 36996
spec 1644 127 4725
spec 36997 17 36998
spec 36994 5 36999
spec 36992 1 37000
mp 960 37001 4725
mp 1640 36991 37002
intro 37003
mp 36990 4725 37004
intro 37005
gen 37006
mp 962 4725 37007
intro 37008
dne 37009
mp 36979 4725 37010
intro 37011
gen 37012
mp 965 36978 37013
intro 37014
dne 37015
mp 1653 4725 37016
intro 37017
= 0 0
imp 206 37019
+ 19723 1
= 37021 17
imp 37022 89
imp 409 37023
imp 37024 89
imp 37025 89
all 37026
imp 37027 89
imp 259 37028
imp 37029 89
imp 37020 37030
imp 37031 89
spec 1651 0 4725
intro 8455
mp 37020 4725 37034
imp 259 8447
spec 204 0 4725
spec 37036 1 37037
mp 259 37038 4725
mp 8446 37039 22204
intro 37040
dne 37041
intro 37042
mp 37029 37035 37043
intro 37044
mp 37032 37033 37045
intro 37046
mp 1653 4725 37047
intro 37048
mp 207 37018 37049
intro 37050
dne 37051
gen 37052
gen 37053
mp 1655 36964 37054
intro 37055
spec 37036 17 37037
imp 201 259
imp 32514 37058
spec 32523 208 32524
spec 37059 17 37060
spec 32527 1 32528
mp 112 37062 35140
mp 250 37061 37063
mp 959 4725 36105
intro 37065
dne 37066
mp 453 37064 37067
mp 523 37057 37068
subst 971 17 0 4725 12855
mp 21500 37069 37070
intro 37071
dne 37072
intro 37073
mp 1624 4725 37074
spec 1634 1 4725
mp 960 37076 4725
intro 37077
intro 37078
mp 1637 37075 37079
intro 37080
intro 37081
gen 37082
gen 37083
gen 37084
gen 37085
mp 1645 37056 37086
intro 37087
spec 1436 5 17814
+ 394 268
= 17840 37090
imp 37091 89
all 37092
imp 37093 89
imp 37094 89
all 37095
imp 37096 89
imp 17854 17847
imp 37097 37098
+ 394 1123
= 37100 1388
imp 37101 89
all 37102
imp 37103 89
imp 37104 89
all 37105
imp 37106 89
= 37100 1379
imp 37108 89
all 37109
imp 37110 89
imp 37111 89
all 37112
imp 37113 89
imp 1386 37114
imp 37107 37115
all 37116
spec 1588 5 17875
spec 37117 17 37118
spec 37099 0 37119
= 1423 37090
imp 37121 89
all 37122
imp 37123 89
imp 37124 89
all 37125
imp 37126 89
imp 17854 37127
spec 1397 17 17887
spec 37128 5 37129
imp 17929 17854
imp 17901 37131
spec 17917 17 17919
spec 37132 5 37133
mp 1606 4725 4725
intro 37135
intro 37136
mp 1608 4725 37137
intro 37138
dne 37139
mp 527 4725 4725
intro 37141
intro 37142
mp 1605 37140 37143
intro 37144
dne 37145
mp 527 37134 37146
mp 1458 37147 4725
mp 17831 37130 37148
mp 17885 37120 37149
spec 1469 17 17945
mp 446 4725 4725
intro 37152
intro 37153
mp 1608 4725 37154
intro 37155
dne 37156
mp 446 37151 37157
mp 17813 37150 37158
mp 17823 37089 37159
mp 298 4725 37160
mp 527 4725 37146
imp 832 446
imp 398 37163
all 37164
imp 37165 89
imp 17901 37166
imp 37167 89
imp 37168 89
imp 35434 37169
mp 37168 4725 4725
intro 37171
intro 37172
mp 37170 4725 37173
intro 37174
dne 37175
mp 37165 4725 4725
intro 37177
intro 37178
mp 37167 37176 37179
intro 37180
dne 37181
spec 37164 1 37182
= 1521 17806
imp 37184 89
all 37185
imp 37186 89
imp 37187 89
all 37188
imp 37189 89
spec 1436 127 17814
+ 542 163
= 37192 37090
imp 37193 89
all 37194
imp 37195 89
imp 37196 89
all 37197
imp 37198 89
= 37192 3501
imp 37200 89
all 37201
imp 37202 89
imp 37203 89
all 37204
imp 37205 89
imp 17854 37206
imp 37199 37207
+ 549 1123
= 37209 1388
imp 37210 89
all 37211
imp 37212 89
imp 37213 89
all 37214
imp 37215 89
= 37209 1379
imp 37217 89
all 37218
imp 37219 89
imp 37220 89
all 37221
imp 37222 89
imp 1386 37223
imp 37216 37224
all 37225
spec 1588 127 17875
spec 37226 17 37227
spec 37208 0 37228
= 17805 35246
imp 37230 89
all 37231
imp 37232 89
imp 37233 89
all 37234
imp 37235 89
spec 37128 127 37129
= 70 542
imp 37238 89
all 37239
imp 37240 89
= 36293 15701
imp 37242 89
all 37243
imp 37244 89
imp 37245 89
all 37246
imp 37247 89
imp 37248 17854
imp 37241 37249
= 268 549
imp 37251 89
all 37252
imp 37253 89
imp 15734 1386
imp 37254 37255
all 37256
spec 1598 142 17918
spec 37257 17 37258
spec 37250 127 37259
mp 398 37260 4725
= 15769 15701
imp 37262 89
all 37263
imp 37264 89
imp 37265 89
all 37266
imp 37267 89
+ 542 1022
= 8384 37269
imp 37270 89
all 37271
imp 37272 89
imp 37273 89
all 37274
imp 37275 89
imp 37268 37276
imp 15734 4444
all 37278
spec 1398 142 4725
spec 37279 127 37280
spec 37277 17 37281
mp 3902 37282 4725
mp 36290 37261 37283
mp 37236 37237 37284
mp 1529 37229 37285
mp 446 37151 4725
mp 17813 37286 37287
mp 37190 37191 37288
mp 527 37183 37289
mp 398 37290 4725
intro 37291
intro 37292
gen 37293
mp 1611 37162 37294
intro 37295
mp 1614 37161 37296
intro 37297
intro 37298
intro 37299
gen 37300
gen 37301
gen 37302
gen 37303
mp 1623 37088 37304
intro 37305
= 15916 17621
imp 37307 89
all 37308
imp 37309 89
imp 37310 89
all 37311
imp 37312 89
+ 142 1022
= 36293 37314
imp 37315 89
all 37316
imp 37317 89
imp 37318 89
all 37319
imp 37320 89
+ 542 3176
+ 394 910
= 37322 37323
imp 37324 89
all 37325
imp 37326 89
imp 37327 89
all 37328
imp 37329 89
* 549 378
+ 394 37331
= 37332 37314
imp 37333 89
all 37334
imp 37335 89
spec 37328 69 4725
* 542 69
+ 142 37338
+ 127 16141
= 37339 37340
spec 37334 70 4725
= 37332 1
* 899 5
+ 142 37344
* 912 17
+ 394 37346
= 37347 1
+ 127 16140
* 912 5
+ 142 37350
= 37351 1
* 1 6880
+ 37353 127
* 549 163
+ 142 37355
= 1 37356
= 37356 1
+ 127 37353
spec 16035 37353 16036
= 37356 143
= 37355 1
* 542 15933
* 549 3867
= 37364 1
* 1 899
* 5 912
= 37367 59
spec 5814 17 5815
refl 37366
law 37370
subst 37368 899 6880 37369 37371
* 5797 17
spec 28247 17 28248
* 863 17
* 4456 127
= 37376 3781
refl 37375
law 37378
subst 37377 863 5797 5816 37379
= 1 37376
spec 15962 17 28262
subst 37381 37375 37363 37382 37379
subst 37365 37375 37373 37380 37383
subst 37365 37373 37366 37374 37384
subst 37365 37366 37353 37372 37385
= 37355 1022
refl 16141
law 37388
subst 37387 70 15933 15974 37389
subst 37362 37363 37353 37386 37390
refl 37340
law 37392
subst 37361 16141 37353 37391 37393
subst 37358 37359 37354 37360 37394
subst 37357 37340 37354 37395 37393
= 37351 143
= 37350 1
* 7014 5
= 37399 1
* 17 5797
* 127 3598
= 37402 1
* 15933 542
spec 15998 542 15999
* 70 542
* 163 549
= 37407 5813
refl 37406
law 37409
subst 37408 70 15933 15974 37410
= 1 37407
spec 16010 542 16011
subst 37412 37406 37401 37413 37410
subst 37403 37406 37404 37411 37414
subst 37403 37404 37353 37405 37415
* 127 4456
= 37417 268
refl 16129
law 37419
subst 37418 863 5797 5816 37420
* 127 1022
= 16288 37422
spec 14964 542 14965
spec 37423 1 37424
subst 37400 16129 37401 37421 37425
subst 37400 37401 37353 37416 37426
= 37350 64
refl 16140
law 37429
subst 37428 899 6880 37369 37430
subst 37398 16128 37353 37427 37431
refl 37349
law 37433
subst 37397 16140 37353 37432 37434
subst 37352 37359 37354 37360 37435
subst 37352 37354 37340 37396 37436
+ 142 64
= 15916 37438
refl 899
law 37440
subst 21803 899 394 4725 37441
subst 37439 394 899 37442 16040
subst 16032 37349 37340 37437 37443
subst 16100 1451 37340 37444 4725
+ 394 15933
= 37347 37446
refl 37345
law 37448
subst 37447 899 394 4725 37449
subst 37348 1450 37340 37445 37450
* 5 6880
+ 37452 142
= 1 37347
+ 142 37452
spec 5806 37452 5807
= 37347 2133
= 37346 1
* 6880 5
* 7014 17
= 37460 1
* 17 3286
* 127 14219
= 37463 1
* 7197 542
spec 16070 542 16073
* 69 542
* 378 549
= 37468 5813
refl 37467
law 37470
subst 37469 69 7197 16078 37471
= 1 37468
spec 16084 542 16085
subst 37473 37467 37462 37474 37471
subst 37464 37467 37465 37472 37475
subst 37464 37465 37452 37466 37476
* 17 1504
* 127 3959
= 37479 268
refl 37478
law 37481
subst 37480 1504 3286 28240 37482
spec 37423 5 37424
subst 37461 37478 37462 37483 37484
subst 37461 37462 37452 37477 37485
= 37346 15933
refl 37344
law 37488
subst 37487 899 6880 37369 37489
subst 37458 37459 37452 37486 37490
subst 37457 37344 37452 37491 37449
subst 37348 37455 37453 37456 37492
subst 37454 37345 37453 37493 37449
= 37332 2133
= 37331 1
* 542 7197
* 549 1797
= 37498 1
* 5 899
* 17 912
= 37501 70
refl 37500
law 37503
subst 37502 899 6880 37369 37504
* 3286 17
spec 28306 17 28307
* 1504 17
* 3959 127
= 37509 3781
refl 37508
law 37511
subst 37510 1504 3286 28240 37512
= 1 37509
* 549 70
= 27984 37515
spec 28260 5 28261
spec 37516 17 37517
subst 37514 37508 37497 37518 37512
subst 37499 37508 37506 37513 37519
subst 37499 37506 37500 37507 37520
subst 37499 37500 37452 37505 37521
= 37331 1022
refl 37338
law 37524
subst 37523 69 7197 16078 37525
subst 37496 37497 37452 37522 37526
refl 37339
law 37528
subst 37495 37338 37452 37527 37529
subst 37343 37455 37453 37456 37530
subst 37343 37453 37345 37494 37531
subst 37343 37345 37340 37451 37532
mp 37341 37342 37533
intro 37534
mp 37336 37337 37535
intro 37536
mp 37330 4725 37537
intro 37538
gen 37539
mp 1454 4725 37540
intro 37541
dne 37542
mp 37321 4725 37543
intro 37544
gen 37545
mp 1457 4725 37546
intro 37547
dne 37548
mp 37313 4725 37549
intro 37550
gen 37551
mp 1593 4725 37552
intro 37553
dne 37554
intro 37555
intro 37556
gen 37557
gen 37558
gen 37559
gen 37560
mp 1600 37306 37561
intro 37562
= 3894 17621
imp 37564 89
all 37565
imp 37566 89
imp 37567 89
all 37568
imp 37569 89
= 15769 37314
imp 37571 89
all 37572
imp 37573 89
imp 37574 89
all 37575
imp 37576 89
= 15788 37323
imp 37578 89
all 37579
imp 37580 89
imp 37581 89
all 37582
imp 37583 89
+ 720 4549
+ 542 3970
= 37585 37586
imp 37587 89
all 37588
imp 37589 89
imp 37590 89
all 37591
imp 37592 89
* 720 148
+ 549 37594
= 37595 37323
imp 37596 89
all 37597
imp 37598 89
spec 37591 150 4725
* 549 150
+ 542 37601
* 549 25
+ 142 37603
= 37602 37604
spec 37597 25 4725
= 37595 1
+ 542 912
+ 37608 4456
+ 549 21793
+ 37610 5841
= 37611 1
+ 394 3959
+ 37613 4456
+ 542 3972
+ 37615 5841
= 37616 1
+ 36293 3959
+ 542 5841
+ 37619 3972
= 37620 1
+ 37314 3959
+ 8743 3972
= 37623 1
+ 14219 142
+ 5813 37625
* 720 150
+ 394 37627
= 1 37628
= 37628 1
+ 5813 14219
+ 142 37631
+ 3751 16549
+ 394 37633
= 37634 1
+ 142 14219
+ 5813 37636
+ 394 16549
+ 3751 37638
+ 3751 1
= 37639 37640
spec 5806 14219 5807
refl 37637
law 37643
subst 37641 37636 37625 37642 37644
+ 394 37640
+ 3751 2133
= 37646 37647
spec 8041 5813 8042
spec 37648 14219 37649
subst 37635 37637 37626 37645 37650
= 37628 2133
= 37627 1
* 549 42
* 720 3116
= 37655 1
+ 1022 3959
+ 3176 3972
= 37658 1
+ 5813 3959
+ 3751 3972
= 37661 37640
= 910 18332
spec 66 549 4725
spec 37663 17 37664
refl 37660
law 37666
subst 37662 3959 14219 37665 37667
+ 1 3972
= 37658 37669
spec 37663 1 37664
refl 37657
law 37672
subst 37670 1022 5813 37671 37673
subst 37659 37660 37631 37668 37674
* 720 8
+ 3176 910
= 37676 37677
* 753 8
+ 4549 3970
= 37679 37680
all 37681
spec 74 549 4725
spec 37682 1 37683
spec 37678 17 37684
subst 37656 37657 37631 37675 37685
= 37627 910
refl 37603
law 37688
subst 37687 25 42 21894 37689
subst 37653 37654 37631 37686 37690
refl 37604
law 37692
subst 37652 37603 37631 37691 37693
subst 37630 37632 37626 37651 37694
subst 37629 37604 37626 37695 37693
+ 5813 142
+ 37697 14219
+ 3751 394
+ 37699 16549
= 37700 1
+ 37699 1
= 37702 37647
* 17 753
+ 37704 5
+ 37705 1
+ 37704 8
= 37706 37707
all 37708
spec 23 5813 4725
spec 37709 142 37710
spec 37703 14219 37711
subst 37701 37637 37626 37645 37712
+ 37697 3959
+ 37699 3972
= 37715 37702
refl 37714
law 37717
subst 37716 3959 14219 37665 37718
= 37623 37669
= 8743 1
+ 142 5813
spec 5806 5813 5807
= 8743 2133
refl 37314
law 37725
subst 37724 1022 5813 37671 37726
subst 37721 37722 37697 37723 37727
refl 37622
law 37729
subst 37720 37314 37697 37728 37730
subst 37624 37714 37698 37719 37731
subst 37624 37698 37626 37713 37732
subst 37624 37626 37604 37696 37733
= 37620 37669
refl 37618
law 37736
subst 37735 36293 37314 4725 37737
subst 37621 37622 37604 37734 37738
+ 14219 394
+ 3598 37740
= 1 37620
+ 3598 394
+ 37743 14219
* 17 720
+ 37745 542
+ 37746 16549
= 37747 1
+ 394 14219
+ 3598 37749
+ 542 16549
+ 37745 37751
+ 37745 1
= 37752 37753
spec 7036 14219 7037
refl 37750
law 37756
subst 37754 37749 37740 37755 37757
+ 37746 1
+ 37745 2296
= 37759 37760
+ 4805 5
+ 37762 1
+ 4805 8
= 37763 37764
all 37765
spec 23 3598 4725
spec 37766 394 37767
spec 37761 14219 37768
subst 37748 37750 37741 37758 37769
+ 37743 3959
+ 37746 3972
= 37772 37759
refl 37771
law 37774
subst 37773 3959 14219 37665 37775
= 37619 1
spec 7036 3598 7037
= 37619 2296
spec 37663 5 37664
refl 36293
law 37781
subst 37779 4456 3598 37780 37782
subst 37777 5803 37743 37778 37783
subst 37735 36293 37743 37784 37737
subst 37621 37771 37744 37776 37785
subst 37621 37744 37741 37770 37786
subst 37742 37618 37741 37787 37737
+ 37740 3598
+ 16549 542
+ 37790 37745
= 37791 1
+ 14219 37743
+ 16549 37753
+ 16549 1
+ 37745 37795
= 37794 37796
* 142 753
+ 37798 8
+ 37798 1
+ 5 37800
= 37799 37801
all 37802
spec 34 14219 4725
spec 37803 3598 37804
spec 37797 394 37805
+ 14219 5803
+ 542 37745
+ 16549 37808
= 37809 37795
refl 37807
law 37811
subst 37810 5803 37743 37778 37812
+ 37790 1
+ 16549 2296
= 37814 37815
+ 37798 5
+ 37817 1
= 37818 37799
all 37819
spec 23 14219 4725
spec 37820 394 37821
spec 37816 3598 37822
subst 37792 37807 37793 37813 37823
subst 37792 37793 37741 37806 37824
+ 37740 4456
+ 37790 5841
= 37827 37814
refl 37826
law 37829
subst 37828 4456 3598 37780 37830
+ 1 5841
= 37616 37832
= 37615 1
= 37615 2296
refl 37613
law 37836
subst 37835 3959 14219 37665 37837
subst 37834 37749 37740 37755 37838
refl 37614
law 37840
subst 37833 37613 37740 37839 37841
subst 37617 37826 37789 37831 37842
subst 37617 37789 37741 37825 37843
subst 37617 37741 37618 37788 37844
subst 37617 37618 37604 37739 37845
= 37611 37832
refl 37609
law 37848
subst 37847 37608 37613 4725 37849
subst 37612 37614 37604 37846 37850
+ 3598 7021
= 1 37611
+ 7021 3598
+ 4519 549
+ 37855 37745
= 37856 1
+ 3598 542
+ 7014 37858
+ 4519 37753
+ 4519 1
+ 37745 37861
= 37860 37862
+ 6236 8
+ 6236 1
+ 5 37865
= 37864 37866
all 37867
spec 34 7014 4725
spec 37868 3598 37869
spec 37863 542 37870
+ 542 3598
+ 7014 37872
+ 549 37745
+ 4519 37874
= 37875 37861
spec 7064 3598 7065
refl 37873
law 37878
subst 37876 37872 37858 37877 37879
+ 37855 1
+ 4519 2174
= 37881 37882
+ 6236 5
+ 37884 1
= 37885 37864
all 37886
spec 23 7014 4725
spec 37887 542 37888
spec 37883 3598 37889
subst 37857 37873 37859 37880 37890
subst 37857 37859 37852 37871 37891
+ 7021 4456
+ 37855 5841
= 37894 37881
refl 37893
law 37896
subst 37895 4456 3598 37780 37897
= 37610 1
spec 7064 7014 7065
= 37610 2174
spec 37663 127 37664
refl 37608
law 37903
subst 37901 912 7014 37902 37904
subst 37899 7015 7021 37900 37905
subst 37847 37608 7021 37906 37849
subst 37612 37893 37854 37898 37907
subst 37612 37854 37852 37892 37908
subst 37853 37609 37852 37909 37849
+ 3598 7014
+ 542 37911
+ 37745 4519
+ 549 37913
= 37914 1
+ 3598 7015
+ 37745 4520
= 37917 37753
refl 37916
law 37919
subst 37918 7015 7021 37900 37920
+ 549 37753
+ 37745 2174
= 37922 37923
+ 720 8
+ 5 2356
= 37925 37926
all 37927
spec 34 542 4725
spec 37928 3598 37929
spec 37924 7014 37930
subst 37915 37916 37852 37921 37931
= 37595 2174
= 37594 1
* 549 3116
* 720 1439
= 37936 1
+ 4456 912
+ 5841 21793
= 37939 1
+ 3598 912
+ 37745 21793
= 37942 37753
refl 37941
law 37944
subst 37943 912 7014 37902 37945
+ 1 21793
= 37939 37947
refl 37938
law 37949
subst 37948 4456 3598 37780 37950
subst 37940 37941 37911 37946 37951
* 720 25
+ 5841 910
= 37953 37954
spec 37682 5 37683
spec 37955 127 37956
subst 37937 37938 37911 37952 37957
= 37594 910
spec 16035 5 16036
refl 37601
law 37961
subst 37959 150 3116 37960 37962
subst 37934 37935 37911 37958 37963
refl 37602
law 37965
subst 37933 37601 37911 37964 37966
subst 37607 37912 37852 37932 37967
subst 37607 37852 37609 37910 37968
subst 37607 37609 37604 37851 37969
mp 37605 37606 37970
intro 37971
mp 37599 37600 37972
intro 37973
mp 37593 4725 37974
intro 37975
gen 37976
mp 37317 4725 37977
intro 37978
dne 37979
mp 37584 4725 37980
intro 37981
gen 37982
mp 37320 4725 37983
intro 37984
dne 37985
mp 37577 4725 37986
intro 37987
gen 37988
mp 1454 4725 37989
intro 37990
dne 37991
mp 37570 4725 37992
intro 37993
gen 37994
mp 1457 4725 37995
intro 37996
dne 37997
intro 37998
intro 37999
gen 38000
gen 38001
gen 38002
gen 38003
mp 1590 37563 38004
intro 38005
mp 1552 4725 4725
intro 38007
intro 38008
mp 1554 4725 38009
intro 38010
dne 38011
mp 298 4725 4725
intro 38013
intro 38014
mp 1551 38012 38015
intro 38016
dne 38017
mp 298 4725 38018
mp 1554 4725 37154
intro 38020
dne 38021
mp 446 4725 38022
imp 527 446
imp 398 38024
all 38025
imp 38026 89
imp 34416 38027
imp 38028 89
imp 38029 89
imp 35434 38030
mp 38029 4725 4725
intro 38032
intro 38033
mp 38031 4725 38034
intro 38035
dne 38036
mp 38026 4725 4725
intro 38038
intro 38039
mp 38028 38037 38040
intro 38041
dne 38042
spec 38025 1 38043
mp 527 38044 4725
mp 446 38045 4725
intro 38046
intro 38047
gen 38048
mp 1558 38023 38049
intro 38050
mp 1561 38019 38051
intro 38052
intro 38053
gen 38054
gen 38055
gen 38056
mp 1568 38006 38057
intro 38058
mp 102 4725 35736
spec 92 1 4725
mp 92 4725 38061
gen 35021
mp 1539 38062 38063
intro 38064
mp 1542 38060 38065
intro 38066
gen 38067
mp 1546 38059 38068
intro 38069
imp 147 89
= 128 142
imp 38072 89
all 38073
imp 22084 89
imp 38075 27036
spec 221 127 4725
spec 38076 17 38077
mp 38071 38078 4725
= 17832 36353
imp 38080 89
all 38081
imp 38082 89
imp 38083 89
all 38084
imp 38085 89
imp 38086 1435
imp 1435 38086
imp 38088 89
imp 38087 38089
+ 549 1378
= 17857 38091
imp 38092 89
all 38093
imp 38094 89
imp 38095 89
all 38096
imp 38097 89
imp 38098 1412
imp 1412 38098
imp 38100 89
imp 38099 38101
imp 38102 89
imp 30445 38103
+ 549 1095
= 38105 1451
imp 38106 89
all 38107
imp 38108 89
imp 38109 89
all 38110
imp 38111 89
imp 38112 1492
imp 1492 38112
imp 38114 89
imp 38113 38115
imp 38116 89
imp 22081 38117
all 38118
imp 37313 22123
imp 22123 37313
imp 38121 89
imp 38120 38122
imp 38123 89
imp 120 38124
all 38125
all 38126
spec 1501 5 4725
spec 38127 127 38128
spec 38119 142 38129
spec 38104 1 38130
mp 38072 38131 4725
mp 38088 4725 4725
intro 38133
intro 38134
mp 38090 38132 38135
intro 38136
dne 38137
= 1022 1123
imp 38139 89
all 38140
imp 38141 89
imp 38142 1412
spec 38143 1 4725
+ 7198 4456
+ 12973 1022
= 38145 38146
imp 38147 89
all 38148
imp 38149 89
imp 38150 89
all 38151
imp 38152 89
imp 38153 1518
imp 1518 38153
imp 38155 89
imp 38154 38156
+ 1797 70
= 38158 1792
= 15926 1503
+ 25835 3176
+ 13279 910
= 38161 38162
imp 38163 89
all 38164
imp 38165 89
imp 38166 89
all 38167
imp 38168 89
= 1022 5
imp 38170 89
all 38171
imp 38172 89
imp 38169 38173
imp 38173 38169
imp 38175 89
imp 38174 38176
imp 38177 89
imp 38160 38178
+ 7198 1
= 38180 5
* 542 549
+ 38182 4549
= 38183 15746
imp 38184 89
all 38185
imp 38186 89
imp 38187 89
all 38188
imp 38189 89
= 910 5
imp 38191 89
all 38192
imp 38193 89
imp 38190 38194
imp 38194 38190
imp 38196 89
imp 38195 38197
imp 38198 89
imp 38181 38199
all 38200
= 3970 5
imp 38202 89
all 38203
imp 38204 89
imp 4779 38205
imp 38205 4779
imp 38207 89
imp 38206 38208
imp 38209 89
imp 120 38210
all 38211
all 38212
spec 1501 394 4725
spec 38213 1797 38214
spec 38201 1792 38215
spec 38179 70 38216
+ 1506 163
= 38218 1
* 17 128
* 127 8080
= 38221 268
refl 38220
law 38223
subst 38222 128 142 4725 38224
+ 15933 1797
= 1 38221
= 38221 1
* 17 7093
* 127 21864
= 38230 1
+ 70 1797
+ 163 1506
= 38233 15927
refl 38232
law 38235
subst 38234 70 15933 15974 38236
* 127 8
+ 163 268
= 38238 38239
spec 16026 1 16027
spec 38240 127 38241
subst 38231 38232 38226 38237 38242
spec 16035 1 16036
subst 38222 128 7093 38244 38224
subst 38228 38229 38226 38243 38245
subst 38227 38220 38226 38246 38224
+ 1797 15933
spec 15928 15933 15929
= 38218 15926
refl 38158
law 38251
subst 38250 70 15933 15974 38252
subst 38219 38248 38226 38249 38253
subst 38219 38226 38220 38247 38254
subst 38219 38220 1792 38225 38255
mp 38159 38217 38256
mp 38154 4725 4725
intro 38258
intro 38259
mp 38157 38257 38260
intro 38261
dne 38262
+ 13279 3176
= 38264 15481
imp 38265 89
all 38266
imp 38267 89
imp 38268 89
all 38269
imp 38270 89
= 4436 38162
imp 38272 89
all 38273
imp 38274 89
imp 38275 89
all 38276
imp 38277 89
imp 38271 38278
all 21707
spec 1398 394 4725
spec 38280 1792 38281
spec 38279 1797 38282
mp 15896 38283 4725
mp 38153 38263 38284
mp 1518 38144 38285
mp 1435 38138 38286
mp 38086 4725 38287
intro 38288
gen 38289
mp 38074 38079 38290
intro 38291
dne 38292
mp 37236 37237 38293
mp 1529 4725 38294
intro 38295
imp 37199 1435
imp 1435 37199
imp 38298 89
imp 38297 38299
+ 542 1378
= 37209 38301
imp 38302 89
all 38303
imp 38304 89
imp 38305 89
all 38306
imp 38307 89
imp 38308 1412
imp 1412 38308
imp 38310 89
imp 38309 38311
imp 38312 89
imp 32083 38313
+ 720 1095
= 38315 1451
imp 38316 89
all 38317
imp 38318 89
imp 38319 89
all 38320
imp 38321 89
imp 38322 1492
imp 1492 38322
imp 38324 89
imp 38323 38325
imp 38326 89
imp 30044 38327
all 38328
spec 38127 142 38128
spec 38329 127 38330
spec 38314 1 38331
mp 144 38332 4725
mp 38298 4725 4725
intro 38334
intro 38335
mp 38300 38333 38336
intro 38337
dne 38338
imp 15896 1518
imp 1518 15896
imp 38341 89
imp 38340 38342
+ 1792 70
= 38344 1797
= 16112 1506
+ 25835 910
= 38264 38347
imp 38348 89
all 38349
imp 38350 89
imp 38351 89
all 38352
imp 38353 89
imp 38354 38173
imp 38173 38354
imp 38356 89
imp 38355 38357
imp 38358 89
imp 38346 38359
+ 12973 1
= 38361 5
+ 13289 4549
= 38363 15746
imp 38364 89
all 38365
imp 38366 89
imp 38367 89
all 38368
imp 38369 89
imp 38370 38194
imp 38194 38370
imp 38372 89
imp 38371 38373
imp 38374 89
imp 38362 38375
all 38376
spec 38213 1792 38214
spec 38377 1797 38378
spec 38360 70 38379
+ 1503 163
= 38381 1
* 17 143
* 127 505
= 38384 268
refl 38383
law 38386
subst 38385 143 127 4725 38387
+ 15933 1792
= 1 38384
= 38384 1
* 17 16034
* 127 21871
= 38393 1
+ 70 1792
+ 163 1503
= 38396 16064
refl 38395
law 38398
subst 38397 70 15933 15974 38399
spec 38240 142 38241
subst 38394 38395 38389 38400 38401
spec 5806 1 5807
subst 38385 143 16034 38403 38387
subst 38391 38392 38389 38402 38404
subst 38390 38383 38389 38405 38387
+ 1792 15933
spec 16113 15933 16114
= 38381 16112
refl 38344
law 38410
subst 38409 70 15933 15974 38411
subst 38382 38407 38389 38408 38412
subst 38382 38389 38383 38406 38413
subst 38382 38383 1797 38388 38414
mp 38345 38380 38415
mp 38340 4725 4725
intro 38417
intro 38418
mp 38343 38416 38419
intro 38420
dne 38421
mp 15896 38422 4725
mp 1518 38144 38423
mp 1435 38339 38424
mp 37199 4725 38425
intro 38426
gen 38427
mp 146 4725 38428
intro 38429
dne 38430
mp 1529 4725 38431
intro 38432
mp 38071 38296 38433
intro 38434
dne 38435
intro 38436
intro 38437
gen 38438
gen 38439
gen 38440
gen 38441
gen 38442
mp 1536 38070 38443
intro 38444
intro 22185
mp 1493 4725 38446
mp 22137 4725 4725
intro 38448
intro 38449
mp 22139 22173 38450
intro 38451
dne 38452
mp 1492 38453 4725
subst 17929 25 5 4725 38454
intro 38455
mp 1494 38447 38456
intro 38457
intro 38458
gen 38459
gen 38460
gen 38461
gen 38462
mp 1502 38445 38463
intro 38464
+ 0 1378
= 1387 38466
imp 38467 89
all 38468
imp 38469 89
imp 38470 89
all 38471
imp 38472 89
+ 0 1077
= 4248 38474
imp 38475 89
all 38476
imp 38477 89
imp 38478 89
all 38479
imp 38480 89
imp 38481 1492
spec 1437 17 4725
spec 38482 1 38483
+ 1472 1123
+ 6202 1378
= 38485 38486
imp 38487 89
all 38488
imp 38489 89
imp 38490 89
all 38491
imp 38492 89
+ 1441 1095
+ 7100 1077
= 38494 38495
imp 38496 89
all 38497
imp 38498 89
imp 38499 89
all 38500
imp 38501 89
= 1569 38474
imp 38503 89
all 38504
imp 38505 89
imp 38506 89
all 38507
imp 38508 89
imp 38502 38509
+ 1439 1504
+ 1441 863
= 38511 38512
imp 38513 89
all 38514
imp 38515 89
imp 38516 89
all 38517
imp 38518 89
imp 38519 37313
all 38520
+ 1439 4456
+ 1441 1022
= 38522 38523
imp 38524 89
all 38525
imp 38526 89
imp 38527 89
all 38528
imp 38529 89
imp 38530 15832
all 38531
all 38532
spec 1462 17 4725
spec 38533 1 38534
spec 38521 0 38535
spec 38510 5 38536
+ 142 127
+ 38538 1095
= 38539 1570
imp 38540 89
all 38541
imp 38542 89
imp 38543 89
all 38544
imp 38545 89
+ 5 0
= 1 7100
add0 5
law 38549
refl 38547
law 38551
subst 38548 38547 5 38550 38552
refl 8
law 38554
spec 21919 8 21922
mp 1480 38556 4725
subst 21918 8 8 38555 38557
subst 38546 5 38547 38553 38558
mp 38493 38537 38559
mp 38473 38484 38560
intro 38561
mp 1481 4725 38562
= 38485 1388
imp 38564 89
all 38565
imp 38566 89
imp 38567 89
all 38568
imp 38569 89
+ 38538 1077
= 4248 38571
imp 38572 89
all 38573
imp 38574 89
imp 38575 89
all 38576
imp 38577 89
imp 38546 38578
spec 21920 8 21921
spec 38579 5 38580
+ 142 0
+ 38582 1077
= 4248 38583
imp 38584 89
all 38585
imp 38586 89
imp 38587 89
all 38588
imp 38589 89
imp 38509 38502
imp 37313 38519
all 38592
imp 15832 38530
all 38594
all 38595
spec 1467 17 4725
spec 38596 1 38597
spec 38593 0 38598
spec 38591 5 38599
imp 1492 38481
spec 1470 17 4725
spec 38601 1 38602
mp 1412 38603 4725
mp 38473 38600 38604
subst 38590 8 8 38555 38605
subst 38546 38547 5 38550 38606
mp 38570 38581 38607
intro 38608
mp 1482 38563 38609
intro 38610
gen 38611
gen 38612
gen 38613
mp 1488 38465 38614
intro 38615
= 1377 38466
imp 38617 89
all 38618
imp 38619 89
imp 38620 89
all 38621
imp 38622 89
+ 17 36423
= 38624 1424
imp 38625 89
all 38626
imp 38627 89
spec 38621 0 4725
= 19716 17806
spec 38626 1 4725
= 38624 1
+ 0 163
= 1 38633
= 38633 1
+ 0 15933
spec 3 15933 4725
= 38633 2
refl 17806
law 38639
subst 38638 70 15933 15974 38640
subst 38635 38636 15933 38637 38641
subst 38634 17806 15933 38642 38640
subst 35148 15933 17806 38643 15974
subst 1671 70 17806 38644 35162
= 38624 25
refl 19716
law 38647
subst 38646 19715 0 35156 38648
subst 38632 38547 5 38550 38649
subst 38632 5 17806 38645 38650
mp 38630 38631 38651
intro 38652
mp 38628 38629 38653
intro 38654
mp 38623 4725 38655
intro 38656
gen 38657
mp 1434 4725 38658
intro 38659
dne 38660
intro 38661
gen 38662
gen 38663
mp 1471 38616 38664
intro 38665
+ 8053 1504
+ 7351 863
= 38667 38668
imp 38669 89
all 38670
imp 38671 89
imp 38672 89
all 38673
imp 38674 89
+ 142 542
+ 38676 4456
+ 22042 1022
= 38677 38678
imp 38679 89
all 38680
imp 38681 89
imp 38682 89
all 38683
imp 38684 89
+ 8053 899
= 38686 38668
imp 38687 89
all 38688
imp 38689 89
spec 38683 5 4725
spec 38688 1 4725
= 38686 1
+ 17 1450
+ 127 15912
= 38695 1
+ 17 1451
+ 127 15916
= 38698 1
+ 7795 1441
+ 7351 1504
= 1 38701
= 38701 1
+ 1441 7795
+ 7351 3286
= 38705 1
+ 17 15984
+ 127 16019
+ 3286 128
= 38708 38709
spec 8064 7795 8065
spec 38710 127 38711
+ 17 16033
+ 142 3286
+ 127 38714
= 38715 128
refl 38713
law 38717
subst 38716 16033 15984 16037 38718
+ 127 143
= 22029 38720
spec 8083 127 8084
spec 38721 7795 38722
subst 38706 38713 38707 38719 38723
subst 38706 38707 38700 38712 38724
= 38701 22029
refl 1442
law 38727
subst 38726 1077 7795 15955 38728
subst 38703 38704 38700 38725 38729
subst 38702 1442 38700 38730 38728
= 38698 128
refl 38697
law 38733
subst 38732 1451 15984 16042 38734
subst 38699 38707 38700 38712 38735
subst 38699 38700 1442 38731 38736
= 38695 128
refl 38694
law 38739
subst 38738 1450 1451 4725 38740
subst 38696 38697 1442 38737 38741
+ 3566 1439
= 1 38695
+ 17 16056
+ 127 16093
+ 6880 128
= 38746 38747
spec 8064 3566 8065
spec 38748 142 38749
subst 38738 1450 16056 16107 38740
subst 38696 38745 38743 38750 38751
subst 38744 38694 38743 38752 38740
+ 1439 3566
+ 8053 6880
= 38755 1
+ 17 6285
+ 127 6881
= 38758 128
refl 38757
law 38760
subst 38759 6285 16056 16101 38761
spec 8079 3566 8085
subst 38756 38757 38745 38762 38763
subst 38756 38745 38743 38750 38764
= 38686 8077
refl 1440
law 38767
subst 38766 1095 3566 16103 38768
subst 38693 38754 38743 38765 38769
subst 38693 38743 38694 38753 38770
subst 38693 38694 1442 38742 38771
mp 1443 38692 38772
intro 38773
mp 38690 38691 38774
intro 38775
mp 38685 4725 38776
intro 38777
gen 38778
mp 1454 4725 38779
intro 38780
dne 38781
mp 38675 4725 38782
intro 38783
gen 38784
mp 1457 4725 38785
intro 38786
dne 38787
intro 38788
gen 38789
gen 38790
gen 38791
gen 38792
mp 1468 38666 38793
intro 38794
= 15912 3895
imp 38796 89
all 38797
imp 38798 89
spec 15775 5 4725
spec 38797 1 4725
= 38694 38697
+ 1 15912
+ 1 15916
= 38803 38804
= 15912 15916
imp 38805 38806
+ 1 37608
= 38808 13
= 37608 5
imp 38809 38810
all 38811
spec 46 1450 4725
spec 38812 1451 38813
spec 38807 17 38814
= 1 38698
subst 38816 38697 38700 38736 38734
subst 38703 38700 38697 38817 38730
subst 38693 1442 38697 38818 4725
= 1 38686
subst 38820 1440 38743 38770 38768
subst 38696 38743 1440 38821 38752
subst 38696 1440 38697 38819 38822
mp 38802 38815 38823
mp 1452 38801 38824
intro 38825
mp 38799 38800 38826
intro 38827
mp 15777 4725 38828
intro 38829
gen 38830
mp 1445 4725 38831
intro 38832
dne 38833
mp 3902 4725 38834
intro 38835
gen 38836
mp 1448 4725 38837
intro 38838
dne 38839
intro 38840
gen 38841
gen 38842
gen 38843
gen 38844
mp 1463 38795 38845
intro 38846
+ 127 161
= 1378 38848
imp 38849 89
all 38850
imp 38851 89
= 1378 161
imp 38853 89
all 38854
imp 38855 89
= 1077 8080
imp 38857 89
all 38858
imp 38859 89
= 1077 142
imp 38861 89
all 38862
imp 38863 89
imp 38860 38864
imp 22123 38865
= 863 18
imp 38867 89
all 38868
imp 38869 89
= 863 17
imp 38871 89
all 38872
imp 38873 89
imp 38870 38874
imp 22164 38875
all 38876
spec 1421 127 4725
spec 38877 17 38878
spec 38866 163 38879
= 163 163
spec 38854 5 4725
refl 163
law 38883
mp 38881 38882 38884
intro 38885
mp 38856 38880 38886
= 268 1423
spec 38850 1 4725
= 1123 1
= 1 38848
refl 1423
law 38892
subst 38891 1423 1424 4725 38893
+ 0 1123
= 1 38895
= 38895 1
+ 0 3781
spec 3 3781 4725
= 38895 2
refl 1424
law 38901
subst 38900 268 3781 7966 38902
subst 38897 38898 3781 38899 38903
subst 38896 1424 3781 38904 38902
subst 38890 3781 1424 38905 7966
subst 38890 1424 1423 38894 38906
mp 38888 38889 38907
intro 38908
mp 38852 38887 38909
mp 1594 4725 38910
intro 38911
gen 38912
mp 1427 4725 38913
intro 38914
dne 38915
mp 272 4725 38916
intro 38917
gen 38918
mp 1430 4725 38919
intro 38920
dne 38921
intro 38922
gen 38923
gen 38924
mp 1438 38847 38925
intro 38926
= 268 21932
imp 38928 89
all 38929
imp 38930 89
= 1378 18
imp 38932 89
all 38933
imp 38934 89
imp 38935 1492
imp 17766 38936
= 1077 18
imp 38938 89
all 38939
imp 38940 89
imp 38941 22123
imp 34367 38942
all 38943
spec 1416 17 4725
spec 38944 1 38945
spec 38937 5 38946
mp 1412 38947 4725
spec 21892 1 36530
subst 1492 8 13 38949 4725
mp 38931 38948 38950
intro 38951
intro 38952
gen 38953
gen 38954
gen 38955
mp 1422 38927 38956
intro 38957
= 1378 1472
imp 38959 89
all 38960
+ 38538 1
= 38962 142
imp 38963 89
all 38964
imp 38965 89
spec 102 142 4725
subst 22164 0 17 37070 38967
intro 38968
= 128 0
imp 38970 89
all 38971
imp 38972 89
spec 1403 17 4725
+ 0 142
= 22029 38975
imp 38976 89
all 38977
imp 38978 89
+ 0 5
= 8081 38980
imp 38981 89
all 38982
imp 38983 89
imp 38984 26643
+ 505 1
= 38986 18
imp 38987 89
all 38988
imp 38989 89
imp 38990 29978
all 38991
spec 181 17 4725
spec 38992 0 38993
spec 38985 127 38994
= 38962 38975
imp 38996 89
all 38997
imp 38998 89
= 22029 38538
imp 39000 89
all 39001
imp 39002 89
+ 394 142
= 22043 39004
imp 39005 89
all 39006
imp 39007 89
+ 39004 1
= 39009 5
imp 39010 89
all 39011
imp 39012 89
imp 39013 22055
imp 39008 39014
+ 0 127
spec 22069 1472 22070
spec 39015 39016 39017
= 1441 1472
= 7351 1
imp 39020 22055
spec 125 1441 4725
spec 39021 1472 39022
= 1 38538
spec 16035 17 16036
refl 1472
law 39026
subst 39024 1472 1441 39025 39027
mp 39019 39023 39028
mp 39003 39018 39029
= 143 38975
imp 39031 89
all 39032
imp 39033 89
= 39009 394
imp 39035 89
all 39036
imp 39037 89
imp 22084 39013
imp 39038 39039
+ 542 394
+ 39041 1
= 39042 17
imp 39043 89
all 39044
imp 39045 89
= 39042 5
imp 39047 89
all 39048
imp 39049 89
imp 123 39050
imp 39046 39051
all 39052
spec 140 1472 4725
spec 39053 127 39054
spec 39040 39016 39055
mp 38966 39056 4725
= 127 39016
imp 12722 22084
spec 125 127 4725
spec 39059 39016 39060
= 1 38975
spec 3 127 4725
refl 39016
law 39064
subst 39062 39016 127 39063 39065
mp 39058 39061 39066
mp 39034 39057 39067
mp 38999 39030 39068
mp 38979 38995 39069
mp 38973 38974 39070
mp 970 38969 39071
intro 39072
= 21336 142
imp 39074 89
all 39075
imp 39076 89
= 38962 1095
imp 39078 89
all 39079
imp 39080 89
= 39009 899
imp 39082 89
all 39083
imp 39084 89
+ 899 1
= 39086 5
imp 39087 89
all 39088
imp 39089 89
imp 39090 39013
imp 39085 39091
spec 39053 1378 39054
spec 39092 127 39093
= 1472 1378
= 38538 1
imp 39096 39013
spec 125 1472 4725
spec 39097 1378 39098
refl 1378
law 39100
subst 1096 1378 1472 4725 39101
mp 39095 39099 39102
mp 39081 39094 39103
= 36460 142
imp 39105 89
all 39106
imp 39107 89
= 21336 1011
imp 39109 89
all 39110
imp 39111 89
= 39086 1024
imp 39113 89
all 39114
imp 39115 89
+ 1024 1
= 39117 5
imp 39118 89
all 39119
imp 39120 89
imp 39121 39090
imp 39116 39122
+ 912 1
= 39124 17
imp 39125 89
all 39126
imp 39127 89
= 39124 5
imp 39129 89
all 39130
imp 39131 89
imp 123 39132
imp 39128 39133
all 39134
spec 140 1378 4725
spec 39135 1123 39136
spec 39123 127 39137
= 2296 542
imp 39139 89
all 39140
imp 39141 89
= 39086 1504
imp 39143 89
all 39144
imp 39145 89
imp 123 39146
imp 39142 39147
= 2174 549
imp 39149 89
all 39150
imp 39151 89
+ 3959 1
= 39153 4456
imp 39154 89
all 39155
imp 39156 89
imp 123 39157
imp 39152 39158
all 39159
= 5842 163
imp 39161 89
all 39162
imp 39163 89
imp 123 39164
imp 2360 39165
all 39166
all 39167
spec 172 142 4725
spec 39168 142 39169
spec 39160 1 39170
spec 39148 5 39171
spec 107 142 4725
mp 22094 39172 39173
imp 302 294
spec 221 5 4725
spec 39175 1 39176
mp 215 39177 4725
mp 219 39174 39178
mp 39112 39138 39179
= 1123 127
= 1011 1
imp 39182 39121
spec 125 1123 4725
spec 39183 127 39184
mp 39181 39185 4725
mp 39108 39180 39186
mp 39077 39104 39187
mp 38966 39073 39188
mp 35938 4725 39189
intro 39190
= 863 142
imp 39192 89
all 39193
imp 39194 89
spec 39193 1 4725
= 17890 38538
+ 1 1504
= 39198 16034
= 1504 142
imp 39199 39200
+ 1 3959
= 39202 13
= 3959 5
imp 39203 39204
all 39205
spec 46 1077 4725
spec 39206 127 39207
spec 39201 142 39208
= 3894 1
+ 1011 1077
+ 1024 1504
= 39212 1
* 394 25
* 542 150
= 39215 1
= 39215 863
refl 39214
law 39218
subst 39217 25 5 4725 39219
subst 39216 1095 38538 4725 39220
= 1 39215
* 542 128
+ 1024 863
= 39223 39224
* 549 8
+ 4456 1022
= 39226 39227
all 39228
spec 74 394 4725
spec 39229 17 39230
spec 39225 1 39231
subst 39222 39214 39211 39232 39219
subst 39213 39214 38538 39221 39233
= 3894 39198
refl 1011
law 39236
subst 21720 1011 142 4725 39237
refl 17890
law 39239
subst 39235 142 1011 39238 39240
subst 39210 39211 38538 39234 39241
mp 39197 39209 39242
mp 35935 39196 39243
intro 39244
mp 39195 4725 39245
intro 39246
gen 39247
mp 122 4725 39248
intro 39249
dne 39250
mp 35938 4725 39251
intro 39252
mp 215 39191 39253
intro 39254
dne 39255
mp 35938 4725 39256
intro 39257
gen 39258
mp 38961 4725 39259
intro 39260
dne 39261
mp 17766 4725 39262
intro 39263
gen 39264
mp 271 4725 39265
intro 39266
dne 39267
intro 39268
intro 39269
gen 39270
gen 39271
gen 39272
mp 1417 38958 39273
intro 39274
spec 229 1 4725
spec 228 0 39276
mp 1402 39277 4725
mp 112 39278 35140
intro 39279
gen 39280
mp 1404 39275 39281
intro 39282
spec 36288 1 4725
= 1379 1377
spec 17892 5 4725
+ 142 1011
= 1 39287
refl 1377
law 39289
subst 39288 1377 1379 4725 39290
mp 39285 39286 39291
intro 39292
mp 17894 39284 39293
intro 39294
mp 36290 4725 39295
intro 39296
gen 39297
mp 1382 4725 39298
intro 39299
dne 39300
mp 17897 4725 39301
intro 39302
gen 39303
mp 1385 4725 39304
intro 39305
dne 39306
intro 39307
gen 39308
gen 39309
gen 39310
mp 1399 39283 39311
intro 39312
imp 1981 89
all 39314
imp 39315 89
imp 1373 39316
all 39317
imp 1918 89
all 39319
imp 39320 89
ind 1373
spec 39319 51 4725
= 720 1177
imp 39324 89
all 39325
imp 39326 89
imp 39327 89
imp 1175 39328
imp 39329 89
imp 39330 1202
imp 39331 89
imp 39332 89
imp 499 39333
imp 39334 89
imp 39335 89
all 39336
imp 39337 89
imp 39338 89
all 39339
imp 39340 89
imp 1169 39341
all 39342
imp 39343 89
imp 1165 39344
imp 39345 89
imp 39346 89
imp 1165 39347
imp 39348 89
imp 39349 89
all 39350
imp 39351 89
imp 39352 89
all 39353
imp 39354 89
spec 1228 5 4725
spec 39355 1 39356
mp 1227 39323 39357
intro 39358
mp 39321 39322 39359
imp 33997 89
all 39361
imp 39362 89
imp 654 89
all 39364
spec 22373 5 22379
imp 30428 2023
all 39367
imp 39368 89
imp 16403 39369
imp 39370 89
imp 39371 89
imp 1165 39372
imp 39373 89
imp 39374 89
all 39375
imp 39376 89
imp 39377 89
all 39378
imp 39379 89
imp 39380 89
all 39381
imp 39382 89
spec 39381 59 4725
= 4055 1983
imp 39385 89
all 39386
imp 39387 89
+ 1988 394
= 17 39389
imp 39390 89
all 39391
imp 39392 89
imp 39393 89
imp 39388 39394
imp 39395 89
imp 39396 2026
imp 39397 89
imp 39398 89
imp 1165 39399
imp 39400 89
imp 39401 89
all 39402
imp 39403 89
imp 39404 89
all 39405
imp 39406 89
= 4308 16366
imp 39408 89
all 39409
imp 39410 89
+ 16371 865
= 17 39412
imp 39413 89
all 39414
imp 39415 89
imp 39416 89
imp 39411 39417
imp 39418 89
imp 39419 39369
imp 39420 89
imp 39421 89
imp 1165 39422
imp 39423 89
imp 39424 89
all 39425
imp 39426 89
imp 39427 89
all 39428
imp 39429 89
imp 2052 39430
imp 39407 39431
= 1288 12374
imp 39433 89
all 39434
imp 39435 89
+ 12379 1286
= 17 39437
imp 39438 89
all 39439
imp 39440 89
imp 39441 89
imp 39436 39442
imp 39443 89
imp 39444 12444
imp 39445 89
imp 39446 89
imp 1165 39447
imp 39448 89
imp 39449 89
all 39450
imp 39451 89
imp 39452 89
all 39453
imp 39454 89
imp 30780 39455
imp 4159 39456
all 39457
imp 862 2859
all 39459
imp 39460 89
imp 1244 39461
imp 39462 89
imp 39463 89
imp 1165 39464
imp 39465 89
imp 39466 89
all 39467
imp 39468 89
imp 39469 89
all 39470
imp 39471 89
imp 1309 2859
all 39473
imp 39474 89
imp 1304 39475
imp 39476 89
imp 39477 89
imp 1165 39478
imp 39479 89
imp 39480 89
all 39481
imp 39482 89
imp 39483 89
all 39484
imp 39485 89
imp 1893 39486
imp 39472 39487
all 39488
all 39489
= 2922 1253
imp 39491 89
all 39492
imp 39493 89
imp 39494 89
imp 1250 39495
imp 39496 89
imp 39497 1202
imp 39498 89
imp 39499 89
imp 499 39500
imp 39501 89
imp 39502 89
all 39503
imp 39504 89
imp 39505 89
all 39506
imp 39507 89
imp 862 39508
all 39509
imp 39510 89
imp 1244 39511
imp 39512 89
imp 39513 89
imp 1165 39514
imp 39515 89
imp 39516 89
all 39517
imp 39518 89
imp 39519 89
all 39520
imp 39521 89
= 753 647
imp 39523 89
all 39524
imp 39525 89
imp 39526 89
imp 646 39527
imp 39528 89
imp 1309 39508
all 39530
imp 39531 89
imp 1304 39532
imp 39533 89
imp 39534 89
imp 1165 39535
imp 39536 89
imp 39537 89
all 39538
imp 39539 89
imp 39540 89
all 39541
imp 39542 89
imp 39529 39543
imp 39522 39544
all 39545
all 39546
all 39547
spec 1329 142 4725
spec 39548 127 39549
spec 39490 17 39550
spec 39458 5 39551
spec 39432 1 39552
mp 1285 39553 4725
mp 654 39554 4725
mp 1323 39384 39555
intro 39556
mp 39383 4725 39557
intro 39558
gen 39559
mp 39365 39366 39560
intro 39561
dne 39562
mp 39363 4725 39563
intro 39564
gen 39565
mp 1372 4725 39566
intro 39567
dne 39568
intro 39569
gen 39570
mp 39318 39360 39571
gen 39572
gen 39573
mp 1376 39313 39574
intro 39575
s 3711
+ 39577 1
= 39578 16366
imp 39579 89
all 39580
imp 39581 89
+ 16371 3711
= 17 39583
imp 39584 89
all 39585
imp 39586 89
imp 39587 89
imp 39582 39588
imp 39589 89
imp 39590 39369
imp 39591 89
imp 39592 89
imp 1165 39593
imp 39594 89
imp 39595 89
all 39596
imp 39597 89
imp 39598 89
all 39599
imp 39600 89
s 13495
+ 39602 1
= 39603 12374
imp 39604 89
all 39605
imp 39606 89
+ 12379 13495
= 17 39608
imp 39609 89
all 39610
imp 39611 89
imp 39612 89
imp 39607 39613
imp 39614 89
imp 39615 12444
imp 39616 89
imp 39617 89
imp 1165 39618
imp 39619 89
imp 39620 89
all 39621
imp 39622 89
imp 39623 89
all 39624
imp 39625 89
imp 12368 18077
all 39627
all 39628
imp 39629 89
imp 39615 39630
imp 39631 89
imp 39632 89
all 39633
imp 39634 89
imp 39635 89
all 39636
= 695 14756
imp 39638 89
all 39639
imp 39640 89
+ 14761 127
= 17 39642
imp 39643 89
all 39644
imp 39645 89
imp 39646 89
imp 39641 39647
imp 39648 89
imp 14750 18089
all 39650
all 39651
imp 39652 89
imp 39649 39653
imp 39654 89
imp 39655 89
all 39656
imp 39657 89
imp 39658 89
all 39659
imp 39660 89
spec 743 591 18125
spec 39661 378 39662
s 14006
+ 39664 1
= 39665 14756
imp 39666 89
all 39667
imp 39668 89
+ 14761 14006
= 17 39670
imp 39671 89
all 39672
imp 39673 89
imp 39674 89
imp 39669 39675
imp 39676 89
imp 30499 2859
all 39678
imp 39679 89
imp 39677 39680
imp 39681 89
imp 39682 89
imp 1165 39683
imp 39684 89
imp 39685 89
all 39686
imp 39687 89
imp 39688 89
all 39689
imp 39690 89
s 15172
+ 39692 1
= 39693 13025
imp 39694 89
all 39695
imp 39696 89
+ 13030 15172
= 17 39698
imp 39699 89
all 39700
imp 39701 89
imp 39702 89
imp 39697 39703
imp 39704 89
imp 13042 4093
all 39706
imp 39707 89
imp 39705 39708
imp 39709 89
imp 39710 89
imp 1165 39711
imp 39712 89
imp 39713 89
all 39714
imp 39715 89
imp 39716 89
all 39717
imp 39718 89
= 127 39670
imp 39720 89
all 39721
imp 39722 89
imp 39723 89
imp 39669 39724
imp 39725 89
= 542 1194
imp 39727 89
all 39728
imp 39729 89
imp 39730 89
imp 1192 39731
imp 39732 89
imp 39733 89
imp 2848 39734
imp 39735 89
imp 39736 89
imp 20661 39737
imp 39738 89
imp 39739 89
all 39740
imp 39741 89
imp 39742 89
all 39743
imp 39744 89
imp 30499 39745
all 39746
imp 39747 89
imp 39726 39748
imp 39749 89
imp 39750 89
imp 18189 39751
imp 39752 89
imp 39753 89
all 39754
imp 39755 89
spec 39717 5 4725
spec 39754 1 4725
= 246 4590
imp 39759 89
all 39760
imp 39761 89
imp 39762 18269
spec 39628 0 4725
spec 39763 51 39764
spec 250 542 4725
mp 18241 39765 39766
mp 18233 39767 4725
mp 1165 4725 39768
mp 39615 4725 4725
imp 5882 89
imp 4134 34802
imp 39772 89
imp 39773 89
imp 3015 39774
imp 39775 89
imp 39776 89
all 39777
imp 39778 89
imp 39779 89
all 39780
imp 2848 34840
imp 39782 89
imp 39783 89
imp 9413 39784
imp 39785 89
imp 39786 89
all 39787
imp 39788 89
imp 39789 89
all 39790
imp 39791 89
imp 3969 39792
spec 39793 1 4725
mp 909 39794 4725
= 184 2039
imp 39796 89
all 39797
imp 39798 89
+ 2044 17
= 542 39800
imp 39801 89
all 39802
imp 39803 89
imp 39804 89
imp 39799 39805
imp 39806 89
* 1948 394
s 39808
= 1185 39809
imp 39810 89
all 39811
imp 39812 89
* 1 39809
+ 39814 69
= 542 39815
imp 39816 89
all 39817
imp 39818 89
imp 39819 89
imp 39813 39820
imp 39821 89
imp 39822 89
imp 30879 39823
imp 39824 89
imp 39825 89
imp 39807 39826
imp 39827 89
imp 39828 89
all 39829
imp 39830 89
imp 39831 89
all 39832
imp 39833 89
= 184 21091
imp 39835 89
all 39836
imp 39837 89
+ 21096 17
= 549 39839
imp 39840 89
all 39841
imp 39842 89
imp 39843 89
imp 39838 39844
imp 39845 89
* 1289 542
s 39847
= 1185 39848
imp 39849 89
all 39850
imp 39851 89
* 1 39848
+ 39853 69
= 549 39854
imp 39855 89
all 39856
imp 39857 89
imp 39858 89
imp 39852 39859
imp 39860 89
imp 39861 89
imp 30906 39862
imp 39863 89
imp 39864 89
imp 39846 39865
imp 39866 89
imp 39867 89
all 39868
imp 39869 89
imp 39870 89
all 39871
imp 39872 89
s 163
+ 39874 1
= 39875 39809
imp 39876 89
all 39877
imp 39878 89
+ 39814 163
= 542 39880
imp 39881 89
all 39882
imp 39883 89
imp 39884 89
imp 39879 39885
imp 39886 89
imp 39887 89
imp 30879 39888
imp 39889 89
imp 39890 89
imp 2647 39891
imp 39892 89
imp 39893 89
all 39894
imp 39895 89
spec 39871 5 4725
spec 39894 1 4725
imp 20809 2052
imp 31495 39899
imp 14844 763
all 39901
spec 39902 17 4725
spec 39900 5 39903
mp 26287 39904 4725
mp 3015 39905 4725
mp 499 4725 39906
mp 4134 4725 4725
= 3531 4592
imp 39909 89
all 39910
imp 39911 89
= 16591 2811
imp 39913 89
all 39914
imp 39915 89
* 1948 549
s 39917
= 7 39918
imp 39919 89
all 39920
imp 39921 89
* 1 39918
+ 39923 5
= 720 39924
imp 39925 89
all 39926
imp 39927 89
imp 39928 89
imp 39922 39929
imp 39930 89
= 7 39809
imp 39932 89
all 39933
imp 39934 89
+ 39814 5
= 542 39936
imp 39937 89
all 39938
imp 39939 89
imp 39940 89
imp 39935 39941
imp 39942 89
imp 39931 39943
imp 39916 39944
spec 39902 183 4725
spec 39945 59 39946
spec 32431 753 32432
mp 22687 39948 4725
mp 39912 39947 39949
mp 34801 39950 4725
mp 1201 39908 39951
intro 39952
mp 4136 39907 39953
intro 39954
mp 4139 39898 39955
intro 39956
mp 39896 39897 39957
intro 39958
intro 39959
mp 34801 4725 4725
intro 39961
intro 39962
mp 39772 4725 39963
intro 39964
dne 39965
mp 34801 39960 39966
intro 39967
intro 39908
intro 39969
mp 39772 4725 39970
intro 39971
dne 39972
mp 4134 39968 39973
intro 39974
mp 39773 4725 4725
intro 39976
intro 39977
mp 39775 4725 39978
intro 39979
dne 39980
mp 39773 39975 39981
intro 39982
mp 3015 4725 4725
intro 39984
intro 39985
mp 39775 4725 39986
intro 39987
dne 39988
mp 3015 39983 39989
intro 39990
mp 39776 39991 4725
mp 39873 4725 39992
intro 39993
gen 39994
mp 39778 4725 39995
intro 39996
dne 39997
mp 39834 4725 39998
intro 39999
gen 40000
mp 39781 39795 40001
intro 40002
dne 40003
intro 40004
= 8 720
imp 40006 89
all 40007
imp 40008 89
spec 225 1 4725
spec 224 549 40010
spec 281 549 25963
mp 12415 40012 4725
mp 40009 40011 40013
mp 39771 40014 4725
mp 909 40005 40015
mp 4145 4725 40016
intro 40017
= 1185 17199
imp 40019 89
all 40020
imp 40021 89
+ 17204 69
= 542 40023
imp 40024 89
all 40025
imp 40026 89
imp 40027 89
imp 40022 40028
imp 40029 89
imp 40030 89
imp 2848 40031
imp 40032 89
imp 40033 89
imp 17375 40034
imp 40035 89
imp 40036 89
all 40037
imp 40038 89
imp 40039 89
all 40040
imp 40041 89
subst 792 1 549 4725 7516
* 2711 127
s 40044
= 4591 40045
imp 40046 89
all 40047
imp 40048 89
* 1 40045
+ 40050 720
= 142 40051
imp 40052 89
all 40053
imp 40054 89
imp 40055 89
imp 40049 40056
imp 40057 89
* 2711 1251
s 40059
= 7 40060
imp 40061 89
all 40062
imp 40063 89
* 1 40060
+ 40065 5
= 2003 40066
imp 40067 89
all 40068
imp 40069 89
imp 40070 89
imp 40064 40071
imp 40072 89
s 3176
+ 40074 1
* 13023 127
s 40076
= 40075 40077
imp 40078 89
all 40079
imp 40080 89
* 1 40077
+ 40082 3176
= 142 40083
imp 40084 89
all 40085
imp 40086 89
imp 40087 89
imp 40081 40088
imp 40089 89
imp 40090 89
imp 40073 40091
imp 40092 89
imp 40093 89
imp 40058 40094
imp 40095 89
imp 40096 89
all 40097
imp 40098 89
= 184 22355
imp 40100 89
all 40101
imp 40102 89
+ 22360 17
= 394 40104
imp 40105 89
all 40106
imp 40107 89
imp 40108 89
imp 40103 40109
imp 40110 89
* 4592 2003
s 40112
= 7 40113
imp 40114 89
all 40115
imp 40116 89
* 1 40113
+ 40118 5
= 2800 40119
imp 40120 89
all 40121
imp 40122 89
imp 40123 89
imp 40117 40124
imp 40125 89
* 13057 142
s 40127
= 1185 40128
imp 40129 89
all 40130
imp 40131 89
* 1 40128
+ 40133 69
= 394 40134
imp 40135 89
all 40136
imp 40137 89
imp 40138 89
imp 40132 40139
imp 40140 89
imp 40141 89
imp 40126 40142
imp 40143 89
imp 40144 89
imp 40111 40145
imp 40146 89
imp 40147 89
all 40148
imp 40149 89
imp 40150 89
spec 40151 542 4725
* 4590 17
s 40153
= 5013 40154
imp 40155 89
all 40156
imp 40157 89
* 1 40154
+ 40159 549
= 127 40160
imp 40161 89
all 40162
imp 40163 89
imp 40164 89
imp 40158 40165
imp 40166 89
= 4027 34685
imp 40168 89
all 40169
imp 40170 89
+ 34690 542
= 1251 40172
imp 40173 89
all 40174
imp 40175 89
imp 40176 89
imp 40171 40177
imp 40178 89
* 14754 17
s 40180
= 39665 40181
imp 40182 89
all 40183
imp 40184 89
* 1 40181
+ 40186 14006
= 127 40187
imp 40188 89
all 40189
imp 40190 89
imp 40191 89
imp 40185 40192
imp 40193 89
imp 40194 89
imp 40179 40195
imp 40196 89
imp 40197 89
imp 40167 40198
imp 40199 89
spec 40097 394 4725
* 4590 142
s 40202
= 5013 40203
imp 40204 89
all 40205
imp 40206 89
* 1 40203
+ 40208 549
= 394 40209
imp 40210 89
all 40211
imp 40212 89
imp 40213 89
imp 40207 40214
imp 40215 89
* 2711 394
s 40217
= 7 40218
imp 40219 89
all 40220
imp 40221 89
* 1 40218
+ 40223 5
= 542 40224
imp 40225 89
all 40226
imp 40227 89
imp 40228 89
imp 40222 40229
imp 40230 89
= 7 40045
imp 40232 89
all 40233
imp 40234 89
+ 40050 5
= 142 40236
imp 40237 89
all 40238
imp 40239 89
imp 40240 89
imp 40235 40241
imp 40242 89
imp 40231 40243
imp 18650 40244
imp 558 777
imp 14750 40246
all 40247
spec 40248 549 4725
spec 40245 542 40249
mp 18646 40250 18670
mp 40216 40251 4725
mp 40167 4725 40252
mp 40179 4725 4725
mp 40194 40254 4725
intro 40255
mp 40197 40253 40256
intro 40257
mp 40200 40201 40258
intro 40259
mp 40099 40152 40260
intro 40261
subst 40042 549 1 40043 40262
mp 4145 4725 40263
intro 40264
mp 39771 40018 40265
intro 40266
dne 40267
intro 40268
gen 40269
mp 12443 39770 40270
intro 40271
mp 39617 39769 40272
intro 40273
mp 39620 39758 40274
intro 40275
mp 39756 39757 40276
intro 40277
intro 40278
mp 39629 4725 4725
intro 40280
intro 40281
mp 39631 4725 40282
intro 40283
dne 40284
mp 39629 40279 40285
intro 40286
intro 39770
intro 40288
mp 39631 4725 40289
intro 40290
dne 40291
mp 39615 40287 40292
intro 40293
mp 39632 40294 4725
mp 39719 4725 40295
intro 40296
gen 40297
mp 39634 4725 40298
intro 40299
dne 40300
mp 39691 4725 40301
intro 40302
gen 40303
mp 39637 39663 40304
intro 40305
dne 40306
intro 40307
mp 1273 4725 4725
intro 40309
intro 40310
mp 1275 4725 40311
intro 40312
dne 40313
mp 1273 40308 40314
intro 40315
mp 1244 4725 4725
intro 40317
intro 40318
mp 1275 4725 40319
intro 40320
dne 40321
mp 1244 40316 40322
intro 40323
mp 1276 4725 4725
intro 40325
intro 40326
mp 1278 4725 40327
intro 40328
dne 40329
mp 1276 40324 40330
intro 40331
mp 1278 4725 17487
intro 40333
dne 40334
mp 1165 40332 40335
intro 40336
mp 1279 40337 4725
mp 39626 4725 40338
intro 40339
gen 40340
mp 1281 4725 40341
intro 40342
dne 40343
mp 39601 4725 40344
intro 40345
gen 40346
mp 1284 4725 40347
intro 40348
dne 40349
intro 40350
intro 40351
gen 40352
gen 40353
gen 40354
gen 40355
gen 40356
mp 1330 39576 40357
intro 40358
= 51 492
imp 40360 89
all 40361
imp 40362 89
imp 40363 89
imp 490 40364
imp 40365 89
= 51 1194
imp 40367 89
all 40368
imp 40369 89
imp 40370 89
imp 1192 40371
imp 40372 89
imp 40373 89
imp 17197 40374
imp 40375 89
imp 40376 89
imp 40366 40377
imp 40378 89
imp 40379 89
all 40380
imp 40381 89
imp 40382 89
all 40383
imp 40384 89
imp 1169 40385
all 40386
imp 40387 89
imp 18794 40388
imp 40389 89
imp 40390 89
imp 18794 40391
imp 40392 89
imp 40393 89
all 40394
imp 40395 89
spec 1225 51 4725
* 313 51
s 40398
= 184 40399
imp 40400 89
all 40401
imp 40402 89
* 1 40399
+ 40404 17
= 51 40405
imp 40406 89
all 40407
imp 40408 89
imp 40409 89
imp 40403 40410
imp 40411 89
* 1186 51
s 40413
= 1185 40414
imp 40415 89
all 40416
imp 40417 89
* 1 40414
+ 40419 69
= 51 40420
imp 40421 89
all 40422
imp 40423 89
imp 40424 89
imp 40418 40425
imp 40426 89
imp 40427 89
imp 654 40428
imp 40429 89
imp 40430 89
imp 40412 40431
imp 40432 89
imp 40433 89
all 40434
imp 40435 89
imp 40436 89
all 40437
imp 40438 89
imp 1169 40439
all 40440
imp 40441 89
imp 18843 40442
imp 40443 89
imp 40444 89
imp 18843 40445
imp 40446 89
spec 40394 51 4725
= 1149 18830
= 1149 1
= 1150 5
imp 40451 89
all 40452
imp 40453 89
imp 40450 40454
spec 125 1149 4725
spec 40455 18830 40456
subst 40450 18891 18830 18915 18909
mp 40449 40457 40458
mp 18834 4725 40459
mp 18840 40460 18953
intro 40461
mp 18843 4725 40462
imp 112 201
imp 3285 40464
spec 21939 0 21940
spec 40465 1 40466
mp 1169 40467 4725
mp 112 40468 35140
mp 195 32548 40469
intro 40470
dne 40471
intro 40472
gen 40473
mp 40441 40463 40474
intro 40475
mp 40444 40463 40476
intro 40477
mp 40447 40448 40478
intro 40479
mp 40396 40397 40480
intro 40481
gen 40482
gen 40483
mp 1229 40359 40484
intro 40485
imp 3686 89
all 40487
imp 40488 89
imp 453 40489
all 40490
imp 852 1067
= 864 161
imp 40493 89
all 40494
imp 40495 89
imp 40496 89
imp 862 40497
imp 40498 89
imp 858 40499
imp 40500 89
imp 40492 40501
imp 40502 89
imp 40503 89
all 40504
imp 40505 89
imp 409 40506
all 40507
imp 898 1096
= 911 899
imp 40510 89
all 40511
imp 40512 89
imp 40513 89
imp 909 40514
imp 40515 89
imp 905 40516
imp 40517 89
imp 40509 40518
imp 40519 89
imp 355 40520
imp 541 40521
all 40522
all 40523
imp 40524 89
all 40525
imp 40526 89
imp 40527 89
all 40528
imp 40529 89
imp 40508 40530
all 40531
spec 1121 5 4725
spec 40532 1 40533
spec 1119 5 40534
imp 990 17642
= 993 1286
imp 40537 89
all 40538
imp 40539 89
imp 40540 89
imp 409 40541
imp 40542 89
imp 255 40543
imp 40544 89
imp 40536 40545
imp 40546 89
imp 40547 89
all 40548
imp 40549 89
spec 1008 59 4725
spec 40550 17 40551
imp 17654 89
all 40553
imp 40554 89
spec 40553 1 4725
mp 3686 40556 4725
intro 40557
mp 40555 4725 40558
intro 40559
gen 40560
mp 40488 40552 40561
intro 40562
dne 40563
intro 40564
gen 40565
mp 40491 40535 40566
gen 40567
gen 40568
mp 1148 40486 40569
intro 40570
imp 32418 1092
all 40572
imp 2524 1109
all 40574
all 40575
imp 40576 89
all 40577
imp 40578 89
imp 40579 89
all 40580
imp 40581 89
imp 40573 40582
imp 1119 40583
all 40584
imp 1169 40489
all 40586
imp 3285 1137
all 40588
all 40589
imp 40590 89
all 40591
imp 40592 89
imp 40593 89
all 40594
imp 40595 89
imp 40587 40596
ind 1119
imp 19750 1089
imp 3285 40599
all 40600
all 40601
imp 40602 89
all 40603
imp 40604 89
spec 40594 0 4725
imp 19813 3686
imp 3285 40607
all 40608
all 40609
spec 40603 0 4725
mp 40610 40611 18983
intro 40612
mp 40605 40606 40613
intro 40614
intro 40615
mp 40597 40598 40616
imp 1136 89
all 40618
imp 40619 89
imp 317 40620
spec 40621 1 4725
mp 32418 40622 32704
intro 40623
gen 40624
mp 1094 4725 40625
imp 355 15563
imp 2536 40627
all 40628
all 40629
imp 40630 89
all 40631
imp 40632 89
imp 40633 89
all 40634
imp 40635 89
imp 355 21782
imp 3814 40637
all 40638
all 40639
imp 40640 89
all 40641
imp 40642 89
imp 40643 89
all 40644
imp 40645 89
imp 3722 89
all 40647
imp 1108 89
all 40649
imp 40650 89
imp 32778 40651
spec 40652 17 4725
mp 32774 40653 32784
imp 16360 3197
all 40655
all 40656
imp 40657 89
all 40658
imp 40659 89
imp 40660 89
all 40661
imp 40662 89
= 1 4549
imp 3217 40664
* 1251 17
= 3225 40666
imp 40667 89
all 40668
imp 40669 89
imp 40670 89
imp 3045 40671
imp 40672 89
imp 3223 40673
imp 40674 89
imp 40665 40675
imp 40676 89
imp 355 40677
imp 12368 40678
all 40679
all 40680
imp 40681 89
all 40682
imp 40683 89
imp 40684 89
all 40685
imp 40686 89
imp 14750 8773
all 40688
all 40689
imp 40690 89
all 40691
imp 40692 89
imp 40693 89
all 40694
imp 40695 89
imp 17078 40677
imp 12368 40697
all 40698
all 40699
imp 40700 89
all 40701
imp 40702 89
spec 40694 5 4725
spec 40701 1 4725
imp 1893 3237
imp 18350 40706
imp 762 8772
imp 3174 40708
all 40709
spec 40710 5 4725
spec 40707 1 40711
mp 2610 40712 4725
mp 558 40713 33025
intro 40714
mp 2610 40715 18490
mp 3196 4725 40716
intro 40717
imp 3217 23588
= 21236 4770
imp 40720 89
all 40721
imp 40722 89
imp 40723 89
imp 3041 40724
imp 40725 89
imp 3223 40726
imp 40727 89
imp 40719 40728
imp 40729 89
* 753 720
= 1 40731
imp 3217 40732
* 1251 753
= 3225 40734
imp 40735 89
all 40736
imp 40737 89
imp 40738 89
imp 3045 40739
imp 40740 89
imp 3223 40741
imp 40742 89
imp 40733 40743
imp 40744 89
subst 40745 142 1 33100 4725
subst 40730 549 5 18512 40746
mp 3196 4725 40747
intro 40748
mp 18278 40718 40749
intro 40750
dne 40751
intro 40752
intro 40753
gen 40754
gen 40755
mp 40657 40705 40756
intro 40757
mp 40703 40704 40758
intro 40759
intro 40760
mp 32809 40761 33122
intro 40762
mp 4190 40763 33130
intro 40764
mp 32812 40765 4725
mp 40696 4725 40766
intro 40767
gen 40768
mp 32814 4725 40769
intro 40770
dne 40771
mp 40687 4725 40772
intro 40773
gen 40774
mp 32817 32869 40775
intro 40776
dne 40777
mp 40663 4725 40778
intro 40779
gen 40780
mp 40648 40654 40781
intro 40782
dne 40783
mp 40646 4725 40784
intro 40785
gen 40786
mp 1114 4725 40787
intro 40788
dne 40789
mp 40636 4725 40790
intro 40791
gen 40792
mp 1117 40626 40793
intro 40794
dne 40795
intro 40796
intro 40797
gen 40798
mp 40585 40617 40799
gen 40800
gen 40801
mp 1122 40571 40802
intro 40803
imp 2123 119
imp 2123 89
imp 40806 882
imp 40807 89
imp 40805 40808
imp 40809 89
imp 40810 89
imp 17654 40811
imp 40812 89
imp 40813 89
all 40814
imp 40815 89
imp 40816 89
all 40817
imp 40818 89
imp 453 40819
all 40820
imp 1010 853
= 1023 865
imp 40823 89
all 40824
imp 40825 89
imp 40826 89
imp 1021 40827
imp 40828 89
imp 1017 40829
imp 40830 89
imp 40822 40831
imp 40832 89
imp 40833 1048
imp 40834 89
imp 40835 89
all 40836
imp 40837 89
imp 40838 89
all 40839
imp 40840 89
imp 409 40841
all 40842
imp 3958 900
= 3971 912
imp 40845 89
all 40846
imp 40847 89
imp 40848 89
imp 3969 40849
imp 40850 89
imp 3965 40851
imp 40852 89
imp 40844 40853
imp 40854 89
imp 40855 3996
imp 40856 89
imp 40857 89
all 40858
imp 40859 89
imp 355 40860
imp 541 40861
all 40862
all 40863
imp 40864 89
all 40865
imp 40866 89
imp 40867 89
all 40868
imp 40869 89
imp 40843 40870
all 40871
spec 954 5 4725
spec 40872 1 40873
spec 952 5 40874
imp 3727 89
all 40876
imp 40877 89
imp 840 89
all 40879
imp 1851 89
imp 40880 89
= 51 1
imp 1851 40883
= 51 51
imp 40881 40885
imp 40886 89
imp 40884 40887
imp 40888 89
spec 40879 51 4725
mp 1851 4725 4725
intro 40891
dne 40892
intro 40893
mp 40884 4725 40894
intro 8467
mp 40886 40895 40896
intro 40897
mp 40889 40890 40898
intro 40899
mp 40882 4725 40900
intro 40901
imp 1851 32591
imp 40881 788
imp 40904 89
imp 40903 40905
imp 40906 89
spec 40879 1 4725
mp 40903 4725 32599
mp 40904 40909 40894
intro 40910
mp 40907 40908 40911
intro 40912
mp 40882 4725 40913
intro 40914
mp 40881 40902 40915
intro 40916
dne 40917
imp 15541 1048
imp 40919 89
imp 40920 89
all 40921
imp 40922 89
imp 40923 89
all 40924
imp 40925 89
spec 40924 1 4725
= 5 378
imp 1066 40928
+ 1077 17
= 40930 1286
imp 40931 89
all 40932
imp 40933 89
imp 40934 89
imp 541 40935
imp 40936 89
imp 1072 40937
imp 40938 89
imp 40929 40939
imp 40940 89
imp 40941 40879
imp 40942 89
spec 3725 5 4725
mp 40941 4725 4725
mp 840 40945 4725
intro 40946
mp 40943 40944 40947
intro 40948
mp 3727 40927 40949
intro 40950
mp 40926 4725 40951
intro 40952
gen 40953
mp 40880 40918 40954
intro 40955
dne 40956
mp 40878 4725 40957
intro 40958
gen 40959
mp 40488 40552 40960
intro 40961
dne 40962
intro 40963
gen 40964
mp 40821 40875 40965
gen 40966
gen 40967
mp 1065 40804 40968
intro 40969
imp 984 89
all 40971
imp 40972 89
imp 36456 89
all 40974
imp 40975 89
spec 40974 1 4725
imp 1633 36456
imp 1669 36483
all 40979
imp 36577 36509
all 40981
all 40982
spec 988 127 4725
spec 40983 17 40984
spec 40980 5 40985
spec 40978 1 40986
mp 960 40987 4725
mp 984 40977 40988
intro 40989
mp 40976 4725 40990
intro 40991
gen 40992
mp 962 4725 40993
intro 40994
dne 40995
mp 40973 4725 40996
intro 40997
gen 40998
mp 965 36978 40999
intro 41000
dne 41001
mp 1007 4725 41002
intro 41003
imp 206 28678
+ 59 17
= 41006 17
imp 41007 89
all 41008
imp 41009 89
imp 41010 89
imp 201 41011
imp 41012 89
imp 259 41013
imp 41014 89
imp 41005 41015
imp 41016 89
spec 1005 5 4725
mp 41005 4725 28715
mp 41014 41019 37043
intro 41020
mp 41017 41018 41021
intro 41022
mp 1007 4725 41023
intro 41024
mp 207 41004 41025
intro 41026
dne 41027
gen 41028
gen 41029
mp 1009 40970 41030
intro 41031
mp 972 4725 37074
mp 453 4725 37067
spec 975 5 4725
mp 959 4725 36592
intro 41036
dne 41037
mp 957 41035 41038
intro 41039
mp 977 41034 41040
intro 41041
intro 41042
mp 981 41033 41043
intro 41044
intro 41045
gen 41046
gen 41047
gen 41048
gen 41049
mp 989 41032 41050
intro 41051
mp 259 32510 4725
imp 36385 89
all 41054
imp 41055 89
imp 36398 89
all 41057
imp 41058 89
+ 36790 5
= 41060 142
imp 41061 89
all 41062
imp 41063 89
imp 41064 89
imp 32418 41065
imp 41066 89
imp 41067 89
all 41068
spec 330 1 4725
spec 329 17 41070
+ 5770 1
= 41072 394
imp 41073 89
imp 32778 41074
imp 41075 89
imp 41076 89
all 41077
imp 41078 89
imp 41079 89
all 41080
imp 41081 89
+ 598 1
= 41083 542
imp 41084 89
imp 1967 41085
imp 41086 89
imp 41087 89
all 41088
imp 41089 89
imp 41090 89
all 41091
imp 41092 89
spec 41091 1 4725
imp 616 41062
imp 41095 89
spec 41077 5 4725
mp 616 4725 4725
mp 41061 41098 4725
intro 41099
mp 41096 41097 41100
intro 41101
mp 41079 41094 41102
intro 41103
mp 41093 4725 41104
intro 41105
gen 41106
mp 41063 4725 41107
intro 41108
dne 41109
intro 41110
mp 41064 4725 4725
intro 41112
intro 41113
mp 41066 4725 41114
intro 41115
dne 41116
mp 41064 41111 41117
intro 41118
mp 32418 4725 4725
intro 41120
intro 41121
mp 41066 4725 41122
intro 41123
dne 41124
mp 32418 41119 41125
intro 41126
mp 41067 41127 4725
mp 41082 4725 41128
intro 41129
gen 41130
mp 41069 41071 41131
intro 41132
dne 41133
subst 41059 208 5 32543 41134
mp 41056 4725 41135
intro 41136
gen 41137
mp 211 41053 41138
intro 41139
dne 41140
intro 41141
gen 41142
gen 41143
mp 969 41052 41144
intro 41145
imp 32418 895
all 41147
imp 2524 942
all 41149
all 41150
imp 41151 89
all 41152
imp 41153 89
imp 41154 89
all 41155
imp 41156 89
imp 41148 41157
imp 952 41158
all 41159
imp 1169 40819
all 41161
imp 3285 1054
all 41163
all 41164
imp 41165 89
all 41166
imp 41167 89
imp 41168 89
all 41169
imp 41170 89
imp 41162 41171
ind 952
imp 19750 892
imp 3285 41174
all 41175
all 41176
imp 41177 89
all 41178
imp 41179 89
spec 41169 0 4725
imp 19813 40816
imp 3285 41182
all 41183
all 41184
spec 41178 0 4725
mp 41185 41186 18983
intro 41187
mp 41180 41181 41188
intro 41189
intro 41190
mp 41172 41173 41191
imp 1053 89
all 41193
imp 41194 89
imp 317 41195
spec 41196 1 4725
mp 32418 41197 32704
intro 41198
gen 41199
mp 897 4725 41200
imp 2536 4002
all 41202
all 41203
imp 41204 89
all 41205
imp 41206 89
imp 41207 89
all 41208
imp 41209 89
= 1 5841
imp 3175 41211
* 753 127
= 3184 41213
imp 41214 89
all 41215
imp 41216 89
imp 41217 89
imp 2730 41218
imp 41219 89
imp 3182 41220
imp 41221 89
imp 41212 41222
imp 41223 89
imp 19405 119
imp 19419 882
imp 41226 89
imp 41225 41227
imp 41228 89
imp 41229 89
imp 41224 41230
imp 41231 89
imp 41232 89
all 41233
imp 41234 89
imp 355 41235
imp 3814 41236
all 41237
all 41238
imp 41239 89
all 41240
imp 41241 89
imp 41242 89
all 41243
imp 41244 89
imp 941 89
all 41246
imp 41247 89
imp 32778 41248
spec 41249 17 4725
mp 32774 41250 32784
imp 16360 8690
all 41252
all 41253
imp 41254 89
all 41255
imp 41256 89
imp 41257 89
all 41258
imp 41259 89
= 1 40666
imp 8699 41261
* 2003 127
= 8705 41263
imp 41264 89
all 41265
imp 41266 89
imp 41267 89
imp 2892 41268
imp 41269 89
imp 8704 41270
imp 41271 89
imp 41262 41272
imp 41273 89
imp 41274 8725
imp 41275 89
imp 41276 89
all 41277
imp 41278 89
imp 355 41279
imp 12368 41280
all 41281
all 41282
imp 41283 89
all 41284
imp 41285 89
imp 41286 89
all 41287
imp 41288 89
= 1 8761
imp 8782 41290
* 2800 127
= 8792 41292
imp 41293 89
all 41294
imp 41295 89
imp 41296 89
imp 8791 41297
imp 41298 89
imp 8787 41299
imp 41300 89
imp 41291 41301
imp 41302 89
imp 41303 20830
imp 41304 89
imp 41305 89
all 41306
imp 41307 89
imp 355 41308
imp 14750 41309
all 41310
all 41311
imp 41312 89
all 41313
imp 41314 89
imp 41315 89
all 41316
imp 41317 89
imp 17078 41279
imp 12368 41319
all 41320
all 41321
imp 41322 89
all 41323
imp 41324 89
spec 41316 5 4725
spec 41323 1 4725
imp 20793 89
imp 1893 41328
imp 18350 41329
imp 762 41308
imp 3174 41331
all 41332
spec 41333 5 4725
spec 41330 1 41334
mp 2610 41335 4725
mp 558 41336 33025
intro 41337
mp 2610 41338 18490
mp 3255 4725 41339
intro 41340
imp 8718 1671
imp 8720 13466
imp 41343 89
imp 41342 41344
imp 41345 89
imp 41346 89
imp 8772 41347
imp 41348 89
imp 41349 89
all 41350
imp 41351 89
= 1 40734
imp 8699 41353
* 2003 1251
= 8705 41355
imp 41356 89
all 41357
imp 41358 89
imp 41359 89
imp 2892 41360
imp 41361 89
imp 8704 41362
imp 41363 89
imp 41354 41364
imp 41365 89
imp 41366 8725
imp 41367 89
imp 41368 89
all 41369
imp 41370 89
subst 41371 142 1 33100 4725
subst 41352 549 5 18512 41372
mp 3255 4725 41373
intro 41374
mp 18278 41341 41375
intro 41376
dne 41377
intro 41378
intro 41379
gen 41380
gen 41381
mp 41254 41327 41382
intro 41383
mp 41325 41326 41384
intro 41385
intro 41386
mp 32809 41387 33122
intro 41388
mp 4190 41389 33130
intro 41390
mp 32812 41391 4725
mp 41318 4725 41392
intro 41393
gen 41394
mp 32814 4725 41395
intro 41396
dne 41397
mp 41289 4725 41398
intro 41399
gen 41400
mp 32817 32869 41401
intro 41402
dne 41403
mp 41260 4725 41404
intro 41405
gen 41406
mp 40925 41251 41407
intro 41408
dne 41409
mp 41245 4725 41410
intro 41411
gen 41412
mp 947 4725 41413
intro 41414
dne 41415
mp 41210 4725 41416
intro 41417
gen 41418
mp 950 41201 41419
intro 41420
dne 41421
intro 41422
intro 41423
gen 41424
mp 41160 41192 41425
gen 41426
gen 41427
mp 955 41146 41428
intro 41429
imp 2117 89
all 41431
imp 41432 89
imp 409 41433
all 41434
spec 827 1 4725
spec 826 1 41436
imp 1814 40883
imp 2099 40885
imp 41439 89
imp 41438 41440
imp 41441 89
spec 41431 51 4725
dne 34439
intro 41444
mp 41438 4725 41445
mp 41439 41446 40896
intro 41447
mp 41442 41443 41448
intro 41449
mp 41433 4725 41450
intro 41451
imp 1814 32591
imp 2099 788
imp 41454 89
imp 41453 41455
imp 41456 89
spec 41431 1 4725
mp 41453 4725 32599
mp 41454 41459 41445
intro 41460
mp 41457 41458 41461
intro 41462
mp 41433 4725 41463
intro 41464
mp 2099 41452 41465
intro 41466
dne 41467
intro 41468
gen 41469
mp 41435 41437 41470
gen 41471
mp 851 41430 41472
intro 41473
imp 32418 801
all 41475
imp 2524 816
all 41477
all 41478
imp 41479 89
all 41480
imp 41481 89
imp 41482 89
all 41483
imp 41484 89
imp 41476 41485
imp 826 41486
all 41487
imp 1169 41433
all 41489
imp 3285 841
all 41491
all 41492
imp 41493 89
all 41494
imp 41495 89
imp 41496 89
all 41497
imp 41498 89
imp 41490 41499
ind 826
imp 19750 798
imp 3285 41502
all 41503
all 41504
imp 41505 89
all 41506
imp 41507 89
spec 41497 0 4725
imp 19813 2117
imp 3285 41510
all 41511
all 41512
spec 41506 0 4725
mp 41513 41514 18983
intro 41515
mp 41508 41509 41516
intro 41517
intro 41518
mp 41500 41501 41519
imp 317 40882
spec 41521 1 4725
mp 32418 41522 32704
intro 41523
gen 41524
mp 803 4725 41525
imp 3386 792
imp 3388 788
imp 41528 89
imp 41527 41529
imp 41530 89
imp 355 41531
imp 2536 41532
all 41533
all 41534
imp 41535 89
all 41536
imp 41537 89
imp 41538 89
all 41539
imp 41540 89
imp 3814 8665
all 41542
all 41543
imp 41544 89
all 41545
imp 41546 89
imp 41547 89
all 41548
imp 41549 89
imp 3700 971
imp 16810 788
imp 41552 89
imp 41551 41553
imp 41554 89
imp 41555 89
all 41556
imp 815 89
all 41558
imp 41559 89
imp 32778 41560
spec 41561 17 4725
mp 32774 41562 32784
imp 355 34229
imp 16360 41564
all 41565
all 41566
imp 41567 89
all 41568
imp 41569 89
imp 41570 89
all 41571
imp 41572 89
imp 355 3212
imp 12368 41574
all 41575
all 41576
imp 41577 89
all 41578
imp 41579 89
imp 41580 89
all 41581
imp 41582 89
imp 8400 792
imp 8402 788
imp 41585 89
imp 41584 41586
imp 41587 89
imp 355 41588
imp 14750 41589
all 41590
all 41591
imp 41592 89
all 41593
imp 41594 89
imp 41595 89
all 41596
imp 41597 89
imp 17078 3212
imp 12368 41599
all 41600
all 41601
imp 41602 89
all 41603
imp 41604 89
spec 41596 5 4725
spec 41603 1 4725
imp 19320 991
imp 19334 788
imp 41609 89
imp 41608 41610
imp 41611 89
imp 1893 41612
imp 18350 41613
imp 762 41588
imp 3174 41615
all 41616
spec 41617 5 4725
spec 41614 1 41618
mp 2610 41619 4725
mp 558 41620 33025
intro 41621
mp 2610 41622 18490
mp 34229 4725 41623
intro 41624
imp 5554 5911
imp 19449 788
imp 41627 89
imp 41626 41628
imp 41629 89
subst 41630 142 1 33100 4725
subst 41229 549 5 18512 41631
mp 34229 4725 41632
intro 41633
mp 18278 41625 41634
intro 41635
dne 41636
intro 41637
intro 41638
gen 41639
gen 41640
mp 41567 41607 41641
intro 41642
mp 41605 41606 41643
intro 41644
intro 41645
mp 32809 41646 33122
intro 41647
mp 4190 41648 33130
intro 41649
mp 32812 41650 4725
mp 41598 4725 41651
intro 41652
gen 41653
mp 32814 4725 41654
intro 41655
dne 41656
mp 41583 4725 41657
intro 41658
gen 41659
mp 32817 32869 41660
intro 41661
dne 41662
mp 41573 4725 41663
intro 41664
gen 41665
mp 41557 41563 41666
intro 41667
dne 41668
mp 41550 4725 41669
intro 41670
gen 41671
mp 821 4725 41672
intro 41673
dne 41674
mp 41541 4725 41675
intro 41676
gen 41677
mp 824 41526 41678
intro 41679
dne 41680
intro 41681
intro 41682
gen 41683
mp 41488 41520 41684
gen 41685
mp 828 41474 41686
intro 41687
imp 1893 89
all 41689
spec 30008 5 30021
= 7 2486
imp 41692 89
all 41693
imp 41694 89
+ 2491 5
= 753 41696
imp 41697 89
all 41698
imp 41699 89
imp 41700 89
imp 41695 41701
imp 41702 89
= 184 2622
imp 41704 89
all 41705
imp 41706 89
+ 2627 17
= 549 41708
imp 41709 89
all 41710
imp 41711 89
imp 41712 89
imp 41707 41713
imp 41714 89
= 7 2622
imp 41716 89
all 41717
imp 41718 89
+ 2627 5
= 549 41720
imp 41721 89
all 41722
imp 41723 89
imp 41724 89
imp 41719 41725
imp 41726 89
imp 41727 119
imp 41715 41728
= 184 30082
imp 41730 89
all 41731
imp 41732 89
+ 30087 17
= 720 41734
imp 41735 89
all 41736
imp 41737 89
imp 41738 89
imp 41733 41739
imp 41740 89
= 7 30082
imp 41742 89
all 41743
imp 41744 89
+ 30087 5
= 720 41746
imp 41747 89
all 41748
imp 41749 89
imp 41750 89
imp 41745 41751
imp 41752 89
imp 41753 119
imp 41741 41754
all 41755
imp 1345 119
imp 9494 41757
all 41758
all 41759
= 1251 492
imp 41761 89
all 41762
imp 41763 89
imp 41764 89
imp 490 41765
imp 41766 89
= 1251 647
imp 41768 89
all 41769
imp 41770 89
imp 41771 89
imp 646 41772
imp 41773 89
imp 41774 119
imp 41767 41775
all 41776
all 41777
all 41778
spec 660 394 4725
spec 41779 142 41780
spec 41760 17 41781
spec 41756 1 41782
spec 41729 5 41783
imp 41703 41727
imp 21321 41785
imp 713 18397
all 41787
spec 41788 17 4725
spec 41786 1 41789
mp 2237 41790 4725
mp 1893 41791 4725
mp 17197 41784 41792
mp 17375 41793 4725
subst 41703 1 5 41794 4725
mp 9413 4725 41795
intro 41796
gen 41797
mp 41690 41691 41798
intro 41799
dne 41800
intro 41801
intro 41802
intro 41803
gen 41804
gen 41805
gen 41806
gen 41807
gen 41808
gen 41809
gen 41810
mp 787 41688 41811
intro 41812
imp 393 298
imp 259 41814
all 41815
= 22096 5
imp 41817 89
all 41818
imp 41819 89
imp 41820 89
imp 41816 41821
imp 41822 89
imp 41823 89
imp 259 41824
imp 41825 89
imp 41826 89
all 41827
+ 542 127
+ 41829 1
= 41830 5
imp 41831 89
all 41832
imp 41833 89
imp 41834 89
imp 301 41835
imp 41836 89
imp 41837 89
imp 259 41838
imp 41839 89
imp 41840 89
all 41841
imp 41842 89
spec 311 128 4725
spec 41843 5 41844
imp 2602 32830
all 41846
all 41847
imp 41848 89
imp 1244 41849
imp 41850 89
imp 41851 89
all 41852
imp 41853 89
imp 41854 89
all 41855
imp 41856 89
imp 729 680
imp 713 41858
all 41859
all 41860
imp 41861 89
all 41862
imp 27036 298
imp 259 41864
all 41865
imp 762 680
imp 2602 41867
all 41868
all 41869
imp 41870 89
all 41871
imp 41872 89
imp 30047 41873
imp 41866 41874
imp 259 41875
imp 2551 680
imp 541 41877
all 41878
all 41879
imp 41880 89
all 41881
imp 41882 89
imp 26496 41883
imp 301 41884
imp 259 41885
all 41886
= 2003 551
imp 41888 89
all 41889
imp 41890 89
imp 41891 89
imp 548 41892
imp 41893 89
imp 41894 680
imp 541 41895
all 41896
all 41897
imp 41898 89
all 41899
imp 41900 89
imp 17242 41901
imp 301 41902
imp 259 41903
all 41904
all 41905
spec 693 142 4725
spec 41906 127 41907
spec 41887 17 41908
spec 41876 1 41909
mp 259 41910 4725
mp 41816 41911 4725
= 2133 22095
imp 41913 89
all 41914
imp 41915 89
= 2296 41829
imp 41917 89
all 41918
imp 41919 89
imp 41834 30047
imp 41920 41921
imp 123 26496
imp 30069 41923
all 41924
spec 140 142 4725
spec 41925 8080 41926
spec 41922 1 41927
= 8080 8080
spec 41914 5 4725
refl 8080
law 41931
mp 41929 41930 41932
intro 41933
mp 41916 41928 41934
mp 41820 41935 4725
mp 22084 41912 41936
imp 2551 355
imp 2610 41938
all 41939
all 41940
imp 41941 89
imp 39396 41942
imp 41943 89
imp 41944 89
all 41945
imp 41946 89
imp 41947 89
all 41948
imp 41949 89
* 593 127
s 41951
= 592 41952
imp 41953 89
all 41954
imp 41955 89
* 1 41952
+ 41957 142
= 5 41958
imp 41959 89
all 41960
imp 41961 89
imp 41962 89
imp 41956 41963
imp 41964 89
= 142 2699
imp 41966 89
all 41967
imp 41968 89
imp 41969 89
imp 2697 41970
imp 41971 89
= 127 2699
imp 41973 89
all 41974
imp 41975 89
imp 41976 89
imp 2697 41977
imp 41978 89
imp 41972 41979
imp 2602 41980
all 41981
all 41982
imp 41983 89
imp 41965 41984
imp 41985 89
imp 41986 89
all 41987
imp 27036 446
imp 259 41989
all 41990
imp 30452 527
imp 259 41992
all 41993
* 1305 142
s 41995
= 184 41996
imp 41997 89
all 41998
imp 41999 89
* 1 41996
+ 42001 17
= 5 42002
imp 42003 89
all 42004
imp 42005 89
imp 42006 89
imp 42000 42007
imp 42008 89
= 394 551
imp 42010 89
all 42011
imp 42012 89
imp 42013 89
imp 548 42014
imp 42015 89
imp 42016 565
imp 2610 42017
all 42018
all 42019
imp 42020 89
imp 42009 42021
imp 42022 89
imp 42023 89
all 42024
imp 42025 89
imp 294 42026
imp 41994 42027
imp 523 42028
imp 294 398
imp 259 42030
all 42031
= 5 17368
imp 42033 89
all 42034
imp 42035 89
imp 42036 89
imp 17367 42037
imp 42038 89
= 542 722
imp 42040 89
all 42041
imp 42042 89
imp 42043 89
imp 719 42044
imp 42045 89
= 127 722
imp 42047 89
all 42048
imp 42049 89
imp 42050 89
imp 719 42051
imp 42052 89
imp 42046 42053
imp 541 42054
all 42055
all 42056
imp 42057 89
imp 42039 42058
imp 42059 89
imp 42060 89
all 42061
imp 42062 89
imp 393 42063
imp 42032 42064
imp 389 42065
all 42066
spec 581 1 4725
spec 580 5 42068
spec 42067 127 42069
spec 42029 17 42070
mp 255 42071 4725
mp 41991 42072 4725
= 41830 17
imp 42074 89
all 42075
imp 42076 89
= 128 41829
imp 42078 89
all 42079
imp 42080 89
+ 549 142
= 143 42082
imp 42083 89
all 42084
imp 42085 89
+ 42082 1
= 42087 5
imp 42088 89
all 42089
imp 42090 89
imp 42091 665
imp 42086 42092
spec 32271 22095 32272
spec 42093 5 42094
= 21981 22095
spec 42079 394 4725
spec 7094 394 7095
mp 42096 42097 42098
intro 42099
mp 42081 42095 42100
mp 42077 42101 4725
mp 132 42073 42102
imp 2350 355
imp 2693 42104
all 42105
all 42106
imp 42107 89
imp 4042 42108
imp 42109 89
imp 42110 89
all 42111
imp 42112 89
imp 42113 89
all 42114
imp 42115 89
spec 42114 1 4725
imp 762 41979
imp 2602 42118
all 42119
all 42120
imp 42121 89
imp 41965 42122
imp 42123 89
spec 41945 17 4725
mp 41965 4725 4725
= 394 1177
imp 42127 89
all 42128
imp 42129 89
imp 42130 89
imp 1175 42131
imp 42132 89
= 142 1177
imp 42134 89
all 42135
imp 42136 89
imp 42137 89
imp 1175 42138
imp 42139 89
imp 42133 42140
imp 2354 42141
= 394 722
imp 42143 89
all 42144
imp 42145 89
imp 42146 89
imp 719 42147
imp 42148 89
imp 42046 42149
imp 2693 42150
all 42151
spec 42152 5 4725
spec 42142 1 42153
mp 2602 42154 4725
imp 1260 42133
imp 2354 42156
imp 2350 42046
imp 2693 42158
all 42159
spec 42160 5 4725
spec 42157 1 42161
mp 2602 42162 4725
mp 762 42163 4725
mp 41972 42155 42164
intro 42165
intro 42166
gen 42167
gen 42168
mp 42121 42126 42169
intro 42170
mp 42124 42125 42171
intro 42172
mp 41947 42117 42173
intro 42174
intro 42175
mp 41983 4725 4725
intro 42177
intro 42178
mp 41985 4725 42179
intro 42180
dne 42181
mp 41983 42176 42182
intro 42183
intro 42126
intro 42185
mp 41985 4725 42186
intro 42187
dne 42188
mp 41965 42184 42189
intro 42190
mp 41986 42191 4725
mp 42116 4725 42192
intro 42193
gen 42194
mp 41988 42103 42195
intro 42196
dne 42197
mp 41950 4725 42198
intro 42199
gen 42200
mp 41863 41937 42201
intro 42202
dne 42203
intro 42204
mp 41820 4725 4725
intro 42206
intro 42207
mp 41822 4725 42208
intro 42209
dne 42210
mp 41820 42205 42211
intro 42212
mp 41816 4725 4725
intro 42214
intro 42215
mp 41822 4725 42216
intro 42217
dne 42218
mp 41816 42213 42219
intro 42220
mp 41823 4725 4725
intro 42222
intro 42223
mp 41825 4725 42224
intro 42225
dne 42226
mp 41823 42221 42227
intro 42228
mp 259 4725 4725
intro 42230
intro 42231
mp 41825 4725 42232
intro 42233
dne 42234
mp 259 42229 42235
intro 42236
mp 41826 42237 4725
mp 41857 4725 42238
intro 42239
gen 42240
mp 41828 41845 42241
intro 42242
dne 42243
gen 42244
gen 42245
gen 42246
gen 42247
mp 746 41813 42248
intro 42249
imp 729 41979
imp 1714 42251
all 42252
all 42253
imp 42254 89
all 42255
imp 42256 89
imp 294 42257
all 42258
spec 42258 5 4725
mp 35979 42260 36001
intro 42261
= 184 591
imp 42263 89
all 42264
imp 42265 89
imp 42266 42251
all 42267
all 42268
imp 42269 89
all 42270
imp 42271 89
imp 453 42272
imp 42258 42273
all 42274
imp 3285 681
all 42276
all 42277
imp 42278 89
all 42279
imp 42280 89
imp 18965 42281
ind 42258
imp 2706 19750
imp 3285 42284
all 42285
all 42286
spec 42279 0 4725
mp 42287 42288 18983
intro 42289
intro 42290
mp 42282 42283 42291
mp 294 4725 4725
imp 762 565
imp 2524 42294
all 42295
all 42296
imp 42297 89
all 42298
imp 42299 89
imp 1184 89
all 42301
spec 33330 5 33336
imp 2551 42053
imp 2536 42304
all 42305
all 42306
imp 42307 89
all 42308
imp 42309 89
= 5 39800
imp 42311 89
all 42312
imp 42313 89
imp 42314 89
imp 39799 42315
imp 42316 89
imp 42149 42053
imp 713 42318
all 42319
all 42320
imp 42321 89
imp 42317 42322
imp 42323 89
imp 42324 89
all 42325
imp 27036 832
imp 259 42327
all 42328
= 5 39839
imp 42330 89
all 42331
imp 42332 89
imp 42333 89
imp 39838 42334
imp 42335 89
= 542 755
imp 42337 89
all 42338
imp 42339 89
imp 42340 89
imp 752 42341
imp 42342 89
= 127 755
imp 42344 89
all 42345
imp 42346 89
imp 42347 89
imp 752 42348
imp 42349 89
imp 42343 42350
imp 2602 42351
all 42352
all 42353
imp 42354 89
imp 42336 42355
imp 42356 89
imp 42357 89
all 42358
imp 42359 89
imp 27036 42360
imp 42329 42361
imp 1072 42362
imp 294 807
imp 259 42364
all 42365
= 5 9406
imp 42367 89
all 42368
imp 42369 89
imp 42370 89
imp 9405 42371
imp 42372 89
= 549 2544
imp 42374 89
all 42375
imp 42376 89
imp 42377 89
imp 2542 42378
imp 42379 89
= 127 2544
imp 42381 89
all 42382
imp 42383 89
imp 42384 89
imp 2542 42385
imp 42386 89
imp 42380 42387
imp 541 42388
all 42389
all 42390
imp 42391 89
imp 42373 42392
imp 42393 89
imp 42394 89
all 42395
imp 42396 89
imp 30452 42397
imp 42366 42398
imp 858 42399
all 42400
imp 30590 565
imp 541 42402
all 42403
all 42404
imp 42405 89
imp 537 42406
imp 42407 89
imp 42408 89
all 42409
imp 42410 89
imp 294 42411
imp 530 42412
imp 523 42413
all 42414
all 42415
spec 581 5 4725
spec 42416 127 42417
spec 42401 17 42418
spec 42363 1 42419
mp 389 42420 4725
imp 4009 832
imp 259 42422
spec 42423 1 4725
mp 259 42424 4725
= 143 542
imp 42426 89
all 42427
imp 42428 89
imp 22084 123
imp 36080 42430
spec 140 1 4725
spec 139 127 42432
spec 42431 394 42433
mp 393 42434 4725
mp 42429 42435 4725
mp 30452 42425 42436
intro 42437
intro 42438
gen 42439
mp 401 42421 42440
imp 17242 123
imp 18476 42442
spec 139 542 42432
spec 42443 127 42444
imp 20809 40009
= 8 753
imp 42447 89
all 42448
imp 42449 89
imp 762 42450
all 42451
imp 30015 22384
all 42453
all 42454
spec 586 542 4725
spec 42455 394 42456
spec 42452 17 42457
spec 42446 1 42458
mp 1184 42459 4725
mp 4009 42445 42460
mp 2289 42461 4725
mp 393 42441 42462
imp 2350 42350
imp 3814 42464
all 42465
all 42466
imp 42467 89
all 42468
imp 42469 89
spec 42468 1 4725
imp 26133 89
= 542 1338
imp 42473 89
all 42474
imp 42475 89
imp 42476 89
imp 1336 42477
imp 42478 89
= 142 1338
imp 42480 89
all 42481
imp 42482 89
imp 42483 89
imp 1336 42484
imp 42485 89
imp 42479 42486
imp 2172 42487
= 394 2544
imp 42489 89
all 42490
imp 42491 89
imp 42492 89
imp 2542 42493
imp 42494 89
imp 42380 42495
imp 2610 42496
all 42497
spec 42498 5 4725
spec 42488 1 42499
mp 713 42500 4725
imp 2012 42479
imp 2172 42502
imp 2959 42380
imp 2610 42504
all 42505
spec 42506 5 4725
spec 42503 1 42507
mp 713 42508 4725
mp 2551 42509 4725
mp 42149 42501 42510
intro 42511
spec 18478 394 18479
spec 18485 394 18486
mp 2536 42514 4725
mp 36085 42513 42515
mp 42472 42516 4725
mp 713 42512 42517
mp 42053 4725 42518
intro 42519
= 142 2190
imp 42521 89
all 42522
imp 42523 89
imp 42524 89
imp 2188 42525
imp 42526 89
subst 991 5 394 4725 6046
= 7 26380
imp 42529 89
all 42530
imp 42531 89
+ 26385 5
= 1251 42533
imp 42534 89
all 42535
imp 42536 89
imp 42537 89
imp 42532 42538
imp 42539 89
= 142 34649
imp 42541 89
all 42542
imp 42543 89
imp 42544 89
imp 34647 42545
imp 42546 89
= 592 26380
imp 42548 89
all 42549
imp 42550 89
+ 26385 142
= 1251 42552
imp 42553 89
all 42554
imp 42555 89
imp 42556 89
imp 42551 42557
imp 42558 89
= 4055 26410
imp 42560 89
all 42561
imp 42562 89
+ 26415 394
= 2003 42564
imp 42565 89
all 42566
imp 42567 89
imp 42568 89
imp 42563 42569
imp 42570 89
= 7 26410
imp 42572 89
all 42573
imp 42574 89
+ 26415 5
= 2003 42576
imp 42577 89
all 42578
imp 42579 89
imp 42580 89
imp 42575 42581
imp 42582 89
imp 42583 12722
imp 42571 42584
= 184 27259
imp 42586 89
all 42587
imp 42588 89
+ 27264 17
= 2800 42590
imp 42591 89
all 42592
imp 42593 89
imp 42594 89
imp 42589 42595
imp 42596 89
= 7 27259
imp 42598 89
all 42599
imp 42600 89
+ 27264 5
= 2800 42602
imp 42603 89
all 42604
imp 42605 89
imp 42606 89
imp 42601 42607
imp 42608 89
imp 42609 119
imp 42597 42610
all 42611
spec 26929 394 26950
spec 42612 127 42613
spec 42585 1 42614
mp 42559 42615 4725
mp 42540 42616 4725
subst 42547 127 1 42617 4725
intro 42618
subst 5854 394 5 42528 27205
subst 33253 5 394 42620 4725
mp 42540 42619 42621
subst 42527 394 5 42528 42622
mp 42053 4725 42623
intro 42624
mp 42472 42520 42625
intro 42626
dne 42627
intro 42628
intro 42629
gen 42630
gen 42631
mp 42307 42471 42632
intro 42633
intro 42634
mp 42321 4725 4725
intro 42636
intro 42637
mp 42323 4725 42638
intro 42639
dne 42640
mp 42321 42635 42641
intro 42642
mp 42317 4725 4725
intro 42644
intro 42645
mp 42323 4725 42646
intro 42647
dne 42648
mp 42317 42643 42649
intro 42650
mp 42324 42651 4725
mp 42470 4725 42652
intro 42653
gen 42654
mp 42326 42463 42655
intro 42656
dne 42657
mp 42310 4725 42658
intro 42659
gen 42660
mp 42302 42303 42661
intro 42662
dne 42663
mp 42300 4725 42664
intro 42665
gen 42666
mp 42256 42293 42667
intro 42668
dne 42669
intro 42670
imp 201 123
imp 22013 42672
spec 139 208 42432
spec 42673 17 42674
mp 117 42675 32461
mp 453 42676 4725
mp 294 42671 42677
intro 42678
intro 42679
gen 42680
mp 42275 42292 42681
mp 42259 42262 42682
intro 42683
intro 42684
intro 42685
gen 42686
gen 42687
gen 42688
gen 42689
mp 694 42250 42690
intro 42691
+ 500 5
= 42693 394
imp 42694 89
all 42695
imp 42696 89
imp 42697 89
imp 646 42698
imp 42699 89
+ 500 17
= 42701 394
imp 42702 89
all 42703
imp 42704 89
imp 42705 89
imp 490 42706
imp 42707 89
* 2039 1
+ 42709 127
= 42710 542
imp 42711 89
all 42712
imp 42713 89
imp 42714 89
imp 2639 42715
imp 42716 89
+ 42709 5
= 42718 542
imp 42719 89
all 42720
imp 42721 89
imp 42722 89
imp 2043 42723
imp 42724 89
imp 42725 1671
imp 42717 42726
* 21091 1
+ 42728 17
= 42729 549
imp 42730 89
all 42731
imp 42732 89
imp 42733 89
imp 39838 42734
imp 42735 89
+ 42728 5
= 42737 549
imp 42738 89
all 42739
imp 42740 89
imp 42741 89
imp 30772 42742
imp 42743 89
imp 42744 119
imp 42736 42745
all 42746
= 617 720
imp 42748 89
all 42749
imp 42750 89
imp 42751 89
imp 616 42752
imp 42753 89
= 319 720
imp 42755 89
all 42756
imp 42757 89
imp 42758 89
imp 317 42759
imp 42760 89
imp 42761 119
imp 42754 42762
all 42763
all 42764
spec 636 142 4725
spec 42765 332 42766
spec 42747 5 42767
spec 42727 1 42768
imp 2052 42725
* 544 1
+ 42771 5
= 42772 549
imp 42773 89
all 42774
imp 42775 89
imp 42776 89
imp 548 42777
imp 42778 89
imp 558 42779
all 42780
= 720 348
imp 42782 89
all 42783
imp 42784 89
imp 42785 89
imp 337 42786
imp 42787 89
= 339 720
imp 42789 89
all 42790
imp 42791 89
imp 42792 89
imp 337 42793
imp 42794 89
imp 42788 42795
all 42796
all 42797
spec 641 142 4725
spec 42798 127 42799
spec 42781 17 42800
spec 42770 5 42801
mp 499 42802 4725
mp 42708 42769 42803
spec 42770 1 42801
mp 654 42805 4725
mp 42700 42804 42806
intro 42807
intro 42808
gen 42809
gen 42810
gen 42811
gen 42812
gen 42813
mp 661 42692 42814
intro 42815
mp 337 4725 4725
intro 42817
intro 42818
mp 354 4725 42819
intro 42820
dne 42821
mp 337 4725 42822
mp 352 4725 4725
intro 42824
intro 42825
mp 354 4725 42826
intro 42827
dne 42828
spec 42703 1 4725
* 458 5
+ 42831 17
= 42832 1
subst 27208 142 348 4725 27210
= 42832 42
= 500 491
spec 66 333 4725
spec 42836 1 42837
refl 339
law 42839
subst 42835 338 347 42838 42840
subst 42833 348 142 42834 42841
mp 340 42830 42842
intro 42843
mp 42705 4725 42844
intro 42845
gen 42846
mp 351 42829 42847
intro 42848
dne 42849
mp 343 42823 42850
intro 42851
intro 42852
gen 42853
gen 42854
gen 42855
gen 42856
mp 642 42816 42857
intro 42858
imp 603 89
all 42860
+ 598 17
= 599 42862
= 16034 7093
imp 42864 22662
spec 36884 17 36885
spec 42865 598 42866
+ 17055 142
= 42868 1
* 593 1
+ 42870 127
+ 17055 127
= 42871 42872
= 592 1305
imp 42874 89
all 42875
imp 42876 89
+ 1230 127
= 42878 542
+ 42870 142
= 42880 542
imp 42881 219
imp 42879 42882
imp 42877 42883
+ 1982 142
= 42885 549
* 1305 1
+ 42887 394
= 42888 549
imp 42889 219
imp 42886 42890
imp 26208 42891
all 42892
+ 4028 394
= 42894 720
* 3810 1
+ 42896 17
= 42897 720
imp 42898 219
imp 42895 42899
imp 26212 42900
all 42901
all 42902
= 592 2711
imp 42904 89
all 42905
imp 42906 89
+ 4637 127
= 42908 753
* 4590 1
+ 42910 17
= 42911 753
imp 42912 219
imp 42909 42913
imp 42907 42914
all 42915
all 42916
all 42917
all 36816
spec 611 394 4725
spec 42919 142 42920
spec 42918 17 42921
spec 42903 127 42922
spec 42893 1 42923
spec 42884 5 42924
mp 2985 42925 4725
mp 603 42926 4725
mp 600 42927 4725
mp 123 21863 42928
= 42868 542
= 42871 542
imp 42931 294
imp 42930 42932
imp 30111 42933
+ 1982 394
= 42935 549
+ 42887 142
= 42937 549
imp 42938 219
imp 42936 42939
imp 30119 42940
all 42941
= 5013 4590
imp 42943 89
all 42944
imp 42945 89
+ 4028 542
= 42947 720
imp 42948 42899
imp 42946 42949
all 42950
all 42951
spec 42918 127 42921
spec 42952 17 42953
spec 42942 5 42954
spec 42934 1 42955
mp 597 42956 4725
mp 600 42957 4725
mp 603 42958 4725
mp 219 42929 42959
subst 991 5 1 42960 6046
subst 792 1 5 42961 7516
refl 42862
law 42963
subst 42873 5 1 42962 42964
= 1 42878
refl 602
law 42967
subst 42966 602 394 4725 42968
subst 5799 602 42862 42965 42969
subst 42869 394 42862 42970 4725
mp 42863 42867 42971
mp 16947 4725 42972
intro 42973
gen 42974
mp 42861 4725 42975
intro 42976
dne 42977
mp 37 4725 42978
intro 42979
gen 42980
mp 620 4725 42981
intro 42982
dne 42983
intro 42984
mp 628 4725 4725
intro 42986
intro 42987
mp 630 4725 42988
intro 42989
dne 42990
mp 628 42985 42991
intro 42992
mp 317 4725 4725
intro 42994
intro 42995
mp 630 4725 42996
intro 42997
dne 42998
mp 317 42993 42999
intro 43000
mp 631 43001 4725
intro 43002
mp 621 4725 4725
intro 43004
intro 43005
mp 623 4725 43006
intro 43007
dne 43008
mp 621 43003 43009
intro 43010
intro 41098
intro 43012
mp 623 4725 43013
intro 43014
dne 43015
mp 616 43011 43016
intro 43017
mp 624 43018 4725
intro 43019
intro 43020
gen 43021
gen 43022
gen 43023
gen 43024
mp 637 42859 43025
intro 43026
s 42868
+ 43028 1
= 43029 42868
imp 43030 89
all 43031
imp 43032 89
spec 196 599 4725
+ 42878 1
= 43035 42868
imp 43036 89
all 43037
imp 43038 89
= 43029 42878
imp 43040 89
all 43041
imp 43042 89
+ 17413 394
s 43044
+ 43045 1
* 1305 17
+ 43047 142
= 43046 43048
imp 43049 89
all 43050
imp 43051 89
+ 43048 1
= 43053 5
imp 43054 89
all 43055
imp 43056 89
= 43046 5
imp 43058 89
all 43059
imp 43060 89
imp 43057 43061
imp 43052 43062
* 3810 142
+ 43064 542
s 43065
+ 43066 1
= 43067 17
imp 43068 89
all 43069
imp 43070 89
= 43067 5
imp 43072 89
all 43073
imp 43074 89
imp 123 43075
imp 43071 43076
all 43077
s 599
spec 140 43079 4725
spec 43078 602 43080
spec 43063 599 43081
+ 17055 593
+ 43083 1
= 43084 42878
imp 43085 89
all 43086
imp 43087 89
= 43029 43083
imp 43089 89
all 43090
imp 43091 89
+ 17413 1305
= 43046 43093
imp 43094 89
all 43095
imp 43096 89
+ 43093 1
= 43098 5
imp 43099 89
all 43100
imp 43101 89
imp 43102 43061
imp 43097 43103
+ 598 591
spec 43078 43105 43080
spec 43104 602 43106
+ 17055 591
+ 43108 1
= 43109 43083
imp 43110 89
all 43111
imp 43112 89
= 43029 43108
imp 43114 89
all 43115
imp 43116 89
+ 17413 593
= 43046 43118
imp 43119 89
all 43120
imp 43121 89
+ 43118 1
= 43123 5
imp 43124 89
all 43125
imp 43126 89
imp 43127 43061
imp 43122 43128
+ 598 313
spec 43078 43130 43080
spec 43129 43105 43131
= 43079 43130
= 43028 1
imp 43134 43061
spec 125 43079 4725
spec 43135 43130 43136
= 1 43108
addS 598 127
law 43139
refl 43130
law 43141
subst 43138 43130 43079 43140 43142
mp 43133 43137 43143
mp 43117 43132 43144
+ 17055 1
= 43146 17055
imp 43147 89
all 43148
imp 43149 89
+ 17413 1
= 43151 17413
imp 43152 89
all 43153
imp 43154 89
+ 17413 5
= 43123 43156
imp 43157 89
all 43158
imp 43159 89
imp 26500 43160
imp 43155 43161
+ 43064 1
= 43163 43064
imp 43164 89
all 43165
imp 43166 89
+ 43064 17
+ 43168 1
+ 43064 5
= 43169 43170
imp 43171 89
all 43172
imp 43173 89
imp 123 43174
imp 43167 43175
all 43176
+ 18628 1
= 43178 127
imp 43179 89
all 43180
imp 43181 89
+ 18628 17
+ 43183 1
= 43184 150
imp 43185 89
all 43186
imp 43187 89
imp 123 43188
imp 43182 43189
all 43190
all 43191
spec 159 598 4725
spec 43192 598 43193
spec 43177 313 43194
spec 43162 591 43195
spec 107 598 4725
mp 43150 43196 43197
mp 597 43198 4725
mp 43113 43145 43199
mp 43092 43107 43200
+ 1230 1
= 43202 42878
imp 43203 89
all 43204
imp 43205 89
= 43084 1230
imp 43207 89
all 43208
imp 43209 89
= 43098 43047
imp 43211 89
all 43212
imp 43213 89
+ 43047 1
= 43215 5
imp 43216 89
all 43217
imp 43218 89
imp 43219 43102
imp 43214 43220
+ 43064 3810
+ 43222 1
= 43223 17
imp 43224 89
all 43225
imp 43226 89
= 43223 5
imp 43228 89
all 43229
imp 43230 89
imp 123 43231
imp 43227 43232
all 43233
spec 140 43105 4725
spec 43234 601 43235
spec 43221 602 43236
* 593 183
+ 43238 1
= 43239 1230
imp 43240 89
all 43241
imp 43242 89
= 43084 43238
imp 43244 89
all 43245
imp 43246 89
* 1305 313
= 43098 43248
imp 43249 89
all 43250
imp 43251 89
+ 43248 1
= 43253 5
imp 43254 89
all 43255
imp 43256 89
imp 43257 43102
imp 43252 43258
* 591 6
spec 43234 43260 43235
spec 43259 601 43261
= 43105 43260
= 43083 1
imp 43264 43102
spec 125 43105 4725
spec 43265 43260 43266
= 1 43238
mulS 591 5
law 43269
refl 43260
law 43271
subst 43268 43260 43105 43270 43272
mp 43263 43267 43273
mp 43247 43262 43274
= 43253 1982
imp 43276 89
all 43277
imp 43278 89
imp 2413 43279
imp 17412 43280
= 5013 3810
imp 43282 89
all 43283
imp 43284 89
* 3810 17
+ 43286 1
= 43287 4028
imp 43288 89
all 43289
imp 43290 89
imp 123 43291
imp 43285 43292
all 43293
= 4591 127
imp 43295 89
all 43296
imp 43297 89
+ 40153 1
= 43299 163
imp 43300 89
all 43301
imp 43302 89
imp 123 43303
imp 43298 43304
all 43305
all 43306
spec 172 591 4725
spec 43307 591 43308
spec 43294 6 43309
spec 43281 1 43310
mp 17408 43311 17446
mp 201 43312 4725
mp 43243 43275 43313
mp 43210 43237 43314
= 602 602
spec 43204 17 4725
mp 43316 43317 42968
intro 43318
mp 43206 43315 43319
mp 43088 43201 43320
mp 43043 43082 43321
= 602 599
= 42878 1
imp 43324 43057
spec 125 602 4725
spec 43325 599 43326
= 1 42868
refl 599
law 43329
subst 43328 599 394 4725 43330
subst 43324 394 599 43331 4725
mp 43323 43327 43332
mp 43039 43322 43333
mp 43033 43034 43334
intro 43335
mp 201 43336 33601
intro 43337
dne 43338
intro 43339
intro 43340
intro 43341
gen 43342
gen 43343
gen 43344
gen 43345
gen 43346
gen 43347
mp 612 43027 43348
intro 43349
spec 224 5 40010
mp 219 43351 39178
imp 1671 136
spec 125 5 4725
spec 43353 1 43354
subst 792 1 5 4725 7516
mp 119 43355 43356
mp 123 4725 43357
intro 43358
mp 2393 43352 43359
intro 43360
gen 43361
gen 43362
mp 590 43350 43363
intro 43364
+ 5 347
= 43366 142
spec 36078 347 4725
* 5 458
+ 17 43369
= 43370 1
spec 21892 347 36530
subst 43371 348 142 42834 43372
mp 43367 43368 43373
intro 43374
mp 36080 4725 43375
intro 43376
gen 43377
mp 351 42829 43378
intro 43379
dne 43380
intro 43381
gen 43382
gen 43383
gen 43384
gen 43385
mp 587 43365 43386
intro 43387
* 33625 1
* 2039 17
s 43390
= 43389 43391
imp 43392 89
all 43393
imp 43394 89
imp 1628 43395
all 43396
imp 43397 89
all 43398
imp 219 398
imp 259 43400
all 43401
* 2144 1
* 1171 17
s 43404
= 43403 43405
imp 43406 89
all 43407
imp 43408 89
imp 453 43409
all 43410
imp 43411 89
all 43412
imp 43413 89
imp 43402 43414
imp 389 43415
spec 472 17 4725
spec 43416 5 43417
mp 523 43418 4725
mp 530 43419 4725
= 5 2640
imp 43421 89
all 43422
imp 43423 89
imp 43424 89
imp 2639 43425
imp 43426 89
imp 729 42053
imp 713 43428
all 43429
all 43430
imp 43431 89
imp 43427 43432
imp 43433 89
imp 43434 89
all 43435
imp 43436 89
s 42831
* 457 394
+ 43439 17
* 43438 43440
+ 394 43441
= 43442 492
imp 43443 89
all 43444
imp 43445 89
imp 43446 89
imp 490 43447
imp 43448 89
* 21091 127
s 43450
* 21090 549
+ 43452 142
* 43451 43453
+ 549 43454
= 43455 551
imp 43456 89
all 43457
imp 43458 89
imp 43459 89
imp 548 43460
imp 43461 89
imp 558 43462
imp 541 43463
all 43464
all 43465
imp 43466 89
imp 43449 43467
imp 43468 89
s 338
* 332 142
+ 43471 5
* 43470 43472
+ 142 43473
spec 43435 43474 4725
= 25 457
imp 43476 89
all 43477
imp 43478 89
imp 136 18484
spec 190 5 4725
spec 43480 332 43481
= 143 457
imp 43483 89
all 43484
imp 43485 89
imp 22084 136
imp 30444 43487
spec 22022 127 22023
spec 43488 332 43489
mp 35995 43490 4725
+ 18242 1
= 43492 457
imp 43493 89
all 43494
imp 43495 89
= 143 18242
imp 43497 89
all 43498
imp 43499 89
= 2133 26973
imp 43501 89
all 43502
imp 43503 89
+ 26973 1
= 43505 5
imp 43506 89
all 43507
imp 43508 89
imp 43509 22084
imp 43504 43510
spec 34195 18219 34196
spec 43511 332 43512
= 127 18219
spec 39059 18219 39060
= 1 18242
spec 56 127 4725
refl 18219
law 43518
subst 43516 18219 127 43517 43519
mp 43514 43515 43520
mp 43500 43513 43521
= 43505 598
imp 43523 89
all 43524
imp 43525 89
imp 22084 43526
imp 36744 43527
= 246 593
imp 43529 89
all 43530
imp 43531 89
+ 12792 1
= 43533 1230
imp 43534 89
all 43535
imp 43536 89
imp 123 43537
imp 43532 43538
all 43539
= 43533 163
imp 43541 89
all 43542
imp 43543 89
imp 123 43544
imp 523 43545
all 43546
all 43547
spec 172 51 4725
spec 43548 183 43549
spec 43540 127 43550
spec 43528 127 43551
spec 250 17 4725
mp 32518 43552 43553
spec 107 127 4725
mp 22080 43554 43555
mp 43496 43522 43556
mp 43486 43491 43557
mp 43479 43482 43558
mp 490 4725 43559
* 1 43472
+ 43561 142
* 43562 333
+ 43563 5
= 43474 43564
spec 43444 43562 4725
s 500
* 43567 43440
+ 394 43568
* 1 43440
+ 43570 394
* 43571 458
+ 43572 17
= 43569 43573
s 42709
* 2038 542
+ 43576 5
* 43575 43577
+ 542 43578
* 1 43577
+ 43580 542
* 43581 2039
+ 43582 5
= 43579 43583
all 43584
s 42728
* 21090 17
+ 43587 5
* 43586 43588
+ 17 43589
* 1 43588
+ 43591 17
* 43592 21091
+ 43593 5
= 43590 43594
all 43595
all 43596
spec 485 332 4725
spec 43597 142 43598
spec 43585 5 43599
spec 43574 1 43600
mp 43565 43566 43601
intro 43602
mp 43446 43560 43603
intro 43604
mp 43449 4725 43605
= 42771 43454
imp 43607 89
all 43608
imp 43609 89
* 1880 1
= 43611 5
imp 43612 89
all 43613
imp 43614 89
+ 720 5
= 43616 9406
imp 43617 89
all 43618
imp 43619 89
imp 43620 89
imp 9405 43621
imp 43622 89
imp 43615 43623
imp 9413 43624
+ 43576 127
* 43391 43626
= 184 2486
imp 43628 89
all 43629
imp 43630 89
+ 2491 17
= 753 43632
imp 43633 89
all 43634
imp 43635 89
imp 43636 89
imp 43631 43637
imp 43638 89
* 2486 1
= 43640 5
imp 43641 89
all 43642
imp 43643 89
+ 753 5
= 43645 43632
imp 43646 89
all 43647
imp 43648 89
imp 43649 89
imp 43631 43650
imp 43651 89
imp 43644 43652
imp 43639 43653
all 43654
* 1246 1
= 43656 5
imp 43657 89
all 43658
imp 43659 89
+ 1251 5
= 43661 20876
imp 43662 89
all 43663
imp 43664 89
imp 43665 89
imp 20875 43666
imp 43667 89
imp 43660 43668
imp 20883 43669
all 43670
all 43671
= 2003 492
imp 43673 89
all 43674
imp 43675 89
imp 43676 89
imp 490 43677
imp 43678 89
+ 2003 5
= 43680 492
imp 43681 89
all 43682
imp 43683 89
imp 43684 89
imp 490 43685
imp 43686 89
imp 504 43687
imp 43679 43688
all 43689
all 43690
all 43691
spec 518 542 4725
spec 43692 394 43693
spec 43672 5 43694
spec 43655 1 43695
spec 43625 43627 43696
mp 558 43697 4725
= 42771 43451
imp 43699 89
all 43700
imp 43701 89
* 21114 142
s 43703
= 43611 43704
imp 43705 89
all 43706
imp 43707 89
* 43704 5
= 43611 43709
imp 43710 89
all 43711
imp 43712 89
imp 43708 43713
= 43640 17
imp 43715 89
all 43716
imp 43717 89
= 43640 69
imp 43719 89
all 43720
imp 43721 89
imp 43718 43722
all 43723
spec 279 33625 4725
spec 43724 43391 43725
spec 43714 43626 43726
* 33175 1
= 43728 43704
imp 43729 89
all 43730
imp 43731 89
imp 862 43732
spec 43733 5 4725
mp 541 43734 4725
mp 43702 43727 43735
mp 43610 43698 43736
intro 43737
intro 43738
gen 43739
gen 43740
mp 43466 43606 43741
intro 43742
mp 43469 43475 43743
intro 43744
mp 43437 4725 43745
intro 43746
gen 43747
mp 43399 43420 43748
intro 43749
dne 43750
intro 43751
intro 43752
intro 43753
gen 43754
gen 43755
gen 43756
gen 43757
mp 582 43388 43758
intro 43759
mp 490 4725 4725
intro 43761
intro 43762
mp 498 4725 43763
intro 43764
dne 43765
mp 490 4725 43766
mp 496 4725 4725
intro 43768
intro 43769
mp 498 4725 43770
intro 43771
dne 43772
= 22104 2640
imp 43774 89
all 43775
imp 43776 89
= 42709 17
imp 43778 89
all 43779
+ 549 127
= 43781 21097
imp 43782 89
all 43783
imp 43784 89
* 8 2039
+ 43786 127
= 22104 43787
spec 43783 8 4725
* 18 21091
+ 43790 142
= 7093 43791
* 5 2039
+ 43793 127
subst 5882 542 43794 4725 13957
* 17 21091
+ 43796 142
+ 43797 1
= 43798 43791
* 21091 5
= 1 43800
refl 42709
law 43802
subst 43801 42709 17 4725 43803
subst 971 17 42709 43804 12855
+ 43797 43800
= 43806 1
* 1 7198
* 5 7198
+ 3566 127
+ 43809 43810
+ 5 43811
+ 7795 43812
+ 43808 43813
+ 1 43814
= 1 43791
= 43791 1
+ 43809 3566
+ 5 43818
+ 7795 43819
+ 43808 43820
+ 1 43821
+ 43822 127
* 5 25835
* 17 25835
+ 43825 6880
+ 17 43826
+ 3286 43827
+ 43824 43828
+ 5 43829
+ 43830 142
= 43831 1
+ 43821 127
+ 1 43833
+ 43829 142
+ 5 43835
= 43836 8
= 43835 1
+ 43820 127
+ 43808 43839
+ 43828 142
+ 43824 43841
+ 43824 1
= 43842 43843
= 43841 1
+ 43819 127
+ 7795 43846
+ 43827 142
+ 3286 43848
= 43849 16019
= 43848 1
+ 43818 127
+ 5 43852
+ 43826 142
+ 17 43854
= 43855 25
+ 43826 1
+ 43825 16093
= 43857 43858
* 127 38182
+ 43860 5
+ 43861 1
+ 43860 8
= 43862 43863
all 43864
spec 23 43809 4725
spec 43865 3566 43866
spec 43859 127 43867
refl 43853
law 43869
subst 43856 43852 43811 43868 43870
+ 43827 1
+ 17 43857
= 43872 43873
+ 127 8
= 174 43875
all 43876
spec 23 5 4725
spec 43877 43818 43878
spec 43874 127 43879
subst 43851 43853 43812 43871 43880
refl 43847
law 43882
subst 43850 43846 43812 43881 43883
+ 43828 1
+ 3286 43872
= 43885 43886
+ 16238 1
+ 14219 8
= 43888 43889
all 43890
spec 23 7795 4725
spec 43891 43819 43892
spec 43887 127 43893
subst 43845 43847 43813 43884 43894
refl 43840
law 43896
subst 43844 43839 43813 43895 43897
+ 43829 1
+ 43824 43885
= 43899 43900
* 17 38182
+ 43902 5
+ 43903 1
+ 43902 8
= 43904 43905
all 43906
spec 23 43808 4725
spec 43907 43820 43908
spec 43901 127 43909
subst 43838 43840 43814 43898 43910
refl 43834
law 43912
subst 43837 43833 43814 43911 43913
+ 43830 1
+ 5 43899
= 43915 43916
spec 23 1 4725
spec 22 43821 43918
spec 43917 127 43919
subst 43832 43834 43815 43914 43920
= 43791 16034
= 43790 1
+ 7198 394
+ 51 43924
* 13 43925
+ 25835 542
+ 51 43927
* 21932 43928
= 43929 1
+ 43808 7795
+ 1 43931
+ 43932 43819
+ 43824 3286
+ 5 43934
+ 43935 43827
= 43936 1
+ 43931 43819
+ 1 43938
+ 43934 43827
+ 5 43940
= 43941 8
+ 43934 1
+ 43824 16019
= 43943 43944
spec 43907 7795 43908
spec 43945 43819 43946
refl 43939
law 43948
subst 43942 43938 43821 43947 43949
+ 43935 1
+ 5 43943
= 43951 43952
spec 22 43931 43918
spec 43953 43819 43954
subst 43937 43939 43822 43950 43955
* 1 43925
* 5 43925
+ 43957 43958
* 5 43928
* 17 43928
+ 43960 43961
= 43962 1
+ 43932 43958
+ 43935 43961
= 43965 43951
= 43961 1
* 5 43924
+ 7186 43968
* 17 43927
+ 7528 43970
= 43971 1
+ 5 43968
+ 17 43970
= 43974 25
+ 25835 1
* 17 43976
+ 43825 70
= 43977 43978
all 38240
spec 74 5 4725
spec 43980 7198 43981
spec 43979 394 43982
refl 43973
law 43984
subst 43975 43968 43818 43983 43985
+ 1 43970
= 43971 43987
refl 43969
law 43989
subst 43988 7186 5 7187 43990
subst 43972 43973 43819 43986 43991
* 17 246
+ 7528 70
= 43993 43994
spec 43980 51 43981
spec 43995 43924 43996
subst 43967 43969 43819 43992 43997
refl 43964
law 43999
subst 43966 43958 43819 43998 44000
+ 1 43961
= 43962 44002
= 43960 1
* 1 43924
+ 52 44005
* 5 43927
+ 7186 44007
= 44008 1
+ 1 44005
+ 5 44007
= 44011 8
* 5 43976
+ 43824 59
= 44013 44014
spec 74 1 4725
spec 73 7198 44016
spec 44015 394 44017
refl 44010
law 44019
subst 44012 44005 43931 44018 44020
+ 1 44007
= 44008 44022
spec 53 1 4725
refl 44006
law 44025
subst 44023 52 1 44024 44026
subst 44009 44010 43932 44021 44027
* 5 246
+ 7186 59
= 44029 44030
spec 73 51 44016
spec 44031 43924 44032
subst 44004 44006 43932 44028 44033
refl 43959
law 44035
subst 44003 43957 43932 44034 44036
subst 43963 43964 43933 44001 44037
* 21932 1
+ 59 70
= 44039 44040
spec 80 1 4725
spec 79 5 44042
spec 44041 43925 44043
subst 43930 43959 43933 44038 44044
subst 43930 43933 43822 43956 44045
* 13 2039
* 21932 21091
= 44048 44039
= 21091 1
+ 43924 51
+ 43927 51
= 44052 1
+ 51 394
+ 7198 44054
+ 25835 246
+ 51 43976
= 44056 44057
+ 38182 8
+ 38182 1
+ 5 44060
= 44059 44061
all 44062
spec 34 7198 4725
spec 44063 51 44064
spec 44058 394 44065
+ 7198 8070
+ 542 51
+ 25835 44068
= 44069 43976
spec 7036 51 7037
refl 44067
law 44072
subst 44070 8070 44054 44071 44073
+ 43927 1
+ 25835 2296
= 44075 44076
+ 38182 5
+ 44078 1
= 44079 44059
all 44080
spec 23 7198 4725
spec 44081 394 44082
spec 44077 51 44083
subst 44053 44067 44055 44074 44084
subst 44053 44055 43925 44066 44085
s 43924
= 1 44052
+ 43924 0
s 44089
+ 43927 0
s 44091
= 44092 208
add0 43924
law 44094
refl 44090
law 44096
subst 44093 44089 43924 44095 44097
addS 43924 0
law 44099
subst 44053 44090 44087 44098 44100
refl 44051
law 44102
subst 44088 44051 44087 44101 44103
= 21091 208
= 21090 1
* 8056 394
* 44054 542
= 44108 1
+ 394 7198
spec 7036 7198 7037
+ 26973 7198
+ 7067 25835
+ 1 25835
= 44113 44114
spec 56 394 4725
refl 44112
law 44117
subst 44115 26973 394 44116 44118
* 44054 1
+ 55 1077
= 44120 44121
spec 7084 142 7085
spec 44122 394 44123
subst 44109 44112 44110 44119 44124
subst 44109 44110 43924 44111 44125
= 21090 5797
= 593 1
= 1 8070
= 8070 1
s 38582
= 7666 208
add0 142
law 44133
refl 44131
law 44135
subst 44132 38582 142 44134 44136
addS 142 0
law 44138
subst 44130 44131 591 44137 44139
refl 8068
law 44141
subst 44129 8068 591 44140 44142
subst 44128 8068 8056 8073 44143
refl 2038
law 44145
subst 44127 591 8056 44144 44146
subst 44106 44107 43924 44126 44147
refl 2039
law 44149
subst 44105 2038 43924 44148 44150
subst 44050 44087 44051 44104 44151
subst 44050 44051 43925 44086 44152
refl 44047
law 44154
subst 44049 2039 43925 44153 44155
= 43790 21096
refl 43786
law 44158
subst 44157 8 13 38949 44159
subst 43923 44047 43926 44156 44160
subst 43923 43926 43822 44046 44161
refl 43787
law 44163
subst 43922 43786 43822 44162 44164
subst 43817 43823 43815 43921 44165
subst 43816 43787 43815 44166 44164
+ 43812 43932
+ 6880 142
+ 43825 44169
+ 17 44170
+ 44171 43935
= 44172 1
+ 7795 43811
+ 43808 44174
+ 1 44175
+ 5 44176
+ 3286 44170
+ 43824 44178
+ 5 44179
+ 17 44180
= 44181 1
+ 5 44175
+ 1 44183
+ 17 44179
+ 5 44185
= 44186 8
= 44185 1
+ 5 44174
+ 43808 44189
+ 17 44178
+ 43824 44191
= 44192 43843
+ 17 16019
+ 3286 25
= 44194 44195
+ 5 128
= 43875 44197
all 44198
spec 34 5 4725
spec 44199 7795 44200
spec 44196 43811 44201
refl 44190
law 44203
subst 44193 44189 43813 44202 44204
+ 17 43843
+ 43824 25
= 44206 44207
spec 44199 43808 44200
spec 44208 44174 44209
subst 44188 44190 43814 44205 44210
refl 44184
law 44212
subst 44187 44183 43814 44211 44213
spec 44199 1 44200
spec 32 44175 44215
subst 44182 44184 43815 44214 44216
+ 43811 43932
+ 5 44218
+ 44170 43935
+ 17 44220
= 44221 25
= 44220 1
+ 7795 43810
+ 43808 44224
+ 1 44225
+ 43809 44226
+ 3286 44169
+ 43824 44228
+ 5 44229
+ 43825 44230
= 44231 1
+ 43809 44225
+ 1 44233
+ 43825 44229
+ 5 44235
= 44236 8
= 44235 1
+ 43809 44224
+ 43808 44239
+ 43825 44228
+ 43824 44241
= 44242 43843
+ 43825 16019
+ 43825 1
+ 3286 44245
= 44244 44246
+ 43860 1
+ 5 44248
= 43863 44249
all 44250
spec 34 43809 4725
spec 44251 7795 44252
spec 44247 43810 44253
refl 44240
law 44255
subst 44243 44239 44174 44254 44256
+ 43825 43843
+ 43824 44245
= 44258 44259
spec 44251 43808 44252
spec 44260 44224 44261
subst 44238 44240 44175 44257 44262
refl 44234
law 44264
subst 44237 44233 44175 44263 44265
+ 43825 8
+ 5 44245
= 44267 44268
spec 44251 1 44252
spec 44269 44225 44270
subst 44232 44234 44176 44266 44271
+ 43810 43932
+ 43809 44273
+ 44169 43935
+ 43825 44275
= 44276 44245
= 44275 1
+ 43808 15984
+ 1 44279
+ 3566 44280
+ 43824 15986
+ 5 44282
+ 6880 44283
= 44284 1
+ 3566 44279
+ 1 44286
+ 6880 44282
+ 5 44288
= 44289 8
= 44288 1
+ 3566 15984
+ 43808 44292
+ 6880 15986
+ 43824 44294
= 44295 43843
+ 6880 16019
+ 3286 16093
= 44297 44298
+ 7014 8
+ 5 7046
= 44300 44301
all 44302
spec 34 3566 4725
spec 44303 7795 44304
spec 44299 127 44305
refl 44293
law 44307
subst 44296 44292 44224 44306 44308
+ 6880 43843
+ 43824 16093
= 44310 44311
spec 44303 43808 44304
spec 44312 15984 44313
subst 44291 44293 44225 44309 44314
refl 44287
law 44316
subst 44290 44286 44225 44315 44317
+ 6880 8
+ 5 16093
= 44319 44320
spec 44303 1 44304
spec 44321 44279 44322
subst 44285 44287 44226 44318 44323
+ 127 43932
+ 3566 44325
+ 142 43935
+ 6880 44327
= 44328 16093
= 44327 1
+ 127 43931
+ 1 44331
+ 142 43934
+ 5 44333
= 44334 8
= 44333 1
+ 43808 16033
+ 43824 38714
= 44338 43843
refl 44337
law 44340
subst 44339 16033 15984 16037 44341
+ 142 43843
+ 43824 143
= 44343 44344
+ 394 8
+ 5 2133
= 44346 44347
all 44348
spec 34 127 4725
spec 44349 43808 44350
spec 44345 7795 44351
subst 44336 44337 44279 44342 44352
refl 44332
law 44354
subst 44335 44331 44279 44353 44355
spec 44349 1 44350
spec 8063 43931 44357
subst 44330 44332 44280 44356 44358
refl 44326
law 44360
subst 44329 44325 44280 44359 44361
+ 44169 1
+ 6880 143
= 44363 44364
+ 16286 1
= 44366 44300
all 44367
spec 23 3566 4725
spec 44368 127 44369
spec 44365 43932 44370
subst 44278 44326 44281 44362 44371
subst 44278 44281 44226 44324 44372
refl 44274
law 44374
subst 44277 44273 44226 44373 44375
+ 44170 1
+ 43825 44363
= 44377 44378
spec 43865 43810 43866
spec 44379 43932 44380
subst 44223 44274 44227 44376 44381
subst 44223 44227 44176 44272 44382
refl 44219
law 44384
subst 44222 44218 44176 44383 44385
+ 44171 1
+ 17 44377
= 44387 44388
spec 43877 43811 43878
spec 44389 43932 44390
subst 44173 44219 44177 44386 44391
subst 44173 44177 43815 44217 44392
+ 43812 42709
+ 44171 43800
= 44395 44387
= 43800 1
* 43925 1
* 43928 5
= 44399 1
* 43924 1
+ 55 44401
* 43927 5
+ 1151 44403
= 44404 1
+ 1 44401
+ 5 44403
= 44407 8
= 44403 1
+ 14931 1077
* 25835 5
+ 44411 1504
= 44412 1
+ 43808 1077
+ 43824 1504
= 44415 43843
refl 44414
law 44417
subst 44416 1077 7795 15955 44418
= 44412 39198
= 44411 1
* 142 7795
* 394 3286
= 44423 1
* 7963 394
* 3566 1
* 5 1077
= 44426 44427
spec 85 142 7959
spec 44428 394 44429
* 1378 394
* 1095 542
= 44432 5797
spec 13995 1 13996
refl 44431
law 44435
subst 44433 1378 7963 44434 44436
= 1 44432
spec 14950 1 14951
spec 7976 394 44439
subst 44438 44431 44422 44440 44436
subst 44424 44431 44425 44437 44441
subst 44424 44425 43808 44430 44442
* 394 1504
= 44444 1077
refl 14932
law 44446
subst 44445 1077 7795 15955 44447
* 25835 1
* 394 863
= 44449 44450
spec 14950 394 14951
spec 44451 1 44452
subst 44421 14932 44422 44448 44453
subst 44421 44422 43808 44443 44454
refl 44410
law 44456
subst 44420 14931 43808 44455 44457
subst 44413 44414 43931 44419 44458
* 43927 1
+ 44449 863
= 44460 44461
* 44078 1
* 38182 1
+ 44464 59
= 44463 44465
all 44466
spec 80 7198 4725
spec 44467 394 44468
spec 44462 1 44469
subst 44409 44410 43931 44459 44470
refl 44406
law 44472
subst 44408 44401 43931 44471 44473
+ 1 44403
= 44404 44475
spec 56 1 4725
refl 44402
law 44478
subst 44476 55 1 44477 44479
subst 44405 44406 43932 44474 44480
* 43928 1
+ 55 44460
= 44482 44483
spec 7084 43924 7085
spec 44484 1 44485
subst 44400 44402 43932 44481 44486
= 43800 64
subst 44488 2039 43925 44153 43803
subst 44397 44398 43932 44487 44489
refl 44394
law 44491
subst 44396 42709 43932 44490 44492
+ 1 43800
= 43806 44494
= 43797 1
= 43797 16034
= 43796 1
= 43796 70
refl 43793
law 44500
subst 44499 2039 43925 44153 44501
subst 44498 43958 43819 43998 44502
refl 43794
law 44504
subst 44497 43793 43819 44503 44505
subst 44496 43846 43812 43881 44506
+ 43794 42709
refl 44508
law 44509
subst 44495 43794 43812 44507 44510
subst 43807 44394 44168 44493 44511
subst 43807 44168 43815 44393 44512
subst 43807 43815 43787 44167 44513
subst 43799 42709 17 43805 44514
subst 43792 43794 542 43795 44515
mp 43788 43789 44516
intro 44517
mp 43785 4725 44518
intro 44519
gen 44520
mp 43780 4725 44521
intro 44522
dne 44523
mp 43777 4725 44524
intro 44525
gen 44526
mp 495 43773 44527
intro 44528
dne 44529
mp 509 43767 44530
intro 44531
intro 44532
intro 44533
gen 44534
gen 44535
gen 44536
gen 44537
gen 44538
mp 519 43760 44539
intro 44540
* 696 1660
+ 127 44542
= 44543 1
* 1 3867
* 127 127
* 17 44546
* 1 44547
+ 17 1797
+ 5 44549
+ 44548 44550
+ 35863 44551
+ 44545 44552
+ 64 44553
* 5 1660
+ 44555 127
* 44556 591
+ 44557 17
= 1 44558
= 44558 1
+ 44548 44549
+ 35863 44561
+ 44545 44562
+ 64 44563
+ 44564 5
* 5 1792
* 142 142
* 127 44567
* 5 44568
+ 127 1506
+ 44569 44570
+ 35782 44571
+ 44566 44572
+ 7197 44573
+ 44574 17
= 44575 1
+ 44563 5
+ 64 44577
+ 44573 17
+ 7197 44579
+ 7197 1
= 44580 44581
= 44579 1
+ 44562 5
+ 44545 44584
+ 44572 17
+ 44566 44586
+ 44566 1
= 44587 44588
= 44586 1
+ 44561 5
+ 35863 44591
+ 44571 17
+ 35782 44593
+ 35782 1
= 44594 44595
= 44593 1
+ 44549 5
+ 44548 44598
+ 44570 17
+ 44569 44600
+ 44569 1
= 44601 44602
= 44600 1
+ 5 1797
+ 17 44605
+ 127 25
+ 17 128
= 44607 44608
spec 8064 5 8065
spec 44609 1797 44610
+ 1797 5
+ 17 44612
+ 1506 17
+ 127 44614
= 44615 128
spec 15928 5 15929
refl 44613
law 44618
subst 44616 44612 44605 44617 44619
+ 44570 1
+ 127 15926
= 44621 44622
spec 8083 1797 8084
spec 44623 5 44624
subst 44604 44613 44606 44620 44625
subst 44604 44606 44550 44611 44626
refl 44599
law 44628
subst 44603 44598 44550 44627 44629
+ 44571 1
+ 44569 44621
= 44631 44632
* 394 394
* 142 44634
* 17 44635
+ 44636 5
+ 44637 1
+ 44636 8
= 44638 44639
all 44640
spec 23 44548 4725
spec 44641 44549 44642
spec 44633 5 44643
subst 44597 44599 44551 44630 44644
refl 44592
law 44646
subst 44596 44591 44551 44645 44647
+ 44572 1
+ 35782 44631
= 44649 44650
* 17 7198
+ 44652 5
+ 44653 1
+ 44652 8
= 44654 44655
all 44656
spec 23 35863 4725
spec 44657 44561 44658
spec 44651 5 44659
subst 44590 44592 44552 44648 44660
refl 44585
law 44662
subst 44589 44584 44552 44661 44663
+ 44573 1
+ 44566 44649
= 44665 44666
* 17 1503
+ 44668 5
+ 44669 1
+ 44668 8
= 44670 44671
all 44672
spec 23 44545 4725
spec 44673 44562 44674
spec 44667 5 44675
subst 44583 44585 44553 44664 44676
refl 44578
law 44678
subst 44582 44577 44553 44677 44679
+ 44574 1
+ 7197 44665
= 44681 44682
+ 44612 1
+ 1797 8
= 44684 44685
all 44686
spec 23 64 4725
spec 44687 44563 44688
spec 44683 5 44689
subst 44576 44578 44554 44680 44690
= 44558 42
= 44557 1
+ 35863 17
+ 64 44694
* 44695 7060
+ 35782 127
+ 7197 44697
* 44698 8056
= 44699 1
+ 64 44545
+ 44701 44562
+ 7197 44566
+ 44703 1
+ 7197 44588
= 44704 44705
spec 44687 44545 44688
spec 44706 44562 44707
* 64 7060
* 44694 7060
+ 44709 44710
* 7197 8056
* 44697 8056
+ 44712 44713
= 44714 1
+ 44701 44710
+ 44703 44713
= 44717 44704
= 44713 1
+ 35863 44548
+ 44720 44549
+ 35782 44569
+ 44722 1
+ 35782 44602
= 44723 44724
spec 44657 44548 44658
spec 44725 44549 44726
* 35863 7060
* 17 7060
+ 44728 44729
* 35782 8056
* 127 8056
+ 44731 44732
= 44733 1
+ 44720 44729
+ 44722 44732
= 44736 44723
= 44732 1
+ 7528 1797
+ 9063 1506
= 44740 15927
refl 44739
law 44742
subst 44741 7528 17 35343 44743
* 127 246
+ 9063 268
= 44745 44746
spec 16026 51 16027
spec 44747 127 44748
subst 44738 44739 44549 44744 44749
refl 44735
law 44751
subst 44737 44729 44549 44750 44752
+ 1 44732
= 44733 44754
= 44731 1
* 35863 51
* 35863 127
+ 44757 44758
* 35782 51
* 35782 142
+ 44760 44761
= 44762 1
+ 35863 44758
+ 35782 44761
= 44765 44595
= 44761 1
* 1797 127
* 1 44768
* 1506 142
* 5 44770
= 44771 59
spec 15060 127 15061
refl 44769
law 44774
subst 44772 44768 44547 44773 44775
* 35782 1
* 5 15058
= 44777 44778
spec 85 1797 7959
spec 44779 127 44780
subst 44767 44769 44548 44776 44781
refl 44764
law 44783
subst 44766 44758 44548 44782 44784
+ 1 44761
= 44762 44786
spec 53 35863 4725
refl 44759
law 44789
subst 44787 44757 35863 44788 44790
subst 44763 44764 44720 44785 44791
* 35782 246
+ 44760 44777
= 44793 44794
* 44652 8
* 44652 5
* 44652 1
+ 44797 44798
= 44796 44799
all 44800
spec 74 35863 4725
spec 44801 51 44802
spec 44795 127 44803
subst 44756 44759 44720 44792 44804
refl 44730
law 44806
subst 44755 44728 44720 44805 44807
subst 44734 44735 44721 44753 44808
* 44697 1
+ 44777 268
= 44810 44811
* 44653 1
+ 44798 59
= 44813 44814
all 44815
spec 80 35863 4725
spec 44816 17 44817
spec 44812 7060 44818
subst 44719 44730 44721 44809 44819
subst 44719 44721 44562 44727 44820
refl 44716
law 44822
subst 44718 44710 44562 44821 44823
+ 1 44713
= 44714 44825
= 44712 1
* 64 51
* 64 127
+ 44828 44829
* 7197 51
* 7197 142
+ 44831 44832
= 44833 1
+ 64 44829
+ 7197 44832
= 44836 44581
spec 28285 127 28286
refl 44835
law 44839
subst 44837 44829 44545 44838 44840
+ 1 44832
= 44833 44842
spec 53 64 4725
refl 44830
law 44845
subst 44843 44828 64 44844 44846
subst 44834 44835 44701 44841 44847
* 7197 246
+ 44831 28283
= 44849 44850
* 1797 8
* 1797 5
+ 44853 16068
= 44852 44854
all 44855
spec 74 64 4725
spec 44856 51 44857
spec 44851 127 44858
subst 44827 44830 44701 44848 44859
refl 44711
law 44861
subst 44826 44709 44701 44860 44862
subst 44715 44716 44702 44824 44863
* 44698 1
+ 28283 44810
= 44865 44866
* 44612 1
+ 16068 59
= 44868 44869
all 44870
spec 80 64 4725
spec 44871 44694 44872
spec 44867 7060 44873
subst 44700 44711 44702 44864 44874
subst 44700 44702 44564 44708 44875
* 44695 313
* 44698 591
= 44878 44865
= 591 1
spec 16035 51 16036
= 1 8068
= 8068 1
= 44131 208
refl 7102
law 44885
subst 44884 6202 127 6204 44886
addS 127 0
law 44888
subst 44883 7102 313 44887 44889
refl 7097
law 44891
subst 44882 7097 313 44890 44892
subst 44880 7097 7060 44881 44893
refl 44877
law 44895
subst 44879 313 7060 44894 44896
* 1 591
= 44557 44898
= 44556 1
+ 64 35863
+ 44901 17
+ 7197 35782
+ 44903 1
+ 7197 44595
= 44904 44905
spec 44687 35863 44688
spec 44906 17 44907
= 44556 7093
= 44555 1
* 1 44605
* 5 25
+ 7197 59
= 44912 44913
spec 73 5 44016
spec 44914 1797 44915
= 44555 59
= 1660 1
= 1660 42
refl 475
law 44920
subst 44919 378 1797 15043 44921
subst 44918 44612 44605 44617 44922
refl 478
law 44924
subst 44917 475 44605 44923 44925
subst 44910 44911 44901 44916 44926
refl 479
law 44928
subst 44909 478 44901 44927 44929
subst 44900 44902 44695 44908 44930
refl 480
law 44932
subst 44899 479 44695 44931 44933
subst 44693 44877 44696 44897 44934
subst 44693 44696 44564 44876 44935
refl 481
law 44937
subst 44692 480 44564 44936 44938
subst 44560 44565 44554 44691 44939
subst 44559 481 44554 44940 44938
+ 44548 44605
+ 35863 44942
+ 44545 44943
+ 64 44944
+ 17 44945
+ 17 1506
+ 44569 44947
+ 35782 44948
+ 44566 44949
+ 7197 44950
+ 127 44951
= 44952 1
+ 17 44944
+ 64 44954
+ 127 44950
+ 7197 44956
= 44957 44581
= 44956 1
+ 17 44943
+ 44545 44960
+ 127 44949
+ 44566 44962
= 44963 44588
= 44962 1
+ 17 44942
+ 35863 44966
+ 127 44948
+ 35782 44968
= 44969 44595
= 44968 1
+ 44548 44606
+ 127 44947
+ 44569 44973
= 44974 44602
refl 44972
law 44976
subst 44975 44606 44550 44611 44977
+ 127 44602
+ 44569 128
= 44979 44980
spec 8064 44548 8065
spec 44981 44605 44982
subst 44971 44972 44551 44978 44983
refl 44967
law 44985
subst 44970 44966 44551 44984 44986
+ 127 44595
+ 35782 128
= 44988 44989
spec 8064 35863 8065
spec 44990 44942 44991
subst 44965 44967 44552 44987 44992
refl 44961
law 44994
subst 44964 44960 44552 44993 44995
+ 127 44588
+ 44566 128
= 44997 44998
spec 8064 44545 8065
spec 44999 44943 45000
subst 44959 44961 44553 44996 45001
refl 44955
law 45003
subst 44958 44954 44553 45002 45004
+ 127 44581
+ 7197 128
= 45006 45007
spec 8064 64 8065
spec 45008 44944 45009
subst 44953 44955 44554 45005 45010
= 44543 128
= 44542 1
+ 1 3781
+ 51 45014
* 45015 44605
+ 5 7955
+ 51 45017
* 45018 44947
= 45019 1
+ 44545 44720
+ 64 45021
+ 44605 45022
+ 44566 44722
+ 7197 45024
+ 44947 45025
= 45026 1
+ 44548 1797
+ 35863 45028
+ 44545 45029
+ 64 45030
+ 5 45031
+ 44569 1506
+ 35782 45033
+ 44566 45034
+ 7197 45035
+ 17 45036
= 45037 1
+ 5 45030
+ 64 45039
+ 17 45035
+ 7197 45041
= 45042 44581
= 45041 1
+ 5 45029
+ 44545 45045
+ 17 45034
+ 44566 45047
= 45048 44588
= 45047 1
+ 5 45028
+ 35863 45051
+ 17 45033
+ 35782 45053
= 45054 44595
+ 17 44602
+ 44569 25
= 45056 45057
spec 44199 44548 44200
spec 45058 1797 45059
refl 45052
law 45061
subst 45055 45051 44942 45060 45062
+ 17 44595
+ 35782 25
= 45064 45065
spec 44199 35863 44200
spec 45066 45028 45067
subst 45050 45052 44943 45063 45068
refl 45046
law 45070
subst 45049 45045 44943 45069 45071
+ 17 44588
+ 44566 25
= 45073 45074
spec 44199 44545 44200
spec 45075 45029 45076
subst 45044 45046 44944 45072 45077
refl 45040
law 45079
subst 45043 45039 44944 45078 45080
+ 17 44581
+ 7197 25
= 45082 45083
spec 44199 64 44200
spec 45084 45030 45085
subst 45038 45040 44945 45081 45086
+ 1797 45022
+ 5 45088
+ 1506 45025
+ 17 45090
= 45091 25
= 45090 1
+ 1797 45021
+ 64 45094
+ 1506 45024
+ 7197 45096
= 45097 44581
= 45096 1
+ 1797 44720
+ 44545 45100
+ 1506 44722
+ 44566 45102
= 45103 44588
= 45102 1
+ 1797 44548
+ 35863 45106
+ 1506 44569
+ 35782 45108
= 45109 44595
spec 15928 44548 15929
refl 45107
law 45112
subst 45110 45106 45028 45111 45113
+ 1506 44595
+ 35782 15926
= 45115 45116
+ 7198 8
+ 5 38180
= 45118 45119
all 45120
spec 34 1797 4725
spec 45121 35863 45122
spec 45117 44548 45123
subst 45105 45107 45029 45114 45124
refl 45101
law 45126
subst 45104 45100 45029 45125 45127
+ 1506 44588
+ 44566 15926
= 45129 45130
spec 45121 44545 45122
spec 45131 44720 45132
subst 45099 45101 45030 45128 45133
refl 45095
law 45135
subst 45098 45094 45030 45134 45136
+ 1506 44581
+ 7197 15926
= 45138 45139
spec 45121 64 45122
spec 45140 45021 45141
subst 45093 45095 45031 45137 45142
refl 45089
law 45144
subst 45092 45088 45031 45143 45145
+ 44947 1
+ 17 15926
= 45147 45148
spec 43877 1797 43878
spec 45149 45022 45150
subst 45027 45089 45032 45146 45151
subst 45027 45032 44945 45087 45152
* 51 44605
* 45014 44605
+ 45154 45155
* 51 44947
* 45017 44947
+ 45157 45158
= 45159 1
+ 44605 45155
+ 44947 45158
= 45162 45147
= 45158 1
+ 44545 44548
+ 44901 45165
+ 44566 44569
+ 44903 45167
= 45168 1
+ 35863 45165
+ 64 45170
+ 35782 45167
+ 7197 45172
= 45173 44581
+ 35782 44588
+ 44566 44595
= 45175 45176
+ 44652 1
+ 5 45178
= 44655 45179
all 45180
spec 34 35863 4725
spec 45181 44545 45182
spec 45177 44548 45183
refl 45171
law 45185
subst 45174 45170 45021 45184 45186
spec 44906 45165 44907
subst 45169 45171 45022 45187 45188
* 3781 44605
+ 44911 45190
* 5 44947
* 7955 44947
+ 45192 45193
= 45194 1
+ 44901 45190
+ 44903 45193
= 45197 44904
= 45193 1
* 3781 5
* 3781 1797
+ 45200 45201
* 7955 17
* 7955 1506
+ 45203 45204
= 45205 1
+ 44545 45201
+ 44566 45204
= 45208 44588
= 45204 1
* 127 1797
* 1 45211
* 142 1506
* 5 45213
= 45214 59
= 45213 1
* 378 127
* 1286 142
= 45218 7963
refl 45217
law 45220
subst 45219 378 1797 15043 45221
= 1 45218
spec 15073 127 15074
subst 45223 45217 45211 45224 45221
subst 45216 45217 44768 45222 45225
subst 45216 44768 44547 44773 45226
refl 45212
law 45228
subst 45215 45211 44547 45227 45229
spec 7958 1797 7960
subst 45210 45212 44548 45230 45231
refl 45207
law 45233
subst 45209 45201 44548 45232 45234
+ 1 45204
= 45205 45236
= 45203 1
* 1 163
* 5 161
= 45240 59
refl 45239
law 45242
subst 45241 163 3867 35798 45243
spec 7958 5 7960
subst 45238 45239 44545 45244 45245
refl 45202
law 45247
subst 45237 45200 44545 45246 45248
subst 45206 45207 45165 45235 45249
* 7955 25
+ 45203 7956
= 45251 45252
* 1787 8
* 1787 5
* 1787 1
+ 45255 45256
= 45254 45257
all 45258
spec 74 3781 4725
spec 45259 5 45260
spec 45253 1797 45261
subst 45199 45202 45165 45250 45262
refl 45196
law 45264
subst 45198 45190 45165 45263 45265
+ 1 45193
= 45194 45267
refl 45191
law 45269
subst 45268 44911 44901 44916 45270
subst 45195 45196 45166 45266 45271
* 45017 1
+ 59 7956
= 45273 45274
spec 79 3781 44042
spec 45275 44605 45276
subst 45164 45191 45166 45272 45277
subst 45164 45166 45022 45189 45278
refl 45161
law 45280
subst 45163 45155 45022 45279 45281
+ 1 45158
= 45159 45283
= 45157 1
* 51 1797
+ 1151 45286
* 51 1506
+ 12792 45288
= 45289 1
+ 5 45286
+ 17 45288
= 45292 25
spec 56 1797 4725
refl 45291
law 45295
subst 45293 45286 1797 45294 45296
+ 1 45288
= 45289 45298
spec 56 5 4725
refl 45287
law 45301
subst 45299 1151 5 45300 45302
subst 45290 45291 44605 45297 45303
* 51 25
+ 12792 55
= 45305 45306
* 51 8
+ 1151 55
= 45308 45309
all 45310
spec 74 51 4725
spec 45311 5 45312
spec 45307 1797 45313
subst 45285 45287 44605 45304 45314
refl 45156
law 45316
subst 45284 45154 44605 45315 45317
subst 45160 45161 45023 45282 45318
* 45018 1
+ 55 45273
= 45320 45321
spec 7084 45014 7085
spec 45322 44605 45323
subst 45020 45156 45023 45319 45324
subst 45020 45023 44945 45153 45325
* 45015 475
* 45018 1660
= 45328 45320
refl 45327
law 45330
subst 45329 475 44605 44923 45331
* 1 1660
= 44542 45333
= 696 1
+ 45014 51
+ 45017 51
= 45337 1
+ 51 3781
+ 1 45339
+ 5 246
+ 51 8
= 45341 45342
spec 34 1 4725
spec 33 51 45344
spec 45343 3781 45345
+ 3781 51
+ 1 45347
+ 7955 51
+ 5 45349
= 45350 8
+ 7955 1
+ 1 7955
= 45352 45353
spec 15 3781 4725
spec 45354 51 45355
refl 45348
law 45357
subst 45351 45347 45339 45356 45358
+ 45017 1
+ 5 45352
= 45360 45361
spec 22 3781 43918
spec 45362 51 45363
subst 45338 45348 45340 45359 45364
subst 45338 45340 45015 45346 45365
s 45014
= 1 45337
+ 45014 0
s 45369
+ 45017 0
s 45371
= 45372 208
add0 45014
law 45374
refl 45370
law 45376
subst 45373 45369 45014 45375 45377
addS 45014 0
law 45379
subst 45338 45370 45367 45378 45380
refl 45336
law 45382
subst 45368 45336 45367 45381 45383
= 696 208
= 598 1
* 8056 5
= 45387 1
+ 1151 1123
= 45389 1
+ 1 268
+ 5 1123
= 45392 8
refl 45391
law 45394
subst 45393 268 3781 7966 45395
+ 1 1123
= 45389 45397
refl 7078
law 45399
subst 45398 55 1 44477 45400
subst 45390 45391 45014 45396 45401
* 8056 1
+ 55 1378
= 45403 45404
spec 7084 127 7085
spec 45405 1 45406
subst 45388 7078 45014 45402 45407
= 598 64
refl 318
law 45410
subst 45409 313 7060 44894 45411
subst 45386 7077 45014 45408 45412
refl 474
law 45414
subst 45385 318 45014 45413 45415
subst 45335 45367 45336 45384 45416
subst 45335 45336 45015 45366 45417
refl 476
law 45419
subst 45334 474 45015 45418 45420
subst 45013 45327 45016 45332 45421
subst 45013 45016 44945 45326 45422
refl 477
law 45424
subst 45012 476 44945 45423 45425
subst 44544 44946 44554 45011 45426
subst 44544 44554 481 44941 45427
gen 45428
gen 45429
gen 45430
gen 45431
mp 486 44541 45432
intro 45433
imp 453 43395
all 45435
imp 45436 89
all 45437
imp 45438 89
imp 219 45439
all 45440
spec 45440 1 4725
spec 107 1 4725
mp 107 45442 45443
intro 45444
imp 317 43395
all 45446
imp 45447 89
all 45448
imp 45449 89
imp 409 45450
imp 45440 45451
all 45452
imp 1169 464
all 45454
imp 45455 89
all 45456
imp 45457 89
imp 112 45458
ind 45440
s 36779
* 45461 1
* 333 0
s 45463
= 45462 45464
imp 45465 89
all 45466
imp 45467 89
imp 1169 45468
all 45469
spec 45456 0 4725
mp 45470 45471 40474
intro 45472
intro 45473
mp 45459 45460 45474
spec 42673 5 42674
mp 117 45476 32461
mp 409 45477 4725
mp 219 4725 45478
* 21091 17
s 45480
= 43403 45481
imp 45482 89
all 45483
imp 45484 89
imp 32778 45485
all 45486
imp 45487 89
all 45488
imp 45489 89
* 414 5
= 45491 43575
imp 45492 89
all 45493
imp 45494 89
imp 45495 89
all 45496
* 544 5
= 45498 43586
imp 45499 89
all 45500
imp 45501 89
imp 45502 89
all 45503
imp 45504 89
imp 1628 45505
imp 22080 45506
imp 42329 45507
imp 1072 45508
imp 30452 807
imp 259 45510
all 45511
* 715 5
s 43611
= 45513 45514
imp 45515 89
all 45516
imp 45517 89
imp 45518 89
all 45519
imp 45520 89
imp 409 45521
imp 36080 45522
imp 45512 45523
imp 858 45524
all 45525
imp 393 1039
imp 259 45527
all 45528
* 748 5
* 1332 1
s 45531
= 45530 45532
imp 45533 89
all 45534
imp 45535 89
imp 45536 89
all 45537
imp 45538 89
imp 409 45539
imp 405 45540
imp 45529 45541
imp 1017 45542
all 45543
all 45544
spec 430 127 4725
spec 45545 17 45546
spec 45526 17 45547
spec 45509 5 45548
mp 389 45549 4725
mp 401 45550 4725
mp 22076 45551 22118
mp 770 45552 4725
* 21114 17
s 45554
= 43728 45555
imp 45556 89
all 45557
imp 45558 89
imp 1967 45559
all 45560
imp 45561 89
all 45562
imp 45563 89
* 2184 1
* 34643 17
s 45566
= 45565 45567
imp 45568 89
all 45569
imp 45570 89
imp 1309 45571
all 45572
imp 45573 89
all 45574
imp 45575 89
* 142 45555
+ 45577 17
* 21114 45578
s 45579
= 43728 45580
imp 45581 89
all 45582
imp 45583 89
imp 1967 45584
all 45585
* 17 43575
+ 45587 1
spec 45574 45588 4725
* 748 1
= 45590 5
imp 45591 89
all 45592
imp 45593 89
s 43800
* 43451 45595
* 127 45595
+ 45597 5
* 21091 45598
s 45599
= 1 45580
* 21114 1
s 45602
* 142 45603
+ 45604 1
* 21114 45605
s 45606
* 43704 45603
= 45607 45608
* 34643 1
s 45610
* 5 45611
+ 45612 1
* 34643 45613
s 45614
* 34643 5
s 45616
* 45617 45611
= 45615 45618
all 45619
spec 441 21091 4725
spec 45620 127 45621
spec 45609 5 45622
refl 45600
law 45624
subst 45601 45600 45596 45623 45625
* 43704 45555
= 43728 45627
imp 45628 89
all 45629
imp 45630 89
* 34643 394
s 45632
= 45590 45633
imp 45634 89
all 45635
imp 45636 89
* 45633 5
= 45590 45638
imp 45639 89
all 45640
imp 45641 89
imp 45637 45642
= 43656 17
imp 45644 89
all 45645
imp 45646 89
= 43656 69
imp 45648 89
all 45649
imp 45650 89
imp 45647 45651
all 45652
* 208 542
s 45654
spec 279 45655 4725
spec 45653 43451 45656
spec 45643 45595 45657
= 45565 45633
imp 45659 89
all 45660
imp 45661 89
imp 862 45662
spec 45663 1 4725
spec 224 142 40010
spec 281 142 25963
mp 1967 45666 4725
mp 27036 45665 45667
mp 30042 45668 4725
mp 1076 45664 45669
mp 43732 45658 45670
mp 45631 4725 45671
intro 45672
* 34643 127
s 45674
* 45633 45675
= 45565 45676
imp 45677 89
all 45678
imp 45679 89
subst 792 1 142 4725 7516
* 30121 1
= 45682 5
imp 45683 89
all 45684
imp 45685 89
* 45595 43451
= 1 45627
* 43704 1
* 1 43704
= 45689 45690
spec 66 43451 4725
spec 45691 45595 45692
refl 45596
law 45694
subst 45688 45596 45687 45693 45695
* 30082 1
= 45697 45555
imp 45698 89
all 45699
imp 45700 89
= 45682 45675
imp 45702 89
all 45703
imp 45704 89
* 45675 5
= 45682 45706
imp 45707 89
all 45708
imp 45709 89
imp 45705 45710
* 3810 753
s 45712
* 45713 1
= 45714 17
imp 45715 89
all 45716
imp 45717 89
= 45714 69
imp 45719 89
all 45720
imp 45721 89
imp 45718 45722
all 45723
spec 279 2622 4725
spec 45724 45595 45725
spec 45711 43451 45726
* 2622 17
= 45728 45595
spec 45699 17 4725
mp 45729 45730 4725
intro 45731
mp 45701 45727 45732
subst 45686 45687 45596 45696 45733
subst 45680 142 1 45681 45734
mp 45631 4725 45735
intro 45736
mp 30042 45673 45737
intro 45738
dne 45739
subst 45594 45596 45600 45626 45740
intro 45741
gen 45742
mp 45586 45589 45743
intro 45744
mp 45576 4725 45745
intro 45746
gen 45747
mp 45494 4725 45748
intro 45749
dne 45750
mp 45564 4725 45751
intro 45752
gen 45753
mp 45497 45553 45754
intro 45755
dne 45756
mp 45490 4725 45757
intro 45758
gen 45759
mp 45438 45479 45760
intro 45761
dne 45762
intro 45763
intro 45764
gen 45765
mp 45453 45475 45766
mp 45441 45445 45767
intro 45768
intro 45769
gen 45770
gen 45771
mp 473 45434 45772
intro 45773
* 17 39874
+ 45775 5
* 127 45776
s 45777
= 45778 1
* 17 17
* 5 45780
* 1 45781
+ 15933 7197
+ 45782 45783
+ 51 45784
s 378
* 45786 39874
= 1 45787
= 45787 1
+ 51 7197
+ 51 15933
* 45790 45791
+ 51 1797
+ 51 3867
* 45793 45794
= 45795 1
+ 45782 7197
+ 45791 45797
* 5 44547
+ 45799 1797
+ 45794 45800
= 45801 1
+ 15933 45797
+ 51 45803
+ 3867 45800
+ 51 45805
= 45806 246
+ 45799 1
+ 3867 45808
+ 3867 1
+ 45799 45810
= 45809 45811
+ 1792 8
+ 1792 1
+ 5 45814
= 45813 45815
all 45816
spec 34 15933 4725
spec 45817 45782 45818
spec 45812 7197 45819
refl 45804
law 45821
subst 45807 45803 45784 45820 45822
+ 45794 1
+ 51 45810
= 45824 45825
+ 7080 1
= 45827 45342
all 45828
spec 23 51 4725
spec 45829 15933 45830
spec 45826 45797 45831
subst 45802 45804 45785 45823 45832
* 51 45791
* 7197 45791
+ 45834 45835
* 51 45794
* 1797 45794
+ 45837 45838
= 45839 1
+ 45791 45835
+ 45794 45838
= 45842 45824
= 45838 1
+ 7197 45782
+ 1797 1
+ 1 1797
= 45846 45847
spec 15 7197 4725
spec 45848 45782 45849
* 7197 15933
+ 44831 45851
* 1797 51
* 1797 3867
+ 45853 45854
= 45855 1
+ 7197 45851
+ 1797 45854
= 45858 45846
= 45854 1
* 1 45780
* 5 45861
* 5 44546
* 17 45863
= 45864 1
* 64 45780
spec 28285 45780 28286
* 59 45780
* 69 44546
* 1 44546
= 45869 45870
refl 45868
law 45872
subst 45871 59 64 28271 45873
= 1 45869
spec 84 45780 28295
subst 45875 45868 45862 45876 45873
subst 45865 45868 45866 45874 45877
subst 45865 45866 45782 45867 45878
* 17 15933
* 5 45880
* 127 3867
* 17 45882
= 45883 70
= 45882 1
* 15933 17
spec 15998 17 15999
* 70 17
* 163 127
= 45889 3781
refl 45888
law 45891
subst 45890 70 15933 15974 45892
= 1 45889
spec 16010 17 16011
subst 45894 45888 45880 45895 45892
subst 45885 45888 45886 45893 45896
subst 45885 45886 45861 45887 45897
refl 45881
law 45899
subst 45884 45880 45861 45898 45900
spec 16070 15933 16073
subst 45860 45881 45862 45901 45902
subst 45860 45862 45782 45879 45903
refl 45857
law 45905
subst 45859 45851 45782 45904 45906
+ 1 45854
= 45855 45908
spec 53 7197 4725
refl 45852
law 45911
subst 45909 44831 7197 45910 45912
subst 45856 45857 45845 45907 45913
* 1797 246
+ 45853 16068
= 45915 45916
* 1506 8
+ 35784 15058
= 45918 45919
all 45920
spec 74 7197 4725
spec 45921 51 45922
spec 45917 15933 45923
subst 45844 45852 45845 45914 45924
subst 45844 45845 45797 45850 45925
refl 45841
law 45927
subst 45843 45835 45797 45926 45928
+ 1 45838
= 45839 45930
= 45837 1
* 51 15933
+ 12864 45933
* 51 3867
+ 12864 45935
= 45936 1
+ 51 45933
+ 51 45935
= 45939 246
spec 56 15933 4725
refl 45938
law 45942
subst 45940 45933 15933 45941 45943
+ 1 45935
= 45936 45945
refl 45934
law 45947
subst 45946 12864 51 12866 45948
subst 45937 45938 45791 45944 45949
* 51 246
+ 12864 55
= 45951 45952
spec 45311 51 45312
spec 45953 15933 45954
subst 45932 45934 45791 45950 45955
refl 45836
law 45957
subst 45931 45834 45791 45956 45958
subst 45840 45841 45798 45929 45959
* 45793 1
+ 55 16068
= 45961 45962
spec 7084 7197 7085
spec 45963 45791 45964
subst 45796 45836 45798 45960 45965
subst 45796 45798 45785 45833 45966
* 45790 432
* 45793 39874
= 45969 45961
= 39874 1
+ 15933 51
+ 1 3867
= 45810 45973
spec 15 15933 4725
spec 45974 51 45975
s 15933
+ 3867 51
= 1 45978
= 45978 1
+ 15933 0
s 45981
+ 3867 0
s 45983
= 45984 208
add0 15933
law 45986
refl 45982
law 45988
subst 45985 45981 15933 45987 45989
addS 15933 0
law 45991
subst 45980 45982 45977 45990 45992
refl 45972
law 45994
subst 45979 45972 45977 45993 45995
= 39874 208
refl 432
law 45998
subst 45997 70 15933 15974 45999
subst 45971 45977 45972 45996 46000
subst 45971 45972 45791 45976 46001
refl 45968
law 46003
subst 45970 432 45791 46002 46004
* 1 39874
= 45787 46006
= 45786 1
+ 7197 51
spec 45848 51 45849
s 7197
+ 1797 51
= 1 46012
= 46012 1
+ 7197 0
s 46015
+ 1797 0
s 46017
= 46018 208
add0 7197
law 46020
refl 46016
law 46022
subst 46019 46015 7197 46021 46023
addS 7197 0
law 46025
subst 46014 46016 46011 46024 46026
refl 46009
law 46028
subst 46013 46009 46011 46027 46029
= 45786 208
refl 437
law 46032
subst 46031 69 7197 16078 46033
subst 46008 46011 46009 46030 46034
subst 46008 46009 45790 46010 46035
refl 438
law 46037
subst 46007 437 45790 46036 46038
subst 45789 45968 45792 46005 46039
subst 45789 45792 45785 45967 46040
subst 45788 438 45785 46041 46038
+ 45784 51
+ 3867 1797
+ 45799 46044
+ 46045 51
= 46046 1
+ 51 45783
+ 45782 46048
+ 45799 246
+ 51 45808
= 46050 46051
* 17 44568
+ 46053 8
+ 46053 1
+ 5 46055
= 46054 46056
all 46057
spec 34 45782 4725
spec 46058 51 46059
spec 46052 45783 46060
+ 45783 51
+ 45782 46062
+ 46044 51
+ 45799 46064
= 46065 45808
= 46064 1
+ 15933 45790
+ 3867 246
= 46069 45825
spec 45817 51 45818
spec 46070 7197 46071
+ 15933 46009
+ 3867 46012
= 46074 45810
refl 46073
law 46076
subst 46075 46009 45790 46010 46077
+ 46044 1
+ 3867 45846
= 46079 46080
+ 1792 5
+ 46082 1
= 46083 45813
all 46084
spec 23 15933 4725
spec 46085 7197 46086
spec 46081 51 46087
subst 46067 46073 46068 46078 46088
subst 46067 46068 46048 46072 46089
refl 46063
law 46091
subst 46066 46062 46048 46090 46092
+ 46045 1
+ 45799 46079
= 46094 46095
+ 46053 5
+ 46097 1
= 46098 46054
all 46099
spec 23 45782 4725
spec 46100 45783 46101
spec 46096 51 46102
subst 46047 46063 46049 46093 46103
subst 46047 46049 45785 46061 46104
s 45784
= 1 46046
+ 45784 0
s 46108
+ 46045 0
s 46110
= 46111 208
add0 45784
law 46113
refl 46109
law 46115
subst 46112 46108 45784 46114 46116
addS 45784 0
law 46118
subst 46047 46109 46106 46117 46119
refl 46043
law 46121
subst 46107 46043 46106 46120 46122
= 45778 208
= 45777 1
* 1 7197
+ 46126 5
+ 1 46127
* 17 46128
* 5 1797
+ 46130 17
+ 5 46131
* 127 46132
= 46133 1
* 17 46127
+ 70 46135
* 127 46131
+ 163 46137
= 46138 1
+ 15933 46135
+ 3867 46137
= 46141 45810
= 46137 1
* 17 46126
+ 46144 69
* 127 46130
+ 46146 378
= 46147 1
+ 45782 69
+ 45799 378
= 46150 45808
refl 46149
law 46152
subst 46151 69 7197 16078 46153
+ 1 378
= 46147 46155
= 46146 1
* 17 7197
* 1 46158
* 5 45211
= 46160 59
= 45211 1
* 7197 17
spec 16070 17 16073
* 69 17
= 45217 3781
refl 46165
law 46167
subst 46166 69 7197 16078 46168
= 1 45217
spec 16084 17 16085
subst 46170 46165 46158 46171 46168
subst 46162 46165 46163 46169 46172
subst 46162 46163 45781 46164 46173
refl 46159
law 46175
subst 46161 46158 45781 46174 46176
* 15933 7197
spec 15998 7197 15999
* 70 7197
* 163 1797
= 46181 35863
refl 46180
law 46183
subst 46182 70 15933 15974 46184
= 1 46181
spec 16010 7197 16011
subst 46186 46180 46144 46187 46184
subst 46157 46180 46178 46185 46188
subst 46157 46178 46159 46179 46189
subst 46157 46159 45782 46177 46190
refl 46145
law 46192
subst 46156 46144 45782 46191 46193
subst 46148 46149 45797 46154 46194
+ 46130 1
* 127 46196
+ 46146 268
= 46197 46198
spec 16026 46126 16027
spec 46199 5 46200
subst 46143 46145 45797 46195 46201
refl 46140
law 46203
subst 46142 46135 45797 46202 46204
+ 1 46137
= 46138 46206
refl 46136
law 46208
subst 46207 70 15933 15974 46209
subst 46139 46140 45803 46205 46210
spec 38240 46127 38241
subst 46134 46136 45803 46211 46212
subst 46134 45803 45784 45820 46213
= 45777 268
= 45776 1
+ 46127 1
+ 46131 5
= 46218 1
+ 46126 13
+ 46130 8
+ 5 46196
= 46221 46222
* 17 1506
+ 46224 8
+ 46224 1
+ 5 46226
= 46225 46227
all 46228
spec 34 46126 4725
spec 46229 1 46230
spec 46223 5 46231
+ 46126 8
+ 46130 18
= 46234 46196
refl 46233
law 46236
subst 46235 8 13 38949 46237
+ 46131 1
+ 46130 25
= 46239 46240
+ 46224 5
+ 46242 1
= 46243 46225
all 46244
spec 23 46126 4725
spec 46245 5 46246
spec 46241 1 46247
subst 46219 46233 46220 46238 46248
subst 46219 46220 46128 46232 46249
= 45776 13
= 45775 1
* 5 45791
* 17 45794
= 46254 1
+ 5 46126
spec 21892 46126 36530
* 5 15933
+ 7186 46258
* 17 3867
+ 7528 46260
= 46261 1
+ 5 46258
+ 17 46260
= 46264 25
= 46260 1
* 64 17
spec 28285 17 28286
* 59 17
* 69 127
= 46270 3781
refl 46269
law 46272
subst 46271 59 64 28271 46273
= 1 46270
spec 84 17 28295
subst 46275 46269 46258 46276 46273
subst 46266 46269 46267 46274 46277
subst 46266 46267 46126 46268 46278
refl 46263
law 46280
subst 46265 46258 46126 46279 46281
+ 1 46260
= 46261 46283
refl 46259
law 46285
subst 46284 7186 5 7187 46286
subst 46262 46263 46256 46282 46287
spec 43995 15933 43996
subst 46255 46259 46256 46288 46289
subst 46255 46256 46127 46257 46290
= 45775 70
refl 433
law 46293
subst 46292 432 45791 46002 46294
subst 46252 46253 46127 46291 46295
refl 434
law 46297
subst 46251 433 46127 46296 46298
subst 46216 46217 46128 46250 46299
refl 435
law 46301
subst 46215 434 46128 46300 46302
subst 46125 46129 45784 46214 46303
refl 436
law 46305
subst 46124 435 45784 46304 46306
subst 45779 46106 46043 46123 46307
subst 45779 46043 45785 46105 46308
subst 45779 45785 438 46042 46309
gen 46310
gen 46311
gen 46312
mp 442 45774 46313
intro 46314
* 1171 5
* 2622 1
s 46317
= 46316 46318
imp 46319 89
all 46320
imp 46321 89
imp 46322 89
all 46323
imp 46324 89
= 58 394
imp 46326 89
all 46327
spec 42328 208 4725
spec 250 1 4725
mp 250 46329 46330
imp 38074 89
spec 21931 127 21941
+ 208 5
= 46334 17
spec 451 5 4725
+ 6 17
= 46337 1
+ 51 13
+ 183 5
= 1 46340
= 46340 1
+ 7058 5
= 46343 1
+ 51 18
= 46345 246
refl 45342
law 46347
subst 46346 8 13 38949 46348
+ 7058 1
+ 51 25
= 46350 46351
spec 45829 5 45830
spec 46352 1 46353
subst 46344 45342 46339 46349 46354
= 46340 13
+ 5 51
spec 21892 51 36530
= 1 7092
= 7092 1
s 38547
= 7101 208
refl 46361
law 46363
subst 46362 38547 5 38550 46364
addS 5 0
law 46366
subst 46360 46361 6 46365 46367
refl 46357
law 46369
subst 46359 46357 6 46368 46370
subst 20195 46357 7080 46358 46371
refl 7
law 46373
subst 46356 6 7080 46372 46374
subst 46342 45827 46339 46355 46375
subst 46341 7 46339 46376 46374
+ 246 5
spec 45829 1 45830
spec 45828 5 46379
= 46337 42
spec 15 1 4725
spec 14 51 46382
= 1 46357
= 46357 1
s 18919
= 46361 208
add0 1
law 46388
refl 46386
law 46390
subst 46387 18919 1 46389 46391
addS 1 0
law 46393
subst 46385 46386 208 46392 46394
refl 18937
law 46396
subst 46384 18937 208 46395 46397
subst 2458 18937 246 46383 46398
refl 46334
law 46400
subst 46381 208 246 46399 46401
subst 46338 46378 46339 46380 46402
subst 46338 46339 7 46377 46403
subst 46338 7 17 4725 46404
mp 46335 46336 46405
intro 46406
mp 453 46333 46407
mp 46332 46408 4725
mp 1628 46331 46409
* 2786 5
s 45697
= 46411 46412
imp 46413 89
all 46414
imp 46415 89
imp 46416 89
all 46417
imp 46418 89
* 1171 1
* 1170 1170
* 1170 46421
s 46422
= 46420 46423
imp 46424 89
all 46425
= 246 1170
imp 46427 89
all 46428
imp 46429 89
spec 376 410 4725
= 246 598
imp 46432 89
all 46433
imp 46434 89
imp 259 46435
imp 36744 46436
spec 266 183 4725
spec 46437 394 46438
mp 32518 46439 43553
mp 858 46440 4725
mp 46430 46431 46441
* 26336 5
s 45682
= 46443 46444
imp 46445 89
all 46446
imp 46447 89
imp 46448 89
all 46449
imp 46450 89
* 591 17
* 591 2785
* 46452 46453
+ 46454 5
* 2786 46455
= 46456 46412
imp 46457 89
all 46458
imp 46459 89
* 313 1170
* 5770 46461
+ 46462 1
spec 46449 46463 4725
* 1171 46463
* 2622 46462
s 46466
= 46465 46467
spec 46458 46462 4725
= 46456 1
* 1171 46462
+ 46471 46420
* 2786 46454
+ 46473 46411
= 46474 1
+ 46471 46423
* 2785 2785
* 2785 46477
s 46478
+ 46473 46479
= 46480 1
* 543 46462
s 46482
+ 46471 46483
* 1879 46454
s 46485
+ 46473 46486
= 46487 1
+ 1171 543
* 46489 46462
s 46490
+ 2786 1879
* 46492 46454
s 46493
* 1 46454
s 46495
= 46494 46496
= 1 30082
= 30082 1
+ 313 183
* 46500 542
s 46501
+ 591 313
* 46503 549
s 46504
= 46505 1
+ 1170 543
s 46507
= 1 46492
+ 2786 1
+ 2785 1
s 46511
= 46510 46512
spec 11 1170 4725
spec 46513 543 46514
refl 46489
law 46516
subst 46509 46489 46508 46515 46517
= 46505 208
* 46503 1
+ 601 318
= 46520 46521
+ 593 5
* 46523 1
+ 42870 59
= 46524 46525
all 46526
spec 80 313 4725
spec 46527 183 46528
spec 46522 542 46529
refl 46502
law 46531
subst 46519 46501 46507 46530 46532
subst 46506 46508 46489 46518 46533
s 5813
= 30082 46535
+ 313 17
s 46537
= 1 46503
addS 313 17
law 46540
refl 46500
law 46542
subst 46539 46500 46538 46541 46543
= 593 208
+ 591 127
= 1 46546
refl 46537
law 46548
subst 46547 46537 142 4725 46549
refl 591
law 46551
subst 46545 142 46537 46550 46552
subst 44128 46538 46500 46544 46553
refl 2622
law 46555
subst 46536 591 46500 46554 46556
subst 46499 46502 46489 46534 46557
subst 46498 2622 46489 46558 46556
refl 46491
law 46560
subst 46497 46489 2622 46559 46561
+ 46471 46482
s 46563
+ 46473 46485
s 46565
= 46566 208
= 1 46493
* 46492 1
* 2786 1
* 1879 1
+ 46570 46571
= 46569 46572
+ 26336 5
* 46574 1
* 26336 1
+ 46576 59
= 46575 46577
all 46578
spec 80 1171 4725
spec 46579 543 46580
spec 46573 46462 46581
refl 46490
law 46583
subst 46568 46490 46563 46582 46584
refl 46564
law 46586
subst 46567 46563 46490 46585 46587
addS 46471 46482
law 46589
subst 46488 46564 46491 46588 46590
subst 46488 46491 46467 46562 46591
+ 46473 208
= 46480 46593
= 1 46485
= 46485 1
* 183 5770
* 542 46461
* 46597 46598
* 549 46453
* 1 46600
= 46601 46478
* 313 46452
= 1 46603
= 46603 1
* 313 36787
* 313 17
* 591 46607
= 46608 601
refl 46606
law 46610
subst 46609 36787 542 4725 46611
+ 46130 3867
+ 7197 46613
+ 5 46614
= 1 46608
= 46608 1
+ 5 7197
* 7060 46618
* 8056 44549
= 46620 1
+ 46618 46613
+ 44549 1
+ 17 45846
= 46623 46624
spec 43877 7197 43878
spec 46625 46613 46626
* 51 46618
* 127 46618
+ 46628 46629
* 51 44549
* 142 44549
+ 46631 46632
= 46633 1
+ 46618 46629
+ 44549 46632
= 46636 46623
= 46632 1
+ 3867 46130
+ 1 1792
= 45814 46640
spec 15 3867 4725
spec 46641 46130 46642
* 127 7197
+ 163 46644
* 142 1797
+ 161 46646
= 46647 1
+ 3867 46644
+ 1792 46646
= 46650 45814
= 46646 1
* 5 378
* 17 1286
= 46654 70
refl 46653
law 46656
subst 46655 378 1797 15043 46657
* 3867 17
spec 35793 17 35794
* 163 17
* 161 127
= 46662 3781
refl 46661
law 46664
subst 46663 163 3867 35798 46665
= 1 46662
spec 35804 17 35805
subst 46667 46661 46644 46668 46665
subst 46652 46661 46659 46666 46669
subst 46652 46659 46653 46660 46670
subst 46652 46653 46130 46658 46671
refl 46649
law 46673
subst 46651 46644 46130 46672 46674
+ 1 46646
= 46647 46676
refl 46645
law 46678
subst 46677 163 3867 35798 46679
subst 46648 46649 46639 46675 46680
* 142 25
+ 161 1378
= 46682 46683
* 394 8
+ 1095 1077
= 46685 46686
all 46687
spec 74 127 4725
spec 46688 5 46689
spec 46684 7197 46690
subst 46638 46645 46639 46681 46691
subst 46638 46639 46613 46643 46692
refl 46635
law 46694
subst 46637 46629 46613 46693 46695
+ 1 46632
= 46633 46697
= 46631 1
* 51 7197
+ 1151 46700
+ 12792 45286
= 46702 1
+ 5 46700
+ 17 45286
= 46705 25
spec 56 7197 4725
refl 46704
law 46708
subst 46706 46700 7197 46707 46709
+ 1 45286
= 46702 46711
refl 46701
law 46713
subst 46712 1151 5 45300 46714
subst 46703 46704 46618 46710 46715
spec 45307 7197 45313
subst 46699 46701 46618 46716 46717
refl 46630
law 46719
subst 46698 46628 46618 46718 46720
subst 46634 46635 46622 46696 46721
spec 45405 46618 45406
subst 46621 46630 46622 46722 46723
subst 46621 46622 46615 46627 46724
* 7060 36787
* 8056 46607
= 46727 45403
= 46607 1
* 7058 5
* 7060 17
= 46731 1
+ 1151 69
+ 12792 378
= 46734 1
+ 5 69
+ 17 378
= 46737 25
refl 46736
law 46739
subst 46738 69 7197 16078 46740
= 46734 46155
refl 46733
law 46743
subst 46742 1151 5 45300 46744
subst 46735 46736 46618 46741 46745
spec 7079 5 7086
subst 46732 46733 46618 46746 46747
= 46607 15933
refl 36787
law 46750
subst 46749 183 7058 7115 46751
subst 46729 46730 46618 46748 46752
refl 46726
law 46754
subst 46728 36787 46618 46753 46755
* 1 46607
= 46608 46757
subst 46758 313 7060 44894 46611
subst 46617 46726 46619 46756 46759
subst 46617 46619 46615 46725 46760
subst 46616 46606 46615 46761 46611
+ 5 3867
* 7058 46763
+ 17 1792
* 7060 46765
= 46766 1
+ 7197 46130
+ 46763 46768
+ 1797 46224
+ 46765 46770
= 46771 1
+ 3867 46768
+ 5 46773
+ 1792 46770
+ 17 46775
= 46776 25
= 46775 1
+ 7197 46639
+ 1792 46224
+ 1797 46780
= 46781 45846
refl 46779
law 46783
subst 46782 46639 46613 46643 46784
+ 1792 45846
+ 1797 45814
= 46786 46787
+ 1503 8
+ 5 16112
= 46789 46790
all 46791
spec 34 3867 4725
spec 46792 7197 46793
spec 46788 46130 46794
subst 46778 46779 46614 46785 46795
refl 46774
law 46797
subst 46777 46773 46614 46796 46798
+ 46765 1
+ 17 45814
= 46800 46801
spec 43877 3867 43878
spec 46802 46768 46803
subst 46772 46774 46615 46799 46804
* 51 46763
* 17 46763
+ 46806 46807
* 51 46765
* 127 46765
+ 46809 46810
= 46811 1
+ 46763 46807
+ 46765 46810
= 46814 46800
= 46810 1
+ 69 46260
* 127 1792
+ 378 46818
= 46819 1
+ 7197 46260
+ 1797 46818
= 46822 45846
= 46818 1
* 7197 127
spec 16070 127 16073
* 378 142
= 46827 7963
refl 46270
law 46829
subst 46828 69 7197 16078 46830
= 1 46827
spec 16084 127 16085
subst 46832 46270 46260 46833 46830
subst 46824 46270 46825 46831 46834
subst 46824 46825 46130 46826 46835
refl 46821
law 46837
subst 46823 46260 46130 46836 46838
+ 1 46818
= 46819 46840
refl 46817
law 46842
subst 46841 69 7197 16078 46843
subst 46820 46821 46768 46839 46844
* 127 25
+ 378 268
= 46846 46847
spec 16026 5 16027
spec 46848 3867 46849
subst 46816 46817 46768 46845 46850
refl 46813
law 46852
subst 46815 46807 46768 46851 46853
+ 1 46810
= 46811 46855
= 46809 1
+ 1151 45935
* 51 1792
+ 12792 46859
= 46860 1
+ 5 45935
+ 17 46859
= 46863 25
spec 56 3867 4725
refl 46862
law 46866
subst 46864 45935 3867 46865 46867
+ 1 46859
= 46860 46869
refl 46858
law 46871
subst 46870 1151 5 45300 46872
subst 46861 46862 46763 46868 46873
spec 45307 3867 45313
subst 46857 46858 46763 46874 46875
refl 46808
law 46877
subst 46856 46806 46763 46876 46878
subst 46812 46813 46769 46854 46879
spec 7079 46763 7086
subst 46767 46808 46769 46880 46881
subst 46767 46769 46615 46805 46882
* 7058 5770
* 7060 46452
= 46885 7077
= 46452 1
* 7060 5
* 8056 17
= 46889 1
+ 1151 163
+ 12792 161
= 46892 1
+ 5 163
+ 17 161
= 46895 25
refl 46894
law 46897
subst 46896 163 3867 35798 46898
+ 1 161
= 46892 46900
refl 46891
law 46902
subst 46901 1151 5 45300 46903
subst 46893 46894 46763 46899 46904
spec 45405 5 45406
subst 46890 46891 46763 46905 46906
= 46452 15933
refl 5770
law 46909
subst 46908 313 7060 44894 46910
subst 46887 46888 46763 46907 46911
refl 46884
law 46913
subst 46886 5770 46763 46912 46914
* 1 46452
= 46603 46916
refl 46597
law 46918
subst 46917 183 7058 7115 46919
subst 46605 46884 46764 46915 46920
subst 46605 46764 46615 46883 46921
subst 46605 46615 46606 46762 46922
subst 46605 46606 1170 46612 46923
subst 46604 46597 1170 46924 46919
* 2785 1
= 46926 46478
= 1 46600
= 46600 1
* 542 313
* 46930 1170
* 549 591
* 46932 2785
* 1 2785
= 46933 46934
spec 5814 313 5815
refl 46931
law 46937
subst 46935 46930 1170 46936 46938
= 1 46933
* 46932 1
* 549 601
= 46941 46942
spec 28260 313 28261
spec 46943 1170 46944
subst 46940 46931 46598 46945 46938
subst 46929 46931 46421 46939 46946
refl 46598
law 46948
subst 46928 46598 46421 46947 46949
refl 46422
law 46951
subst 46927 46421 46598 46950 46952
subst 46602 1170 46597 46925 46953
* 46452 1
* 1879 46955
* 46603 1022
= 46956 46957
* 2485 59
* 598 910
= 46959 46960
all 46961
* 17055 59
* 1230 70
= 46963 46964
all 46965
all 46966
spec 384 183 4725
spec 46967 542 46968
spec 46962 5770 46969
spec 46958 46461 46970
subst 46596 46599 46422 46954 46971
refl 46482
law 46973
subst 46595 46482 46422 46972 46974
refl 46476
law 46976
subst 46594 46422 46482 46975 46977
subst 46481 46484 46467 46592 46978
+ 46473 1
= 46474 46980
refl 46472
law 46982
subst 46981 46420 46423 4725 46983
subst 46475 46476 46467 46979 46984
+ 46454 1
* 2786 46986
+ 46473 46570
= 46987 46988
* 26336 8
+ 46443 46576
= 46990 46991
all 46992
spec 74 1171 4725
spec 46993 46462 46994
spec 46989 1 46995
subst 46470 46472 46467 46985 46996
mp 46468 46469 46997
intro 46998
mp 46460 46464 46999
intro 47000
mp 46451 4725 47001
intro 47002
gen 47003
mp 46426 46442 47004
intro 47005
dne 47006
mp 46419 4725 47007
intro 47008
gen 47009
mp 46328 46410 47010
intro 47011
dne 47012
mp 46325 4725 47013
intro 47014
gen 47015
mp 408 4725 47016
intro 47017
dne 47018
intro 47019
intro 47020
intro 47021
intro 47022
gen 47023
gen 47024
gen 47025
gen 47026
mp 431 46315 47027
intro 47028
* 1286 69
= 47030 1
* 127 83
* 127 69
* 142 47033
= 47034 1
* 127 28284
* 161 163
= 1 47037
spec 35804 70 35805
refl 380
law 47040
subst 47038 380 47036 47039 47041
= 47034 1378
= 47033 1
* 17 163
= 1 47045
= 47045 1
= 47045 70
refl 28284
law 47049
subst 47048 70 15933 15974 47050
subst 47047 46258 46126 46279 47051
subst 47046 28284 46126 47052 47050
* 17 64
= 46644 1
* 1 69
= 46653 59
refl 47056
law 47058
subst 47057 69 7197 16078 47059
* 15933 5
spec 15998 5 15999
* 70 5
= 46661 15933
refl 47063
law 47065
subst 47064 70 15933 15974 47066
= 1 46661
spec 16010 5 16011
subst 47068 47063 47054 47069 47066
subst 47055 47063 47061 47067 47070
subst 47055 47061 47056 47062 47071
subst 47055 47056 46126 47060 47072
= 47033 268
refl 83
law 47075
subst 47074 59 64 28271 47076
subst 47044 47054 46126 47073 47077
subst 47044 46126 28284 47053 47078
refl 47032
law 47080
subst 47043 83 28284 47079 47081
subst 47035 47036 380 47042 47082
spec 15073 59 15074
subst 47031 47032 380 47083 47084
gen 47085
gen 47086
gen 47087
gen 47088
mp 385 47029 47089
intro 47090
* 17 45780
s 47092
= 36790 47093
imp 47094 89
all 47095
imp 47096 89
s 59
* 6 47098
= 47099 371
spec 47095 47098 4725
s 64
* 208 47102
* 1 1
* 1 47104
s 47105
= 47103 47106
* 6 5
s 47108
* 3336 47109
= 47110 1
+ 47104 47105
+ 47104 47112
+ 47104 47113
+ 1 47114
+ 1 47115
+ 1 47116
+ 51 47117
+ 51 47118
* 208 208
* 208 47120
s 47121
* 6 6
* 6 47123
s 47124
= 1 47125
= 47125 1
+ 47118 51
+ 369 370
+ 369 47129
+ 369 47130
+ 5 47131
+ 5 47132
+ 5 47133
+ 51 47134
+ 47135 51
= 47136 1
+ 47117 51
+ 51 47138
+ 47134 51
+ 51 47140
= 47141 246
= 47140 1
+ 51 47116
+ 1 47144
spec 45343 47116 45345
+ 47116 51
+ 1 47147
+ 47133 51
+ 5 47149
= 47150 8
= 47149 1
+ 51 47115
+ 1 47153
spec 45343 47115 45345
+ 47115 51
+ 1 47156
+ 47132 51
+ 5 47158
= 47159 8
= 47158 1
+ 51 47114
+ 1 47162
spec 45343 47114 45345
+ 47114 51
+ 1 47165
+ 47131 51
+ 5 47167
= 47168 8
= 47167 1
+ 51 47113
+ 47104 47171
+ 369 246
+ 369 1
+ 51 47174
= 47173 47175
+ 45780 8
+ 45780 1
+ 5 47178
= 47177 47179
all 47180
spec 34 47104 4725
spec 47181 51 47182
spec 47176 47113 47183
+ 47113 51
+ 47104 47185
+ 47130 51
+ 369 47187
= 47188 47174
= 47187 1
+ 51 47112
+ 47104 47191
spec 47176 47112 47183
+ 47112 51
+ 47104 47194
+ 47129 51
+ 369 47196
= 47197 47174
= 47196 1
+ 51 47105
+ 47104 47200
spec 47176 47105 47183
+ 47105 51
+ 47104 47203
+ 370 51
+ 369 47205
= 47206 47174
+ 370 1
+ 1 370
= 47208 47209
spec 15 47105 4725
spec 47210 51 47211
refl 47204
law 47213
subst 47207 47203 47200 47212 47214
+ 47129 1
+ 369 47208
= 47216 47217
+ 45780 5
+ 47219 1
= 47220 47177
all 47221
spec 23 47104 4725
spec 47222 47105 47223
spec 47218 51 47224
subst 47199 47204 47201 47215 47225
subst 47199 47201 47191 47202 47226
refl 47195
law 47228
subst 47198 47194 47191 47227 47229
+ 47130 1
+ 369 47216
= 47231 47232
spec 47222 47112 47223
spec 47233 51 47234
subst 47190 47195 47192 47230 47235
subst 47190 47192 47171 47193 47236
refl 47186
law 47238
subst 47189 47185 47171 47237 47239
+ 47131 1
+ 369 47231
= 47241 47242
spec 47222 47113 47223
spec 47243 51 47244
subst 47170 47186 47172 47240 47245
subst 47170 47172 47162 47184 47246
refl 47166
law 47248
subst 47169 47165 47162 47247 47249
+ 47132 1
+ 5 47241
= 47251 47252
spec 22 47114 43918
spec 47253 51 47254
subst 47161 47166 47163 47250 47255
subst 47161 47163 47153 47164 47256
refl 47157
law 47258
subst 47160 47156 47153 47257 47259
+ 47133 1
+ 5 47251
= 47261 47262
spec 22 47115 43918
spec 47263 51 47264
subst 47152 47157 47154 47260 47265
subst 47152 47154 47144 47155 47266
refl 47148
law 47268
subst 47151 47147 47144 47267 47269
+ 47134 1
+ 5 47261
= 47271 47272
spec 22 47116 43918
spec 47273 51 47274
subst 47143 47148 47145 47270 47275
subst 47143 47145 47118 47146 47276
refl 47139
law 47278
subst 47142 47138 47118 47277 47279
+ 47135 1
+ 51 47271
= 47281 47282
spec 45829 47117 45830
spec 47283 51 47284
subst 47137 47139 47119 47280 47285
s 47118
= 1 47136
+ 47118 0
s 47289
+ 47135 0
s 47291
= 47292 208
add0 47118
law 47294
refl 47290
law 47296
subst 47293 47289 47118 47295 47297
addS 47118 0
law 47299
subst 47137 47290 47287 47298 47300
refl 47128
law 47302
subst 47288 47128 47287 47301 47303
= 47125 208
= 47124 1
+ 1 47104
+ 1 47307
+ 51 47308
* 246 47309
+ 5 369
+ 5 47311
+ 51 47312
* 7080 47313
= 47314 1
+ 1 47113
+ 47309 47316
+ 5 47130
+ 47313 47318
= 47319 1
+ 47308 47316
+ 51 47321
+ 47312 47318
+ 51 47323
= 47324 246
= 47323 1
+ 47307 47316
+ 1 47327
+ 47311 47318
+ 5 47329
= 47330 8
= 47329 1
+ 47104 47316
+ 1 47333
+ 369 47318
+ 5 47335
= 47336 8
+ 369 8
+ 5 47174
= 47338 47339
spec 47181 1 47182
spec 47340 47113 47341
refl 47334
law 47343
subst 47337 47333 47115 47342 47344
+ 47311 1
= 47346 47339
spec 22 47104 43918
spec 47347 47316 47348
subst 47332 47334 47116 47345 47349
refl 47328
law 47351
subst 47331 47327 47116 47350 47352
+ 47312 1
+ 5 47346
= 47354 47355
spec 22 47307 43918
spec 47356 47316 47357
subst 47326 47328 47117 47353 47358
refl 47322
law 47360
subst 47325 47321 47117 47359 47361
+ 47313 1
+ 51 47354
= 47363 47364
spec 45829 47308 45830
spec 47365 47316 47366
subst 47320 47322 47118 47362 47367
* 51 47309
* 1 47309
+ 47369 47370
* 51 47313
* 5 47313
+ 47372 47373
= 47374 1
+ 47309 47370
+ 47313 47373
= 47377 47363
= 47373 1
* 1 47308
+ 52 47380
* 5 47312
+ 7186 47382
= 47383 1
+ 1 47380
+ 5 47382
= 47386 8
= 47382 1
* 1 47307
+ 47104 47389
* 5 47311
+ 369 47391
= 47392 47174
* 5 8
+ 369 59
= 47394 47395
spec 73 1 44016
spec 47396 47104 47397
refl 47390
law 47399
subst 47393 47389 47112 47398 47400
spec 47396 47307 47397
subst 47388 47390 47113 47401 47402
refl 47385
law 47404
subst 47387 47380 47113 47403 47405
+ 1 47382
= 47383 47407
refl 47381
law 47409
subst 47408 52 1 44024 47410
subst 47384 47385 47316 47406 47411
spec 44031 47308 44032
subst 47379 47381 47316 47412 47413
refl 47376
law 47415
subst 47378 47370 47316 47414 47416
+ 1 47373
= 47374 47418
= 47372 1
* 51 47308
+ 12864 47421
* 51 47312
+ 12864 47423
= 47424 1
+ 51 47421
+ 51 47423
= 47427 246
= 47423 1
* 51 47307
+ 55 47430
* 51 47311
+ 1151 47432
= 47433 1
+ 1 47430
+ 5 47432
= 47436 8
= 47432 1
* 51 47104
+ 55 47439
* 51 369
+ 1151 47441
= 47442 1
+ 1 47439
+ 5 47441
= 47445 8
spec 56 47104 4725
refl 47444
law 47448
subst 47446 47439 47104 47447 47449
+ 1 47441
= 47442 47451
refl 47440
law 47453
subst 47452 55 1 44477 47454
subst 47443 47444 47307 47450 47455
spec 45311 1 45312
spec 45310 47104 47457
subst 47438 47440 47307 47456 47458
refl 47435
law 47460
subst 47437 47430 47307 47459 47461
+ 1 47432
= 47433 47463
refl 47431
law 47465
subst 47464 55 1 44477 47466
subst 47434 47435 47308 47462 47467
spec 45310 47307 47457
subst 47429 47431 47308 47468 47469
refl 47426
law 47471
subst 47428 47421 47308 47470 47472
+ 1 47423
= 47424 47474
refl 47422
law 47476
subst 47475 12864 51 12866 47477
subst 47425 47426 47309 47473 47478
spec 45953 47308 45954
subst 47420 47422 47309 47479 47480
refl 47371
law 47482
subst 47419 47369 47309 47481 47483
subst 47375 47376 47317 47417 47484
spec 7084 1 7085
spec 7083 47309 47486
subst 47315 47371 47317 47485 47487
subst 47315 47317 47118 47368 47488
* 246 47120
* 7080 47123
= 47491 7081
= 47123 1
* 246 246
* 7080 7080
= 47495 1
+ 246 47307
spec 45828 47307 46379
* 1 246
+ 45951 47499
* 51 7080
* 5 7080
+ 47501 47502
= 47503 1
+ 246 47499
+ 7080 47502
= 47506 45827
= 47502 1
+ 52 47104
+ 7186 369
+ 1 369
= 47510 47511
refl 47509
law 47513
subst 47512 52 1 44024 47514
spec 44031 1 44032
subst 47508 47509 47307 47515 47516
refl 47505
law 47518
subst 47507 47499 47307 47517 47519
+ 1 47502
= 47503 47521
= 47501 1
+ 12864 1151
= 47524 1
+ 51 55
+ 51 1151
= 47527 246
refl 47526
law 47529
subst 47528 55 1 44477 47530
+ 1 1151
= 47524 47532
refl 45952
law 47534
subst 47533 12864 51 12866 47535
subst 47525 47526 246 47531 47536
spec 45953 1 45954
subst 47523 45952 246 47537 47538
refl 47500
law 47540
subst 47522 45951 246 47539 47541
subst 47504 47505 47497 47520 47542
spec 7083 246 47486
subst 47496 47500 47497 47543 47544
subst 47496 47497 47309 47498 47545
* 246 208
* 7080 6
= 47548 7081
refl 47547
law 47550
subst 47549 208 246 46399 47551
* 1 6
= 47123 47553
refl 47120
law 47555
subst 47554 208 246 46399 47556
subst 47493 47547 47494 47552 47557
subst 47493 47494 47309 47546 47558
refl 47490
law 47560
subst 47492 47120 47309 47559 47561
* 1 47123
= 47124 47563
refl 47121
law 47565
subst 47564 208 246 46399 47566
subst 47306 47490 47310 47562 47567
subst 47306 47310 47118 47489 47568
refl 47122
law 47570
subst 47305 47121 47118 47569 47571
subst 47127 47287 47128 47304 47572
subst 47127 47128 47119 47286 47573
subst 47126 47122 47119 47574 47571
+ 51 246
+ 51 47307
* 47576 47577
+ 51 7080
+ 51 47311
* 47579 47580
= 47581 1
+ 1 47316
+ 51 47583
+ 47577 47584
+ 5 47318
+ 51 47586
+ 47580 47587
= 47588 1
+ 47307 47584
+ 51 47590
+ 47311 47587
+ 51 47592
= 47593 246
= 47592 1
+ 47104 47584
+ 1 47596
+ 369 47587
+ 5 47598
= 47599 8
= 47598 1
+ 47104 47583
+ 51 47602
+ 369 47586
+ 51 47604
= 47605 246
= 47604 1
spec 47340 47316 47341
subst 47607 47334 47116 47345 47608
refl 47603
law 47610
subst 47606 47602 47116 47609 47611
spec 47176 47583 47183
subst 47601 47603 47144 47612 47613
refl 47597
law 47615
subst 47600 47596 47144 47614 47616
spec 47347 47584 47348
subst 47595 47597 47145 47617 47618
subst 47595 47145 47118 47146 47619
refl 47591
law 47621
subst 47594 47590 47118 47620 47622
+ 47580 1
+ 51 47346
= 47624 47625
spec 45829 47307 45830
spec 47626 47584 47627
subst 47589 47591 47119 47623 47628
* 51 47577
* 246 47577
+ 47630 47631
* 51 47580
* 7080 47580
+ 47633 47634
= 47635 1
+ 47577 47631
+ 47580 47634
= 47638 47624
= 47634 1
+ 1 47112
+ 47577 47641
+ 5 47129
+ 47580 47643
= 47644 1
+ 47307 47641
+ 51 47646
+ 47311 47643
+ 51 47648
= 47649 246
= 47648 1
+ 47104 47641
+ 1 47652
+ 369 47643
+ 5 47654
= 47655 8
spec 47340 47112 47341
refl 47653
law 47658
subst 47656 47652 47316 47657 47659
spec 47347 47641 47348
subst 47651 47653 47583 47660 47661
refl 47647
law 47663
subst 47650 47646 47583 47662 47664
spec 47626 47641 47627
subst 47645 47647 47584 47665 47666
* 1 47577
+ 47630 47668
* 5 47580
+ 47633 47670
= 47671 1
+ 47577 47668
+ 47580 47670
= 47674 47624
= 47670 1
+ 52 47389
+ 7186 47391
= 47678 1
+ 1 47389
+ 5 47391
= 47681 8
refl 47680
law 47683
subst 47682 47389 47112 47398 47684
+ 1 47391
= 47678 47686
refl 47677
law 47688
subst 47687 52 1 44024 47689
subst 47679 47680 47641 47685 47690
spec 44031 47307 44032
subst 47676 47677 47641 47691 47692
refl 47673
law 47694
subst 47675 47668 47641 47693 47695
+ 1 47670
= 47671 47697
= 47633 1
+ 12864 47430
+ 12864 47432
= 47701 1
+ 51 47430
+ 51 47432
= 47704 246
refl 47703
law 47706
subst 47705 47430 47307 47459 47707
= 47701 47463
refl 47700
law 47710
subst 47709 12864 51 12866 47711
subst 47702 47703 47577 47708 47712
spec 45953 47307 45954
subst 47699 47700 47577 47713 47714
refl 47669
law 47716
subst 47698 47630 47577 47715 47717
subst 47672 47673 47642 47696 47718
spec 7083 47577 47486
subst 47640 47669 47642 47719 47720
subst 47640 47642 47584 47667 47721
refl 47637
law 47723
subst 47639 47631 47584 47722 47724
+ 1 47634
= 47635 47726
refl 47632
law 47728
subst 47727 47630 47577 47715 47729
subst 47636 47637 47585 47725 47730
* 47579 1
+ 55 7081
= 47732 47733
spec 7084 246 7085
spec 47734 47577 47735
subst 47582 47632 47585 47731 47736
subst 47582 47585 47119 47629 47737
* 208 1
s 47739
* 47576 47740
* 47579 47109
= 47742 47732
= 47109 1
+ 47307 51
+ 47311 51
= 47746 1
+ 51 47104
+ 1 47748
spec 45343 47104 45345
+ 47104 51
+ 1 47751
+ 369 51
+ 5 47753
= 47754 8
= 47174 47511
spec 15 47104 4725
spec 47756 51 47757
refl 47752
law 47759
subst 47755 47751 47748 47758 47760
spec 47347 51 47348
subst 47747 47752 47749 47761 47762
subst 47747 47749 47577 47750 47763
s 47307
= 1 47746
+ 47307 0
s 47767
+ 47311 0
s 47769
= 47770 208
add0 47307
law 47772
refl 47768
law 47774
subst 47771 47767 47307 47773 47775
addS 47307 0
law 47777
subst 47747 47768 47765 47776 47778
refl 47745
law 47780
subst 47766 47745 47765 47779 47781
= 47109 208
= 47108 1
* 246 1
* 7080 5
= 47786 1
+ 55 47104
+ 1151 369
= 47789 47511
refl 47788
law 47791
subst 47790 55 1 44477 47792
spec 7083 1 47486
subst 47787 47788 47307 47793 47794
= 47108 64
refl 47739
law 47797
subst 47796 208 246 46399 47798
subst 47784 47785 47307 47795 47799
refl 47740
law 47801
subst 47783 47739 47307 47800 47802
subst 47744 47765 47745 47782 47803
subst 47744 47745 47577 47764 47804
refl 47741
law 47806
subst 47743 47740 47577 47805 47807
* 1 47109
= 47110 47809
s 208
= 3336 1
+ 246 51
+ 7080 51
= 47814 1
+ 51 18937
+ 51 46357
= 47817 246
refl 47816
law 47819
subst 47818 18937 246 46383 47820
spec 45828 51 46379
subst 47815 47816 47576 47821 47822
s 246
= 1 47814
+ 246 0
s 47826
+ 7080 0
s 47828
= 47829 208
add0 246
law 47831
refl 47827
law 47833
subst 47830 47826 246 47832 47834
addS 246 0
law 47836
subst 47815 47827 47824 47835 47837
refl 47813
law 47839
subst 47825 47813 47824 47838 47840
= 3336 208
refl 47811
law 47843
subst 47842 208 246 46399 47844
subst 47812 47824 47813 47841 47845
subst 47812 47813 47576 47823 47846
* 47811 47740
refl 47848
law 47849
subst 47810 47811 47576 47847 47850
subst 47111 47741 47578 47808 47851
subst 47111 47578 47119 47738 47852
subst 47111 47119 47122 47575 47853
subst 47107 208 5 32543 47854
mp 47100 47101 47855
intro 47856
mp 47097 4725 47857
intro 47858
gen 47859
mp 211 41053 47860
intro 47861
dne 47862
intro 47863
gen 47864
mp 377 47091 47865
intro 47866
spec 213 1 4725
mp 207 47868 37041
intro 47869
gen 47870
mp 368 47867 47871
intro 47872
imp 346 89
all 47874
= 42693 17
imp 47876 89
all 47877
imp 47878 89
imp 47879 89
imp 646 47880
imp 47881 89
imp 47882 89
all 47883
imp 47884 89
* 208 5
spec 330 47886 4725
spec 47885 17 47887
imp 39365 89
spec 39364 1 4725
imp 42700 654
* 411 1
+ 47892 5
= 47893 542
imp 47894 89
all 47895
imp 47896 89
imp 47897 89
imp 2697 47898
imp 47899 89
imp 47900 2706
all 47901
= 339 549
imp 47903 89
all 47904
imp 47905 89
imp 47906 89
imp 337 47907
imp 47908 89
imp 47909 10417
all 47910
all 47911
spec 359 127 4725
spec 47912 17 47913
spec 47902 5 47914
spec 47891 1 47915
mp 346 47916 4725
mp 355 47890 47917
intro 47918
mp 47889 4725 47919
intro 47920
gen 47921
mp 47875 47888 47922
intro 47923
dne 47924
gen 47925
gen 47926
gen 47927
mp 366 47873 47928
intro 47929
mp 345 4725 42819
intro 47931
dne 47932
mp 337 4725 47933
mp 343 4725 4725
intro 47935
intro 47936
mp 345 4725 47937
intro 47938
dne 47939
spec 494 1 4725
= 1 42832
subst 47942 339 142 4725 42840
subst 21360 339 348 42841 47943
mp 349 47941 47944
intro 47945
mp 496 4725 47946
intro 47947
gen 47948
mp 342 47940 47949
intro 47950
dne 47951
mp 352 47934 47952
intro 47953
intro 47954
gen 47955
gen 47956
gen 47957
gen 47958
mp 360 47930 47959
intro 47960
= 319 183
imp 47962 89
all 47963
imp 47964 89
imp 47965 89
imp 317 47966
imp 47967 89
imp 47968 89
all 47969
imp 47970 89
imp 329 47971
all 47972
= 41060 0
imp 47974 89
all 47975
imp 47976 89
imp 47977 89
imp 32418 47978
imp 47979 89
imp 47980 89
all 47981
imp 47982 89
ind 329
+ 58 0
= 47985 0
imp 47986 89
all 47987
imp 47988 89
imp 47989 89
imp 250 47990
imp 47991 89
spec 47981 0 4725
mp 250 4725 46330
* 208 0
+ 47995 0
= 47996 0
spec 47987 0 4725
* 6 0
+ 47999 0
= 48000 1
mul0 208
law 48002
add0 47995
law 48004
subst 48001 47995 0 48003 48005
mp 47997 47998 48006
intro 48007
mp 47989 47994 48008
intro 48009
mp 47992 47993 48010
intro 48011
mp 47983 47984 48012
+ 601 5
= 48014 313
imp 48015 89
all 48016
imp 48017 89
imp 48018 89
imp 32778 48019
imp 48020 89
imp 48021 89
all 48022
imp 48023 89
mp 323 4725 4725
intro 48025
intro 48026
mp 325 4725 48027
intro 48028
dne 48029
+ 42870 5
= 48031 591
imp 48032 89
all 48033
imp 48034 89
imp 48035 89
imp 1967 48036
imp 48037 89
imp 48038 89
all 48039
imp 48040 89
= 6 313
imp 48042 89
= 18294 591
imp 48044 89
all 48045
imp 48046 89
+ 601 183
= 48048 313
imp 48049 89
all 48050
imp 48051 89
imp 48052 89
imp 48047 48053
imp 48054 89
spec 48039 6 4725
imp 20195 89
imp 48057 32192
imp 2413 48058
spec 225 6 4725
spec 48059 313 48060
mp 42266 48061 4725
mp 48043 48062 4725
mp 48047 4725 48063
+ 318 6
= 48065 183
spec 48050 1 4725
+ 598 183
= 48068 1
s 319
s 42862
= 48071 208
refl 48070
law 48073
subst 48072 319 17 4725 48074
addS 318 5
law 48076
subst 48069 48070 183 48075 48077
mp 48066 48067 48078
intro 48079
mp 48052 48064 48080
intro 48081
mp 48055 48056 48082
intro 48083
mp 48041 4725 48084
intro 48085
+ 601 0
= 48087 313
imp 48088 89
all 48089
imp 48090 89
imp 48091 89
imp 36744 48092
imp 48093 89
spec 48039 0 4725
spec 250 127 4725
mp 36744 4725 48096
* 313 208
+ 48098 0
= 48099 183
spec 48089 208 4725
+ 43260 0
= 48102 1
+ 318 313
= 43105 1
+ 64 1
+ 64 183
= 48106 48107
subst 2138 6 313 4725 20206
refl 313
law 48110
subst 26395 313 6 48109 48111
+ 58 6
refl 48113
law 48114
subst 48108 6 313 48112 48115
subst 48105 48065 183 48078 48116
mulS 313 1
law 48118
add0 48098
law 48120
subst 48103 48098 48104 48119 48121
subst 48103 48104 183 48117 48122
mp 48100 48101 48123
intro 48124
mp 48091 48097 48125
intro 48126
mp 48094 48095 48127
intro 48128
mp 48041 4725 48129
intro 48130
mp 48043 48086 48131
intro 48132
dne 48133
mp 48041 4725 48134
intro 48135
gen 48136
mp 322 48030 48137
intro 48138
dne 48139
intro 48140
mp 325 4725 42996
intro 48142
dne 48143
mp 317 48141 48144
mp 48024 4725 48145
intro 48146
gen 48147
mp 328 4725 48148
intro 48149
dne 48150
intro 48151
gen 48152
mp 47973 48013 48153
gen 48154
mp 331 47961 48155
intro 48156
= 8 313
imp 48158 89
all 48159
imp 48160 89
imp 48161 298
imp 259 48162
all 48163
imp 48164 302
imp 48165 89
imp 48166 89
imp 259 48167
imp 48168 89
imp 48169 89
all 48170
imp 48171 89
imp 310 48172
all 48173
imp 1402 298
imp 259 48175
all 48176
imp 48177 215
imp 48178 89
imp 48179 89
imp 259 48180
imp 48181 89
imp 48182 89
all 48183
imp 48184 89
ind 310
= 59 183
imp 48187 89
all 48188
imp 48189 89
imp 1402 48190
imp 259 48191
all 48192
imp 117 89
imp 48193 48194
imp 48195 89
imp 48196 89
imp 250 48197
imp 48198 89
spec 48183 208 4725
= 246 0
imp 48201 89
all 48202
imp 48203 89
spec 196 0 4725
spec 32523 1 32524
spec 32522 0 48206
mp 259 48207 4725
mp 1402 48208 4725
mp 48204 48205 48209
intro 48210
dne 48211
intro 48212
intro 48213
gen 48214
mp 48193 4725 48215
mp 117 48216 32461
intro 48217
mp 48196 47994 48218
intro 48219
mp 48199 48200 48220
intro 48221
mp 48185 48186 48222
= 8 591
imp 48224 89
all 48225
imp 48226 89
imp 48227 298
imp 259 48228
all 48229
imp 665 89
imp 48230 48231
imp 48232 89
imp 48233 89
imp 259 48234
imp 48235 89
imp 48236 89
all 48237
imp 48238 89
* 5 183
= 246 48240
imp 48241 89
all 48242
imp 48243 89
* 17 313
= 59 48245
imp 48246 89
all 48247
imp 48248 89
imp 48161 48249
imp 259 48250
all 48251
= 128 48240
imp 48253 89
all 48254
imp 48255 89
imp 48256 89
imp 48252 48257
imp 48258 89
imp 48259 89
imp 48244 48260
imp 48261 89
spec 48237 47553 4725
spec 266 1 4725
spec 265 6 48264
mp 259 48265 4725
spec 250 5 4725
mp 32514 48266 48267
mp 48244 4725 48268
imp 2138 89
spec 34506 183 34508
imp 393 446
imp 259 48272
spec 48273 1 4725
mp 259 48274 4725
spec 281 17 25963
spec 224 183 40010
mp 48161 48277 4725
mp 48270 48278 4725
mp 317 48276 48279
mp 294 48275 48280
mp 298 48271 48281
mp 48249 4725 48282
intro 48283
= 64 48240
spec 48247 5 4725
= 15933 48245
subst 792 1 183 4725 7516
* 1 313
= 318 48289
spec 66 183 4725
spec 48290 5 48291
subst 48287 183 1 48288 48292
mp 48285 48286 48293
intro 48294
mp 48249 4725 48295
intro 48296
mp 48270 48284 48297
intro 48298
dne 48299
intro 48300
intro 48301
gen 48302
mp 48252 4725 48303
= 8 48240
imp 48305 89
all 48306
imp 48307 89
spec 32271 1 32272
spec 22021 47553 48309
mp 136 48310 4725
spec 289 1 4725
spec 288 6 48312
mp 32514 48313 48267
mp 48308 48311 48314
mp 48256 48304 48315
intro 48316
mp 48259 48269 48317
intro 48318
mp 48262 48263 48319
intro 48320
intro 48321
mp 136 4725 4725
intro 48323
intro 48324
mp 303 4725 48325
intro 48326
dne 48327
mp 136 48322 48328
intro 48329
mp 301 4725 4725
intro 48331
intro 48332
mp 303 4725 48333
intro 48334
dne 48335
mp 301 48330 48336
intro 48337
mp 304 4725 4725
intro 48339
intro 48340
mp 306 4725 48341
intro 48342
dne 48343
mp 304 48338 48344
intro 48345
mp 306 4725 42232
intro 48347
dne 48348
mp 259 48346 48349
intro 48350
mp 307 48351 4725
mp 48239 4725 48352
intro 48353
gen 48354
mp 309 4725 48355
intro 48356
dne 48357
intro 48358
gen 48359
mp 48174 48223 48360
gen 48361
mp 312 48157 48362
intro 48363
+ 7528 1
= 48365 69
imp 48366 89
all 48367
imp 48368 89
= 25 7528
imp 48370 89
all 48371
imp 48372 89
= 128 9063
imp 48374 89
all 48375
imp 48376 89
+ 9063 1
= 48378 5
imp 48379 89
all 48380
imp 48381 89
imp 48382 136
imp 48377 48383
spec 22022 7186 22023
spec 48384 59 48385
= 5 7186
spec 43353 7186 43354
mp 48387 48388 9365
mp 48373 48386 48389
= 48378 163
imp 48391 89
all 48392
imp 48393 89
imp 259 48394
imp 22076 48395
= 162 1123
imp 48397 89
all 48398
imp 48399 89
imp 123 48400
imp 22080 48401
all 48402
= 36460 163
imp 48404 89
all 48405
imp 48406 89
imp 123 48407
imp 2137 48408
all 48409
all 48410
spec 172 5 4725
spec 48411 5 48412
spec 48403 51 48413
spec 48396 1 48414
mp 35979 48415 36001
mp 259 48416 4725
mp 48369 48390 48417
intro 48418
gen 48419
gen 48420
mp 290 48364 48421
intro 48422
+ 7092 1
= 48424 46357
imp 48425 89
all 48426
imp 48427 89
= 8081 18
imp 48429 89
all 48430
imp 48431 89
imp 48432 2474
all 48433
spec 181 5 4725
spec 48434 1 48435
spec 179 51 48436
= 184 46357
imp 48438 89
all 48439
imp 48440 89
= 48424 183
imp 48442 89
all 48443
imp 48444 89
+ 7097 1
= 48446 313
imp 48447 89
all 48448
imp 48449 89
= 48446 5
imp 48451 89
all 48452
imp 48453 89
imp 2413 48454
imp 48450 48455
+ 8068 1
= 48457 17
imp 48458 89
all 48459
imp 48460 89
= 48457 5
imp 48462 89
all 48463
imp 48464 89
imp 123 48465
imp 48461 48466
all 48467
spec 140 46357 4725
spec 48468 6 48469
spec 48456 18937 48470
= 46357 6
imp 46360 48454
spec 125 46357 4725
spec 48473 6 48474
subst 2138 6 7080 46372 20206
subst 46360 7080 6 48476 46358
mp 48472 48475 48477
mp 48445 48471 48478
= 7 46357
imp 48480 89
all 48481
imp 48482 89
imp 201 2413
imp 32145 48484
spec 17255 208 17256
spec 48485 18937 48486
mp 188 48487 4725
= 208 18937
imp 2458 201
spec 125 208 4725
spec 48490 18937 48491
subst 46384 18937 246 46383 46397
subst 2458 246 18937 48493 46399
mp 48489 48492 48494
mp 48483 48488 48495
mp 48441 48479 48496
mp 48428 48437 48497
intro 48498
gen 48499
gen 48500
mp 283 48423 48501
intro 48502
= 1378 378
imp 48504 89
all 48505
imp 48506 89
* 127 64
= 48508 69
spec 48505 64 4725
* 142 7197
= 48511 1
* 268 5
* 1123 17
= 48514 15933
refl 48513
law 48516
subst 48515 268 17 4725 48517
= 1 48514
spec 7973 5 7979
subst 48519 48513 48508 48520 48517
subst 48512 48513 69 48518 48521
mp 48509 48510 48522
intro 48523
mp 48507 4725 48524
intro 48525
gen 48526
mp 271 4725 48527
intro 48528
dne 48529
intro 48530
gen 48531
gen 48532
gen 48533
mp 280 48503 48534
intro 48535
+ 12864 1
= 48537 69
imp 48538 89
all 48539
imp 48540 89
= 246 12864
imp 48542 89
all 48543
imp 48544 89
= 48537 5
imp 48546 89
all 48547
imp 48548 89
imp 48549 259
imp 48545 48550
spec 32523 12864 32524
spec 48551 59 48552
= 51 12864
imp 40883 259
spec 125 51 4725
spec 48555 12864 48556
mp 48554 48557 12869
mp 48545 48553 48558
= 48537 163
imp 48560 89
all 48561
imp 48562 89
imp 259 48563
imp 523 48564
= 43533 1123
imp 48566 89
all 48567
imp 48568 89
imp 123 48569
imp 389 48570
all 48571
spec 43548 5 43549
spec 48572 51 48573
spec 48565 1 48574
mp 255 48575 4725
mp 259 48576 4725
mp 48541 48559 48577
intro 48578
intro 48579
gen 48580
gen 48581
mp 267 48536 48582
intro 48583
gen 37063
mp 251 48584 48585
intro 48586
imp 132 89
= 236 235
= 235 35762
imp 48590 2426
imp 46332 48591
= 35762 236
imp 48593 1670
imp 2474 48594
all 48595
spec 241 5 4725
spec 48596 17 48597
spec 48592 1 48598
imp 48231 393
spec 221 17 4725
spec 48600 5 48601
mp 48588 48602 4725
mp 405 48599 48603
* 127 6
= 1 48605
refl 235
law 48607
subst 48606 235 236 4725 48608
mp 48589 48604 48609
subst 991 5 17 48610 6046
mp 37 4725 48611
intro 48612
= 35762 235
imp 48614 16947
imp 147 48615
* 142 208
= 48617 236
imp 48618 21376
imp 29978 48619
all 48620
spec 241 17 4725
spec 48621 5 48622
spec 48616 1 48623
mp 132 48624 4725
mp 237 48625 4725
mp 37 4725 48626
intro 48627
mp 48588 48613 48628
intro 48629
dne 48630
intro 48631
gen 48632
gen 48633
gen 48634
mp 245 48587 48635
intro 48636
= 47553 0
= 142 143
= 1 38582
refl 6202
law 48641
subst 48640 6202 127 6204 48642
subst 48639 0 1 22204 48643
subst 12722 128 17 4725 48644
intro 48645
= 48106 0
= 44581 0
imp 48648 206
spec 233 64 4725
spec 48649 1 48650
+ 7197 5
= 48652 1
= 1 48240
mulS 1 5
law 48655
refl 47553
law 48657
subst 48654 47553 48106 48656 48658
subst 48653 47553 0 4725 48659
mp 48647 48651 48660
mp 206 48646 48661
intro 48662
+ 48605 47553
+ 48605 0
= 48664 48665
+ 1 48240
= 48667 18919
= 48240 0
imp 48668 48669
+ 1 48245
= 48671 13
= 48245 5
imp 48672 48673
all 48674
spec 46 47553 4725
spec 48675 0 48676
spec 48670 48605 48677
* 142 183
+ 48679 48240
= 48680 1
* 128 6
* 8080 183
= 48683 1
* 17 6
* 127 183
= 48686 1
+ 48679 0
= 1 48688
add0 48605
law 48690
refl 48665
law 48692
subst 48689 48665 48605 48691 48693
= 1 48679
refl 48605
law 48696
subst 48695 48605 48685 4725 48697
subst 48687 48605 48665 48694 48698
* 1 183
= 48683 48700
refl 48682
law 48702
subst 48701 128 17 4725 48703
subst 48684 48685 48665 48699 48704
+ 3867 127
+ 64 48706
+ 1 48707
= 1 48683
* 7093 7080
* 21864 7058
= 48711 1
+ 1 64
+ 48713 48706
+ 46618 1
+ 5 44581
= 48715 48716
spec 22 64 43918
spec 48717 48706 48718
* 1 7080
* 127 7080
+ 48720 48721
* 5 7058
* 142 7058
+ 48723 48724
= 48725 1
+ 48713 48721
+ 46618 48724
= 48728 48715
= 48724 1
+ 127 3867
spec 16035 3867 16036
+ 9063 163
+ 7188 161
= 48734 1
+ 127 163
+ 142 161
= 48737 143
refl 48736
law 48739
subst 48738 163 3867 35798 48740
= 48734 46900
refl 48733
law 48743
subst 48742 9063 127 13999 48744
subst 48735 48736 48731 48741 48745
* 142 246
+ 7188 1378
= 48747 48748
spec 46688 51 46689
spec 48749 5 48750
subst 48730 48733 48731 48746 48751
subst 48730 48731 48706 48732 48752
refl 48727
law 48754
subst 48729 48721 48706 48753 48755
+ 1 48724
= 48725 48757
= 48723 1
+ 52 64
+ 7186 7197
+ 1 7197
= 48761 48762
refl 48760
law 48764
subst 48763 52 1 44024 48765
spec 44031 5 44032
subst 48759 48760 48713 48766 48767
refl 48722
law 48769
subst 48758 48720 48713 48768 48770
subst 48726 48727 48714 48756 48771
* 21864 1
+ 59 1378
= 48773 48774
spec 79 127 44042
spec 48775 7080 48776
subst 48712 48722 48714 48772 48777
subst 48712 48714 48708 48719 48778
* 7093 6
* 21864 183
= 48781 48773
refl 48780
law 48783
subst 48782 6 7080 46372 48784
subst 48701 128 7093 38244 48703
subst 48684 48780 48710 48785 48786
subst 48684 48710 48708 48779 48787
subst 48709 48682 48708 48788 48703
+ 48706 48713
+ 1792 142
+ 48791 46618
= 48792 1
+ 64 127
+ 1 48794
+ 3867 48795
+ 7197 142
+ 5 48797
+ 1792 48798
= 48799 1
+ 3867 48794
+ 1 48801
+ 1792 48797
+ 5 48803
= 48804 8
+ 1792 44581
+ 7197 45814
= 48806 48807
spec 46792 64 46793
spec 48808 127 48809
refl 48802
law 48811
subst 48805 48801 48707 48810 48812
spec 46792 1 46793
spec 45816 48794 48814
subst 48800 48802 48708 48813 48815
+ 127 48713
+ 3867 48817
+ 142 46618
+ 1792 48819
= 48820 45814
= 48819 1
+ 127 64
+ 1 48823
+ 142 7197
+ 5 48825
= 48826 8
spec 16035 64 16036
refl 48824
law 48829
subst 48827 48823 48794 48828 48830
spec 8063 64 44357
subst 48822 48824 48795 48831 48832
refl 48818
law 48834
subst 48821 48817 48795 48833 48835
+ 48791 1
+ 1792 143
= 48837 48838
+ 1503 5
+ 48840 1
= 48841 46789
all 48842
spec 23 3867 4725
spec 48843 127 48844
spec 48839 48713 48845
subst 48793 48818 48796 48836 48846
subst 48793 48796 48708 48816 48847
+ 48706 47553
+ 48791 48240
= 48850 48837
= 48240 1
= 48240 59
subst 48853 6 7080 46372 48658
subst 48852 48720 48713 48768 48854
refl 48849
law 48856
subst 48851 47553 48713 48855 48857
= 48680 48667
= 48679 1
= 48679 1378
subst 48861 6 7080 46372 48697
subst 48860 48721 48706 48753 48862
refl 48664
law 48864
subst 48859 48605 48706 48863 48865
subst 48681 48849 48790 48858 48866
subst 48681 48790 48708 48848 48867
subst 48681 48708 48682 48789 48868
subst 48681 48682 48665 48705 48869
mp 48666 48678 48870
mp 48638 48663 48871
mp 16947 4725 48872
intro 48873
gen 48874
mp 131 4725 48875
intro 48876
dne 48877
intro 48878
intro 48879
gen 48880
gen 48881
gen 48882
mp 242 48637 48883
intro 48884
+ 5 208
= 48886 0
= 208 0
imp 48887 48888
imp 232 48889
all 48890
= 18919 0
imp 48892 37019
ind 232
mp 48893 48894 37034
= 9 0
nz 8
law 48897
s 18
= 48899 1
+ 17 6
= 1 48901
addS 5 1
law 48903
refl 48886
law 48905
subst 48902 48886 9 48904 48906
subst 48900 48886 0 4725 48907
mp 48896 48898 48908
intro 48909
dne 48910
intro 48911
intro 48912
gen 48913
mp 48891 48895 48914
gen 48915
mp 234 48885 48916
intro 48917
spec 17255 1 17256
spec 21938 5 48919
mp 123 32579 4725
mp 202 48921 4725
mp 201 48920 48922
mp 219 48923 4725
mp 18960 18961 48924
intro 48925
dne 48926
intro 48927
intro 48928
gen 48929
gen 48930
mp 230 48918 48931
intro 48932
mp 207 47868 4725
spec 2429 1 4725
+ 591 5
= 48936 1
= 1 148
refl 150
law 48939
subst 48938 150 17 4725 48940
subst 971 17 150 48941 12855
= 48936 143
+ 51 7093
+ 127 208
+ 142 6
= 1 48946
= 48946 1
+ 142 7080
= 48949 1
+ 51 8080
= 48951 246
refl 8059
law 48953
subst 48952 128 7093 38244 48954
+ 142 246
+ 51 143
= 48956 48957
spec 44349 51 44350
spec 48958 1 48959
subst 48950 8059 48944 48955 48960
= 48946 143
refl 48945
law 48963
subst 48962 208 246 46399 48964
subst 48948 8058 48944 48961 48965
subst 48947 48945 48944 48966 48964
+ 7060 1
+ 8056 5
= 48969 1
+ 8056 1
= 48971 48957
spec 45829 127 45830
spec 48972 1 48973
subst 48970 8059 48944 48955 48974
= 48936 13
refl 695
law 48977
subst 48976 313 7060 44894 48978
subst 48937 48968 48944 48975 48979
subst 48937 48944 48945 48967 48980
subst 48943 208 5 32543 48981
subst 48937 150 17 48942 48982
mp 21933 48935 48983
intro 48984
mp 2431 4725 48985
intro 48986
gen 48987
mp 211 48934 48988
intro 48989
dne 48990
mp 21936 4725 48991
intro 48992
= 127 128
subst 48994 0 1 22204 7775
subst 20283 25 5 4725 48995
mp 37 4725 48996
intro 48997
dne 48998
mp 21936 4725 48999
intro 49000
mp 207 48993 49001
intro 49002
dne 49003
mp 21936 4725 49004
intro 49005
gen 49006
mp 122 4725 49007
intro 49008
dne 49009
intro 49010
intro 49011
gen 49012
gen 49013
mp 226 48933 49014
intro 49015
= 8 183
imp 49017 89
all 49018
imp 49019 89
imp 2219 49020
all 49021
imp 221 49022
all 49023
imp 112 89
imp 49025 1402
all 49026
ind 221
mp 112 4725 35140
intro 49029
dne 49030
intro 49031
gen 49032
mp 49027 49028 49033
spec 190 1 4725
spec 189 17 49035
spec 48600 1 4725
spec 32222 1 32223
mp 136 49038 4725
subst 17252 208 5 32543 49039
mp 21936 4725 49040
intro 49041
mp 302 49037 49042
mp 294 49036 49043
subst 48227 208 5 32543 49044
mp 36010 4725 49045
intro 49046
gen 49047
mp 211 48934 49048
intro 49049
dne 49050
mp 49020 4725 49051
intro 49052
spec 112 6 4725
subst 48161 0 1 22204 49054
mp 49020 4725 49055
intro 49056
mp 207 49053 49057
intro 49058
dne 49059
intro 49060
gen 49061
intro 49062
gen 49063
mp 49024 49034 49064
mp 222 49016 49065
intro 49066
imp 48888 89
imp 2454 89
all 49069
imp 49070 89
imp 49068 49071
imp 213 49072
all 49073
imp 37019 89
= 0 208
imp 49076 89
all 49077
imp 49078 89
imp 49075 49079
ind 213
mp 37019 4725 8455
intro 49082
dne 49083
intro 49084
mp 49080 49081 49085
spec 49069 1 4725
mp 32544 49087 32558
intro 49088
intro 49089
intro 49090
gen 49091
mp 49074 49086 49092
mp 214 49067 49093
intro 49094
mp 201 48920 4725
spec 125 1 4725
spec 124 5 49097
mp 792 49098 32584
mp 219 49096 49099
mp 18960 18961 49100
intro 49101
intro 49102
gen 49103
gen 49104
mp 205 49095 49105
intro 49106
nz 1
law 49108
= 48886 38547
+ 1 6
= 49111 18919
imp 49112 2456
+ 1 183
= 49114 13
= 183 5
imp 49115 49116
all 49117
spec 46 208 4725
spec 49118 0 49119
spec 49113 5 49120
= 48901 1
subst 46342 5 38547 38553 4725
+ 17 7080
= 49124 1
+ 17 246
= 49126 46351
spec 44199 51 44200
spec 49127 1 49128
subst 49125 45342 46339 46349 49129
= 48901 25
subst 49131 208 246 46399 48906
subst 49122 45341 46339 49130 49132
subst 49122 46339 7 46377 49133
subst 49122 7 38547 49123 49134
mp 49110 49121 49135
mp 48888 49109 49136
mp 89 4725 49137
intro 49138
gen 49139
mp 194 4725 49140
intro 49141
dne 49142
intro 49143
gen 49144
mp 197 49107 49145
intro 49146
spec 32143 1 4725
+ 313 5
= 49149 208
subst 991 5 25 22183 6046
= 49149 1
+ 51 42
s 25
s 150
= 1 49155
= 49155 1
+ 42 51
+ 3116 51
= 49159 1
+ 1 7058
spec 45343 17 45345
+ 1 7092
+ 5 7097
= 49164 8
refl 49163
law 49166
subst 49165 7092 7058 7096 49167
= 21960 44197
spec 22 17 43918
spec 49169 51 49170
subst 49160 49163 49161 49168 49171
subst 49160 49161 49153 49162 49172
s 42
= 1 49159
+ 42 0
s 49176
+ 3116 0
s 49178
= 49179 208
add0 42
law 49181
refl 49177
law 49183
subst 49180 49176 42 49182 49184
addS 42 0
law 49186
subst 49160 49177 49174 49185 49187
refl 49158
law 49189
subst 49175 49158 49174 49188 49190
= 49155 208
refl 49154
law 49193
subst 49192 25 42 21894 49194
subst 49157 49174 49158 49191 49195
subst 49157 49158 49153 49173 49196
subst 49156 49154 49153 49197 49194
+ 7060 5
= 49199 1
+ 51 150
= 49201 246
refl 46351
law 49203
subst 49202 25 42 21894 49204
= 48968 8059
spec 45829 17 45830
spec 49206 1 49207
subst 49200 46351 49153 49205 49208
= 49149 13
refl 184
law 49211
subst 49210 183 7058 7115 49212
subst 49152 46350 49153 49209 49213
subst 49152 49153 49154 49198 49214
subst 49150 25 5 49151 49215
mp 185 49148 49216
intro 49217
mp 32145 4725 49218
intro 49219
gen 49220
mp 122 4725 49221
intro 49222
dne 49223
intro 49224
gen 49225
gen 49226
mp 191 49147 49227
intro 49228
spec 145 1 4725
+ 128 5
= 49231 18
= 8081 128
= 8080 127
imp 49233 49234
= 22096 8
= 22095 5
imp 49236 49237
all 49238
spec 40 128 4725
spec 49239 17 49240
spec 49235 5 49241
+ 8080 17
= 49243 1
+ 1 3116
+ 148 5
= 1 49246
= 49246 1
+ 1439 5
= 49249 1
+ 5 7093
spec 32 127 44215
+ 17 8080
= 49253 25
refl 44197
law 49255
subst 49254 128 7093 38244 49256
+ 17 143
= 21969 49258
spec 43877 127 43878
spec 49259 1 49260
subst 49250 44197 49251 49257 49261
subst 49250 49251 49245 49252 49262
= 49246 13
refl 174
law 49265
subst 49264 150 3116 37960 49266
subst 49248 21960 49245 49263 49267
subst 49247 174 49245 49268 49266
+ 7093 5
+ 21864 17
= 49271 1
+ 1 150
+ 5 148
= 49274 8
refl 49273
law 49276
subst 49275 150 3116 37960 49277
+ 21864 1
= 49279 8062
spec 22 127 43918
spec 49280 5 49281
subst 49272 49273 49245 49278 49282
= 49243 42
refl 49231
law 49285
subst 49284 128 7093 38244 49286
subst 49244 49270 49245 49283 49287
subst 49244 49245 174 49269 49288
subst 49244 174 18 4725 49289
mp 49232 49242 49290
mp 129 49230 49291
intro 49292
mp 147 4725 49293
intro 49294
gen 49295
mp 177 4725 49296
intro 49297
dne 49298
intro 49299
gen 49300
gen 49301
gen 49302
mp 182 49229 49303
intro 49304
+ 865 1
= 49306 161
imp 49307 89
all 49308
imp 49309 89
+ 7873 1
= 49311 865
imp 49312 89
all 49313
imp 49314 89
+ 3867 1378
+ 865 49316
= 49317 161
spec 49313 49316 4725
+ 1792 64
+ 7873 49320
= 49321 3781
= 1 22104
refl 505
law 49324
subst 49323 505 142 4725 49325
subst 27208 142 505 49326 27210
* 22104 5
+ 1792 49328
+ 7873 49329
* 22104 1
= 49330 49331
= 1 8080
refl 128
law 49334
subst 49333 128 17 4725 49335
subst 971 17 128 49336 12855
= 49330 1
+ 3867 1503
+ 7795 49339
+ 64 49340
* 505 128
* 22104 8080
= 1 49343
= 49343 1
* 21871 7093
+ 17 542
* 49347 21864
= 49348 1
+ 64 3867
+ 7795 1503
+ 49350 49351
+ 7197 1792
+ 3286 12973
+ 49353 49354
= 49355 1
+ 3867 49351
+ 64 49357
+ 1792 49354
+ 7197 49359
= 49360 44581
+ 1792 16019
+ 3286 45814
= 49362 49363
spec 46792 7795 46793
spec 49364 1503 49365
refl 49358
law 49367
subst 49361 49357 49340 49366 49368
+ 49353 1
= 49370 48807
spec 44687 3867 44688
spec 49371 49351 49372
subst 49356 49358 49341 49369 49373
* 5 7093
* 394 7093
+ 49375 49376
* 17 21864
* 542 21864
+ 49378 49379
= 49380 1
+ 49350 49376
+ 49353 49379
= 49383 49370
= 49379 1
+ 1077 865
+ 1504 7873
= 49387 1
+ 7795 865
+ 3286 7873
= 49390 16019
spec 15940 127 15941
refl 49389
law 49393
subst 49391 865 1503 49392 49394
+ 1 7873
= 49387 49396
refl 49386
law 49398
subst 49397 1077 7795 15955 49399
subst 49388 49389 49351 49395 49400
* 542 8
+ 1504 863
= 49402 49403
spec 39229 1 39230
spec 49404 127 49405
subst 49385 49386 49351 49401 49406
refl 49382
law 49408
subst 49384 49376 49351 49407 49409
+ 1 49379
= 49380 49411
= 49378 1
+ 59 3867
+ 69 1792
= 49415 46640
refl 49414
law 49417
subst 49416 59 64 28271 49418
spec 43980 1 43981
spec 72 127 49420
subst 49413 49414 49350 49419 49421
refl 49377
law 49423
subst 49412 49375 49350 49422 49424
subst 49381 49382 49352 49410 49425
* 49347 1
+ 70 863
= 49427 49428
* 150 1
+ 268 59
= 49430 49431
all 49432
spec 80 5 4725
spec 49433 394 49434
spec 49429 7093 49435
subst 49349 49377 49352 49426 49436
subst 49349 49352 49341 49374 49437
* 21871 128
* 49347 8080
= 49440 49427
refl 49439
law 49442
subst 49441 128 7093 38244 49443
* 1 8080
= 49343 49445
spec 7036 5 7037
refl 49342
law 49448
subst 49446 505 21871 49447 49449
subst 49345 49439 49346 49444 49450
subst 49345 49346 49341 49438 49451
subst 49344 49342 49341 49452 49449
+ 7795 3867
+ 64 49454
+ 1503 49455
+ 3286 1792
+ 7197 49457
+ 12973 49458
= 49459 1
+ 1503 49454
+ 64 49461
+ 12973 49457
+ 7197 49463
= 49464 44581
= 49463 1
+ 1503 3867
+ 7795 49467
+ 12973 1792
+ 3286 49469
= 49470 16019
+ 1 12973
= 38361 49472
spec 15 1503 4725
spec 49473 3867 49474
refl 49468
law 49476
subst 49471 49467 49339 49475 49477
+ 12973 16019
+ 3286 38361
= 49479 49480
+ 13279 8
+ 13279 1
+ 5 49483
= 49482 49484
all 49485
spec 34 1503 4725
spec 49486 7795 49487
spec 49481 3867 49488
subst 49466 49468 49340 49478 49489
refl 49462
law 49491
subst 49465 49461 49340 49490 49492
+ 12973 44581
+ 7197 38361
= 49494 49495
spec 49486 64 49487
spec 49496 49454 49497
subst 49460 49462 49341 49493 49498
* 505 1
+ 3867 49500
+ 1503 49501
+ 12973 49329
= 49503 38361
= 49329 1
+ 64 7795
+ 3867 49506
+ 7197 3286
+ 1792 49508
= 49509 1
+ 3867 7795
+ 64 49511
+ 1792 3286
+ 7197 49513
= 49514 44581
spec 46641 7795 46642
refl 49512
law 49517
subst 49515 49511 49454 49516 49518
spec 48808 7795 48809
subst 49510 49512 49455 49519 49520
= 49329 45814
= 49328 1
* 21871 1
* 49347 5
= 49525 1
+ 59 1077
+ 69 1504
= 49528 1
+ 64 1077
+ 7197 1504
= 49531 44581
refl 49530
law 49533
subst 49532 1077 7795 15955 49534
= 49528 39198
refl 49527
law 49537
subst 49536 59 64 28271 49538
subst 49529 49530 49506 49535 49539
spec 49429 1 49435
subst 49526 49527 49506 49540 49541
= 49328 64
refl 49500
law 49544
subst 49543 505 21871 49447 49545
subst 49523 49524 49506 49542 49546
refl 49501
law 49548
subst 49522 49500 49506 49547 49549
subst 49505 49507 49455 49521 49550
refl 49502
law 49552
subst 49504 49501 49455 49551 49553
+ 1 49329
= 49330 49555
+ 865 49501
refl 49557
law 49558
subst 49556 865 1503 49392 49559
subst 49338 49502 49456 49554 49560
subst 49338 49456 49341 49499 49561
subst 49338 49341 49342 49453 49562
subst 49332 128 17 49337 49563
subst 49322 505 142 49327 49564
mp 49318 49319 49565
intro 49566
mp 49315 4725 49567
intro 49568
gen 49569
mp 131 4725 49570
intro 49571
dne 49572
mp 49310 4725 49573
intro 49574
gen 49575
mp 146 4725 49576
intro 49577
dne 49578
intro 49579
intro 49580
gen 49581
gen 49582
gen 49583
gen 49584
mp 173 49305 49585
intro 49586
+ 8018 1
= 49588 148
imp 49589 89
all 49590
imp 49591 89
+ 4309 1
= 49593 8018
imp 49594 89
all 49595
imp 49596 89
+ 8018 8
= 49598 148
spec 49595 8 4725
+ 4309 18
= 49601 7093
= 49601 22105
= 49601 1
+ 5 8053
+ 1 49605
+ 505 128
+ 22104 8080
= 1 49608
= 49608 1
+ 21871 7093
+ 49347 21864
= 49612 1
+ 1 8053
+ 5 49614
spec 32 8053 44215
+ 394 7093
+ 5 49617
+ 542 21864
+ 17 49619
= 49620 25
= 49619 1
+ 1 8018
+ 5 4309
= 49624 8
spec 7036 127 7037
refl 49623
law 49627
subst 49625 8018 8053 49626 49628
spec 7052 1 7053
spec 8040 127 49630
subst 49622 49623 49614 49629 49631
refl 49618
law 49633
subst 49621 49617 49614 49632 49634
+ 49347 1
+ 17 2296
= 49636 49637
spec 43877 394 43878
spec 49638 7093 49639
subst 49613 49618 49615 49635 49640
subst 49613 49615 49606 49616 49641
+ 21871 128
+ 49347 8080
= 49644 49636
refl 49643
law 49646
subst 49645 128 7093 38244 49647
+ 1 8080
= 49608 49649
refl 49607
law 49651
subst 49650 505 21871 49447 49652
subst 49610 49643 49611 49648 49653
subst 49610 49611 49606 49642 49654
subst 49609 49607 49606 49655 49652
+ 8053 13
+ 38676 21932
= 49658 1
+ 1 21871
+ 127 49660
+ 5 49347
+ 142 49662
= 49663 1
+ 127 21871
+ 1 49665
+ 142 49347
+ 5 49667
= 49668 8
+ 142 25
= 49670 49258
spec 44349 5 44350
spec 49671 394 49672
refl 49666
law 49674
subst 49669 49665 49605 49673 49675
spec 8063 21871 44357
subst 49664 49666 49606 49676 49677
+ 394 13
+ 127 49679
+ 542 21932
+ 142 49681
= 49682 143
= 49681 1
+ 1 505
+ 5 22104
= 49686 8
refl 49685
law 49688
subst 49687 505 21871 49447 49689
spec 8040 5 49630
subst 49684 49685 49660 49690 49691
refl 49680
law 49693
subst 49683 49679 49660 49692 49694
+ 38676 1
+ 142 2296
= 49696 49697
= 38986 44346
all 49699
spec 23 127 4725
spec 49700 394 49701
spec 49698 13 49702
subst 49659 49680 49661 49695 49703
subst 49659 49661 49606 49678 49704
+ 8053 8
+ 38676 18
= 49707 49696
refl 49706
law 49709
subst 49708 8 13 38949 49710
+ 1 18
= 49601 49712
refl 49598
law 49714
subst 49713 8018 8053 49626 49715
subst 49604 49706 49657 49711 49716
subst 49604 49657 49606 49705 49717
subst 49604 49606 49607 49656 49718
subst 49603 128 17 49337 49719
subst 49602 505 142 49327 49720
mp 49599 49600 49721
intro 49722
mp 49597 4725 49723
intro 49724
gen 49725
mp 131 4725 49726
intro 49727
dne 49728
mp 49592 4725 49729
intro 49730
gen 49731
mp 146 4725 49732
intro 49733
dne 49734
intro 49735
intro 49736
gen 49737
gen 49738
gen 49739
gen 49740
mp 160 49587 49741
intro 49742
= 8061 17
spec 2135 8 4725
+ 394 18
= 49746 1
= 49746 13
= 1 22095
subst 49749 8080 127 4725 41932
subst 21157 127 8080 49750 26485
+ 1 21864
+ 22095 5
= 1 49753
= 49753 1
+ 21981 5
= 49756 1
+ 5 16034
spec 32 142 44215
+ 17 505
= 49760 25
refl 8062
law 49762
subst 49761 143 16034 38403 49763
+ 17 2133
= 21982 49765
spec 43877 142 43878
spec 49766 1 49767
subst 49757 8062 49758 49764 49768
subst 49757 49758 49752 49759 49769
= 49753 13
spec 5806 5 5807
refl 8081
law 49773
subst 49771 8080 21864 49772 49774
subst 49755 49279 49752 49770 49775
subst 49754 8081 49752 49776 49774
+ 142 13
+ 394 21932
= 49779 1
+ 5 22095
= 49781 8
refl 49649
law 49783
subst 49782 8080 21864 49772 49784
spec 8041 1 8042
spec 44348 5 49786
subst 49780 49649 49752 49785 49787
= 49746 2133
refl 8061
law 49790
subst 49789 8 13 38949 49791
subst 49747 49778 49752 49788 49792
subst 49747 49752 8081 49777 49793
subst 49748 8080 127 49751 49794
subst 49747 128 17 49337 49795
mp 49744 49745 49796
intro 49797
mp 2137 4725 49798
intro 49799
gen 49800
mp 131 4725 49801
intro 49802
dne 49803
mp 2474 4725 49804
intro 49805
gen 49806
mp 131 4725 49807
intro 49808
dne 49809
intro 49810
intro 49811
gen 49812
gen 49813
gen 49814
mp 141 49743 49815
intro 49816
= 38547 1
spec 121 0 4725
= 7100 1
subst 49820 5 1 4725 38550
mp 49818 49819 49821
intro 49822
intro 49823
gen 49824
gen 49825
mp 126 49817 49826
intro 49827
= 18937 208
spec 115 51 4725
subst 2224 208 246 46399 32558
subst 46385 246 208 49831 46383
mp 49829 49830 49832
intro 49833
gen 49834
mp 118 49828 49835
intro 49836
spec 110 1 4725
mp 3 49838 36599
intro 49839
gen 49840
mp 113 49837 49841
intro 49842
= 18919 1
spec 105 0 4725
mp 49844 49845 46389
intro 49846
gen 49847
mp 108 49843 49848
intro 49849
* 1 0
= 49851 0
spec 100 0 4725
mul0 1
law 49854
mp 49852 49853 49855
intro 49856
gen 49857
mp 103 49850 49858
intro 49859
spec 95 1 4725
mp 56 49861 44477
intro 49862
gen 49863
mp 98 49860 49864
intro 49865
spec 90 51 4725
mp 53 49867 44024
intro 49868
gen 49869
mp 93 49866 49870
intro 49871
* 69 208
* 17 236
= 49873 49874
imp 84 49875
all 49876
* 59 0
* 5 49851
= 49878 49879
ind 84
* 69 0
= 49882 1
= 19715 70
= 1 19723
refl 49851
law 49886
subst 49885 49851 0 49855 49887
refl 19723
law 49889
subst 49884 0 49851 49888 49890
= 1 19715
mul0 5
law 49893
subst 49892 19723 0 49894 49890
subst 8446 19723 49879 49891 49895
mul0 59
law 49897
subst 49883 0 49879 49896 49898
mp 49880 49881 49899
* 378 6
= 49901 1
+ 82 69
* 378 5
+ 49904 378
= 49905 1
+ 83 69
+ 47033 378
= 49908 1
+ 59 5
* 17 49910
+ 69 17
* 127 49912
= 49913 268
= 1 48685
mulS 5 1
law 49916
refl 236
law 49918
subst 49915 236 49910 49917 49919
refl 49911
law 49921
subst 49914 49910 236 49920 49922
= 1 49913
* 127 956
+ 47033 268
= 49925 49926
spec 16026 59 16027
spec 49927 5 49928
subst 49924 49911 49907 49929 49922
subst 49909 49911 49874 49923 49930
= 49905 46155
refl 49903
law 49933
subst 49932 82 83 4725 49934
subst 49906 49907 49874 49931 49935
mulS 69 1
law 49937
subst 49902 49903 49874 49936 49938
intro 49939
gen 49940
mp 49877 49900 49941
gen 49942
gen 49943
mp 87 49872 49944
intro 49945
* 1472 5
= 49947 1
* 1 18
* 5 1472
= 49950 1
+ 15933 64
+ 3867 7197
= 49953 1
+ 70 64
+ 163 7197
= 49956 35111
spec 66 1 4725
spec 65 5 49958
refl 49955
law 49960
subst 49957 64 59 49959 49961
= 49953 48762
spec 65 17 49958
refl 49952
law 49965
subst 49963 15933 70 49964 49966
subst 49954 49955 77 49962 49967
* 5 128
+ 3867 59
= 49969 49970
spec 73 17 44016
spec 49971 5 49972
subst 49951 49952 77 49968 49973
* 1472 1
* 1 1472
= 49975 49976
spec 66 18 4725
spec 49977 1 49978
subst 49948 49949 77 49974 49979
gen 49980
gen 49981
gen 49982
mp 81 49946 49983
intro 49984
* 17 48886
+ 69 235
= 49986 49987
imp 72 49988
all 49989
* 5 18919
+ 59 19723
= 49991 49992
ind 72
* 17 38547
= 49995 1
= 69 1
+ 59 0
+ 69 0
= 49999 956
refl 49998
law 50001
subst 50000 0 19723 49895 50002
= 1 49999
add0 59
law 50005
subst 50004 49998 59 50006 50002
subst 49997 49998 49992 50003 50007
= 49995 70
refl 49991
law 50010
subst 50009 18919 1 46389 50011
subst 49996 59 49992 50008 50012
mp 49993 49994 50013
* 127 48901
= 50015 1
* 17 9
* 127 48899
= 50018 1
+ 68 17
* 127 18
+ 50021 127
= 50022 1
+ 71 17
+ 378 163
+ 50025 127
= 50026 1
+ 70 17
+ 69 50028
+ 163 127
+ 378 50030
= 50031 1629
mulS 17 1
law 50033
subst 48606 235 50028 50034 48608
refl 50029
law 50036
subst 50032 50028 235 50035 50037
+ 50025 1
+ 378 35111
= 50039 50040
+ 36642 1
+ 1286 8
= 50042 50043
all 50044
spec 23 69 4725
spec 50045 70 50046
spec 50041 17 50047
subst 50027 50029 49987 50038 50048
= 50022 7093
refl 50020
law 50051
subst 50050 68 71 4725 50052
subst 50023 50024 49987 50049 50053
mulS 17 8
law 50055
subst 50019 50020 49987 50054 50056
= 50015 268
refl 49986
law 50059
subst 50058 48886 9 48904 50060
subst 50016 50017 49987 50057 50061
intro 50062
gen 50063
mp 49990 50014 50064
gen 50065
gen 50066
mp 75 49985 50067
intro 50068
= 236 47886
imp 65 50070
all 50071
= 49851 48
ind 65
= 19723 1
subst 35096 48 0 35094 35098
subst 50075 0 48 50076 49855
mp 50073 50074 50077
= 48685 1
= 49912 1
+ 64 5
* 6 17
= 1 50082
spec 62 1 4725
spec 61 5 50084
refl 47886
law 50086
subst 50083 47886 50081 50085 50087
= 49912 42
refl 49910
law 50090
subst 50089 59 64 4725 50091
subst 50080 50081 47886 50088 50092
subst 50079 49910 47886 50093 49917
intro 50094
gen 50095
mp 50072 50078 50096
gen 50097
mp 67 50069 50098
intro 50099
* 6 208
+ 236 208
= 50101 50102
imp 61 50103
all 50104
+ 49851 0
= 47995 50106
ind 61
= 47999 1
+ 19723 0
= 1 50110
add0 49851
law 50112
refl 50106
law 50114
subst 50111 50106 49851 50113 50115
subst 8446 49851 50106 50116 49888
subst 50109 0 50106 50117 48003
mp 50107 50108 50118
* 183 6
= 50120 1
+ 36787 183
= 50122 1
+ 60 6
+ 69 5
+ 50125 183
= 50126 1
+ 60 5
s 50128
+ 50125 17
s 50130
= 50131 1
+ 49910 1
s 50133
+ 49912 5
s 50135
= 50136 1
+ 49910 208
+ 49912 6
= 50139 49111
refl 50138
law 50141
subst 50140 49910 236 49920 50142
= 1 50139
addS 49910 1
law 50145
subst 50144 50138 50134 50146 50142
subst 50137 50138 50102 50143 50147
= 50131 208
+ 50125 1
+ 956 5
= 50150 50151
+ 475 1
+ 1629 5
= 50153 50154
all 50155
spec 29 59 4725
spec 50156 1 50157
spec 50152 5 50158
refl 50129
law 50160
subst 50149 50128 50133 50159 50161
subst 50132 50134 50102 50148 50162
addS 60 5
law 50164
subst 50127 50129 50102 50163 50165
= 50122 49114
subst 50167 58 60 4725 48115
subst 50123 50124 50102 50166 50168
mulS 6 1
law 50170
subst 50121 48113 50102 50169 50171
intro 50172
gen 50173
mp 50105 50119 50174
gen 50175
mp 63 50100 50176
intro 50177
* 51 208
= 50179 208
imp 56 50180
all 50181
= 19784 0
ind 56
mp 50183 50184 19863
* 51 6
= 50186 1
+ 55 51
+ 1151 51
= 50189 1
+ 55 0
s 50191
+ 1151 0
s 50193
= 50194 1
s 55
= 1152 208
refl 50196
law 50198
subst 50197 55 1 4725 50199
= 50194 208
add0 55
law 50202
refl 50192
law 50204
subst 50201 50191 55 50203 50205
subst 50195 50196 208 50200 50206
addS 55 0
law 50208
subst 50190 50192 208 50207 50209
mulS 51 1
law 50211
subst 50187 50188 208 50210 50212
intro 50213
gen 50214
mp 50182 50185 50215
mp 57 50178 50216
intro 50217
= 7186 1
+ 49851 1
+ 19723 5
= 50221 1
= 50221 13
refl 50220
law 50224
subst 50223 49851 0 49855 50225
subst 50222 2 1 36599 50226
mulS 1 0
law 50228
subst 50219 50220 1 50227 50229
gen 50230
mp 54 50218 50231
intro 50232
* 0 208
= 50234 0
imp 49 50235
all 50236
* 0 0
= 50238 0
ind 49
mul0 0
law 50241
mp 50239 50240 50242
* 0 6
= 50244 1
+ 48 0
+ 35095 0
= 50247 1
add0 48
law 50249
subst 50248 48 0 4725 50250
mulS 0 1
law 50252
subst 50245 50246 0 50251 50253
intro 50254
gen 50255
mp 50237 50243 50256
mp 50 50233 50257
intro 50258
= 128 25
imp 50260 16947
= 143 8
imp 50262 21376
all 50263
spec 40 17 4725
spec 50264 5 50265
spec 50261 1 50266
= 3116 1
spec 14 5 46382
subst 50268 13 8 50269 4725
subst 22190 42 8 50270 21894
mp 36 50267 50271
intro 50272
gen 50273
gen 50274
gen 50275
mp 47 50259 50276
intro 50277
+ 17 208
= 50279 48886
imp 50280 37
imp 38 50281
all 50282
= 38547 18919
imp 50284 119
ind 38
subst 49820 18919 1 46389 4725
subst 1671 38547 1 50287 38553
intro 50288
mp 50285 50286 50289
= 49154 9
inj 25 8
law 50292
+ 127 6
= 50294 1
subst 50295 48886 9 48904 4725
= 1 50294
addS 17 1
law 50298
refl 50279
law 50300
subst 50297 50279 49154 50299 50301
subst 49157 50279 9 50296 50302
mp 50291 50293 50303
mp 36 4725 50304
intro 50305
intro 50306
gen 50307
mp 50283 50290 50308
gen 50309
gen 50310
mp 41 50278 50311
intro 50312
+ 127 18
= 50314 1
+ 1472 5
= 50316 1
+ 21932 1
= 3106 44608
spec 43877 17 43878
spec 50319 1 50320
= 50316 13
refl 19
law 50323
subst 50322 18 21932 21946 50324
subst 50317 50318 31 50321 50325
= 1 50316
+ 1472 1
= 50328 44607
spec 8083 5 8084
spec 50329 1 50330
subst 50327 19 20 50331 50324
subst 50315 19 31 50326 50332
gen 50333
gen 50334
gen 50335
mp 35 50313 50336
intro 50337
+ 17 13
+ 150 17
= 1 50340
spec 8083 1 8084
spec 43876 5 50342
refl 26
law 50344
subst 50341 26 50339 50343 50345
= 50314 128
refl 20
law 50348
subst 50347 8 13 38949 50349
subst 50315 50339 26 50346 50350
subst 50317 20 26 50351 50331
gen 50352
gen 50353
gen 50354
mp 30 50338 50355
intro 50356
+ 18 208
+ 17 48886
= 50358 50359
imp 21 50360
all 50361
+ 8 0
+ 5 18919
= 50363 50364
ind 21
+ 18 0
= 50367 1
= 18 25
= 1 38547
refl 18919
law 50371
subst 50370 18919 1 46389 50372
subst 50369 1 18919 50373 38555
add0 8
law 50375
subst 50368 8 50364 50374 50376
mp 50365 50366 50377
+ 1472 6
= 50379 1
s 19
s 50316
= 50382 1
s 20
s 50314
= 50385 1
+ 17 9
+ 127 48899
= 50388 128
refl 50387
law 50390
subst 50389 9 48886 48907 50391
= 1 50388
addS 17 8
law 50394
subst 50393 50387 50384 50395 50391
subst 50386 50387 50359 50392 50396
= 50382 208
refl 50381
law 50399
subst 50398 19 20 4725 50400
subst 50383 50384 50359 50397 50401
addS 18 1
law 50403
subst 50380 50381 50359 50402 50404
intro 50405
gen 50406
mp 50362 50378 50407
gen 50408
gen 50409
mp 24 50357 50410
intro 50411
= 48886 46334
imp 14 50413
all 50414
= 18919 2
ind 14
= 1 38980
refl 2
law 50419
subst 50418 2 1 36599 50420
subst 49818 1 2 50421 46389
mp 50416 50417 50422
s 13
= 1 46337
spec 11 1 4725
spec 10 5 50426
subst 50425 46334 50424 50427 46401
= 48899 208
refl 9
law 50430
subst 50429 8 13 4725 50431
subst 48900 50424 46334 50428 50432
subst 49122 9 46334 50433 48904
intro 50434
gen 50435
mp 50415 50423 50436
gen 50437
mp 16 50412 50438
intro 50439
+ 6 208
s 48886
= 50441 50442
imp 10 50443
all 50444
+ 208 0
= 50446 46386
ind 10
+ 6 0
= 50449 1
subst 2454 1 18919 50373 32558
add0 208
law 50452
subst 50450 208 46386 50451 50453
mp 50447 50448 50454
+ 183 6
= 50456 1
s 7
s 46340
= 50459 1
s 9
s 48899
= 50462 208
refl 50461
law 50464
subst 50463 9 48886 48907 50465
= 50459 208
refl 50458
law 50468
subst 50467 7 9 4725 50469
subst 50460 50461 50442 50466 50470
addS 6 1
law 50472
subst 50457 50458 50442 50471 50473
intro 50474
gen 50475
mp 50445 50455 50476
gen 50477
mp 12 50440 50478
intro 50479
+ 0 208
= 50481 208
imp 3 50482
all 50483
= 19878 0
ind 3
mp 50485 50486 19880
+ 0 6
= 50488 1
s 2
s 38980
= 50491 208
refl 50490
law 50493
subst 50492 2 1 4725 50494
addS 0 1
law 50496
subst 50489 50490 208 50495 50497
intro 50498
gen 50499
mp 50484 50487 50500
mp 4 50480 50501"
run_cmd PeanisMeta.Checked.install ``target ``certificate `CarmEulerLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((n4 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n3 + n2)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (n3 + n2)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n3 + n2)) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n5 + (n0 * n8))) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n3 + (n6 * n2))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n0 * n8)) = (n5 + (n0 * n9))) → False)) → False) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (n8 = (Nat.succ 0))))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n0) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11))) → False)) → False) → False)) → False)) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n0) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n4 = n3)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n2) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((n2 * n8) + n4) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n6 + (n0 * n8)) = (n7 + (n0 * n9))) → False)) → False) → False)) → False))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, ((n4 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n3 + n2))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (n3 + n2)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n3 + n2)) * n8))) + n6)))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n5 + (n0 * n8)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n3 + (n6 * n2)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9))) + n7)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n0 * n8)) = (n5 + (n0 * n9))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n1)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n0)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11)))))) ∧ (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n0)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → False) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n2)))))))) → ((((n2 = 0) → (n4 = n3)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n2)) → ((∃ n8 : Nat, (((Nat.succ n4) + n8) = n2)) ∧ (∃ n8 : Nat, (((n2 * n8) + n4) = n3))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n6 + (n0 * n8)) = (n7 + (n0 * n9))))))))))))))))))))))) :=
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
end CarmEulerLinked
